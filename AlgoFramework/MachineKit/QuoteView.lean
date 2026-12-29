import MachineKit.QuoteAction
import MachineKit.Recode
import Engine.Allocate
import Engine.ScopeTransfer
import MachineKit.RowAllocate
import MachineKit.RowAccess

/-! Representation changes are proved on mathematical values, before
the expression compiler assigns locations. A change of representation is
accepted only when the physical computation and storage both agree. -/

namespace MachineKit.Control
open Engine

theorem Layout.Agrees.pair {A B X Y : Type} [Layout A] [Layout B] [Layout X] [Layout Y]
    {f : A → X} {g : B → Y} (a : Agrees f) (b : Agrees g) :
    Agrees (fun x : A × B => (f x.1, g x.2)) :=
  ⟨fun _ => congrArg₂ List.append (a.fields _) (b.fields _),
   fun _ => congrArg₂ List.append (a.arrays _) (b.arrays _)⟩

namespace Quote
open Lean Meta

/-- A representation is a tree of independently replaceable fields.
The witness certifies equality of the abstract and concrete layouts. -/
inductive View where
  | plain (type : Expr)
  | packed (type : Expr)
  | pair (left right : View)

namespace View

partial def ofType (A : Expr) : MetaM View := do
  let t ← shape A
  if t.isAppOf ``Prod then
    let a ← ofType t.appFn!.appArg!
    let b ← ofType t.appArg!
    if let (.plain _, .plain _) := (a,b) then return .plain t
    return .pair a b
  if t.isAppOf ``List && t.appArg!.isAppOf ``Prod then
    return .packed t
  return .plain t

def plain? : View → Bool
  | .plain _ => true
  | _ => false

def original : View → Expr
  | .plain t | .packed t => t
  | .pair a b => mkApp2 (mkConst ``Prod [0,0]) a.original b.original

def physical : View → Expr
  | .plain t => t
  | .packed _ => mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat)
      (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  | .pair a b => mkApp2 (mkConst ``Prod [0,0]) a.physical b.physical

private def select (snd : Bool) (x : Expr) : MetaM Expr := do
  let proj ← mkAppM (if snd then ``Prod.snd else ``Prod.fst) #[x]
  expose proj primitives

def encode (v : View) (x : Expr) : MetaM Expr := do
  match v with
  | .plain _ => return x
  | .packed _ => mkAppM ``rows #[x]
  | .pair a b =>
    mkAppM ``Prod.mk #[← a.encode (← select false x), ← b.encode (← select true x)]

def forward (v : View) : MetaM Expr :=
  withLocalDeclD `s v.original fun x => do mkLambdaFVars #[x] (← v.encode x)

def agrees (v : View) : MetaM Expr := do
  match v with
  | .plain t => mkAppOptM ``Layout.Agrees.refl #[some t, none]
  | .packed _ => mkAppM ``Layout.Agrees.via #[← v.forward]
  | .pair a b => mkAppM ``Layout.Agrees.pair #[← a.agrees, ← b.agrees]

/-- Substitute only complete representations of source fields. A field
which has no representation left at the end signals an unsupported operation. -/
private def abstractFields (v : View) (x y e : Expr) : MetaM Expr := do
  match v with
  | .pair a b =>
    let e ← a.abstractFields (← select false x) (← select false y) e
    b.abstractFields (← select true x) (← select true y) e
  | _ => return (← kabstract e (← v.encode x)).instantiate1 y

-- A field is identified by a path from a fixed local variable. The two
-- projection syntaxes and aliases of the product type denote the same
-- path. Match a packed field only together with its entire encoding.
private partial def path? (x : Expr) (e : Expr) (path : List Bool := []) :
    Option (List Bool) := do
  if e == x then return path
  let (snd,p) ← part? e
  path? x p (snd :: path)

private abbrev Fields := Std.HashMap (List Bool × Bool) Expr

private def fields (y : Expr) (path : List Bool) (acc : Fields) : View → MetaM Fields
  | .pair a b => do
    let l ← fields (← select false y) (false :: path) acc a
    fields (← select true y) (true :: path) l b
  | .packed _ => pure (acc.insert (path.reverse, true) y)
  | .plain _ => pure (acc.insert (path.reverse, false) y)

/-- Rewrite all recognized projections in one walk through the term.
The pointwise representation equation is still checked below. -/
private def projectFields (v : View) (x y e : Expr) : MetaM Expr := do
  let table ← fields y [] {} v
  let result := e.replace fun term => do
    if !term.hasFVar then return term
    let packed := term.isAppOfArity ``rows 3
    let p ← path? x (if packed then term.appArg! else term)
    table[(p, packed)]?
  if result.containsFVar x.fvarId! then return ← v.abstractFields x y result
  return result

private def rule? (e : Expr) : MetaM (Option Expr) := do
  if let some (xs,i,z) := lookup? e then
    if (← shape (← inferType z)).isAppOf ``Prod then
      let read ← mkAppM ``Row.fetch #[xs,i]
      let defaultValue := (← inferType read).appFn!.appArg!.appArg!
      let read ← if ← withTransparency .default (isDefEq z defaultValue) then pure read
        else mkAppM ``Row.fetchWith #[xs,i,z]
      if e.isAppOf ``List.getD then
        let h ← mkAppOptM ``List.getD_eq_getElem?_getD #[none,some xs,some i,some z]
        return some (← mkEqTrans h read)
      return some read
  if e.isAppOfArity ``List.length 2 then
    if (← shape e.appFn!.appArg!).isAppOf ``Prod then
      return some (← mkAppM ``Row.length #[e.appArg!])
  if e.isAppOfArity ``rows 3 then
    let xs := e.appArg!
    if xs.isAppOfArity ``List.set 4 then
      return some (← mkAppM ``Row.replace
        #[xs.appFn!.appFn!.appArg!,xs.appFn!.appArg!,xs.appArg!])
  return none

-- A decision depends on the same operands as the visible guard.
-- Expose them together before rewriting reads, including those used
-- as indices of further reads. Otherwise the guard alone can change
-- while the implicit decision still refers to the unrepresented row.
private def alignGuards (t : Expr) : MetaM Expr :=
  Meta.transform t (post := fun e => do
    if e.isAppOfArity ``ite 5 && !e.hasLooseBVars then
      let args := e.getAppArgs
      let type := mkApp (mkConst ``Decidable) args[1]!
      if let some d ← synthInstance? type then
        if ← isDefEq args[2]! d then return .done (mkAppN e.getAppFn (args.set! 2 d))
    return .continue)

-- Simplifier congruence handles binders, including the proof arguments
-- of dependent branches. Each rewrite is justified by a representation
-- law. The unconditional read is reserved for the layout's zero.
private def laws (t : Expr) : MetaM (Expr × Expr) := do
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[]
  let pre : Simp.Simproc := fun e => do
    if !e.hasFVar then return .continue
    let some h ← rule? e | return .continue
    let eq ← inferType h
    unless ← withTransparency .default (isDefEq e eq.appFn!.appArg!) do
      throwError "the representation law does not cover {e}"
    return .visit { expr := eq.appArg!, proof? := some h }
  let (out,_) ← Simp.main t ctx (methods := { pre })
  return (out.expr, ← out.getProof)

-- When the whole result depends on a test, represent the two results
-- separately. In particular, taking a field of a conditional pair must
-- not hide the update which changes that field.
private partial def acrossCases (encode : Expr → MetaM Expr) (v : Expr) :
    MetaM (Expr × Expr) := do
  if !v.isAppOfArity ``ite 5 then
    let t ← encode v
    return (t,← mkEqRefl t)
  let a := v.getAppArgs
  let f ← withLocalDeclD `branch a[0]! fun z => do mkLambdaFVars #[z] (← encode z)
  let h ← mkAppOptM ``apply_ite #[none,none,some f,some a[1]!,some a[2]!,some a[3]!,some a[4]!]
  let (_,yes) ← acrossCases encode a[3]!
  let (_,no) ← acrossCases encode a[4]!
  let branches := (← inferType h).appArg!
  let step ← mkCongr (← mkCongrArg branches.appFn!.appFn! yes) no
  return ((← inferType step).appArg!,← mkEqTrans h step)

-- The control pass must see a choice of fields even when a later
-- operation will project the chosen record after this pass finishes.
private theorem chooseFields {A B : Type} (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y) =
      ((if p then x.1 else y.1), (if p then x.2 else y.2)) := by
  split <;> rfl

private theorem fstIf {A B : Type} (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y).1 = if p then x.1 else y.1 := by split <;> rfl

private theorem sndIf {A B : Type} (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y).2 = if p then x.2 else y.2 := by split <;> rfl

private theorem rowsIf {A : Type} [Formalgo.Code A Nat] (p : Prop) [Decidable p]
    (xs ys : List A) : rows (if p then xs else ys) = if p then rows xs else rows ys := by
  split <;> rfl

-- Find the first mismatched component before reporting a large product.
private partial def mismatch (left right : Expr) : MetaM (Expr × Expr) := do
  if left.isApp && right.isApp && left.getAppNumArgs == right.getAppNumArgs &&
      (← isDefEq left.getAppFn right.getAppFn) then
    for a in left.getAppArgs, b in right.getAppArgs do
      unless ← isDefEq a b do return ← mismatch a b
  return (left, right)

/-- Translate a function and return the pointwise commuting equation.
The equation is checked against its required type where it is used. -/
def transport (a : View) (f : Expr) (encodeResult : Expr → MetaM Expr) :
    MetaM (Expr × Expr) :=
  withLocalDeclD `original a.original fun x =>
  withLocalDeclD `physical a.physical fun y => do
    let (t,distributed) ← acrossCases encodeResult (← normalize (mkApp f x))
    -- Project each field before looking for row laws. Two alternatives
    -- can update different scalars while retaining the very same array.
    let mut rules : SimpTheorems := {}
    for n in [``fstIf, ``sndIf, ``chooseFields, ``rowsIf, ``ite_self] do rules ← rules.addConst n
    let ctx ← Simp.mkContext {failIfUnchanged := false} #[rules]
    let (separate,_) ← simp t ctx
    let (term,eq) ← laws (← alignGuards separate.expr)
    let proof ← mkEqTrans distributed (← mkEqTrans (← separate.getProof) eq)
    let raw ← a.projectFields x y term
    let result ← Meta.transform raw (post := fun e => do
      if e.isAppOfArity ``ite 5 && e.containsFVar x.fvarId! then
        let args := e.getAppArgs
        if args[2]!.containsFVar x.fvarId! && !args[1]!.containsFVar x.fvarId! then
          let d ← synthInstance (mkApp (mkConst ``Decidable) args[1]!)
          return .done (mkAppN e.getAppFn (args.set! 2 d))
      return .continue)
    if result.containsFVar x.fvarId! then
      let mut stuck := result
      for _ in [:90] do
        let some arg := stuck.getAppArgs.find? (·.containsFVar x.fvarId!) | break
        if (path? x arg).isSome then break
        stuck := arg
      throwError "the observation {stuck} still needs a representation law"
    let ax ← a.encode x
    let restored := result.replaceFVar y ax
    unless ← withTransparency .all (isDefEq restored term) do
      let (got,want) ← mismatch restored term
      throwError "a projected component has representation {got}, expected {want}"
    let (r,_) ← simp result ctx
    let g ← mkLambdaFVars #[y] r.expr
    let law := (← r.getProof).replaceFVar y ax
    return (g, ← mkLambdaFVars #[x] (← mkEqSymm (← mkEqTrans proof law)))

def action (a b : View) (f : Expr) : MetaM Expr := do
  profileitM Exception "QuoteView.action" (← getOptions) do
    let (g,eq) ← a.transport f b.encode
    mkAppM ``Kernel.Recode.action #[← a.forward,← b.forward,f,g,eq]

def predicate (a : View) (p : Expr) : MetaM (Expr × Expr) := do
  let (q,eq) ← a.transport p pure
  withLocalDeclD `x a.original fun x => do
    let le ← mkAppM ``iff_of_eq #[mkApp eq x]
    return (q,← mkLambdaFVars #[x] le)

/-- Infer representation parameters from the body, before checking the guard. -/
private theorem loopVia {A X : Type} {input : A → X} {p : Kernel A A} {q : Kernel X X}
    (h : Kernel.Recode input input p q) (g : A → Prop) (test : X → Prop)
    (eq : ∀ x, test (input x) ↔ g x) :
    Kernel.Recode input input (Kernel.loop g p) (Kernel.loop test q) :=
  Kernel.Recode.loop g test eq h

private theorem branchVia {A B X Y : Type} {input : A → X} {output : B → Y}
    {p r : Kernel A B} {q s : Kernel X Y} (h : Kernel.Recode input output p q)
    (j : Kernel.Recode input output r s) (g : A → Prop) (test : X → Prop)
    (eq : ∀ x, test (input x) ↔ g x) :
    Kernel.Recode input output (Kernel.branch g p r) (Kernel.branch test q s) :=
  Kernel.Recode.branch g test eq h j

/-- Allocation preserves the representation of all earlier components. -/
private theorem allocateVia {A X : Type} (input : A → X)
    (len value : A → Nat) (size init : X → Nat)
    (hl : ∀ x, size (input x) = len x) (hv : ∀ x, init (input x) = value x) :
    Kernel.Recode input (fun y => (input y.1, y.2)) (Kernel.allocate len value)
      (Kernel.allocate size init) := by
  constructor
  rintro x y k ⟨rfl,rfl⟩
  change (input x, List.replicate (len x) (value x)) =
    (input x, List.replicate (size (input x)) (init (input x))) ∧ len x + 1 = size (input x) + 1
  rw [hl, hv]
  exact ⟨rfl,rfl⟩

private def forms : List Name :=
  [``Kernel.act, ``Kernel.first, ``Kernel.second, ``Kernel.thenDo, ``Kernel.loop,
   ``Kernel.branch, ``Kernel.allocate, ``Kernel.allocateRows, ``Kernel.scope,
   ``Kernel.localArray, ``Row.logicalAllocate]

private def identityWhenMissing (p : Expr) : Option Expr → MetaM Expr
  | some proof => pure proof
  | none => mkAppM ``Kernel.Expansion.refl #[p]

/-- Repricing is independent of representation. A packed row can take
several scalar writes to initialize. Lift that expansion through the
surrounding control constructs before changing any layout. -/
partial def reprice? (p : Expr) : MetaM (Option Expr) := do
  let t ← expose p forms
  if t.isAppOf ``Kernel.allocateRows then
    let R ← shape t.appFn!.appFn!.appArg!
    if R.isConstOf ``Nat then return none
    return some (← mkAppM ``Row.allocate_expand #[R,t.appArg!])
  if t.isAppOf ``Kernel.thenDo || t.isAppOf ``Kernel.branch then
    let l := t.appFn!.appArg!
    let r := t.appArg!
    let a ← reprice? l
    let b ← reprice? r
    if a.isNone && b.isNone then return none
    let a ← identityWhenMissing l a
    let b ← identityWhenMissing r b
    if t.isAppOf ``Kernel.thenDo then
      return some (← mkAppM ``Kernel.Expansion.thenDo #[a,b])
    return some (← mkAppM ``Kernel.Expansion.branch #[a,b,t.appFn!.appFn!.appArg!])
  if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
    let some h ← reprice? t.appFn!.appArg! | return none
    let op := if t.isAppOf ``Kernel.first then ``Kernel.Expansion.first
      else ``Kernel.Expansion.second
    return some (← mkAppM op #[h,t.appArg!])
  if t.isAppOf ``Kernel.loop || t.isAppOf ``Kernel.scope || t.isAppOf ``Kernel.localArray then
    let some h ← reprice? t.appArg! | return none
    if t.isAppOf ``Kernel.scope then return some (← mkAppM ``Kernel.Expansion.scope #[h])
    if t.isAppOf ``Kernel.localArray then
      return some (← mkAppM ``Kernel.Expansion.localArray
        #[t.appFn!.appFn!.appArg!,t.appFn!.appArg!,h])
    return some (← mkAppM ``Kernel.Expansion.loop #[h,t.appFn!.appArg!])
  return none

/-- Recode a control region with one consistent view on every edge.
A region whose endpoints are unchanged may be lowered independently. -/
partial def region (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteView.region" (← getOptions) do
    let ty ← whnf (← inferType p)
    let a ← ofType ty.appFn!.appArg!
    let b ← ofType ty.appArg!
    if a.plain? && b.plain? then return ← mkAppM ``Kernel.Recode.refl #[p]
    let t ← expose p forms
    if t.isAppOf ``Kernel.scope then
      let target ← whnf (← inferType t.appArg!)
      let temp ← ofType (← shape target.appArg!).appArg!
      return ← mkAppM ``Kernel.Recode.scope #[← b.forward,← temp.forward,← region t.appArg!]
    if t.isAppOf ``Row.logicalAllocate then
      let R ← shape t.appFn!.appFn!.appFn!.appArg!
      let len := t.appArg!
      let (l,eq) ← a.transport len pure
      let zero ← mkAppOptM ``Inhabited.default #[some R,none]
      return ← mkAppM ``Row.allocate_recode #[R,← a.forward,len,l,eq,← mkEqRefl zero]
    if t.isAppOf ``Kernel.allocateRows then
      let R ← shape t.appFn!.appFn!.appArg!
      unless R.isConstOf ``Nat do throwError "packed row initialization needs repricing"
      let len := t.appArg!
      let init ← withLocalDeclD `input a.original fun x => mkLambdaFVars #[x] (mkNatLit 0)
      return ← region (← mkAppM ``Kernel.allocate #[len,init])
    if t.isAppOf ``Kernel.act then return ← a.action b t.appArg!
    if t.isAppOf ``Kernel.allocate then
      let len := t.appFn!.appArg!
      let init := t.appArg!
      let (l,hl) ← a.transport len pure
      let (v,hv) ← a.transport init pure
      return ← mkAppM ``allocateVia #[← a.forward,len,init,l,v,hl,hv]
    if t.isAppOf ``Kernel.thenDo then
      return ← mkAppM ``Kernel.Recode.thenDo #[← region t.appFn!.appArg!,← region t.appArg!]
    if t.isAppOf ``Kernel.loop then
      let g := t.appFn!.appArg!
      let (test,eq) ← a.predicate g
      return ← mkAppM ``loopVia #[← region t.appArg!,g,test,eq]
    if t.isAppOf ``Kernel.branch then
      let g := t.appFn!.appFn!.appArg!
      let (test,eq) ← a.predicate g
      return ← mkAppM ``branchVia
        #[← region t.appFn!.appArg!,← region t.appArg!,g,test,eq]
    if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
      let op := if t.isAppOf ``Kernel.first then ``Kernel.Recode.first else ``Kernel.Recode.second
      let held ← ofType t.appArg!
      return ← mkAppM op #[← region t.appFn!.appArg!, ← held.forward]
    throwError "no representation transport for {p}"

private def applyRecode (rule : Name) (code h input output : Expr) : MetaM Expr := do
  let ht ← inferType h
  let ct ← inferType code
  let it ← inferType input
  let ot ← inferType output
  if ht.isAppOfArity ``Engine.Kernel.Recode 8 &&
      (ct.isAppOfArity ``Compiled 6 || ct.isAppOfArity ``Pass 6) &&
      it.isAppOfArity ``Layout.Agrees 5 &&
      ot.isAppOfArity ``Layout.Agrees 5 then
    let ha := ht.getAppArgs
    let ia := it.getAppArgs
    let oa := ot.getAppArgs
    return mkAppN (mkConst rule) #[ha[0]!, ha[1]!, ha[2]!, ha[3]!,
      ia[2]!, oa[2]!, ia[3]!, oa[3]!,
      ha[4]!, ha[5]!, ha[6]!, ha[7]!,
      ct.appArg!, code, h, input, output]
  mkAppM rule #[code, h, input, output]

def implement (a b : View) (h : Expr) (result : Result) : M Result := do
  profileitM Exception "QuoteView.implement" (← getOptions) do
    let input ← a.agrees
    let output ← b.agrees
    match result with
    | .stable code => return .stable (← applyRecode ``Compiled.recode code h input output)
    | .grows code rate => return .grows (← applyRecode ``Pass.recode code h input output) rate

end View

end Quote
end MachineKit.Control
