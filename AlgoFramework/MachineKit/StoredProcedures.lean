import Engine.Library.SharedWorkspace
import Engine.Library.StoredProgramCase
import Engine.Library.StoredProcedure
import MachineKit.MatchViews
import MachineKit.StoredDecisions
import MachineKit.StoredTail
import MachineKit.QuoteValue

/-! Elaborate mathematical calls without introducing a separate source
language. Procedure arguments, results and captured variables are ordinary
values. Representations are inferred from their types. -/

namespace MachineKit.Control.Quote.Stored
open Lean Meta Engine
open Engine.Stored

private def inspect {α I F B : Type} (q : TreeRecursion α I F B)
    (x : I × BinaryTree α) : Decision (I × BinaryTree α) F B :=
  match x.2 with
  | .nil => .done (q.leaf x.1)
  | .node a l r =>
    match q.node x.1 a l r with
    | .done b => .done b
    | .left i f => .next (i,l) f
    | .right i f => .next (i,r) f

/-- Expose just the changing field of a product as a discriminant. -/
private def adaptStep {α I F B X G Y : Type} {frame : Stored α F G} {s : Stored α I X}
    {t : Stored α B Y} (q : TreeRecursion α I F B)
    (code : DecisionCode (s.prod (tree α)) (s.prod (tree α)) frame t (inspect q)) :
    DecisionCode (s.prod (tree α)) (s.prod (tree α)) frame t q.step where
  run := code.run
  ok := by
    rintro rows x ⟨i,v⟩ wf h
    cases v <;> exact code.ok wf h

def treeCodes (α q : Expr) : MetaM (Expr × Expr) := do
  let code ← decision α (← mkAppM ``inspect #[q])
  let code ← mkAppM ``adaptStep #[q,code]
  let combine ← resume α (← mkAppM ``TreeRecursion.resume #[q])
  return (code,combine)

private def conditional {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {guard : A → Prop} {d : DecidablePred guard} {p q : A → Charged B}
    (test : Read s (plain α Bool) (fun x => @decide (guard x) (d x)))
    (l : Program s t p) (r : Program s t q) :
    Program s t (fun x => @ite (Charged B) (guard x) (d x) (p x) (q x)) :=
  (Program.branch test l r).congr (fun x => by
    letI := d x
    simp only [decide_eq_true_eq])

private def boolCase {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {guard : A → Bool} {p q : A → Charged B}
    (test : Read s (plain α Bool) guard) (l : Program s t p) (r : Program s t q) :
    Program s t (fun x => cond (guard x) (p x) (q x)) :=
  (Program.branch test l r).congr (fun x => by cases guard x <;> rfl)

private def sharedIf {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {guard : A → Prop} {d : DecidablePred guard} {p q : A → Charged B}
    (test : Read s (plain α Bool) (fun x => @decide (guard x) (d x)))
    (l : Program s t p) (r : Program s t q) (e : r.code.Scratch = l.code.Scratch)
    (initial : cast e r.code.start = l.code.start) :
    Program s t (fun x => @ite (Charged B) (guard x) (d x) (p x) (q x)) :=
  (Program.choose test l r e initial).congr (fun x => by
    letI := d x
    simp only [decide_eq_true_eq])

private def sharedCond {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {guard : A → Bool} {p q : A → Charged B}
    (test : Read s (plain α Bool) guard) (l : Program s t p) (r : Program s t q)
    (e : r.code.Scratch = l.code.Scratch) (initial : cast e r.code.start = l.code.start) :
    Program s t (fun x => cond (guard x) (p x) (q x)) :=
  (Program.choose test l r e initial).congr (fun x => by cases guard x <;> rfl)

-- A routine always returns its workspace in its initial state. Equal
-- types and seeds therefore suffice to reuse that storage, independently
-- of either routine's implementation or the caller's live variables.
private def shared? (l r : Expr) : MetaM (Option (Expr × Expr)) := do
  let init := fun p => do
    let code ← mkAppM ``Program.code #[p]
    mkAppM ``Routine.start #[code]
  let a ← init l
  let b ← init r
  let S ← inferType a
  unless ← isDefEq S (← inferType b) do return none
  unless ← isDefEq a b do return none
  return some (← mkEqRefl S,← mkEqRefl a)

private def forms : List Name :=
  [``TreeRecursion.call, ``Ranked.call, ``Charged.free, ``Charged.thenDo, ``Charged.map,
    ``Bind.bind, ``Pure.pure, ``Functor.map, ``ite, ``cond]

-- Move a shared producer outside a choice without executing either
-- continuation eagerly. The equality also preserves the exact charge.
private theorem shareIf {A B : Type} (p : Prop) [Decidable p] (a : Charged A)
    (f g : A → Charged B) :
    a.thenDo (fun z => if p then f z else g z) =
      if p then a.thenDo f else a.thenDo g := by
  by_cases h : p <;> simp only [h, if_true, if_false]

private theorem shareCond {A B : Type} (p : Bool) (a : Charged A)
    (f g : A → Charged B) :
    a.thenDo (fun z => cond p (f z) (g z)) =
      cond p (a.thenDo f) (a.thenDo g) := by
  cases p <;> rfl

-- Lean's do notation can distribute a common continuation over the two
-- arms. Share it too, exposing the original calls for further composition.
private theorem joinIf {A B : Type} (p : Prop) [Decidable p] (a b : Charged A)
    (f : A → Charged B) :
    (if p then a else b).thenDo f = if p then a.thenDo f else b.thenDo f := by
  by_cases h : p <;> simp only [h, if_true, if_false]

private theorem joinCond {A B : Type} (p : Bool) (a b : Charged A)
    (f : A → Charged B) :
    (cond p a b).thenDo f = cond p (a.thenDo f) (b.thenDo f) := by
  cases p <;> rfl

private def factor? (e : Expr) : MetaM (Option Expr) := do
  let l ← Quote.expose e.appFn!.appArg! forms
  let r ← Quote.expose e.appArg! forms
  let bind := fun t : Expr => t.isAppOf ``Charged.thenDo || t.isAppOf ``Bind.bind
  unless bind l && bind r do return none
  let a := l.appFn!.appArg!
  let b := r.appFn!.appArg!
  let args := e.getAppArgs
  let prove := fun (prop bool : Name) (u v w : Expr) => do
    if e.isAppOf ``ite then
      return some (← mkAppOptM prop
        #[none,none,some args[1]!,some args[2]!,some u,some v,some w])
    return some (← mkAppM bool #[args[1]!,u,v,w])
  if ← withReducible (isDefEq a b) then
    return ← prove ``shareIf ``shareCond a l.appArg! r.appArg!
  if ← withReducible (isDefEq l.appArg! r.appArg!) then
    return ← prove ``joinIf ``joinCond a b l.appArg!
  return none

private def inputOf (x arg : Expr) : MetaM Expr := mkLambdaFVars #[x] arg

-- Returning a pure value after a call only transforms its output. Even
-- when the continuation reads the old argument, it needs no new scratch.
private def continueWith (f g : Expr) (keep : Bool) : MetaM Expr := do
  if g.isAppOf ``Program.action then
    let p ← if keep then mkAppM ``Program.keep #[f] else pure f
    return ← mkAppM ``Program.postcompose #[p,g.appArg!]
  if let some (e,h) ← shared? f g then
    let p ← if keep then mkAppM ``Program.keep #[f] else pure f
    return ← mkAppM ``Program.chain #[p,g,e,h]
  mkAppM (if keep then ``Program.bind else ``Program.thenDo) #[f,g]

/-- A continuation is compiled once in the extended environment. The
outer variable and the new result may occur freely in its body. -/
private partial def translate (s x term : Expr) : MetaM Expr := do
  let (α,A,_) ← parts s
  -- Keep the discriminant available before unfolding an equation compiler
  -- matcher. Each branch has the original input and its bound fields.
  let e ← Stored.expose term
  if let some (family, m) ← storedMatch? α x e then
    let scrut ← read s (← inputOf x m.scrutinee)
    let empty ← translate s x m.nilBody
    let node ← lambdaTelescope m.nodeFun fun xs body =>
      translate m.nodeRep xs[0]! body
    let law := if family == ``List then ``Program.listCase else ``Program.treeCase
    return ← mkAppM law #[scrut,empty,node,m.source,m.nilEq,m.nodeEq]
  if let some eq ← MatchViews.head? e then
    let code ← translate s x (← inferType eq).appArg!
    return ← mkAppM ``Program.congr #[code,← inputOf x (← mkEqSymm eq)]
  unless forms.any (e.isAppOf ·) do
    if let some r ← reduceRecMatcher? e then
      if r != e then return ← translate s x r
    if let some r ← unfoldDefinition? e true then
      if r != e then return ← translate s x r
  if e.isAppOf ``Charged.free || e.isAppOf ``Pure.pure then
    return ← mkAppM ``Program.action #[← write s (← inputOf x e.appArg!)]
  if e.isAppOf ``TreeRecursion.call then
    let q := e.appFn!.appFn!.appArg!
    let arg ← mkAppM ``Prod.mk #[e.appFn!.appArg!,e.appArg!]
    let (step,cont) ← treeCodes α q
    let sub ← mkAppM ``Program.structural #[q,step,cont]
    return ← mkAppM ``Program.precompose #[sub,← write s (← inputOf x arg)]
  if e.isAppOf ``Ranked.call then
    let q := e.appFn!.appArg!
    let step ← decision α (← mkAppM ``Ranked.step #[q])
    let tail ← if q.isAppOf ``Recursive.ranked then
        observing? (tailProof q.appArg!)
      else pure none
    let sub ← match tail with
      | some h => mkAppM ``Program.tail #[q,step,h]
      | none => do
        let cont ← resume α (← mkAppM ``Ranked.resume #[q])
        mkAppM ``Program.ranked #[q,step,cont]
    return ← mkAppM ``Program.precompose #[sub,← write s (← inputOf x e.appArg!)]
  let map := e.isAppOf ``Charged.map || e.isAppOf ``Functor.map
  if map || e.isAppOf ``Charged.thenDo || e.isAppOf ``Bind.bind then
    let first := if map then e.appArg! else e.appFn!.appArg!
    let k := if map then e.appFn!.appArg! else e.appArg!
    let f ← translate s x first
    let B := (← whnf (← inferType first)).appArg!
    let rep ← representation α B
    -- After its last use an input need not survive the call.
    if !k.containsFVar x.fvarId! then
      return ← withLocalDeclD `answer B fun y => do
        let g ← if map then mkAppM ``Program.action #[← write rep k]
          else translate rep y (mkApp k y)
        continueWith f g false
    let pair ← mkAppM ``Prod #[A,B]
    let input ← mkAppM ``Engine.Stored.prod #[s,rep]
    withLocalDeclD `ctx pair fun z => do
      let a ← mkAppM ``Prod.fst #[z]
      let b ← mkAppM ``Prod.snd #[z]
      let body := mkApp (k.replaceFVar x a) b
      let g ← if map then
          mkAppM ``Program.action #[← write input (← inputOf z body)]
        else translate input z body
      continueWith f g true
  else if e.isAppOf ``ite || e.isAppOf ``cond then
    if let some h ← factor? e then
      let p ← translate s x (← inferType h).appFn!.appArg!
      return ← mkAppM ``Program.congr #[p,← inputOf x h]
    let args := e.getAppArgs
    let test ← if e.isAppOf ``ite then
        mkAppOptM ``decide #[some args[1]!,some args[2]!]
      else pure args[1]!
    let expr ← read s (← inputOf x test)
    let yes ← translate s x e.appFn!.appArg!
    let no ← translate s x e.appArg!
    if let some (eq,h) ← shared? yes no then
      let law := if e.isAppOf ``ite then ``sharedIf else ``sharedCond
      return ← mkAppM law #[expr,yes,no,eq,h]
    let law := if e.isAppOf ``ite then ``conditional else ``boolCase
    mkAppM law #[expr,yes,no]
  else
    throwError "expected pure, a recursive call, a binding or a branch, found {e}"

private def operation (s step : Expr) : MetaM Expr := do
  let (_,A,_) ← parts s
  withLocalDeclD `input A fun x => do
    let i ← mkAppM ``Prod.fst #[x]
    let state ← mkAppM ``Prod.snd #[x]
    let e ← Quote.expose (mkApp2 step i state) [``Charged.value]
    unless e.isAppOf ``Charged.value do
      throwError "expected the value of a charged procedure, found {e}"
    translate s x e.appArg!

/-- Resolve a service carrying a mathematical tree across requests. -/
def procedure (α I step : Expr) : MetaM Expr := do
  let input ← mkAppM ``Engine.Stored.prod
    #[← mkAppM ``plain #[α,I], ← mkAppM ``tree #[α]]
  mkAppM ``Program.fromEmpty #[← operation input step]

/-- The same procedure proof works for products of values and roots.
The initial-state proof chooses the representation used by the operation. -/
def fromInitial (α initial step : Expr) : MetaM Expr := do
  let seed ← seedCode α initial
  let state := (← inferType seed).appFn!.appArg!
  let I := (← whnf (← inferType step)).bindingDomain!
  let input ← mkAppM ``Engine.Stored.prod #[← mkAppM ``plain #[α,I],state]
  mkAppM ``Program.fromSeed #[← operation input step,seed]

end MachineKit.Control.Quote.Stored
