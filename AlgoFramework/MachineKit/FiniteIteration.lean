import Engine.IndexedIteration
import Engine.FieldInclusion
import Engine.SetTable
import Engine.FiniteCoordinates
import Engine.FiniteExtrema
import Engine.IndexCut
import MachineKit.Packing
import MachineKit.TableViews
import MachineKit.ScalarLeaf

/-! A finite family is a function in a proof. Its coordinates are stored
only inside the implementation. Infer three commuting equations, at
initialization, at one update, and at final observation. None of the
equations depends on the algorithm's mathematical postcondition. -/

namespace MachineKit.Control.Quote.Families
open Lean Meta Engine

open Engine.Coordinates
variable {n : Nat}

private theorem at_materialize {α : Type} [Inhabited α] (f : Fin n → α) (i : Fin n) :
    f i = read (materialize f) i.val := by
  change _ = vector n (materialize f) i
  rw [vector_materialize]

private theorem tabulate_agrees {α : Type} [Inhabited α] (f : Fin n → α) (g : Nat → α)
    (h : ∀ i, f i = g i.val) : materialize f = tabulate n g :=
  materialize_eq h

private theorem replace_agrees {α : Type} [Inhabited α] (old f : Fin n → α) (g : Nat → α)
    (h : ∀ i, f i = g i.val) : materialize f = replace (materialize old) g := by
  rw [replace, length_materialize, materialize_eq h]

private theorem total_agrees (f : Fin n → Nat) (g : Nat → Nat)
    (h : ∀ i, f i = g i.val) : (∑ j, f j) = IndexFold.sum n g :=
  (IndexFold.sum_eq (fun i => (h i).symm)).symm

private theorem least_agrees (hn : 0 < n) (f : Fin n → Nat) (g : Nat → Nat)
    (h : ∀ i, f i = g i.val) : (IndexFold.argmin hn f).val = IndexFold.least n g :=
  IndexFold.argmin_val hn h

private theorem greatest_agrees (hn : 0 < n) (f : Fin n → Nat) (g : Nat → Nat)
    (h : ∀ i, f i = g i.val) : (IndexFold.argmax hn f).val = IndexFold.greatest n g :=
  IndexFold.argmax_val hn h

private theorem same_index {α : Type} (i j : Fin n) (yes no : α) :
    (if i = j then yes else no) = if i.val = j.val then yes else no := by
  simp [Fin.ext_iff]

private theorem indexChoice (test : Prop) [Decidable test] (a b : Fin n) :
    (if test then a else b).val = if test then a.val else b.val := by
  split <;> rfl

private def dim? (A : Expr) : MetaM (Option Expr) := do
  let t ← whnf A
  unless t.isForall && !t.bindingBody!.hasLooseBVars do return none
  let value ← whnf t.bindingBody!
  unless ← isScalarLeaf value do return none
  let idx ← whnf t.bindingDomain!
  unless idx.isAppOfArity ``Fin 1 do return none
  return some idx.appArg!

private def pair (a b : Expr) := mkAppM ``Prod.mk #[a,b]

-- Only the dimensions depend on the input. The type of the stored
-- state must be uniform across all invocations.
private partial def fields (s : Expr) : MetaM Expr := do
  let A ← whnf (← inferType s)
  if let some v ← TableViews.represent? s then return v
  if let some v ← SignedColumns.represent? s then return v
  if (← dim? A).isSome then return ← mkAppM ``Coordinates.materialize #[s]
  if A.isAppOf ``Prod then
    return ← pair (← fields (← mkAppM ``Prod.fst #[s])) (← fields (← mkAppM ``Prod.snd #[s]))
  if (← isScalarLeaf A) || A.isAppOf ``List then return s
  let d ← Packing.ofType A
  if d.plain then return s
  let z ← whnf (← mkAppM ``Domain.encode #[d.domain,s])
  unless z.isAppOf ``Prod.mk do return z
  fields z

private def stops : List Name :=
  SignedColumns.heads ++
  [``Coordinates.materialize, ``Rectangle.materialize, ``Coordinates.read,
   ``Rectangle.read, ``Grid.bounded,
   ``Bool.and, ``Bool.or, ``Bool.not, ``Bool.true, ``Bool.false,
   ``Fin.val, ``IndexFold.argmin, ``IndexFold.argmax, ``Finset.sum, ``Function.update,
   ``Membership.mem, ``Decidable.decide, ``Inclusion.encode,
   ``LT.lt, ``LE.le, ``Eq, ``Ne, ``Not, ``And, ``Or, ``List.replicate] ++ primitives

private def same (e : Expr) : MetaM (Expr × Expr) := do return (e,← mkEqRefl e)

private def result (h : Expr) : MetaM (Expr × Expr) := do
  return ((← inferType h).appArg!,h)

private def binary (f : Expr) (l r : Expr × Expr) : MetaM (Expr × Expr) := do
  return (mkApp2 f l.1 r.1, ← mkCongr (← mkCongrArg f l.2) r.2)

private def unindex (i body : Expr) : MetaM Expr := do
  let v ← mkAppM ``Fin.val #[i]
  let expr ← kabstract body v
  if expr.containsFVar i.fvarId! then throwError "unrepresented finite index in {body}"
  return Lean.mkLambda `index .default (mkConst ``Nat) expr

-- Reading a field and retaining that same field are different operations.
-- A projection into another slot is a copy. Derive the tabulation equation
-- for it like any other pointwise assignment, including in cyclic moves.
private def retained (old : Option Expr) (value : Expr) : MetaM Bool :=
  match old with
  | none => pure true
  | some previous => isDefEq previous value

mutual

-- Abstract just the natural value of i in the lowered expression.
-- The proof of agreement still quantifies over i in the original Fin n.
private partial def agreed (f : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType f)
  withLocalDeclD `i t.bindingDomain! fun i => do
    let (expr,h) ← lower (mkApp f i) none
    return (← unindex i expr, ← mkLambdaFVars #[i] h)

private partial def agreement₂ (f : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType f)
  let u ← whnf t.bindingBody!
  withLocalDeclD `row t.bindingDomain! fun i =>
  withLocalDeclD `col u.bindingDomain! fun j => do
    let (expr,h) ← lower (mkApp2 f i j) none
    return (← unindex i (← unindex j expr), ← mkLambdaFVars #[i,j] h)

private partial def lower (e : Expr) (old : Option Expr) : MetaM (Expr × Expr) := do
  let t ← expose e stops
  if t.isAppOf ``Rectangle.materialize then
    let f ← expose t.appArg! (``TableViews.project :: stops)
    let producer := if f.isAppOf ``TableViews.project then f.appArg! else f
    let src ← expose producer (``Nat.iterate :: stops)
    if src.isFVar || src.isProj || (part? src).isSome then
      if ← retained old t then return ← same t
    let (g,h) ← agreement₂ f
    if let some u := old then
      if u.isAppOf ``Rectangle.materialize then
        return ← result (← mkAppM ``TableViews.replace_agrees #[u.appArg!,f,g,h])
    return ← result (← mkAppM ``TableViews.tabulate_agrees #[f,g,h])
  if let some h ← TableViews.read? t stops then
    let (v,l) ← lower (← inferType h).appArg! old
    return (v,← mkEqTrans h l)
  if let some h ← SignedColumns.equation? t then
    let (v,l) ← lower (← inferType h).appArg! old
    return (v,← mkEqTrans h l)
  if t.isAppOfArity ``Prod.mk 4 then
    let prev := old.filter (·.isAppOf ``Prod.mk)
    return ← binary t.appFn!.appFn!
      (← lower t.appFn!.appArg! (prev.map (·.appFn!.appArg!)))
      (← lower t.appArg! (prev.map (·.appArg!)))
  if t.isAppOf ``Coordinates.materialize then
    let f ← expose t.appArg! (``SignedColumns.column :: stops)
    if f.isAppOf ``SignedColumns.column then
      let src ← expose f.appArg! (``Nat.iterate :: stops)
      if src.isAppOfArity ``Function.update 6 then
        let h ← mkAppM ``SignedColumns.materialize_update
          #[f.appFn!.appArg!, src.appFn!.appFn!.appArg!, src.appFn!.appArg!, src.appArg!]
        let (v,proof) ← lower (← inferType h).appArg! none
        return (v,← mkEqTrans h proof)
      if src.isFVar || src.isProj || (part? src).isSome then
        if ← retained old t then return ← same t
    if f.isAppOfArity ``Function.update 6 then
      let h ← mkAppM ``Coordinates.materialize_update
        #[f.appFn!.appFn!.appArg!, f.appFn!.appArg!, f.appArg!]
      let (v,proof) ← lower (← inferType h).appArg! none
      return (v,← mkEqTrans h proof)
    if f.isFVar || f.isProj || (part? f).isSome then
      if ← retained old t then return ← same t
    let (g,h) ← agreed f
    if let some u := old then
      if u.isAppOf ``Coordinates.materialize then
        return ← result (← mkAppM ``replace_agrees #[u.appArg!,f,g,h])
    if !g.bindingBody!.hasLooseBVars then
      return ← result (← mkAppM ``Coordinates.materialize_const
        #[t.appFn!.appArg!,g.bindingBody!])
    return ← result (← mkAppM ``tabulate_agrees #[f,g,h])
  if t.isAppOf ``Finset.sum then
    let f := t.appArg!
    let (g,h) ← agreed f
    return ← result (← mkAppM ``total_agrees #[f,g,h])
  if t.isAppOfArity ``Membership.mem 5 then
    let s := t.appFn!.appArg!
    let i := t.appArg!
    if let some h ← observing? (mkAppM ``Inclusion.mem_members #[s,i]) then
      let (out,proof) ← lower (← inferType h).appArg! old
      return (out,← mkEqTrans h proof)
  if t.isAppOfArity ``Decidable.decide 2 then
    let p ← expose t.appFn!.appArg! [``Membership.mem, ``Eq, ``LE.le, ``LT.lt]
    if p.isAppOfArity ``Membership.mem 5 then
      if let some h ← observing? (mkAppM ``Inclusion.decide_mem_members
          #[p.appFn!.appArg!,p.appArg!]) then
        let (out,proof) ← lower (← inferType h).appArg! old
        return (out,← mkEqTrans h proof)
  if t.isAppOf ``Fin.val then
    let i ← expose t.appArg! stops
    if i.isAppOfArity ``ite 5 then
      let a := i.getAppArgs
      let h ← mkAppOptM ``indexChoice #[none,some a[1]!,some a[2]!,some a[3]!,some a[4]!]
      let (out,proof) ← lower (← inferType h).appArg! old
      return (out,← mkEqTrans h proof)
    if i.isAppOf ``IndexFold.argmin || i.isAppOf ``IndexFold.argmax then
      let (g,h) ← agreed i.appArg!
      let op := if i.isAppOf ``IndexFold.argmin then ``least_agrees else ``greatest_agrees
      return ← result (← mkAppM op #[i.appFn!.appArg!, i.appArg!,g,h])
    if i.isAppOf ``Fin.mk then return ← lower i.appFn!.appArg! none
    if i.isApp then
      let d ← mkAppM ``Inclusion.index #[t.appFn!.appArg!]
      if let some h ← observing? (mkAppM ``Inclusion.read_family #[d,i.appFn!,i.appArg!]) then
        let (out,proof) ← lower (← inferType h).appArg! old
        return (out,← mkEqTrans h proof)
    return ← same t
  let readType ← if t.isApp then dim? (← inferType t.appFn!) else pure none
  if readType.isSome then
    let h ← mkAppM ``at_materialize #[t.appFn!,t.appArg!]
    let (idx,b) ← lower (← mkAppM ``Fin.val #[t.appArg!]) none
    let readFn := (← inferType h).appArg!.appFn!
    let f ← expose t.appFn! stops
    if f.isAppOf ``Function.update then
      let (table,ht) ← lower readFn.appArg! none
      let aligned ← mkCongr (← mkCongrArg readFn.appFn! ht) b
      return (mkApp2 readFn.appFn! table idx,← mkEqTrans h aligned)
    return (mkApp readFn idx, ← mkEqTrans h (← mkCongrArg readFn b))
  if t.isAppOfArity ``ite 5 then
    let a := t.getAppArgs
    let cond ← expose a[1]! [``Membership.mem, ``Eq, ``LE.le, ``LT.lt, ``Not, ``And, ``Or]
    let finite ← if cond.isAppOfArity ``Eq 3 then do
        pure ((← whnf cond.getAppArgs[0]!).isAppOf ``Fin)
      else pure false
    if finite then
      let h ← mkAppM ``same_index #[cond.appFn!.appArg!,cond.appArg!,a[3]!,a[4]!]
      let (v,k) ← lower (← inferType h).appArg! old
      return (v, ← mkEqTrans h k)
    let (q,h) ← lower cond none
    let (yes,l) ← lower a[3]! old
    let (no,r) ← lower a[4]! old
    let out ← mkAppM ``ite #[q,yes,no]
    let same ← mkAppM ``if_congr #[← mkAppM ``iff_of_eq #[h],l,r]
    return (out,same)
  if t.isAppOf ``Coordinates.read || t.isAppOf ``Rectangle.read || t.isAppOf ``List.set ||
      t.isAppOf ``Grid.bounded then
    let updated ← if t.isAppOf ``Coordinates.read then do
        let tab := t.appFn!.appArg!
        if tab.isAppOf ``Coordinates.materialize && tab.appArg!.isAppOf ``SignedColumns.column then
          pure ((← expose tab.appArg!.appArg! stops).isAppOf ``Function.update)
        else pure false
      else pure false
    let arity := if t.isAppOf ``Rectangle.read || updated then 2
      else if t.isAppOf ``Coordinates.read then 1
      else if t.isAppOf ``Grid.bounded || t.isAppOf ``List.set then 3 else 2
    let args := t.getAppArgs
    let mut v := mkAppN t.getAppFn (args.extract 0 (args.size-arity))
    let mut h ← mkEqRefl v
    for a in args.extract (args.size-arity) args.size do
      let (y,b) ← lower a none
      v := mkApp v y
      h ← mkCongr h b
    return (v,h)
  if [``HAdd.hAdd,``Nat.add,``HSub.hSub,``Nat.sub,``HMul.hMul,``Nat.mul,``Min.min,``Max.max,
      ``HDiv.hDiv,``Nat.div,``HMod.hMod,``Nat.mod,
      ``LT.lt,``LE.le,``Eq,``And,``Or,``Bool.and,``Bool.or].any t.isAppOf then
    return ← binary t.appFn!.appFn! (← lower t.appFn!.appArg! none) (← lower t.appArg! none)
  if [``Nat.succ,``Nat.pred,``Not,``Bool.not].any t.isAppOf then
    let (a,h) ← lower t.appArg! none
    return (mkApp t.appFn! a,← mkCongrArg t.appFn! h)
  same t

end

/-- Pointwise agreement for a read or update within another binding
construct. The caller determines how the outer state is represented. -/
def lowerValue (e : Expr) : MetaM (Expr × Expr) := lower e none

private theorem image_choice {A B : Type} (f : A → B) (p : Prop) [Decidable p] (a b : A) :
    f (if p then a else b) = if p then f a else f b := by split <;> rfl

/-- Move a state-wide choice outside its representation before visiting
fields. In particular, an idle branch can return the previous state
unchanged and a common guard is evaluated just once. -/
private def image (s v value : Expr) (old : Option Expr) : MetaM (Expr × Expr) := do
  let t ← expose value stops
  unless t.isAppOfArity ``ite 5 do return ← lower (v.replaceFVar s value) old
  let a := t.getAppArgs
  let h ← mkAppOptM ``image_choice
    #[none, none, some (← mkLambdaFVars #[s] v), some a[1]!, some a[2]!, some a[3]!, some a[4]!]
  let (u,b) ← lower (← inferType h).appArg! old
  return (u, ← mkEqTrans h b)

private partial def reuse (v u body : Expr) : MetaM Expr := do
  if v.isAppOf ``Prod.mk then
    let body ← reuse v.appFn!.appArg! (← mkAppM ``Prod.fst #[u]) body
    return ← reuse v.appArg! (← mkAppM ``Prod.snd #[u]) body
  return (← kabstract body v).instantiate1 u

/-- Synthesize the commuting equations. The caller must still plan the
resulting ordinary function and justify its cost. -/
def indexed? (x body op t : Expr) : MetaM (Option Expr) := do
  let S ← inferType op
  withLocalDeclD `s S fun s => do
    let v ← fields s
    unless (v.find? fun e => e.isConstOf ``Coordinates.materialize ||
        e.isConstOf ``Rectangle.materialize ||
        e.isConstOf ``Signed.pos).isSome do return none
    let U ← inferType v
    if U.containsFVar x.fvarId! then throwError "no uniform representation for {S}"
    let exposeResult := body.replace fun e => if e == op then some s else none
    let close := fun f => mkLambdaFVars #[x] f
    let closed := fun f => mkLambdaFVars #[x,s] f
    let step := t.appFn!.appFn!.appArg!
    let (start,h₀) ← image s v t.appArg! none
    let (move,h₁) ← image s v (mkApp step s) (some v)
    let (observed,h₂) ← lower exposeResult none
    withLocalDeclD `values U fun u => do
      let realize := fun val => do
        let f ← reuse v u val
        if f.containsFVar s.fvarId! then throwError "unrepresented coordinate in {f}"
        mkLambdaFVars #[x,u] f
      -- Lowering scalar consumers may have revealed further accesses
      -- through a named projection of the same endpoint. Abstract these
      -- only after lowering. The observation law is checked at the
      -- actual endpoint so it also covers those implicit accesses.
      let observed ← reuse (v.replaceFVar s op) u observed
      let plan ← mkAppM ``Algorithm.viaIndexedResult #[← closed v,← close t.appArg!,
        ← close step,← close t.appFn!.appArg!,← close body,← close start,
        ← realize move,← realize observed,← close h₀,← closed h₁,← close (h₂.replaceFVar s op)]
      return some plan

private def snapshot {X Y : Type} (f g : X → Y) (eq : ∀ x, f x = g x)
    (a : Algorithm g) : Algorithm f :=
  a.congr (fun x => (eq x).symm)

/-- A finite function can be observed directly without an enclosing
iteration. Use the same pointwise equations as initialization. -/
def snapshot? (x t : Expr) (recurse : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let marker := fun e : Expr => e.isConstOf ``Coordinates.materialize ||
    e.isConstOf ``Rectangle.materialize ||
    e.isConstOf ``Signed.pos || e.isConstOf ``Signed.neg
  if !marker t.getAppFn && !(t.isAppOf ``Prod.mk && (t.find? marker).isSome) then
    return none
  let (value,h) ← lower t none
  if (value.find? marker).isSome then return none
  let g ← mkLambdaFVars #[x] value
  return some (← mkAppM ``snapshot
    #[← mkLambdaFVars #[x] t, g, ← mkLambdaFVars #[x] h, ← recurse g])

end MachineKit.Control.Quote.Families
