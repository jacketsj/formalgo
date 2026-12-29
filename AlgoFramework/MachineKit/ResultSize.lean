import Engine.SizeBound
import MachineKit.InputViews
import MachineKit.ChargeBounds

/-! Predict the length of a field fed to a later traversal. Follow just
that field through updates and split on decisions without normalizing
their tests. The result is an inequality checked by Lean. -/

namespace MachineKit.Control.Quote.Work.ResultSize
open Lean Meta Engine

private theorem setLe {α : Type} (xs : List α) (i : Nat) (x : α) :
    (xs.set i x).length ≤ xs.length := Nat.le_of_eq List.length_set

private theorem reverseLe {α : Type} (xs : List α) :
    xs.reverse.length ≤ xs.length := Nat.le_of_eq List.length_reverse

private theorem mapLe {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length ≤ xs.length := Nat.le_of_eq (List.length_map _)

private theorem tailLe {α : Type} (xs : List α) :
    xs.tail.length ≤ xs.length := by simp

private theorem dropLe {α : Type} (n : Nat) (xs : List α) :
    (xs.drop n).length ≤ xs.length := by simp

private theorem takeLe {α : Type} (n : Nat) (xs : List α) :
    (xs.take n).length ≤ xs.length := by simp

private theorem rangeLe (n : Nat) : (List.range n).length ≤ n :=
  Nat.le_of_eq List.length_range

private theorem repeatLe {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length ≤ n := Nat.le_of_eq List.length_replicate

private theorem consLe {α : Type} (x : α) {xs : List α} {n : Nat}
    (h : xs.length ≤ n) : (x :: xs).length ≤ n + 1 :=
  Nat.add_le_add_right h 1

private theorem appendLe {α : Type} {xs ys : List α} {m n : Nat}
    (h : xs.length ≤ m) (g : ys.length ≤ n) : (xs ++ ys).length ≤ m + n := by
  rw [List.length_append]
  exact Nat.add_le_add h g

private theorem more {a n i : Nat} (h : a ≤ n + i) (k : Nat) : a + k ≤ n + (i + k) := by
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right h k

private theorem stable (n : Nat) : n ≤ n + 0 := Nat.le_refl _
private theorem fixed (n k : Nat) : k ≤ n + k := Nat.le_add_left _ _


/-- Reduce just the projections and beta-redexes that arise from passing
values between calls. Leave a projection of an iteration intact. -/
private partial def localHead (e : Expr) : Expr :=
  let t := e.consumeMData.headBeta.consumeMData
  if let .letE _ _ v b _ := t then localHead (b.instantiate1 v)
  else if t.isAppOfArity ``bindValue 4 then
    localHead (mkApp t.appArg! t.appFn!.appArg!)
  else if let some (second,p) := part? t then
    let q := localHead p
    if q.isAppOfArity ``Prod.mk 4 then localHead (if second then q.appArg! else q.appFn!.appArg!)
    else if p == q then t
    else if let .proj n i _ := t then mkProj n i q
    else mkApp t.appFn! q
  else t


private partial def base (t : Expr) : Expr :=
  if let some (_,p) := part? t then base p else t

private def len (xs : Expr) := mkAppM ``List.length #[xs]

private def project (xs p state : Expr) : Expr :=
  localHead (xs.replace fun e => if e == p then some state else none)

/-- Length estimates which ignore the actual elements. -/
private def shrink? (xs : Expr) : MetaM (Option (Expr × Expr)) := do
  if xs.isAppOfArity ``List.set 4 then
    let a := xs.getAppArgs
    return some (a[1]!,← mkAppM ``setLe (a.extract 1))
  let one := [(``List.reverse,``reverseLe), (``List.tail,``tailLe)]
  for (name,law) in one do
    if xs.isAppOf name then return some (xs.appArg!, ← mkAppM law #[xs.appArg!])
  let two := [(``List.map,``mapLe), (``List.filter,``List.length_filter_le),
    (``List.filterMap,``List.length_filterMap_le), (``List.take,``takeLe), (``List.drop,``dropLe)]
  for (name,law) in two do
    if xs.isAppOf name then
      return some (xs.appArg!, ← mkAppM law #[xs.appFn!.appArg!,xs.appArg!])
  return none

private def boundBy (a b : Expr) := mkAppM ``Nat.le_trans #[a,b]

/-- A local increase independent of the state can be paid for once per step. -/
private partial def gain (old now : Expr) : MetaM Expr := do
  let xs := localHead now
  if xs == old then return ← mkAppM ``stable #[← len old]
  if let some (ys,h) ← shrink? xs then return ← boundBy h (← gain old ys)
  if xs.isAppOfArity ``List.cons 3 then
    let h ← gain old xs.appArg!
    return ← mkAppM ``more #[h,mkNatLit 1]
  let p := base xs
  if p.isAppOfArity ``ite 5 then
    let a := p.getAppArgs
    return ← withLocalDeclD `state a[0]! fun s => do
      let size ← mkLambdaFVars #[s] (← len (project xs p s))
      let yes ← gain old (project xs p a[3]!)
      let no ← gain old (project xs p a[4]!)
      mkAppOptM ``SizeBound.branch #[none,none,none,none,some size,
        some a[1]!,some a[2]!,some a[3]!,some a[4]!,some yes,some no]
  let n ← if xs.isAppOf ``List.nil then pure (mkNatLit 0) else len xs
  mkAppM ``fixed #[← len old,n]

private partial def bound (values : Expr) : MetaM Expr := do
  let xs := localHead values
  if let some (ys,h) ← shrink? xs then return ← boundBy h (← bound ys)
  if xs.isAppOf ``List.nil then return ← mkAppM ``Nat.le_refl #[mkNatLit 0]
  if xs.isAppOf ``List.range then return ← mkAppM ``rangeLe #[xs.appArg!]
  if xs.isAppOf ``List.replicate then
    return ← mkAppM ``repeatLe #[xs.appFn!.appArg!,xs.appArg!]
  if xs.isAppOf ``List.cons then
    let h ← bound xs.appArg!
    return ← mkAppOptM ``consLe #[none,some xs.appFn!.appArg!,some xs.appArg!,none,some h]
  if xs.isAppOf ``List.append || xs.isAppOf ``HAppend.hAppend then
    let left := xs.appFn!.appArg!
    let right := xs.appArg!
    return ← mkAppOptM ``appendLe #[none,some left,some right,none,none,
      some (← bound left),some (← bound right)]
  let p := base xs
  let fold := p.isAppOfArity ``List.foldl 5
  unless fold || p.isAppOfArity ``Nat.iterate 4 do
    return ← mkAppM ``Nat.le_refl #[← len xs]
  let seed := if fold then p.appFn!.appArg! else p.appArg!
  let count := if fold then p.appArg! else localHead p.appFn!.appArg!
  let step := p.appFn!.appFn!.appArg!
  let start ← bound (project xs p seed)
  let rounds ← if fold then bound count
    else if count.isAppOfArity ``List.length 2 then bound count.appArg!
    else mkAppM ``Nat.le_refl #[count]
  withLocalDeclD `state (← inferType seed) fun s => do
    let old := project xs p s
    let size ← mkLambdaFVars #[s] (← len old)
    let prove := fun (args : Array Expr) => do
      let h ← gain old (project xs p (mkAppN step args))
      let k := (← inferType h).appArg!.appArg!
      if args.any (fun a => k.containsFVar a.fvarId!) then failure
      mkLambdaFVars args h
    let inc ← if fold then
        withLocalDeclD `item (← whnf (← inferType count)).appArg! fun a => prove #[s,a]
      else prove #[s]
    mkAppM (if fold then ``SizeBound.fold else ``SizeBound.iterate)
      #[size,step,seed,count,start,rounds,inc]

private def estimate? (term : Expr) : MetaM (Option Expr) := do
  let e := localHead term
  unless e.isAppOfArity ``List.length 2 do return none
  -- A caller can have a precise size theorem for a view, such as a
  -- single row of a table. Preserve it unless a producer lies beneath it.
  unless (e.appArg!.find? fun a => a.isConstOf ``Nat.iterate ||
      a.isConstOf ``List.foldl).isSome do return none
  let h ← bound e.appArg!
  if (← inferType h).appArg! == e then return none
  return some h

/-- Reduce administrative pairs before scanning costs. A loop body or
a guard may contain a complete copy of the previous computation. No
rewrite is needed under such expressions. -/
def prices? (raw : Expr) : MetaM (Option Expr) := do
  unless (raw.find? fun t => t.isConstOf ``Nat.iterate ||
      t.isConstOf ``List.foldl).isSome do return none
  let v ← Meta.transform raw (pre := fun t => do
    let head := localHead t
    if head != t then return .visit head
    if t.isAppOf ``List.foldl || t.isAppOf ``Nat.iterate || t.isAppOf ``ite then return .done t
    return .continue)
  let some h ← liftBound? estimate? false v | return none
  let some branches ← branchBound? (← inferType h).appArg! | return some h
  return some (← boundBy h branches)

end MachineKit.Control.Quote.Work.ResultSize
