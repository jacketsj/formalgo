import MachineKit.InvariantCharge

/-! Estimate the size of a field produced by a fold, including branches
that keep the old field, clear it or add a bounded number of entries. -/
namespace MachineKit.Control.Quote.Work
open Lean Meta

private theorem foldGrowth {S A : Type} (step : S → A → S) (seed : S)
    (size : S → Nat) (k : Nat) (localBound : ∀ s a, size (step s a) ≤ size s + k)
    (xs : List A) : size (xs.foldl step seed) ≤ size seed + k * xs.length := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
    have h := ih (step seed a)
    have h' := localBound seed a
    omega

private theorem choiceLe (p : Prop) [Decidable p] {a b n i j : Nat}
    (ha : a ≤ n + i) (hb : b ≤ n + j) : (if p then a else b) ≤ n + max i j := by
  split <;> omega

private theorem more {a n i : Nat} (h : a ≤ n + i) (k : Nat) : a + k ≤ n + (i + k) := by
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right h k

private theorem equalSize (n : Nat) : n ≤ n + 0 := Nat.le_refl _

private theorem fixedSize (n k : Nat) : k ≤ n + k := Nat.le_add_left _ _

private partial def gain (now old : Expr) : MetaM Expr := do
  if ← isDefEq now old then return ← mkAppM ``equalSize #[old]
  if now.isAppOfArity ``ite 5 then
    let args := now.getAppArgs
    let a ← gain args[3]! old
    let b ← gain args[4]! old
    return ← mkAppOptM ``choiceLe
      #[some args[1]!,some args[2]!,none,none,none,none,none,some a,some b]
  if now.isAppOf ``Nat.add || now.isAppOf ``HAdd.hAdd then
    return ← mkAppM ``more #[← gain now.appFn!.appArg! old,now.appArg!]
  if now.isAppOf ``Nat.succ then
    return ← mkAppM ``more #[← gain now.appArg! old,mkNatLit 1]
  mkAppM ``fixedSize #[old,now]

/-- Estimate the final length through any path of projections. A
per-step bound must be independent of the state and the current item. -/
def foldLengthBound? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``List.length 2 do return none
  let mut p := e.appArg!
  while let some (_,pair) := part? p do p := pair
  if p.isFVar || !p.isApp || p.hasLooseBVars then return none
  observing? do
    let t ← expose p ([``List.foldl, ``List.map, ``List.range,
      ``List.replicate, ``List.reverse, ``List.append] ++ primitives)
    unless t.isAppOfArity ``List.foldl 5 do failure
    let step := t.appFn!.appFn!.appArg!
    let seed := t.appFn!.appArg!
    let xs := t.appArg!
    let S ← inferType seed
    let A := (← whnf (← inferType xs)).appArg!
    withLocalDeclD `state S fun s =>
      withLocalDeclD `entry A fun a => do
        let size ← mkLambdaFVars #[s] (e.replace fun u => if u == p then some s else none)
        let now := (mkApp size (mkApp2 step s a)).headBeta
        let (next,equal) ← simplifySize now
        let proof ← gain next (mkApp size s)
        let bound ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[equal],proof]
        let k := (← inferType proof).appArg!.appArg!
        if k.containsFVar s.fvarId! || k.containsFVar a.fvarId! then failure
        let law ← mkAppM ``foldGrowth #[step,seed,size,k,← mkLambdaFVars #[s,a] bound,xs]
        let (_,eq) ← simplifySize (← inferType law).appArg!
        let result ← mkAppM ``Nat.le_trans #[law,← mkAppM ``Nat.le_of_eq #[eq]]
        check result
        return result

end MachineKit.Control.Quote.Work
