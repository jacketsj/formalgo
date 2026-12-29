import MachineKit.Caps
import MachineKit.Protected
import Lean

/-! Transfer pointwise inequalities to the loop analyses. The compiler may
bound an update by a simpler expression without changing the update itself.
For example, if a nonnegative increment fits the remaining room below b,
adding it to a value x gives at most max x b, even when b < x. -/
namespace MachineKit.Control
open Layout

variable {A : Type} [Layout A] {u : A → A} {f g : A → Nat}

theorem Protected.under (a : Protected u g) (h : ∀ x, f x ≤ g x) :
    Protected u f :=
  ⟨fun hm hs => SizeOK.nat_iff.mpr ((h _).trans_lt (SizeOK.nat_iff.mp (a.sound hm hs)))⟩

def Change.under (a : Change u g) (h : ∀ x, f x ≤ g x) : Change u f where
  delta := a.delta
  sound hm hn hs ht :=
    SizeOK.nat_iff.mpr ((h _).trans_lt (SizeOK.nat_iff.mp (a.sound hm hn hs ht)))

namespace Quote.Bounds
open Lean Meta

private theorem capped {x d b : Nat} (h : d ≤ b - x) : x + d ≤ max x b := by omega

private theorem cappedLeft {x d b : Nat} (h : d ≤ b - x) : d + x ≤ max x b := by omega

private theorem both (p : Prop) [Decidable p] {x y a b : Nat}
    (left : p → x ≤ a) (right : ¬p → y ≤ b) :
    (if p then x else y) ≤ max a b := by
  split
  · exact (left ‹_›).trans (le_max_left _ _)
  · exact (right ‹_›).trans (le_max_right _ _)

private theorem left {x z : Nat} (h : x ≤ z) (y : Nat) : min x y ≤ z :=
  (min_le_left _ _).trans h

private theorem right (x : Nat) {y z : Nat} (h : y ≤ z) : min x y ≤ z :=
  (min_le_right _ _).trans h

-- The path stores the proposition and the local proof of its polarity.
-- It is valid only inside the branch that supplied the proof.
private structure Assumption where
  test : Expr
  taken : Bool
  proof : Expr

-- Find b with a proof of d ≤ b - x. A minimum may supply a bound from
-- either side. A decision repeated within a branch uses its path fact.
private partial def room? (path : List Assumption) (x d : Expr) : MetaM (Option Expr) := do
  if d.isAppOf ``HSub.hSub || d.isAppOf ``Nat.sub then
    if d.appArg! == x then return some (← mkAppM ``Nat.le_refl #[d])
  if d.isAppOf ``HDiv.hDiv || d.isAppOf ``Nat.div then
    let some h ← room? path x d.appFn!.appArg! | return none
    let hd ← mkAppM ``Nat.div_le_self #[d.appFn!.appArg!, d.appArg!]
    return some (← mkAppM ``Nat.le_trans #[hd, h])
  if d.isAppOf ``HMod.hMod || d.isAppOf ``Nat.mod then
    let some h ← room? path x d.appFn!.appArg! | return none
    let hd ← mkAppM ``Nat.mod_le #[d.appFn!.appArg!, d.appArg!]
    return some (← mkAppM ``Nat.le_trans #[hd, h])
  if d.isAppOf ``Min.min || d.isAppOf ``Nat.min then
    let l := d.appFn!.appArg!
    let r := d.appArg!
    if let some h ← room? path x r then return some (← mkAppM ``right #[l,h])
    if let some h ← room? path x l then return some (← mkAppM ``left #[h,r])
  if d.isAppOfArity ``ite 5 then
    let args := d.getAppArgs
    let some a := path.find? (·.test == args[1]!) | return none
    let some h ← room? path x (if a.taken then args[3]! else args[4]!) | return none
    let rule := if a.taken then ``if_pos else ``if_neg
    let eq ← mkAppOptM rule
      #[some args[1]!,some args[2]!,some a.proof,some args[0]!,some args[3]!,some args[4]!]
    return some (← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[eq],h])
  return none

private partial def upper? (path : List Assumption) (t : Expr) : MetaM (Option Expr) := do
  if t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add then
    let x := t.appFn!.appArg!
    let y := t.appArg!
    if let some h ← room? path x y then return some (← mkAppM ``capped #[h])
    if let some h ← room? path y x then return some (← mkAppM ``cappedLeft #[h])
  if t.isAppOf ``HDiv.hDiv || t.isAppOf ``Nat.div then
    return some (← mkAppM ``Nat.div_le_self #[t.appFn!.appArg!, t.appArg!])
  if t.isAppOf ``HMod.hMod || t.isAppOf ``Nat.mod then
    return some (← mkAppM ``Nat.mod_le #[t.appFn!.appArg!, t.appArg!])
  if t.isAppOfArity ``ite 5 && t.getAppArgs[0]!.isConstOf ``Nat then
    let args := t.getAppArgs
    let p := args[1]!
    let arm := fun (taken : Bool) (e : Expr) => do
      let ty := if taken then p else mkNot p
      withLocalDeclD `condition ty fun h => do
        let bound ← upper? (⟨p,taken,h⟩ :: path) e
        let proof ← bound.getDM (mkAppM ``Nat.le_refl #[e])
        return (bound.isSome, ← mkLambdaFVars #[h] proof)
    let (l,a) ← arm true args[3]!
    let (r,b) ← arm false args[4]!
    unless l || r do return none
    return some (← mkAppOptM ``both
      #[some p,some args[2]!,none,none,none,none,some a,some b])
  return none

/-- Return a strictly simpler upper expression and its pointwise proof.
All analysis runs on the normalized data arguments of one action. -/
def reduce? (x t : Expr) : MetaM (Option (Expr × Expr)) := do
  let some h ← upper? [] t | return none
  return some ((← inferType h).appArg!, ← mkLambdaFVars #[x] h)

end Quote.Bounds
end MachineKit.Control
