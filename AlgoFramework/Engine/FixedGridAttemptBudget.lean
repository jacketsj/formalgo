import Engine.FixedGridAttempt
import Engine.FixedGridFlatTrialWork
import Engine.FixedGridResidualCoordinates

/-!
# Uniform cost of a complete initialized attempt

No tape-dependent quantity occurs in the bound except the requested
length. Coordinates start at zero, and public power caps bound their
growth through the trial and both residual scans.
-/

namespace Engine.FixedGrid.Storage.Attempt

open Engine.WordMetric Engine.FixedGrid.Residual

structure Limits (x : Begin.Input) (s b : Nat) : Prop where
  params : Fits (2 ^ b) x.2.1
  price : priceNumeratorBound x.2.1 ≤ 2 ^ b
  response : responseNumeratorBound x.2.1 ≤ 2 ^ b
  support : ∀ i, rowCount (Begin.build x).1.1 i ≤ s

theorem initial (x : Begin.Input) (P : Nat) :
    CoordinatesWithin P (Begin.build x).2.1 := by
  let z := (Launch.frame (Begin.setup x)).2
  change CoordinatesWithin P (initialDynamic z)
  constructor
  · intro r hr
    have hr' := (List.mem_replicate.mp hr).2
    rw [hr']
    exact Nat.zero_le _
  · intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact Nat.zero_le _

def budget (x : Begin.Input) (n s b : Nat) :=
  let e := (Begin.build x).1
  Begin.work x + (n / 2 * (trialFee e s b + 4) + 5) + scanBound e.1 b + 3

theorem uniform_cost (x : Input) {s b : Nat} (h : Limits x.1.1 s b) :
    plan.cost x ≤ budget x.1.1 x.1.2.length s b := by
  let z := tape (Begin.build x.1.1, x.1.2)
  have hl := flatTrialPlan_cost_uniform z h.params (initial x.1.1 _) h.price h.response h.support
  have hc : CoordinatesWithin (2 ^ b) (ready x).2.2.1 :=
    flatPrefix_coordinates z _ (initial x.1.1 _) h.price h.response (z.1.1.length / 2)
  have hn : (ready x).2.1.1 ≤ 2 ^ b :=
    (nat_iff _ _).mp ((prod_iff _ _ _).mp h.params).1
  have hr := checkWork_of_coordinates (ready x) hn hc
  apply (cost_le x).trans
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hl) hr) le_rfl

end Engine.FixedGrid.Storage.Attempt
