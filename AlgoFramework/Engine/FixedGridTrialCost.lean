import Engine.FixedGridFlatController

/-!
# Explicit controller cost from public input bits and support

The generic coordinate envelope increases only the word logarithm
by a constant factor. Uniform sparse support and a public input
metric bound therefore yield the intended per-draw local charge.
-/

namespace Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR

theorem supportCap_le_of_rows (s : Static) (S : Nat)
    (h : ∀ i : Nat, i < s.1.length → rowCount s i ≤ S) : supportCap s ≤ S := by
  have step (xs : List Nat) (hx : ∀ i ∈ xs, i < s.1.length) :
      (xs.map (rowCount s)).foldr max 0 ≤ S := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i is ih =>
      exact max_le (h i (hx i (by simp))) (ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)))
  exact step _ (fun i hi => List.mem_range.mp hi)

theorem trialBits_le_bits (x : FlatTrialInput) {b : Nat} (hx : inputMetric x ≤ 2^b) :
    trialBits x ≤ 3*b+9 := by
  have hp : 1 ≤ (2 : Nat)^b := Nat.pow_pos (by decide)
  have hm : inputMetric x+2 ≤ 4*2^b := by omega
  have hpow : trialCoordinateCap x ≤ 2^(3*b+8) := calc
    _ ≤ 4*(4*2^b)^3 := by unfold trialCoordinateCap; gcongr
    _ = _ := by rw [Nat.mul_comm 3 b,pow_add,pow_mul,Nat.mul_pow]; norm_num; ring
  have hlog : (trialCoordinateCap x).log2 ≤ 3*b+8 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide) _)
  unfold trialBits
  omega

/-- Uniform bound for the same work atom used by the word theorem.
The controller's local budgets retain the sampler depths, bisection
depth and maximum sparse row support. -/
theorem flatControllerWork_le_bits (x : FlatTrialInput) {b s : Nat}
    (hx : inputMetric x ≤ 2^b)
    (hs : ∀ i : Nat, i < x.1.2.1.1.length → rowCount x.1.2.1 i ≤ s) :
    flatControllerWork x ≤ (x.1.1.length/2)*(trialFee x.1.2 s (3*b+9)+5)+5 := by
  have hB := trialBits_le_bits x hx
  have hS := supportCap_le_of_rows _ s hs
  have ht : trialFee x.1.2 (supportCap x.1.2.1) (trialBits x) ≤ trialFee x.1.2 s (3*b+9) := by
    unfold trialFee
    dsimp only
    gcongr
  unfold flatControllerWork flatTrialWork
  rw [show (x.1.1.length/2)*(trialFee x.1.2 s (3*b+9)+5)+5 =
    (x.1.1.length/2)*(trialFee x.1.2 s (3*b+9)+4)+5+x.1.1.length/2 by ring]
  gcongr

end Engine.FixedGrid.Storage
