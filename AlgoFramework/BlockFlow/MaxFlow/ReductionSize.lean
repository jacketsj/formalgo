import BlockFlow.MaxFlow.ReductionFacts
import BlockFlow.MaxFlow.ReductionStart
import BlockFlow.Ipm.Driver.DataBounds
import BlockFlow.Gen.Dyadic

/-!
# L7: a decision-instance scale uniform over the binary search

The reduced graph has n vertices and M=m+2n+2 edges. For an
integral value F≤Σu, both Ubig and the starting cost have polynomial
bounds in n+m+2 and capMax+2. Inverse flows/slacks are at most two.
Consequently one R suffices for every IPM call of the search, with
ceil(log₂ R)=O(log(n+m)+log(capMax+2)).
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Ipm.Driver Finset

variable (P : Input)

/-- A uniform data scale for every threshold the search can query. -/
noncomputable def decisionScale : ℝ :=
  16 * ((P.n : ℝ) + P.m + 2) ^ 3 * ((P.capMax : ℝ) + 2)

/-- Each input capacity is bounded by capMax. -/
-- Sketch: It is a member of the finite supremum.
theorem cap_le_capMax (e : Fin P.m) : P.cap e ≤ P.capMax :=
  le_sup (f := P.cap) (mem_univ e)

/-- The total capacity is at most m times the largest capacity. -/
-- Sketch: Sum the pointwise supremum bound.
theorem capSum_le_mul_capMax : P.capSum ≤ P.m * P.capMax := by
  unfold capSum
  calc
    _ ≤ ∑ _e : Fin P.m, P.capMax := sum_le_sum (fun e _ => P.cap_le_capMax e)
    _ = _ := by simp

/-- The reduced large capacity has a bound independent of the target. -/
-- Sketch: Set T=n+m+2, U=capMax+2. Then F≤capSum≤TU,
-- capSum+2≤TU, and n+2≤T. Substitute in Ubig≤4T²U.
theorem Ubig_uniform_le (F : ℕ) (hF : F ≤ P.capSum) :
    (P.Ubig F : ℝ) ≤ 4 * ((P.n : ℝ) + P.m + 2) ^ 2 * ((P.capMax : ℝ) + 2) := by
  let T : ℝ := (P.n : ℝ) + P.m + 2
  let U : ℝ := (P.capMax : ℝ) + 2
  have hT : 2 ≤ T := by
    unfold T
    linarith [Nat.cast_nonneg (α := ℝ) P.n, Nat.cast_nonneg (α := ℝ) P.m]
  have hT1 : 1 ≤ T := by linarith
  have hU : 0 ≤ U := by unfold U; positivity
  have hCapSum : (P.capSum : ℝ) ≤ P.m * (P.capMax : ℝ) := by
    exact_mod_cast P.capSum_le_mul_capMax
  have hC : (P.capSum : ℝ) + 2 ≤ T * U := by
    unfold T U
    nlinarith [Nat.cast_nonneg (α := ℝ) P.n, Nat.cast_nonneg (α := ℝ) P.m,
      Nat.cast_nonneg (α := ℝ) P.capMax,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) P.n) (Nat.cast_nonneg (α := ℝ) P.capMax)]
  have hF' : (F : ℝ) ≤ T * U := by
    have hcast : (F : ℝ) ≤ P.capSum := by exact_mod_cast hF
    linarith
  have hmul : ((P.n : ℝ) + 2) * ((P.capSum : ℝ) + 2) ≤ T * (T * U) := by
    apply mul_le_mul _ hC (by positivity) (by linarith)
    unfold T
    linarith [Nat.cast_nonneg (α := ℝ) P.m]
  rw [P.Ubig_cast]
  change 2 * ((F : ℝ) + ((P.n : ℝ) + 2) * ((P.capSum : ℝ) + 2)) ≤ 4 * T ^ 2 * U
  have hTU : T * U ≤ T ^ 2 * U := by
    have ht := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ T by linarith)
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ht]) hU
  nlinarith only [hF', hmul, hTU]

/-- Every shifted upper capacity of the decision instance fits the
same uniform large-capacity bound. -/
-- Sketch: Original edges use an input capacity; auxiliaries use Ubig.
theorem reduced_cap_uniform_le (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (e : Fin (P.m + (2 * P.n + 2))) :
    (P.reduced F hcap).cap e ≤ 4 * ((P.n : ℝ) + P.m + 2) ^ 2 * ((P.capMax : ℝ) + 2) := by
  unfold BlockInstance.cap
  refine Fin.addCases ?_ ?_ e <;> intro k
  · simp only [reduced, Fin.addCases_left, sub_zero]
    have hk : (P.cap k : ℝ) ≤ P.capMax := by exact_mod_cast P.cap_le_capMax k
    have hT : (2 : ℝ) ≤ (P.n : ℝ) + P.m + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) P.n, Nat.cast_nonneg (α := ℝ) P.m]
    have hT2 : (1 : ℝ) ≤ 4 * ((P.n : ℝ) + P.m + 2) ^ 2 := by nlinarith
    have hU := mul_le_mul_of_nonneg_right hT2 (show 0 ≤ (P.capMax : ℝ) + 2 by positivity)
    nlinarith only [hk, hU]
  · simp only [reduced, Fin.addCases_right, sub_zero]
    exact P.Ubig_uniform_le F hF

/-- The actual paper input scale of every queried reduction is at most
the single decisionScale, including the sum of all edge scales. -/
-- Sketch: Every edge-scale term is ≤4T²U using the unit coefficients
-- and half-unit starting margins. At most 2T terms bound both the
-- starting cost and the edge-scale sum. The remaining maxima fit R.
theorem reduced_R_le (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) :
    max 2 ((P.reduced F hcap).R (P.start F) 1 1 (1 / 4)) ≤ P.decisionScale := by
  let I := P.reduced F hcap
  let T : ℝ := (P.n : ℝ) + P.m + 2
  let U : ℝ := (P.capMax : ℝ) + 2
  let C := 4 * T ^ 2 * U
  let R := P.decisionScale
  have hT : 2 ≤ T := by
    unfold T
    linarith [Nat.cast_nonneg (α := ℝ) P.n, Nat.cast_nonneg (α := ℝ) P.m]
  have hU : 2 ≤ U := by
    unfold U
    linarith [Nat.cast_nonneg (α := ℝ) P.capMax]
  have hC : 4 ≤ C := by
    have ht : 1 ≤ T ^ 2 := by nlinarith
    have hh := mul_le_mul ht hU (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
    unfold C
    nlinarith only [hh]
  have hR : R = 4 * T * C := by unfold R decisionScale C T U; ring
  have hR4 : 4 ≤ R := by
    have hh := mul_le_mul (show 1 ≤ 4 * T by linarith) hC
      (by norm_num : (0 : ℝ) ≤ 4) (by linarith)
    rw [hR]
    simpa using hh
  have hsize : (I.n : ℝ) + I.m ≤ 3 * T := by
    change (P.n : ℝ) + ((P.m + (2 * P.n + 2) : ℕ) : ℝ) ≤ _
    unfold T
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) P.m]
  have hM : (I.m : ℝ) ≤ 2 * T := by
    change ((P.m + (2 * P.n + 2) : ℕ) : ℝ) ≤ _
    unfold T
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) P.m]
  have hsizeR : (I.n : ℝ) + I.m ≤ R := by
    rw [hR]
    have hh := mul_le_mul_of_nonneg_left hC (show 0 ≤ 4 * T by linarith)
    linarith
  have hmargin := P.reduced_start_margin F hcap
  have hedge : ∀ e, I.edgeScale (P.start F) e ≤ C := by
    intro e
    have hc : I.cap e ≤ C := P.reduced_cap_uniform_le F hF hcap e
    have he := hmargin e
    have hlo : ((P.start F e - I.lower e) : ℝ)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by linarith [he.1])]
      linarith [he.1]
    have hhi : ((I.upper e - P.start F e) : ℝ)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by linarith [he.2])]
      linarith [he.2]
    unfold BlockInstance.edgeScale
    change max (max (I.cap e) (max (1 : ℝ) 1⁻¹))
      (max (P.start F e - I.lower e)⁻¹ (I.upper e - P.start F e)⁻¹) ≤ C
    simp only [inv_one, max_self]
    exact max_le (max_le hc (by linarith))
      (max_le (hlo.trans (by linarith)) (hhi.trans (by linarith)))
  have hMC : (I.m : ℝ) * C ≤ R := by
    rw [hR]
    have hh := mul_le_mul_of_nonneg_right hM (show 0 ≤ C by linarith)
    nlinarith only [hh, mul_nonneg (show 0 ≤ T by linarith) (show 0 ≤ C by linarith)]
  have hsum : ∑ e, I.edgeScale (P.start F) e ≤ R := calc
    _ ≤ ∑ _e : Fin I.m, C := sum_le_sum (fun e _ => hedge e)
    _ = I.m * C := by simp
    _ ≤ R := hMC
  have hcost : I.objective (P.start F) ≤ R := by
    change (P.reduced F hcap).objective (P.start F) ≤ R
    rw [P.objective_eq]
    calc
      _ ≤ ∑ _k : Fin (2 * P.n + 2), C := by
        apply sum_le_sum
        intro k _
        rw [P.start_eq_addCases]
        change Fin.addCases (fun e : Fin P.m => (P.cap e : ℝ) / 2) (P.auxStart F)
          (Fin.natAdd P.m k) ≤ C
        rw [Fin.addCases_right]
        exact (le_of_lt (P.auxStart_lt_Ubig F k)).trans (P.Ubig_uniform_le F hF)
      _ = ((2 * P.n + 2 : ℕ) : ℝ) * C := by simp
      _ ≤ I.m * C := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        change ((2 * P.n + 2 : ℕ) : ℝ) ≤ ((P.m + (2 * P.n + 2) : ℕ) : ℝ)
        exact_mod_cast Nat.le_add_left _ _
      _ ≤ R := hMC
  change max 2 (I.R (P.start F) 1 1 (1 / 4)) ≤ R
  unfold BlockInstance.R
  norm_num only [inv_one, inv_div, div_one]
  exact max_le (by linarith) (max_le
    (max_le (max_le hsizeR (by linarith)) (max_le (by linarith) hR4))
    (max_le hcost hsum))

/-- The uniform scale discharges all numerical data bounds used by L6. -/
-- Sketch: Enlarge the actual max(2,R) by reduced_R_le.
theorem reduced_dataBounds (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) :
    DataBounds (P.reduced F hcap) (P.start F) 1 1 (1 / 4) P.decisionScale :=
  (dataBounds_of_R (I := P.reduced F hcap) (P.start F) 1 1 (1 / 4)).mono
    (P.reduced_R_le F hF hcap)


/-- The graph size including reduced vertices and edges fits the
uniform decision scale. -/
-- Sketch: This is the first term in the actual paper scale.
theorem reduced_graphSize_le (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) :
    ((P.reduced F hcap).n + (P.reduced F hcap).m : ℝ) ≤ P.decisionScale := by
  let I := P.reduced F hcap
  have hle : I.R (P.start F) 1 1 (1 / 4) ≤ P.decisionScale :=
    (le_max_right _ _).trans (P.reduced_R_le F hF hcap)
  unfold BlockInstance.R at hle
  exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hle

/-- The uniform data scale is at least two, for arbitrary input. -/
-- Sketch: Both n+m+2 and capMax+2 are at least two.
theorem decisionScale_two_le : 2 ≤ P.decisionScale := by
  have hT : (2 : ℝ) ≤ (P.n : ℝ) + P.m + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) P.n, Nat.cast_nonneg (α := ℝ) P.m]
  have hU : (2 : ℝ) ≤ (P.capMax : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) P.capMax]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 3
  have hh := mul_le_mul hpow hU (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ ((P.n : ℝ) + P.m + 2) ^ 3)
  unfold decisionScale
  norm_num at hh
  linarith

/-- Its logarithm has the expected graph-size and capacity dependence. -/
-- Sketch: Expand log₂(16 T³ U) in the dyadic enlargement bound.
theorem decisionScale_bits :
    (BlockFlow.Gen.scaleBits P.decisionScale : ℝ) ≤
      5 + 3 * Real.logb 2 ((P.n : ℝ) + P.m + 2) + Real.logb 2 ((P.capMax : ℝ) + 2) := by
  have hh := BlockFlow.Gen.scaleBits_log P.decisionScale_two_le
  unfold decisionScale at hh
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at hh
  have h16 : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h16] at hh
  push_cast at hh
  unfold decisionScale
  linarith

end BlockFlow.MaxFlow.Input
