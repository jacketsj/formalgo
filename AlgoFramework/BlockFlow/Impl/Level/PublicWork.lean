import BlockFlow.Impl.Level.PublicLevel

/-!
# All-reply allowance at any opaque scalar type

The public setup has fixed numerical counts independent of opaque
answers. Its work bound therefore applies unchanged at every scalar
type and to every actual reply sequence.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Approx.Level BlockFlow.Impl.Fair

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))}

-- Sketch: The four constant requests precede the concrete level.
-- Its actual counts and fair schedule are determined by public data
-- and the remaining fee holds for arbitrary numerical answers.
theorem publicLevelM_within_of_counts (x : Input V G cuts L) (B r hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hT : (levelCountsPlan n m B r).value.rounds ≤ roundBound B r)
    (hd : (levelCountsPlan n m B r).value.depth ≤ depthBound B r) :
    (publicLevelM x B r).Within (queryFee hCost)
      (4 + levelPolynomial B r * (1 + n + 2 * m)) := by
  unfold publicLevelM
  let a := (levelCountsPlan n m B r).value
  refine (liftScalar_within (constantsM_within a.rounds a.depth L hCost)).bind ?_
  intro c
  rw [hierarchyProviderPlan_value]
  exact hierarchyLevel_within_poly x B r a.rounds a.depth hCost hn hm hL hT hd
    c.φ c.ε c.roundQ c.repairQ

-- Sketch: The count plan uses the same natural schedule as the
-- prescribed budget. Bound its first log by logCount, and its
-- ratio log by the public error exponent times logCount.
theorem publicCounts_le (B r n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    (levelCountsPlan n m B r).value.rounds ≤ roundBound B r ∧
    (levelCountsPlan n m B r).value.depth ≤ depthBound B r := by
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hnl : Nat.clog 2 (n + 1) + 1 ≤ J :=
    Nat.succ_le_succ (Nat.clog_mono_right _ (Nat.add_le_add_right hn 1))
  have hrl : Nat.clog 2 (roundRatio n m B r) ≤ (r + 8) * J := calc
    _ ≤ 2 + Nat.clog 2 (B + 1) * (r + 6) := roundRatio_log B r n m hn hm
    _ ≤ (r + 8) * J := by unfold J logCount; ring_nf; omega
  have hdl : Nat.clog 2 (depthRatio n m B) ≤ 3 * J := by
    have h := depthRatio_log B n m hn hm
    unfold J logCount
    omega
  let T := max 3 (138240 * (2 * (3 * Nat.clog 2 (n + 1) + 3)) *
    Nat.clog 2 (roundRatio n m B r))
  have hT : T ≤ roundBound B r := by
    unfold T
    apply max_le (roundBound_ge B r)
    calc
      _ ≤ 138240 * (6 * J) * ((r + 8) * J) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hrl
      _ = _ := by unfold J roundBound; ring
  have hval : (levelCountsPlan n m B r).value =
      ⟨T, 12 * T * Nat.clog 2 (depthRatio n m B)⟩ := by
    simp only [levelCountsPlan, Engine.Library.ceilLogPlan_value, (riskPowerPlan_spec _ _).1]
    rfl
  rw [hval]
  refine ⟨hT, ?_⟩
  change 12 * T * Nat.clog 2 (depthRatio n m B) ≤ _
  calc
    _ ≤ 12 * roundBound B r * (3 * J) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hdl
    _ = _ := by unfold J depthBound; ring

-- Sketch: The public counts always satisfy their size/risk envelope;
-- instantiate the opaque all-reply theorem with these bounds.
theorem publicLevelM_within_uniform (x : Input V G cuts L) (B r hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B) :
    (publicLevelM x B r).Within (queryFee hCost)
      (4 + levelPolynomial B r * (1 + n + 2 * m)) :=
  publicLevelM_within_of_counts x B r hCost hn hm hL
    (publicCounts_le B r n m hn hm).1 (publicCounts_le B r n m hn hm).2

end BlockFlow.Impl.Level
