import BlockFlow.Impl.CMGSelector.Method
import BlockFlow.Impl.CMGSelector.ScanEval
import BlockFlow.Approx.CMGSparseSplit

/-!
# Exact scalar selector agrees with the RST split

After exact arithmetic is linked, the active-list traversals implement
the deterministic squared-threshold choice. The correspondence uses
only a duplicate-free active list representing its finite set. Every
scalar question is part of the opaque implementation, whereas the
separator and its energy guarantee follow from the RST proof.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Approx Finset

variable {n : ℕ} (d p : Fin n → ℝ)

/-- Interpret the two selected lists as mathematical cut-player sets. -/
def CutLists.toCut (r : CutLists n) : RSTCut (Fin n) := ⟨r.left.toFinset, r.right.toFinset⟩

-- Sketch: A duplicate-free list's filtered traversal contains exactly one
-- occurrence of each element of the finite filtered set.
theorem filtered_sum (xs : List (Fin n)) (hn : xs.Nodup) (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → ℝ) :
    ((xs.filter fun v => decide (P v)).map f).sum = ∑ v ∈ xs.toFinset.filter P, f v := by
  rw [← List.sum_toFinset f (hn.filter _), List.toFinset_filter]
  simp

-- Sketch: At exact replies the orientation test is precisely the comparison
-- of negative energy with half the total. Centering/reflection yields the
-- scalar vector used by the mathematical cut.
theorem oriented_eq (μ Q neg : ℝ) :
    (fun v => oriented p μ (!decide (Q / 2 ≤ neg)) v) =
      if Q / 2 ≤ neg then (fun v => p v - μ) else fun v => -(p v - μ) := by
  funext v
  by_cases h : Q / 2 ≤ neg <;> simp [oriented, h]

-- Sketch: The near traversal evaluates its weighted mass and selected set.
-- On the high-near-mass branch, far threshold filtering gives the other set.
-- The remaining branch is the positive/nonpositive split.
theorem thresholdPhase_eval (xs : List (Fin n)) (hn : xs.Nodup)
    (S Q neg μ : ℝ) (hQ : Q ≠ 0) :
    (evalExact (thresholdPhase d p xs S Q neg μ 0 2 9 (9 / 4))).toCut =
      rstCenteredCut xs.toFinset d
        (if Q / 2 ≤ neg then (fun v => p v - μ) else fun v => -(p v - μ)) Q S := by
  let reflect := !decide (Q / 2 ≤ neg)
  let q := oriented p μ reflect
  let r := Q / (9 * S)
  let a := evalExact (xs.foldlM (nearStep d p μ 0 r reflect) (0, []))
  have ha := (nearFold_eval d p μ r reflect xs (0, [])).1
  have hmass : a.1 = rstMass (xs.toFinset.filter fun v => rstNear r (q v)) d := by
    change a.1 = 0 + ((xs.filter fun v => decide (rstNear r (q v))).map d).sum at ha
    rw [zero_add, filtered_sum xs hn] at ha
    exact ha
  have hnear : a.2.toFinset = xs.toFinset.filter fun v => rstNear r (q v) := by
    have h := (nearFold_eval d p μ r reflect xs (0, [])).2
    simpa [a, q] using h
  have hq : q = if Q / 2 ≤ neg then (fun v => p v - μ) else fun v => -(p v - μ) :=
    oriented_eq p μ Q neg
  rw [← hq]
  unfold rstCenteredCut
  simp only [hQ, if_false]
  unfold thresholdPhase
  simp only [evalExact_bind, evalExact_ask, evalOp]
  change (evalExact (if decide (S / 2 ≤ a.1) then do
      let threshold ← Method.ask (R := OpRet ℝ) (.mul (9 / 4) r)
      let far ← xs.foldlM (farStep p μ 0 threshold reflect) []
      pure ⟨far, a.2⟩
    else xs.foldlM (signStep p μ 0 reflect) ⟨[], []⟩)).toCut =
      if S / 2 ≤ rstMass (xs.toFinset.filter fun v => rstNear r (q v)) d then
        RSTCut.mk (xs.toFinset.filter fun v => rstFar r (q v))
          (xs.toFinset.filter fun v => rstNear r (q v))
      else RSTCut.mk (xs.toFinset.filter fun v => 0 < q v) (xs.toFinset.filter fun v => q v ≤ 0)
  rw [hmass]
  simp only [decide_eq_true_eq]
  split_ifs with hhalf
  · simp only [evalExact_bind, evalExact_ask, evalOp]
    let far := evalExact (xs.foldlM (farStep p μ 0 (9 / 4 * r) reflect) [])
    change RSTCut.mk far.toFinset a.2.toFinset = _
    rw [hnear]
    have hf := farFold_eval p μ (9 / 4 * r) reflect xs []
    change far.toFinset = _ at hf
    rw [List.toFinset_nil, empty_union] at hf
    rw [hf]
    congr 1
    ext v
    simp [rstFar, q, show (9 : ℝ) / 4 * r = 9 * r / 4 by ring]
  · obtain ⟨hL, hR⟩ := signFold_eval p μ reflect xs ⟨[], []⟩
    rw [CutLists.toCut, hL, hR]
    simp [q]

-- Sketch: Mean and energy scans produce the weighted sums over the active
-- set. Nonnegative weights make the zero comparison equivalent to zero
-- energy. Otherwise apply the proved exact threshold phase.
theorem select_eval (xs : List (Fin n)) (hn : xs.Nodup)
    (hd : ∀ v ∈ xs, 0 ≤ d v) :
    (evalExact (select d p xs)).toCut = rstScalarCut xs.toFinset d p := by
  let A := xs.toFinset
  let S := rstMass A d
  let μ := rstMean A d p
  let q := fun v => p v - μ
  let Q := rstEnergy A d q
  let N := rstEnergy (A.filter fun v => q v < 0) d q
  have hS : (xs.map d).sum = S := (List.sum_toFinset d hn).symm
  have hmoment : (xs.map fun v => d v * p v).sum / S = μ := by
    rw [← List.sum_toFinset _ hn]
    rfl
  have hQ : (xs.map fun v => d v * (p v - μ) ^ 2).sum = Q :=
    (List.sum_toFinset _ hn).symm
  have hN : (xs.map fun v => if p v - μ < 0 then d v * (p v - μ) ^ 2 else 0).sum = N := by
    rw [← List.sum_toFinset _ hn]
    change _ = rstEnergy (A.filter fun v => q v < 0) d q
    rw [rstEnergy, sum_filter]
  have hQ0 : 0 ≤ Q := rstEnergy_nonneg A d q (fun v hv => hd v (List.mem_toFinset.mp hv))
  unfold select
  simp only [evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, Rat.cast_ofNat,
    momentFold_eval, zero_add]
  rw [hS, hmoment]
  simp only [energyFold_eval, zero_add]
  rw [hQ, hN]
  have hz : (Q ≤ 0) ↔ Q = 0 := ⟨fun h => le_antisymm h hQ0, fun h => h ▸ le_rfl⟩
  simp only [decide_eq_true_eq, hz]
  rw [show ((9 / 4 : ℚ) : ℝ) = (9 / 4 : ℝ) by norm_num]
  unfold rstScalarCut
  change (evalExact (if Q = 0 then pure (⟨[], xs⟩ : CutLists n)
    else thresholdPhase d p xs S Q N μ 0 2 9 (9 / 4))).toCut =
    rstCenteredCut A d (if Q / 2 ≤ N then q else fun v => -q v) Q S
  split
  · rename_i hzero
    simp [evalExact_pure, CutLists.toCut, rstCenteredCut, hzero, A]
  · rename_i hnonzero
    exact thresholdPhase_eval d p xs hn S Q N μ hnonzero

-- Sketch: The exact linked arithmetic service returns the evaluated lists,
-- whose finite-set interpretation agrees with the scalar partition data.
theorem select_correct (xs : List (Fin n)) (hn : xs.Nodup)
    (hd : ∀ v ∈ xs, 0 ≤ d v) :
    ((select d p xs).link exact).Ensures (fun out => out.toCut = rstScalarCut xs.toFinset d p) := by
  rw [link_exact_iff]
  exact select_eval d p xs hn hd

end BlockFlow.Impl.CMGSelector
