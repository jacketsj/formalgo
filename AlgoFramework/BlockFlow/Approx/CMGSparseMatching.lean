import BlockFlow.Approx.CMGSparseRaw
import BlockFlow.Approx.CMGSparseRouting
import BlockFlow.Approx.CMGMatchFlow

/-!
# Sparse matching reply from an endpoint decomposition

A decomposition of the raw restricted fair flow supplies sparse
source-sink endpoint weights. Prune the source masses proportionally,
then interpret the surviving records symmetrically. This gives an
admissible `CMGMatching` with at most m+2n records and the proved
shortcut-surgery count. All routing matrices in the certificate are
proof witnesses; only the endpoint list is passed to projection replay.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Sparse data and its exact agreement with the round matching matrix. -/
structure CMGSparseMatching (C : CMGContext G c) (R Ar S : Finset (Fin n)) where
  records : List (Arc (Fin n))
  nonneg : ∀ a ∈ records, 0 ≤ a.amount
  size : records.length ≤ m + 2 * n
  work : ℕ
  surgery_bound : work ≤ 2 * (m + 2 * n) * (Nat.clog 2 n + 1)
  matching : CMGMatching C R Ar S
  matrix_eq : matching.M = symMass records

-- Sketch: Every positive ordered-pair mass contributes to its source row and
-- sink column, whose other terms are nonnegative.
private theorem positive_mass_row_col {es : List (Arc (Fin n))} (hn : ∀ a ∈ es, 0 ≤ a.amount)
    {u v : Fin n} (hp : pairMass es u v ≠ 0) : 0 < rowMass es u ∧ 0 < colMass es v := by
  have hpos := lt_of_le_of_ne (pairMass_nonneg hn u v) hp.symm
  rw [← pairMass_row es u, ← pairMass_col es v]
  exact ⟨hpos.trans_le (single_le_sum (fun w _ => pairMass_nonneg hn u w) (mem_univ v)),
    hpos.trans_le (single_le_sum (fun w _ => pairMass_nonneg hn w v) (mem_univ u))⟩

-- Sketch: The sparse decomposition's row supply covers the desired left-active
-- mass. Source pruning attains those rows exactly and only decreases columns
-- and edge loads. The resulting symmetric matrix has the degree and support
-- conditions of a CMG matching, with routing inherited from the raw flow.
noncomputable def cmg_sparseMatching_of_decomp (C : CMGContext G c) (R Ar : Finset (Fin n))
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c C.Ptop C.A (C.active R) Ar C.ε C.φ S f)
    (es : List (Arc (Fin n))) (work : ℕ)
    (dec : Decomposition G (roundRawFlow G C.A C.φ S f)
      (roundRawSource G (roundRawFlow G C.A C.φ S f))
      (roundRawSink G (roundRawFlow G C.A C.φ S f)) es work) :
    CMGSparseMatching C R Ar (trimB C.A S) := by
  let B := trimB C.A S
  let L := (C.active R \ Ar) \ B
  let Rt := Ar \ B
  let raw := roundRawFlow G C.A C.φ S f
  let desired := roundWanted G c C.Ptop C.A (C.active R) Ar B
  let records := pruneRecords desired (roundRawSource G raw) es
  have hsup := roundRaw_supply G c h
  obtain ⟨hn, hrows, hcols, hroute, hsize⟩ := dec.prune G (desired := desired) (fun v => (hsup v).1)
  have hcols' (v : Fin n) : colMass records v ≤ if v ∈ Rt then C.weight v else 0 :=
    (hcols v).trans (hsup v).2.2
  have hcol0 (v : Fin n) : 0 ≤ colMass records v := by
    rw [← pairMass_col records v]
    exact sum_nonneg (fun u _ => pairMass_nonneg hn u v)
  have hsupp : ∀ u v, symMass records u v ≠ 0 → (u ∈ L ∧ v ∈ Rt) ∨ (u ∈ Rt ∧ v ∈ L) := by
    intro u v hp
    have hL (w : Fin n) (hw : 0 < rowMass records w) : w ∈ L := by
      rw [hrows w] at hw
      by_contra hnot
      have hz : desired w = 0 := by simp [desired, roundWanted, L, hnot]
      rw [hz] at hw
      exact (lt_irrefl _ hw)
    have hRt (w : Fin n) (hw : 0 < colMass records w) : w ∈ Rt := by
      by_contra hnot
      have hle := hcols' w
      rw [if_neg hnot] at hle
      exact (not_lt_of_ge hle) hw
    have hne : pairMass records u v ≠ 0 ∨ pairMass records v u ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hp (by simp [symMass, hno.1, hno.2])
    rcases hne with hne | hne
    · obtain ⟨hu, hv⟩ := positive_mass_row_col hn hne
      exact Or.inl ⟨hL _ hu, hRt _ hv⟩
    · obtain ⟨hv, hu⟩ := positive_mass_row_col hn hne
      exact Or.inr ⟨hRt _ hu, hL _ hv⟩
  have hdegree (u : Fin n) (hu : u ∈ L) : ∑ v, symMass records u v = C.padded u / 24 := by
    have hnot : u ∉ Rt := fun hv => (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_sdiff.mp hv).1
    have hcolz : colMass records u = 0 := le_antisymm (by simpa [hnot] using hcols' u) (hcol0 u)
    rw [symMass_degree, hcolz, add_zero, hrows u]
    have hau := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
    rw [C.padded_eq hau]
    simp [desired, roundWanted, L, hu, CMGContext.weight]
  have hdeg_le (u : Fin n) : ∑ v, symMass records u v ≤ C.padded u := by
    by_cases hu : u ∈ L
    · rw [hdegree u hu]
      linarith [C.padded_ge_one u]
    · rw [symMass_degree, hrows u]
      have hz : desired u = 0 := by simp [desired, roundWanted, L, hu]
      rw [hz, zero_add]
      refine (hcols' u).trans ?_
      split_ifs
      · exact le_max_right _ _
      · linarith [C.padded_ge_one u]
  have hκ : 0 ≤ 1 / (12 * C.φ) := div_nonneg (by norm_num) (mul_nonneg (by norm_num) C.phi_pos.le)
  have hr : Routed G id (fun e => (1 / (12 * C.φ)) * indCap G c (C.A \ B) e) records := by
    obtain ⟨fs, hf, hl⟩ := hroute
    exact ⟨fs, hf, fun e => (hl e).trans (roundRaw_cap G c h e)⟩
  have hp := sparseMatching_routable G (indCap G c (C.A \ B)) (1 / (12 * C.φ)) hr
  have hm := cmg_pairRoutable_mono G _ (cmg_indCap_mono G c (fun e => (C.cap_pos e).le) sdiff_subset)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ) hp
  have he : 2 * (1 / (12 * C.φ)) = 1 / (6 * C.φ) := by field_simp [C.phi_pos.ne']; ring
  rw [he] at hm
  exact ⟨records, hn, hsize, work, dec.work_le,
    ⟨symMass records, symMass_nonneg hn, symMass_symmetric records, hdeg_le, hsupp, hdegree, hm⟩, rfl⟩

-- Sketch: The generic shortcut elimination decomposes the explicit raw flow
-- into exact supply/sink masses. Apply the construction above to those records.
theorem cmg_sparseMatching_exists (C : CMGContext G c) (R Ar : Finset (Fin n))
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c C.Ptop C.A (C.active R) Ar C.ε C.φ S f) :
    Nonempty (CMGSparseMatching C R Ar (trimB C.A S)) := by
  let raw := roundRawFlow G C.A C.φ S f
  obtain ⟨es, work, dec⟩ := decompose_exists G raw (s := roundRawSource G raw)
    (t := roundRawSink G raw) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (roundRaw_balance G raw)
  exact ⟨cmg_sparseMatching_of_decomp C R Ar h es work dec⟩

end BlockFlow.Approx
