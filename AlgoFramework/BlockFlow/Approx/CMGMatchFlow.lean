import BlockFlow.Approx.CMGContext
import BlockFlow.Approx.CMGCapacity
import BlockFlow.Approx.CMGRoundFlow
import BlockFlow.Approx.CMGMatching

/-!
# Matching data from a cut-matching fair pair

LRW App. A.2, `Constructing the matching and updating the flow-matrix`.
The matching produced by `round_flow` and `round_matching_nonneg` connects
left sources with right sinks. Its degree and support properties, and pair
routing in the original induced graph G[A], are the contract used by the
T-round model and by the projection analysis.
-/

namespace BlockFlow.Approx

open BlockFlow Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- An admissible matching for a cut-matching round. `Ar` is the selected right set,
`S` the full removed set. Sources are the surviving active vertices outside Ar. -/
structure CMGMatching (C : CMGContext G c) (R Ar S : Finset (Fin n)) where
  M : Fin n → Fin n → ℝ
  nonneg : ∀ u v, 0 ≤ M u v
  symmetric : ∀ u v, M u v = M v u
  degree_le : ∀ u, ∑ v, M u v ≤ C.padded u
  support : ∀ u v, M u v ≠ 0 →
    (u ∈ (C.active R \ Ar) \ S ∧ v ∈ Ar \ S) ∨
    (u ∈ Ar \ S ∧ v ∈ (C.active R \ Ar) \ S)
  source_degree : ∀ u ∈ (C.active R \ Ar) \ S, ∑ v, M u v = C.padded u / 24
  routed : PairRoutable G (indCap G c C.A) M (1 / (6 * C.φ))

-- Sketch: Take `round_flow`'s source/sink flow on G[A ∖ S]. Decompose and symmetrize it
-- via `round_matching_nonneg`. The source and sink sets are disjoint, so the total
-- degree is at most the padded weight, and source degrees are exactly d/24.
-- Increasing the capacities to G[A] gives the asserted routing congestion.
theorem cmg_matching_exists (C : CMGContext G c) (R Ar : Finset (Fin n))
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c C.Ptop C.A (C.active R) Ar C.ε C.φ S f) :
    Nonempty (CMGMatching C R Ar (trimB C.A S)) := by
  classical
  let St := trimB C.A S
  let L := (C.active R \ Ar) \ St
  let Rt := Ar \ St
  let src : Fin n → ℝ := fun v => if v ∈ L then C.weight v / 24 else 0
  obtain ⟨snk, hsnk, hflow⟩ := round_flow G c h
  have hsrc : ∀ v, 0 ≤ src v := by
    intro v
    unfold src
    split_ifs
    · exact div_nonneg (C.weight_nonneg v) (by norm_num)
    · exact le_rfl
  have hflow' : Routable G (indCap G c (C.A \ St))
      (fun v => snk v - src v) (1 / (12 * C.φ)) := hflow
  have hκ : 0 ≤ 1 / (12 * C.φ) := div_nonneg (by norm_num)
    (mul_nonneg (by norm_num) C.phi_pos.le)
  have hc := cmg_indCap_nonneg G c (fun e => (C.cap_pos e).le) (C.A \ St)
  obtain ⟨M, hM0, hMsym, hMrow, hMsupp, hMr⟩ :=
    round_matching_nonneg G (indCap G c (C.A \ St)) hc hsrc (fun v => (hsnk v).1) hκ hflow'
  have hLactive : ∀ u ∈ L, u ∈ C.active R := fun u hu =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
  have hLnotRt : ∀ u ∈ L, u ∉ Rt := fun u hu hr =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2 ((Finset.mem_sdiff.mp hr).1)
  have hsink0 : ∀ u, u ∉ Rt → snk u = 0 := by
    intro u hu
    refine le_antisymm ?_ (hsnk u).1
    have hb := (hsnk u).2
    change snk u ≤ if u ∈ Rt then C.weight u else 0 at hb
    rwa [if_neg hu] at hb
  have hdegsrc : ∀ u ∈ L, ∑ v, M u v = C.padded u / 24 := by
    intro u hu
    rw [hMrow, hsink0 u (hLnotRt u hu), add_zero, C.padded_eq (hLactive u hu)]
    simp [src, hu]
  refine ⟨⟨M, hM0, hMsym, ?_, ?_, hdegsrc, ?_⟩⟩
  · intro u
    by_cases hu : u ∈ L
    · rw [hdegsrc u hu]
      linarith [C.padded_ge_one u]
    · rw [hMrow]
      simp only [src, if_neg hu, zero_add]
      have hb := (hsnk u).2
      change snk u ≤ if u ∈ Rt then C.weight u else 0 at hb
      apply hb.trans
      split_ifs
      · exact le_max_right _ _
      · linarith [C.padded_ge_one u]
  · intro u v hne
    have hsrcmem : ∀ u, 0 < src u → u ∈ L := by
      intro u hpos
      by_contra hu
      simp [src, hu] at hpos
    have hsnkmem : ∀ u, 0 < snk u → u ∈ Rt := by
      intro u hpos
      by_contra hu
      rw [hsink0 u hu] at hpos
      exact (lt_irrefl _ hpos)
    rcases hMsupp u v hne with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hsrcmem u hu, hsnkmem v hv⟩
    · exact Or.inr ⟨hsnkmem u hu, hsrcmem v hv⟩
  · have hmono := cmg_pairRoutable_mono G _
        (cmg_indCap_mono G c (fun e => (C.cap_pos e).le) Finset.sdiff_subset)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ) hMr
    have heq : 2 * (1 / (12 * C.φ)) = 1 / (6 * C.φ) := by
      field_simp [C.phi_pos.ne']; ring
    rwa [heq] at hmono

-- Sketch: Both source and sink endpoints are in the previous active set and outside S.
theorem CMGMatching.surviving {C : CMGContext G c} {R Ar S : Finset (Fin n)}
    (M : CMGMatching C R Ar S) (hAr : Ar ⊆ C.active R) {u v : Fin n} (h : M.M u v ≠ 0) :
    u ∈ C.active (R ∪ S) ∧ v ∈ C.active (R ∪ S) := by
  rw [C.active_union]
  rcases M.support u v h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1,
      (Finset.mem_sdiff.mp hu).2⟩,
      Finset.mem_sdiff.mpr ⟨hAr (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩⟩
  · exact ⟨Finset.mem_sdiff.mpr ⟨hAr (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1,
      (Finset.mem_sdiff.mp hv).2⟩⟩

end BlockFlow.Approx
