import BlockFlow.Rbcd.Scalar.Rate

/-!
# Exact singleton responses of a scalar barrier system

Paper §5.2. The bracket for the scalar equation is strictly above the
barrier. Continuity gives a root, and updating the sole block coordinate
gives an exact response. This mathematical witness is used only in the
convergence proof, separately from the bounded search implementation.
-/

namespace BlockFlow.Rbcd.ScalarData

open BlockFlow BlockFlow.Ipm.Bracket BlockFlow.Impl SaddleSystem

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Every singleton block has an exact response, directly from the scalar
bracket and the intermediate value theorem. -/
theorem exists_response (a : ScalarData S) (hd : d.Rep S) {r : Fin S.N → ℝ} (hr : S.Dom r)
    (v : Fin S.p → ℝ) (i : Fin S.q) : ∃ re, S.IsBlockResponse r v i re := by
  let c := d.coord i
  let R := S.blockRate r v i
  let A := S.F 0 c + a.B c
  let ρ := rhs S r v c
  let φ := phiS A (a.B c) R a.h ρ
  let Q := |ρ| + (|A| + a.B c) / R + 1
  let Q' := |A| / R + |ρ| + 1
  let low : ℝ := min 0 ((a.B c / (R * Q') - 1) / a.h)
  let high : ℝ := 2 ^ (⌈Q⌉₊ + 1)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (rate_lower hd r v i).1
  have hbr := bracket (A := A) (rhs := ρ) (a.B_pos c) hR a.h_pos
  change -1 / a.h < low ∧ low ≤ high ∧ φ low ≤ 0 ∧ 0 < φ high ∧ _ at hbr
  obtain ⟨hlo, hab, ha, hb, _, _⟩ := hbr
  have hden (t : ℝ) (ht : t ∈ Set.Icc low high) : 1 + a.h * t ≠ 0 := by
    have hlt := hlo.trans_le ht.1
    have hm := (div_lt_iff₀ a.h_pos).mp hlt
    have hp : 0 < 1 + a.h * t := by linarith [mul_comm a.h t]
    exact hp.ne'
  have hcden : ContinuousOn (fun t : ℝ => 1 + a.h * t) (Set.Icc low high) := by fun_prop
  have hcont : ContinuousOn φ (Set.Icc low high) := by
    change ContinuousOn (fun t : ℝ => H t + (A - a.B c / (1 + a.h * t)) / R - ρ) _
    exact (H_continuous.continuousOn.add
      ((continuousOn_const.sub (continuousOn_const.div hcden hden)).div
        continuousOn_const (fun _ _ => hR.ne'))).sub continuousOn_const
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hcont (show 0 ∈ Set.Icc (φ low) (φ high) from
    ⟨ha,hb.le⟩)
  have hblk : S.blk c = i := hd.1 i
  have htl : S.lo c < t := by rw [a.lo_eq c]; exact hlo.trans_le ht.1
  have hφ := a.phi1_eq (v := v) hr c t htl
  rw [hblk] at hφ
  have hzero : S.phi1 r v c t = 0 := hφ.trans hz
  refine ⟨Function.update r c t, ?_, ?_, ?_⟩
  · intro j
    by_cases he : j = c
    · subst j; simpa using htl
    · simpa [Function.update_of_ne he] using hr j
  · intro j hj
    have hne : j ≠ c := by intro he; exact hj (he.symm ▸ hblk)
    exact Function.update_of_ne hne _ _
  · intro j hj
    have he : j = c := hsingle_coord S d hd i j (hj.trans hblk.symm)
    subst j
    rw [Function.update_self]
    unfold phi1 at hzero
    rw [hblk] at hzero
    exact sub_eq_zero.mp hzero

/-- A proof-only function selecting an exact response at every state in the
open domain. Its off-domain value is irrelevant to the convergence proof. -/
theorem exists_response_fn (a : ScalarData S) (hd : d.Rep S) :
    ∃ resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ,
      ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i) := by
  classical
  let resp (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) : Fin S.N → ℝ :=
    if hr : S.Dom r then Classical.choose (a.exists_response hd hr v i) else r
  refine ⟨resp, ?_⟩
  intro r v hr i
  simp only [resp, dif_pos hr]
  exact Classical.choose_spec (a.exists_response hd hr v i)

end BlockFlow.Rbcd.ScalarData
