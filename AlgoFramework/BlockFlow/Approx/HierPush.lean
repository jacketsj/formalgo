import BlockFlow.Approx.Routing
import BlockFlow.Approx.FlowFacts
import BlockFlow.Approx.HierRefine

/-!
# LRW Subclaim 4.10 (task X1b)

Frozen (manager-written). Source: `briefs/sources/LRW25_sec3_4.tex.txt`. Index shift: the paper's
levels `1..L` are our `0..L-1` (paper level `i` = our `i-1`).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private lemma degIn_nonneg (hc : ∀ e, 0 < c e) (F : Fin m → Prop) [DecidablePred F]
    (v : Fin n) : 0 ≤ degIn G c F v := by
  unfold degIn
  apply Finset.sum_nonneg
  intro e _
  exact le_of_lt (hc e)

private lemma degIn_congr (F F' : Fin m → Prop) [DecidablePred F] [DecidablePred F']
    (hF : ∀ e, F e ↔ F' e) (v : Fin n) :
    degIn G c F v = degIn G c F' v := by
  classical
  unfold degIn
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hFe, hinc⟩
    exact ⟨(hF e).mp hFe, hinc⟩
  · rintro ⟨hFe, hinc⟩
    exact ⟨(hF e).mpr hFe, hinc⟩

-- Sketch (paper Subclaim 4.10, downward induction on i from L-1): base i = L-1: y = x
-- (`crossR_top`), empty flow. Step: x' = (degR (i+1) / degR i) · x (0 where degR i = 0); induction
-- gives y' ≤ 2 deg_{∂P(i+1)} and a flow; `subflow` (X0) on Hyp.routing at level i with s = y'/2
-- gives t ≤ deg_{∂P i}/2 and a flow of congestion β; double it; y = x − x' + 2t, bounded by
-- `degR_diff`.
theorem push {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (i : ℕ) (hi : i < L) {x : Fin n → ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ degIn G c (CrossR G P L i) v) :
    ∃ y : Fin n → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 2 * degIn G c (CrossP G (P i)) v) ∧
      Routable G c (fun v => y v - x v) (2 * ((L : ℝ) - 1 - i) * β) := by
  classical
  let dR : ℕ → Fin n → ℝ := fun j v => degIn G c (CrossR G P L j) v
  let dP : ℕ → Fin n → ℝ := fun j v => degIn G c (CrossP G (P j)) v
  have hdR_nonneg : ∀ j v, 0 ≤ dR j v := fun j v =>
    degIn_nonneg G c hc (CrossR G P L j) v
  have hdP_nonneg : ∀ j v, 0 ≤ dP j v := fun j v =>
    degIn_nonneg G c hc (CrossP G (P j)) v
  have hdR_mono : ∀ j, j < L → ∀ v, dR (j + 1) v ≤ dR j v := by
    intro j _ v
    exact degR_mono G c P L j hc v
  have hmain : ∀ k : ℕ, ∀ (i : ℕ), i < L → L - 1 - i = k →
      ∀ x : Fin n → ℝ,
        (∀ v, 0 ≤ x v ∧ x v ≤ dR i v) →
        ∃ y : Fin n → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 2 * dP i v) ∧
          Routable G c (fun v => y v - x v) (2 * ((L : ℝ) - 1 - i) * β) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi hk x hx
      by_cases htop : i = L - 1
      · subst i
        refine ⟨x, ?_, ?_⟩
        · intro v
          have hx' := hx v
          have hLpos : 0 < L := by omega
          have hdeg : dR (L - 1) v = dP (L - 1) v := by
            apply degIn_congr G c
            intro e
            exact crossR_top G P L hLpos e
          have hxp : x v ≤ dP (L - 1) v := by
            rw [← hdeg]
            exact hx'.2
          have hnonneg : 0 ≤ dP (L - 1) v := hdP_nonneg (L - 1) v
          refine ⟨hx'.1, ?_⟩
          linarith
        · have hLpos : 0 < L := by omega
          have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ L)]
            simp
          have hfac : 2 * ((L : ℝ) - 1 - ((L - 1 : ℕ) : ℝ)) * β = 0 := by
            rw [hcast]
            ring
          refine ⟨fun _ => 0, ?_, ?_⟩
          · intro v
            simp only [sub_self, Digraph.inflow]
            apply Finset.sum_eq_zero
            intro e _
            simp
          · intro e
            rw [hfac, zero_mul, abs_zero]
      · have hilt : i + 1 < L := by omega
        let x' : Fin n → ℝ := fun v =>
          if dR i v = 0 then 0 else (dR (i + 1) v / dR i v) * x v
        have hx'_le_x : ∀ v, x' v ≤ x v := by
          intro v
          dsimp only [x']
          by_cases h0 : dR i v = 0
          · rw [if_pos h0]
            exact (hx v).1
          · rw [if_neg h0]
            have hpos : 0 < dR i v := lt_of_le_of_ne (hdR_nonneg i v) (Ne.symm h0)
            have hratio_le : dR (i + 1) v / dR i v ≤ 1 := by
              rw [div_le_one hpos]
              exact hdR_mono i hi v
            calc
              dR (i + 1) v / dR i v * x v ≤ 1 * x v :=
                mul_le_mul_of_nonneg_right hratio_le (hx v).1
              _ = x v := one_mul _
        have hx'_bounds : ∀ v, 0 ≤ x' v ∧ x' v ≤ dR (i + 1) v := by
          intro v
          dsimp only [x']
          by_cases h0 : dR i v = 0
          · rw [if_pos h0]
            have hmono := hdR_mono i hi v
            have hz : dR (i + 1) v = 0 :=
              le_antisymm (by simpa [h0] using hmono) (hdR_nonneg (i + 1) v)
            rw [hz]
            exact ⟨le_rfl, le_rfl⟩
          · rw [if_neg h0]
            have hpos : 0 < dR i v := lt_of_le_of_ne (hdR_nonneg i v) (Ne.symm h0)
            have hdiv_nonneg : 0 ≤ dR (i + 1) v / dR i v :=
              div_nonneg (hdR_nonneg (i + 1) v) (le_of_lt hpos)
            constructor
            · exact mul_nonneg hdiv_nonneg (hx v).1
            · calc
                (dR (i + 1) v / dR i v) * x v
                    ≤ (dR (i + 1) v / dR i v) * dR i v :=
                      mul_le_mul_of_nonneg_left (hx v).2 hdiv_nonneg
                _ = dR (i + 1) v := by field_simp [h0]
        have hx_diff : ∀ v, x v - x' v ≤ dP i v := by
          intro v
          dsimp only [x']
          by_cases h0 : dR i v = 0
          · rw [if_pos h0]
            have hxv_le : x v ≤ dR i v := (hx v).2
            have hx0 : x v = 0 := le_antisymm (by simpa [h0] using hxv_le) (hx v).1
            rw [hx0, sub_zero]
            exact hdP_nonneg i v
          · rw [if_neg h0]
            have hpos : 0 < dR i v := lt_of_le_of_ne (hdR_nonneg i v) (Ne.symm h0)
            have hmono := hdR_mono i hi v
            have hratio_nonneg : 0 ≤ (dR i v - dR (i + 1) v) / dR i v :=
              div_nonneg (sub_nonneg.mpr hmono) (le_of_lt hpos)
            have hrew : x v - (dR (i + 1) v / dR i v) * x v =
                ((dR i v - dR (i + 1) v) / dR i v) * x v := by
              field_simp [h0]
            rw [hrew]
            calc
              ((dR i v - dR (i + 1) v) / dR i v) * x v
                  ≤ ((dR i v - dR (i + 1) v) / dR i v) * dR i v :=
                    mul_le_mul_of_nonneg_left (hx v).2 hratio_nonneg
              _ = dR i v - dR (i + 1) v := by field_simp [h0]
              _ ≤ dP i v := degR_diff G c P L i hc hi v
        have hklt : L - 1 - (i + 1) < k := by omega
        obtain ⟨y', hy'bounds, hy'flow⟩ :=
          ih (L - 1 - (i + 1)) hklt (i + 1) hilt rfl x' hx'_bounds
        -- Apply subflow to the routing hypothesis at level i with s = y' / 2.
        rcases h.routing i hilt with ⟨tr, htrbounds, htrflow⟩
        have hβ_nonneg : 0 ≤ β := le_trans (by norm_num) h.one_le_β
        have hs₀ : ∀ v, 0 ≤ dP (i + 1) v := fun v => hdP_nonneg (i + 1) v
        have ht₀ : ∀ v, 0 ≤ tr v := fun v => (htrbounds v).1
        have hflow_sub : Routable G c (fun v => tr v - dP (i + 1) v) β := htrflow
        have hs_bounds : ∀ v, 0 ≤ y' v / 2 ∧ y' v / 2 ≤ dP (i + 1) v := by
          intro v
          refine ⟨div_nonneg (hy'bounds v).1 (by norm_num), ?_⟩
          have hle := (hy'bounds v).2
          linarith
        obtain ⟨t, htbounds, htflow⟩ :=
          subflow G c hβ_nonneg hc hs₀ ht₀ hflow_sub hs_bounds
        -- Double the flow routing `t - y'/2` to get one routing `2t - y'`.
        have h2t_flow : Routable G c (fun v => 2 * t v - y' v) (2 * β) := by
          have hscaled := route_scale G c 2 (by norm_num) htflow
          have hfun : (fun v => 2 * (t v - y' v / 2)) = fun v => 2 * t v - y' v := by
            funext v
            ring
          rw [← hfun]
          exact hscaled
        -- Add the induction flow and the doubled flow.
        have hsum_flow : Routable G c
            (fun v => (y' v - x' v) + (2 * t v - y' v))
            (2 * ((L : ℝ) - 1 - (i : ℝ)) * β) := by
          have h0 := route_add G c hy'flow h2t_flow
          have hfac : 2 * ((L : ℝ) - 1 - ((i + 1 : ℕ) : ℝ)) * β + 2 * β =
              2 * ((L : ℝ) - 1 - (i : ℝ)) * β := by
            push_cast
            ring
          rw [hfac] at h0
          exact h0
        have hsum_congr : ∀ v, ((y' v - x' v) + (2 * t v - y' v)) =
            ((x v - x' v + 2 * t v) - x v) := by
          intro v
          ring
        have hfinal_flow : Routable G c
            (fun v => (x v - x' v + 2 * t v) - x v)
            (2 * ((L : ℝ) - 1 - i) * β) := by
          exact route_congr G c hsum_congr hsum_flow
        refine ⟨fun v => x v - x' v + 2 * t v, ?_, hfinal_flow⟩
        intro v
        have hxnonneg : 0 ≤ x v - x' v := sub_nonneg.mpr (hx'_le_x v)
        have ht_nonneg : 0 ≤ t v := (htbounds v).1
        refine ⟨by linarith, ?_⟩
        have hdiffv := hx_diff v
        have ht_le : t v ≤ dP i v / 2 := le_trans (htbounds v).2 (htrbounds v).2
        linarith
  exact hmain (L - 1 - i) i hi rfl x hx

end BlockFlow.Approx
