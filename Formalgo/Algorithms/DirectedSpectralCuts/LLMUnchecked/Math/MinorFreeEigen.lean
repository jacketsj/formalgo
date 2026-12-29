import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses

set_option linter.all false

/-!
# Improved Reweighted Eigenvalues for Graphs with Cost-Weighted Separators

Pure-mathematics formalization of the `O(C_sep² log(2 + C_sep) · ‖μ‖_∞)` reweighted
second-eigenvalue bound (giving `O(h² log h · ‖μ‖_∞)` for `K_h`-minor-free graphs with
`C_sep = C₁ h`), using:

1. **Cost-weighted balanced separators & multiway separator**
   (`HasCostWeightedSeparator`, `multiway_separator_of_costWeighted`): potential-function
   induction with Cauchy–Schwarz converting a `2/3`-balanced cost-weighted separator into a
   multiway separator with component mass `≤ s` and cost `≤ 100 C_sep √(β(V) / s) ‖γ‖₂`.
2. **Harmonic-variation entropy bound** (`harmonic_variation_entropy_bound`): convex
   entropy test function `ψ(t) = ln(1 + q t) + q t / (1 + q t)`, MVT lower bound,
   Cauchy–Schwarz, and summation by parts for discrete harmonic extensions of `q`-colorings.
3. **SDP minimax equality** (`lambda2Star_eq_lambda2Rayleigh`): exact equality
   `λ₂*(Γ, π) = sup_{w admissible} λ₂(Π⁻¹/² L_w Π⁻¹/²)` via Hahn–Banach separation and
   the finite-dimensional spectral theorem.
4. **Grounded capacity & connected capacity chain** (`groundedCap`,
   `exists_connected_capacity_chain`): greedy extraction of pairwise disjoint connected
   blocks `B₁, ..., Bᵣ` with `1 ≤ cap(Wᵢ) - cap(Wᵢ₋₁) ≤ 4` and `cap(Wᵣ) ≥ (α / b) / 256`.
5. **Contraction quotient & reweighted eigenvalue bound**
   (`IsContractionQuotient`, `HasMinorClosedCostWeightedSeparator`,
   `lambda2Star_le_of_minorClosed_costWeightedSeparator`), together with end-to-end
   applications to `DirectedCutInput.accepts` and `TDirectedSpectralCut`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## 1. Cost-Weighted Balanced Separators and Multiway Separator -/

open Classical in
/-- Vertex set of a connected component `c` of the induced subgraph `Γ[S]`. -/
noncomputable def inducedCompVerts {n : ℕ} (Γ : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (c : (Γ.induce {v : Fin n | v ∈ S}).ConnectedComponent) : Finset (Fin n) :=
  S.filter (fun v =>
    ∃ hv : v ∈ S, (Γ.induce {x : Fin n | x ∈ S}).connectedComponentMk ⟨v, hv⟩ = c)

/-- A graph `Γ` on `Fin n` satisfies the cost-weighted balanced separator property with
parameter `C_sep` if every induced subgraph `Γ[U]` (`U ⊆ Fin n`) with nonnegative vertex
masses `β` and costs `γ` admits a separator `Z ⊆ U` such that every connected component of
`Γ[U \ Z]` has `β`-mass at most `(2 / 3) β(U)` and
`∑_{v ∈ Z} γ(v) ≤ C_sep √(∑_{v ∈ U} γ(v)²)`. -/
def HasCostWeightedSeparator {n : ℕ} (Γ : SimpleGraph (Fin n)) (C_sep : ℝ) : Prop :=
  ∀ (U : Finset (Fin n)) (β γ : Fin n → ℝ),
    (∀ v ∈ U, 0 ≤ β v) → (∀ v ∈ U, 0 ≤ γ v) →
    ∃ Z : Finset (Fin n), Z ⊆ U ∧
      (∀ c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent,
        ∑ v ∈ inducedCompVerts Γ (U \ Z) c, β v ≤ (2 / 3 : ℝ) * ∑ v ∈ U, β v) ∧
      ∑ v ∈ Z, γ v ≤ C_sep * Real.sqrt (∑ v ∈ U, (γ v) ^ 2)

/-- Potential function for the multiway separator induction:
`Ψ(m, s) = 100 √(m / s) - 10` when `m > s`, and `0` when `m ≤ s`. -/
private noncomputable def multiwayPotential (m s : ℝ) : ℝ :=
  if s < m then 100 * Real.sqrt (m / s) - 10 else 0

private theorem multiwayPotential_nonneg {m s : ℝ} (hs : 0 < s) :
    0 ≤ multiwayPotential m s := by
  unfold multiwayPotential
  split_ifs with h
  · have h1 : 1 ≤ m / s := (one_le_div hs).mpr (le_of_lt h)
    have hsq : 1 ≤ Real.sqrt (m / s) := by
      simpa using Real.sqrt_le_sqrt h1
    linarith
  · exact le_rfl

private theorem multiwayPotential_le {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) :
    multiwayPotential m s ≤ 100 * Real.sqrt (m / s) := by
  unfold multiwayPotential
  split_ifs
  · linarith
  · positivity

/-- Core potential-contraction step: if `X > 1`, every active child satisfies
`1 < x_i ≤ (2 / 3) X`, and `∑_{i ∈ I} x_i ≤ X`, then
`1 + √(∑_{i ∈ I} (100 √x_i - 10)²) ≤ 100 √X - 10`. -/
private theorem multiwayPotential_step {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (x : ι → ℝ) {X : ℝ} (hX : 1 < X)
    (hx_gt : ∀ i ∈ I, 1 < x i)
    (hx_le : ∀ i ∈ I, x i ≤ (2 / 3 : ℝ) * X)
    (hsum : ∑ i ∈ I, x i ≤ X) :
    1 + Real.sqrt (∑ i ∈ I, (100 * Real.sqrt (x i) - 10) ^ 2) ≤ 100 * Real.sqrt X - 10 := by
  have hX_pos : 0 < X := by linarith
  have hsqrtX_ge : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt (le_of_lt hX)
  have htarget_nn : 0 ≤ 100 * Real.sqrt X - 11 := by linarith
  suffices hsq : ∑ i ∈ I, (100 * Real.sqrt (x i) - 10) ^ 2 ≤ (100 * Real.sqrt X - 11) ^ 2 by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq htarget_nn] at h1
    linarith
  have hterm : ∀ i ∈ I,
      (100 * Real.sqrt (x i) - 10) ^ 2 ≤
        (10000 - 2280 / Real.sqrt X) * x i := by
    intro i hi
    have hxi : 1 < x i := hx_gt i hi
    have hxi_nn : 0 ≤ x i := by linarith
    have hsxi : 1 ≤ Real.sqrt (x i) := by simpa using Real.sqrt_le_sqrt (le_of_lt hxi)
    have hsq_xi : Real.sqrt (x i) ^ 2 = x i := Real.sq_sqrt hxi_nn
    have hbound_sxi : Real.sqrt (x i) ≤ (5 / 6 : ℝ) * Real.sqrt X := by
      have h1 : x i ≤ (25 / 36 : ℝ) * X := by linarith [hx_le i hi]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt (25 / 36 : ℝ) = 5 / 6 by
          rw [show (25 / 36 : ℝ) = (5 / 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hsxi_pos : 0 < Real.sqrt (x i) := by linarith
    have hsqrtX_pos : 0 < Real.sqrt X := by linarith
    have hinv : (6 / 5 : ℝ) / Real.sqrt X * x i ≤ Real.sqrt (x i) := by
      have hmul : (6 / 5 : ℝ) * Real.sqrt (x i) ≤ Real.sqrt X := by linarith
      have hdiv : (6 / 5 : ℝ) / Real.sqrt X ≤ 1 / Real.sqrt (x i) := by
        rw [div_le_div_iff₀ hsqrtX_pos hsxi_pos]
        linarith
      calc
        (6 / 5 : ℝ) / Real.sqrt X * x i
            ≤ (1 / Real.sqrt (x i)) * x i := mul_le_mul_of_nonneg_right hdiv hxi_nn
        _ = Real.sqrt (x i) := by
              rw [one_div, inv_mul_eq_div, div_eq_iff (ne_of_gt hsxi_pos)]
              exact (Real.mul_self_sqrt hxi_nn).symm
    have hquad : (100 * Real.sqrt (x i) - 10) ^ 2 =
        10000 * x i - 2000 * Real.sqrt (x i) + 100 := by
      nlinarith [hsq_xi]
    have hlin : 100 ≤ 100 * Real.sqrt (x i) := by linarith
    have h2280 : (2280 / Real.sqrt X) * x i ≤ 1900 * Real.sqrt (x i) := by
      have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 1900)
      linarith [show 1900 * ((6 / 5 : ℝ) / Real.sqrt X * x i) = (2280 / Real.sqrt X) * x i by ring]
    linarith
  have hsum_le : ∑ i ∈ I, (100 * Real.sqrt (x i) - 10) ^ 2 ≤
      (10000 - 2280 / Real.sqrt X) * ∑ i ∈ I, x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsum_nn : 0 ≤ ∑ i ∈ I, x i := Finset.sum_nonneg (fun i hi => by linarith [hx_gt i hi])
  by_cases hcoeff : 0 ≤ 10000 - 2280 / Real.sqrt X
  · have h1 : (10000 - 2280 / Real.sqrt X) * ∑ i ∈ I, x i ≤
        (10000 - 2280 / Real.sqrt X) * X :=
      mul_le_mul_of_nonneg_left hsum hcoeff
    have hsqrtX_pos : 0 < Real.sqrt X := by linarith
    have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt (le_of_lt hX_pos)
    have h2 : (10000 - 2280 / Real.sqrt X) * X = 10000 * X - 2280 * Real.sqrt X := by
      have hmulX : (2280 / Real.sqrt X) * X = 2280 * Real.sqrt X := by
        rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hsqrtX_pos)]
        nlinarith [hsqX]
      linarith [show (10000 - 2280 / Real.sqrt X) * X = 10000 * X - (2280 / Real.sqrt X) * X by ring]
    have h3 : (100 * Real.sqrt X - 11) ^ 2 = 10000 * X - 2200 * Real.sqrt X + 121 := by
      nlinarith [hsqX]
    linarith
  · push Not at hcoeff
    have hneg : (10000 - 2280 / Real.sqrt X) * ∑ i ∈ I, x i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcoeff) hsum_nn
    nlinarith [sq_nonneg (100 * Real.sqrt X - 11)]

/-- Inductive multiway separator on any induced subgraph `Γ[U]`. -/
private theorem multiway_separator_induced {n : ℕ} (Γ : SimpleGraph (Fin n)) {C_sep : ℝ}
    (hC : 0 ≤ C_sep) (hsep : HasCostWeightedSeparator Γ C_sep)
    (β γ : Fin n → ℝ) (hβ : ∀ v, 0 ≤ β v) (hγ : ∀ v, 0 ≤ γ v)
    {s : ℝ} (hs : 0 < s) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card ≤ k →
      ∃ Z : Finset (Fin n), Z ⊆ U ∧
        (∀ c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent,
          ∑ v ∈ inducedCompVerts Γ (U \ Z) c, β v ≤ s) ∧
        ∑ v ∈ Z, γ v ≤
          C_sep * multiwayPotential (∑ v ∈ U, β v) s * Real.sqrt (∑ v ∈ U, (γ v) ^ 2) := by
  classical
  intro k
  induction k with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hU0
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · intro c
      have : inducedCompVerts Γ (∅ \ ∅) c = ∅ := by simp [inducedCompVerts]
      rw [this, Finset.sum_empty]
      exact le_of_lt hs
    · simp [multiwayPotential, le_of_lt hs]
  | succ k ih =>
    intro U hU
    by_cases hsmall : ∑ v ∈ U, β v ≤ s
    · refine ⟨∅, Finset.empty_subset U, ?_, ?_⟩
      · intro c
        have hsub : inducedCompVerts Γ (U \ ∅) c ⊆ U := by
          intro v hv
          simpa using (Finset.mem_filter.mp hv).1
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hβ v)).trans hsmall
      · simp only [Finset.sum_empty]
        have hpot : multiwayPotential (∑ v ∈ U, β v) s = 0 := by
          unfold multiwayPotential; rw [if_neg (not_lt.mpr hsmall)]
        rw [hpot, mul_zero, zero_mul]
    · push Not at hsmall
      obtain ⟨Z₀, hZ₀sub, hZ₀comp, hZ₀cost⟩ := hsep U β γ (fun v _ => hβ v) (fun v _ => hγ v)
      let H := Γ.induce {v : Fin n | v ∈ U \ Z₀}
      let comps : Finset H.ConnectedComponent := Finset.univ.image H.connectedComponentMk
      have hcomp_sub : ∀ c : H.ConnectedComponent, inducedCompVerts Γ (U \ Z₀) c ⊆ U := by
        intro c v hv
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
      have hcomp_card_lt : ∀ c : H.ConnectedComponent,
          (inducedCompVerts Γ (U \ Z₀) c).card ≤ k := by
        intro c
        have hssub : inducedCompVerts Γ (U \ Z₀) c ⊂ U := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hcomp_sub c, ?_⟩
          intro heq
          have hmass := hZ₀comp c
          rw [heq] at hmass
          linarith
        have hlt := Finset.card_lt_card hssub
        omega
      have hdisj_comps : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ →
          Disjoint (inducedCompVerts Γ (U \ Z₀) c₁) (inducedCompVerts Γ (U \ Z₀) c₂) := by
        intro c₁ c₂ hne
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨_, hc₁⟩ := (Finset.mem_filter.mp hv₁).2
        obtain ⟨_, hc₂⟩ := (Finset.mem_filter.mp hv₂).2
        exact hne (hc₁.symm.trans hc₂)
      have hrec : ∀ c : H.ConnectedComponent,
          ∃ Zc : Finset (Fin n), Zc ⊆ inducedCompVerts Γ (U \ Z₀) c ∧
            (∀ d : (Γ.induce {v : Fin n | v ∈ inducedCompVerts Γ (U \ Z₀) c \ Zc}).ConnectedComponent,
              ∑ v ∈ inducedCompVerts Γ (inducedCompVerts Γ (U \ Z₀) c \ Zc) d, β v ≤ s) ∧
            ∑ v ∈ Zc, γ v ≤
              C_sep * multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) :=
        fun c => ih (inducedCompVerts Γ (U \ Z₀) c) (hcomp_card_lt c)
      choose Zc hZc_sub hZc_comp hZc_cost using hrec
      let Z : Finset (Fin n) := Z₀ ∪ comps.biUnion Zc
      have hZ_sub : Z ⊆ U := by
        refine Finset.union_subset hZ₀sub ?_
        rw [Finset.biUnion_subset]
        intro c _
        exact (hZc_sub c).trans (hcomp_sub c)
      refine ⟨Z, hZ_sub, ?_, ?_⟩
      · -- Every component of `Γ[U \ Z]` lies inside a component of `Γ[U_c \ Z_c]` for some `c`.
        intro d
        by_cases hne : (inducedCompVerts Γ (U \ Z) d).Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne
          obtain ⟨hv₀_sdiff, hd₀⟩ := (Finset.mem_filter.mp hv₀).2
          have hv₀U : v₀ ∈ U := (Finset.mem_sdiff.mp hv₀_sdiff).1
          have hv₀Z : v₀ ∉ Z := (Finset.mem_sdiff.mp hv₀_sdiff).2
          have hv₀Z₀ : v₀ ∉ Z₀ := fun h => hv₀Z (Finset.mem_union_left _ h)
          have hv₀_UZ₀ : v₀ ∈ U \ Z₀ := Finset.mem_sdiff.mpr ⟨hv₀U, hv₀Z₀⟩
          let c₀ : H.ConnectedComponent := H.connectedComponentMk ⟨v₀, hv₀_UZ₀⟩
          have hc₀_mem : c₀ ∈ comps := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hv₀_Uc₀ : v₀ ∈ inducedCompVerts Γ (U \ Z₀) c₀ :=
            Finset.mem_filter.mpr ⟨hv₀_UZ₀, hv₀_UZ₀, rfl⟩
          have hv₀_Zc₀ : v₀ ∉ Zc c₀ := fun h =>
            hv₀Z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c₀, hc₀_mem, h⟩))
          have hv₀_rem : v₀ ∈ inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀ :=
            Finset.mem_sdiff.mpr ⟨hv₀_Uc₀, hv₀_Zc₀⟩
          let d₀ := (Γ.induce {v : Fin n | v ∈ inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀}).connectedComponentMk
            ⟨v₀, hv₀_rem⟩
          have hsub_d : inducedCompVerts Γ (U \ Z) d ⊆
              inducedCompVerts Γ (inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀) d₀ := by
            intro v hv
            obtain ⟨hv_sdiff, hdv⟩ := (Finset.mem_filter.mp hv).2
            have hreach_UZ : (Γ.induce {x : Fin n | x ∈ U \ Z}).Reachable ⟨v₀, hv₀_sdiff⟩ ⟨v, hv_sdiff⟩ :=
              SimpleGraph.ConnectedComponent.exact (hd₀.trans hdv.symm)
            obtain ⟨p⟩ := hreach_UZ
            -- Lift the walk from `U \ Z` into `U \ Z₀` to see every vertex stays in component `c₀`.
            have hsub_UZ₀ : ∀ x : {x : Fin n // x ∈ U \ Z}, x.1 ∈ U \ Z₀ := fun x =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x.2).1,
                fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_left _ h)⟩
            have hstay : ∀ x : {x : Fin n // x ∈ U \ Z},
                (Γ.induce {y : Fin n | y ∈ U \ Z}).Reachable ⟨v₀, hv₀_sdiff⟩ x →
                x.1 ∈ inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀ := by
              intro x hrx
              obtain ⟨px⟩ := hrx
              let fH : (Γ.induce {y : Fin n | y ∈ U \ Z}) →g H :=
                { toFun := fun a => ⟨a.1, hsub_UZ₀ a⟩, map_rel' := fun hadj => hadj }
              have hreach_H : H.Reachable ⟨v₀, hv₀_UZ₀⟩ ⟨x.1, hsub_UZ₀ x⟩ := ⟨px.map fH⟩
              have hxc₀ : x.1 ∈ inducedCompVerts Γ (U \ Z₀) c₀ :=
                Finset.mem_filter.mpr ⟨hsub_UZ₀ x, hsub_UZ₀ x,
                  (SimpleGraph.ConnectedComponent.sound hreach_H).symm⟩
              have hxZc₀ : x.1 ∉ Zc c₀ := fun h =>
                (Finset.mem_sdiff.mp x.2).2
                  (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c₀, hc₀_mem, h⟩))
              exact Finset.mem_sdiff.mpr ⟨hxc₀, hxZc₀⟩
            have hv_rem : v ∈ inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀ :=
              hstay ⟨v, hv_sdiff⟩ ⟨p⟩
            -- Now build the walk directly inside `U_{c₀} \ Zc c₀` by induction on `p`.
            have hwalk_in : ∀ {a b : {x : Fin n // x ∈ U \ Z}}
                (q : (Γ.induce {x : Fin n | x ∈ U \ Z}).Walk a b)
                (ha : (Γ.induce {x : Fin n | x ∈ U \ Z}).Reachable ⟨v₀, hv₀_sdiff⟩ a),
                (Γ.induce {x : Fin n | x ∈ inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀}).Reachable
                  ⟨a.1, hstay a ha⟩ ⟨b.1, hstay b (ha.trans ⟨q⟩)⟩ := by
              intro a b q
              induction q with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons a b c hab q' ihq =>
                intro ha
                have hb : (Γ.induce {x : Fin n | x ∈ U \ Z}).Reachable ⟨v₀, hv₀_sdiff⟩ b :=
                  ha.trans (SimpleGraph.Adj.reachable hab)
                have hstep : (Γ.induce {x : Fin n | x ∈ inducedCompVerts Γ (U \ Z₀) c₀ \ Zc c₀}).Adj
                    ⟨a.1, hstay a ha⟩ ⟨b.1, hstay b hb⟩ := hab
                exact (SimpleGraph.Adj.reachable hstep).trans (ihq hb)
            have hreach_rem := hwalk_in p (SimpleGraph.Reachable.refl _)
            exact Finset.mem_filter.mpr ⟨hv_rem, hv_rem,
              (SimpleGraph.ConnectedComponent.sound hreach_rem).symm⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun v _ _ => hβ v)).trans
            (hZc_comp c₀ d₀)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact le_of_lt hs
      · -- Cost bound via Cauchy–Schwarz and `multiwayPotential_step`.
        have hcost_Z : ∑ v ∈ Z, γ v ≤ ∑ v ∈ Z₀, γ v + ∑ c ∈ comps, ∑ v ∈ Zc c, γ v := by
          have h1 : ∑ v ∈ Z, γ v ≤ ∑ v ∈ Z₀, γ v + ∑ v ∈ comps.biUnion Zc, γ v := by
            have hiu := Finset.sum_union_inter (s₁ := Z₀) (s₂ := comps.biUnion Zc) (f := γ)
            have hinter : 0 ≤ ∑ v ∈ Z₀ ∩ comps.biUnion Zc, γ v :=
              Finset.sum_nonneg (fun v _ => hγ v)
            linarith
          have h2 : ∑ v ∈ comps.biUnion Zc, γ v = ∑ c ∈ comps, ∑ v ∈ Zc c, γ v := by
            apply Finset.sum_biUnion
            intro c₁ _ c₂ _ hne
            exact (hdisj_comps c₁ c₂ hne).mono (hZc_sub c₁) (hZc_sub c₂)
          linarith
        let I : Finset H.ConnectedComponent :=
          comps.filter (fun c => s < ∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v)
        have hsum_rec : ∑ c ∈ comps, ∑ v ∈ Zc c, γ v ≤
            C_sep * ∑ c ∈ I,
              multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) := by
          have h1 : ∑ c ∈ comps, ∑ v ∈ Zc c, γ v ≤
              ∑ c ∈ comps,
                C_sep * multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                  Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) :=
            Finset.sum_le_sum (fun c _ => hZc_cost c)
          have h2 : ∑ c ∈ comps,
              C_sep * multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) =
              C_sep * ∑ c ∈ I,
                multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                  Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) := by
            rw [Finset.mul_sum]
            symm
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro c _
            by_cases hc : s < ∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v
            · rw [if_pos hc]; ring
            · rw [if_neg hc]
              have hpot : multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s = 0 := by
                unfold multiwayPotential; rw [if_neg hc]
              rw [hpot, mul_zero, zero_mul]
          linarith
        -- Cauchy–Schwarz over active children `I`.
        have hCS : ∑ c ∈ I,
            multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
              Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) ≤
            Real.sqrt (∑ c ∈ I,
              multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s ^ 2) *
              Real.sqrt (∑ v ∈ U, (γ v) ^ 2) := by
          have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq I
            (fun c => multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s)
            (fun c => Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2))
          have hsq_g : ∑ c ∈ I,
              Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) ^ 2 ≤
              ∑ v ∈ U, (γ v) ^ 2 := by
            have h1 : ∑ c ∈ I,
                Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) ^ 2 =
                ∑ c ∈ I, ∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2 :=
              Finset.sum_congr rfl (fun c _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
            rw [h1, ← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne)]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · rw [Finset.biUnion_subset]; intro c _; exact hcomp_sub c
            · intro _ _ _; exact sq_nonneg _
          have hlhs_nn : 0 ≤ ∑ c ∈ I,
              multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2) :=
            Finset.sum_nonneg (fun c _ =>
              mul_nonneg (multiwayPotential_nonneg hs) (Real.sqrt_nonneg _))
          have hprod : (∑ c ∈ I,
              multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
                Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2)) ^ 2 ≤
              (∑ c ∈ I, multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s ^ 2) *
                (∑ v ∈ U, (γ v) ^ 2) :=
            hcs_sq.trans (mul_le_mul_of_nonneg_left hsq_g (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
          have hsqrt := Real.sqrt_le_sqrt hprod
          rw [Real.sqrt_sq hlhs_nn,
            Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt
          exact hsqrt
        -- Apply `multiwayPotential_step`.
        have hstep : 1 + Real.sqrt (∑ c ∈ I,
            multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s ^ 2) ≤
            multiwayPotential (∑ v ∈ U, β v) s := by
          have hpotU : multiwayPotential (∑ v ∈ U, β v) s =
              100 * Real.sqrt ((∑ v ∈ U, β v) / s) - 10 := by
            unfold multiwayPotential; rw [if_pos hsmall]
          rw [hpotU]
          have hpotI : ∑ c ∈ I,
              multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s ^ 2 =
              ∑ c ∈ I, (100 * Real.sqrt ((∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) / s) - 10) ^ 2 := by
            apply Finset.sum_congr rfl
            intro c hc
            have hgt : s < ∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v := (Finset.mem_filter.mp hc).2
            unfold multiwayPotential
            rw [if_pos hgt]
          rw [hpotI]
          apply multiwayPotential_step I (fun c => (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) / s)
            ((one_lt_div hs).mpr hsmall)
          · intro c hc
            exact (one_lt_div hs).mpr (Finset.mem_filter.mp hc).2
          · intro c _
            have hle := hZ₀comp c
            calc
              (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) / s
                  ≤ ((2 / 3 : ℝ) * ∑ v ∈ U, β v) / s :=
                    div_le_div_of_nonneg_right hle (le_of_lt hs)
              _ = (2 / 3 : ℝ) * ((∑ v ∈ U, β v) / s) := by ring
          · rw [← Finset.sum_div]
            apply div_le_div_of_nonneg_right _ (le_of_lt hs)
            rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne)]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · rw [Finset.biUnion_subset]; intro c _; exact hcomp_sub c
            · intro v _ _; exact hβ v
        have hmul1 : C_sep * (∑ c ∈ I,
            multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s *
              Real.sqrt (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, (γ v) ^ 2)) ≤
            C_sep * (Real.sqrt (∑ c ∈ I,
              multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s ^ 2) *
              Real.sqrt (∑ v ∈ U, (γ v) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS hC
        have hmul2 : C_sep * (1 + Real.sqrt (∑ c ∈ I,
            multiwayPotential (∑ v ∈ inducedCompVerts Γ (U \ Z₀) c, β v) s ^ 2)) *
              Real.sqrt (∑ v ∈ U, (γ v) ^ 2) ≤
            C_sep * multiwayPotential (∑ v ∈ U, β v) s * Real.sqrt (∑ v ∈ U, (γ v) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hC) (Real.sqrt_nonneg _)
        linarith

/-- **Multiway Separator Theorem from Cost-Weighted Balanced Separators**:
if `Γ` satisfies `HasCostWeightedSeparator Γ C_sep` (`0 ≤ C_sep`), then for every
nonnegative vertex mass function `β`, nonnegative cost function `γ`, and threshold `s > 0`,
there exists a separator `Z ⊆ Fin n` such that every connected component of `Γ - Z` has
`β`-mass at most `s` and
`∑_{v ∈ Z} γ(v) ≤ 100 C_sep √((∑_v β(v)) / s) √(∑_v γ(v)²)`. -/
theorem multiway_separator_of_costWeighted {n : ℕ} (Γ : SimpleGraph (Fin n)) {C_sep : ℝ}
    (hC : 0 ≤ C_sep) (hsep : HasCostWeightedSeparator Γ C_sep)
    (β γ : Fin n → ℝ) (hβ : ∀ v, 0 ≤ β v) (hγ : ∀ v, 0 ≤ γ v)
    {s : ℝ} (hs : 0 < s) :
    ∃ Z : Finset (Fin n),
      (∀ c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
        ∑ v ∈ compVerts Γ Z c, β v ≤ s) ∧
      ∑ v ∈ Z, γ v ≤
        100 * C_sep * Real.sqrt ((∑ v : Fin n, β v) / s) * Real.sqrt (∑ v : Fin n, (γ v) ^ 2) := by
  classical
  obtain ⟨Z, _, hcomp, hcost⟩ := multiway_separator_induced Γ hC hsep β γ hβ hγ hs n Finset.univ (by simp)
  refine ⟨Z, ?_, ?_⟩
  · intro c
    -- Identify `{v | v ∉ Z}` with `{v | v ∈ Finset.univ \ Z}`.
    have hset : ({v : Fin n | v ∉ Z} : Set (Fin n)) = {v : Fin n | v ∈ Finset.univ \ Z} := by
      ext v; simp
    let e : (Γ.induce {v : Fin n | v ∉ Z}) ≃g (Γ.induce {v : Fin n | v ∈ Finset.univ \ Z}) :=
      { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    let c' : (Γ.induce {v : Fin n | v ∈ Finset.univ \ Z}).ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map e.toHom c
    have hverts : compVerts Γ Z c = inducedCompVerts Γ (Finset.univ \ Z) c' := by
      ext v
      simp only [compVerts, inducedCompVerts, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_sdiff, true_and]
      constructor
      · rintro ⟨hv, hcv⟩
        refine ⟨hv, hv, ?_⟩
        dsimp only [c']
        rw [← hcv]
        rfl
      · rintro ⟨hv, _, hcv⟩
        refine ⟨hv, ?_⟩
        have h1 : SimpleGraph.ConnectedComponent.map e.toHom
            ((Γ.induce {x : Fin n | x ∉ Z}).connectedComponentMk ⟨v, hv⟩) =
            SimpleGraph.ConnectedComponent.map e.toHom c := hcv
        have hinj : Function.Injective (SimpleGraph.ConnectedComponent.map e.toHom) := by
          intro a b hab
          have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hab
          simpa [SimpleGraph.ConnectedComponent.map_comp] using this
        exact hinj h1
    rw [hverts]
    exact hcomp c'
  · have hpot := multiwayPotential_le (m := ∑ v : Fin n, β v) (Finset.sum_nonneg (fun v _ => hβ v)) hs
    have h1 : C_sep * multiwayPotential (∑ v : Fin n, β v) s *
        Real.sqrt (∑ v : Fin n, (γ v) ^ 2) ≤
        C_sep * (100 * Real.sqrt ((∑ v : Fin n, β v) / s)) *
          Real.sqrt (∑ v : Fin n, (γ v) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpot hC) (Real.sqrt_nonneg _)
    linarith

/-! ## 2. Harmonic-Variation Entropy Bound -/

/-- Entropy test derivative `ψ(q, t) = ln(1 + q t) + q t / (1 + q t)`. -/
private noncomputable def entropyPsi (q t : ℝ) : ℝ :=
  Real.log (1 + q * t) + (q * t) / (1 + q * t)

private theorem entropyPsi_zero (q : ℝ) : entropyPsi q 0 = 0 := by
  simp [entropyPsi]

private theorem entropyPsi_nonneg {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    0 ≤ entropyPsi q t := by
  unfold entropyPsi
  have h1 : 0 ≤ Real.log (1 + q * t) := Real.log_nonneg (by nlinarith)
  have h2 : 0 ≤ (q * t) / (1 + q * t) := div_nonneg (by nlinarith) (by nlinarith)
  linarith

private theorem entropyPsi_le_at_one {q : ℝ} (hq : 0 < q) :
    entropyPsi q 1 ≤ Real.log (q + 1) + 1 := by
  unfold entropyPsi
  rw [mul_one, add_comm 1 q]
  have hdiv : q / (q + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private theorem hasDerivAt_entropyPsi {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    HasDerivAt (entropyPsi q) (q * (2 + q * t) / (1 + q * t) ^ 2) t := by
  have hpos : 0 < 1 + q * t := by nlinarith
  have hne : 1 + q * t ≠ 0 := ne_of_gt hpos
  have hlin : HasDerivAt (fun x : ℝ => 1 + q * x) q t := by
    have h1 := ((hasDerivAt_id t).const_mul q).const_add 1
    simpa only [id_eq, mul_one] using h1
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + q * x)) (q / (1 + q * t)) t := by
    have := hlin.log hne
    simpa [div_eq_mul_inv, mul_comm] using this
  have hqt : HasDerivAt (fun x : ℝ => q * x) q t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul q
  have hfrac : HasDerivAt (fun x : ℝ => (q * x) / (1 + q * x))
      ((q * (1 + q * t) - (q * t) * q) / (1 + q * t) ^ 2) t :=
    hqt.div hlin hne
  have hsum := hlog.add hfrac
  have hder_eq : q / (1 + q * t) + (q * (1 + q * t) - q * t * q) / (1 + q * t) ^ 2 =
      q * (2 + q * t) / (1 + q * t) ^ 2 := by
    field_simp [hne]
    ring
  rw [← hder_eq]
  exact hsum

/-- Pointwise monotonicity-variation lower bound for `entropyPsi`:
for all `q > 0` and `a, b ≥ 0`,
`(a - b)² / (a + b + 1 / q) ≤ (ψ(q, a) - ψ(q, b)) * (a - b)`. -/
private theorem entropyPsi_diff_mul_ge {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 / (a + b + 1 / q) ≤ (entropyPsi q a - entropyPsi q b) * (a - b) := by
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      (y - x) ^ 2 / (y + x + 1 / q) ≤ (entropyPsi q y - entropyPsi q x) * (y - x) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hcont : ContinuousOn (entropyPsi q) (Set.Icc x y) := fun z hz =>
        (hasDerivAt_entropyPsi hq (hx.trans hz.1)).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Set.Ioo x y,
          HasDerivAt (entropyPsi q) (q * (2 + q * z) / (1 + q * z) ^ 2) z := fun z hz =>
        hasDerivAt_entropyPsi hq (hx.trans (le_of_lt hz.1))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (entropyPsi q) _ hlt hcont hderiv
      have hc0 : 0 ≤ c := hx.trans (le_of_lt hc.1)
      have h1pos : 0 < 1 + q * c := by nlinarith
      have hderiv_ge : 1 / (y + x + 1 / q) ≤ q * (2 + q * c) / (1 + q * c) ^ 2 := by
        have hstep1 : q / (1 + q * c) ≤ q * (2 + q * c) / (1 + q * c) ^ 2 := by
          rw [div_le_div_iff₀ h1pos (sq_pos_of_pos h1pos)]
          nlinarith
        have hstep2 : 1 / (y + x + 1 / q) ≤ q / (1 + q * c) := by
          have hden : 0 < y + x + 1 / q := by
            have h1q : 0 < 1 / q := one_div_pos.mpr hq
            linarith
          rw [div_le_div_iff₀ hden h1pos]
          have hqinv : q * (1 / q) = 1 := mul_one_div_cancel (ne_of_gt hq)
          have hcy : c ≤ y := le_of_lt hc.2
          nlinarith [hqinv, mul_le_mul_of_nonneg_left hcy (le_of_lt hq)]
        exact hstep2.trans hstep1
      have hdiff_eq : entropyPsi q y - entropyPsi q x =
          (q * (2 + q * c) / (1 + q * c) ^ 2) * (y - x) := by
        have hne : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        rw [hslope, div_mul_cancel₀ _ hne]
      rw [hdiff_eq]
      have hmul := mul_le_mul_of_nonneg_right hderiv_ge (sq_nonneg (y - x))
      linarith [show 1 / (y + x + 1 / q) * (y - x) ^ 2 = (y - x) ^ 2 / (y + x + 1 / q) by ring,
        show (q * (2 + q * c) / (1 + q * c) ^ 2) * (y - x) * (y - x) =
          (q * (2 + q * c) / (1 + q * c) ^ 2) * (y - x) ^ 2 by ring]
  rcases le_total a b with hab | hba
  · have h := hle ha hab
    have h1 : (a - b) ^ 2 / (a + b + 1 / q) = (b - a) ^ 2 / (b + a + 1 / q) := by ring
    have h2 : (entropyPsi q a - entropyPsi q b) * (a - b) =
        (entropyPsi q b - entropyPsi q a) * (b - a) := by ring
    rw [h1, h2]
    exact h
  · exact hle hb hba

/-- Discrete summation by parts for symmetric edge weights `w`. -/
theorem sum_by_parts_symm {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hsym : ∀ u v, w u v = w v u) (f h : Fin m → ℝ) :
    (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, w u v * (f u - f v) * (h u - h v) =
      ∑ v : Fin m, f v * ∑ u : Fin m, w v u * (h v - h u) := by
  have hsplit : ∑ u : Fin m, ∑ v : Fin m, w u v * (f u - f v) * (h u - h v) =
      (∑ u : Fin m, ∑ v : Fin m, f u * (w u v * (h u - h v))) +
        (∑ u : Fin m, ∑ v : Fin m, f v * (w v u * (h v - h u))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [hsym v u]
    ring
  rw [hsplit]
  have hswap : ∑ u : Fin m, ∑ v : Fin m, f v * (w v u * (h v - h u)) =
      ∑ v : Fin m, ∑ u : Fin m, f v * (w v u * (h v - h u)) := Finset.sum_comm
  rw [hswap]
  have hfactor : ∀ x : Fin m,
      ∑ y : Fin m, f x * (w x y * (h x - h y)) = f x * ∑ y : Fin m, w x y * (h x - h y) :=
    fun x => (Finset.mul_sum _ _ _).symm
  simp_rw [hfactor]
  ring

/-- **Harmonic-Variation Entropy Bound**:
given symmetric nonnegative weights `w` on `Fin m`, terminals `T`, a `q`-coloring
`χ : Fin m → Fin q` (`1 ≤ q`), and nonnegative functions `H c : Fin m → ℝ` satisfying:
- `∑_{c : Fin q} H c v ≤ 1` for every `v`,
- `H c t = if χ t = c then 1 else 0` for every `t ∈ T`,
- `∑_u w v u * (H c v - H c u) ≤ 0` for every non-terminal `v ∉ T` and color `c`,
we have
`(1/2) ∑_{u, v} w u v * (∑_c |H c u - H c v|)² ≤ 3 (ln(q + 1) + 1) ∑_{t ∈ T} ∑_u w t u * (1 - H (χ t) u)`. -/
theorem harmonic_variation_entropy_bound {m q : ℕ} (hq : 1 ≤ q)
    {w : Fin m → Fin m → ℝ} (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (T : Finset (Fin m)) (χ : Fin m → Fin q) (H : Fin q → Fin m → ℝ)
    (hH_nn : ∀ c v, 0 ≤ H c v)
    (hH_sum : ∀ v, ∑ c : Fin q, H c v ≤ 1)
    (hH_bdry : ∀ c, ∀ t ∈ T, H c t = if χ t = c then 1 else 0)
    (hH_harm : ∀ c, ∀ v ∉ T, ∑ u : Fin m, w v u * (H c v - H c u) ≤ 0) :
    (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, w u v * (∑ c : Fin q, |H c u - H c v|) ^ 2 ≤
      3 * (Real.log ((q : ℝ) + 1) + 1) *
        ∑ t ∈ T, ∑ u : Fin m, w t u * (1 - H (χ t) u) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  -- Step 1: pointwise Cauchy–Schwarz + entropy lower bound at every pair `(u, v)`.
  have hpt : ∀ u v : Fin m,
      (∑ c : Fin q, |H c u - H c v|) ^ 2 ≤
        3 * ∑ c : Fin q,
          (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) := by
    intro u v
    have hden_pos : ∀ c : Fin q, 0 < H c u + H c v + 1 / (q : ℝ) := fun c => by
      have := hH_nn c u; have := hH_nn c v; positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun c => Real.sqrt (H c u + H c v + 1 / (q : ℝ)))
      (fun c => |H c u - H c v| / Real.sqrt (H c u + H c v + 1 / (q : ℝ)))
    have hlhs : ∑ c : Fin q,
        Real.sqrt (H c u + H c v + 1 / (q : ℝ)) *
          (|H c u - H c v| / Real.sqrt (H c u + H c v + 1 / (q : ℝ))) =
        ∑ c : Fin q, |H c u - H c v| := by
      apply Finset.sum_congr rfl
      intro c _
      have hne : Real.sqrt (H c u + H c v + 1 / (q : ℝ)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hden_pos c))
      exact mul_div_cancel₀ _ hne
    have hfac1 : ∑ c : Fin q, Real.sqrt (H c u + H c v + 1 / (q : ℝ)) ^ 2 ≤ 3 := by
      have heq : ∑ c : Fin q, Real.sqrt (H c u + H c v + 1 / (q : ℝ)) ^ 2 =
          (∑ c : Fin q, H c u) + (∑ c : Fin q, H c v) + 1 := by
        calc
          ∑ c : Fin q, Real.sqrt (H c u + H c v + 1 / (q : ℝ)) ^ 2
              = ∑ c : Fin q, (H c u + H c v + 1 / (q : ℝ)) :=
                Finset.sum_congr rfl (fun c _ => Real.sq_sqrt (le_of_lt (hden_pos c)))
          _ = (∑ c : Fin q, H c u) + (∑ c : Fin q, H c v) + ∑ _c : Fin q, (1 / (q : ℝ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = (∑ c : Fin q, H c u) + (∑ c : Fin q, H c v) + 1 := by
                simp [mul_inv_cancel₀ hq_ne]
      linarith [hH_sum u, hH_sum v]
    have hfac2 : ∑ c : Fin q,
        (|H c u - H c v| / Real.sqrt (H c u + H c v + 1 / (q : ℝ))) ^ 2 ≤
        ∑ c : Fin q,
          (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) := by
      apply Finset.sum_le_sum
      intro c _
      rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt (hden_pos c))]
      exact entropyPsi_diff_mul_ge hq_pos (hH_nn c u) (hH_nn c v)
    rw [hlhs] at hcs
    have hfac2_nn : 0 ≤ ∑ c : Fin q,
        (|H c u - H c v| / Real.sqrt (H c u + H c v + 1 / (q : ℝ))) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc
      (∑ c : Fin q, |H c u - H c v|) ^ 2
          ≤ (∑ c : Fin q, Real.sqrt (H c u + H c v + 1 / (q : ℝ)) ^ 2) *
              ∑ c : Fin q, (|H c u - H c v| / Real.sqrt (H c u + H c v + 1 / (q : ℝ))) ^ 2 := hcs
      _ ≤ 3 * ∑ c : Fin q,
              (|H c u - H c v| / Real.sqrt (H c u + H c v + 1 / (q : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hfac1 hfac2_nn
      _ ≤ 3 * ∑ c : Fin q,
              (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) :=
            mul_le_mul_of_nonneg_left hfac2 (by norm_num)
  -- Step 2: sum over edges, exchange sums, and sum by parts for each color `c`.
  have hsum_edges :
      (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, w u v * (∑ c : Fin q, |H c u - H c v|) ^ 2 ≤
        3 * ∑ c : Fin q,
          ((1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m,
            w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) *
              (H c u - H c v)) := by
    have h1 : ∑ u : Fin m, ∑ v : Fin m, w u v * (∑ c : Fin q, |H c u - H c v|) ^ 2 ≤
        ∑ u : Fin m, ∑ v : Fin m, w u v *
          (3 * ∑ c : Fin q,
            (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v)) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
        mul_le_mul_of_nonneg_left (hpt u v) (hw_nn u v)))
    have h2 : (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, w u v *
        (3 * ∑ c : Fin q,
          (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v)) =
        3 * ∑ c : Fin q,
          ((1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m,
            w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) *
              (H c u - H c v)) := by
      have hcomm : ∑ u : Fin m, ∑ v : Fin m, ∑ c : Fin q,
          w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) =
          ∑ c : Fin q, ∑ u : Fin m, ∑ v : Fin m,
            w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) := by
        calc
          ∑ u : Fin m, ∑ v : Fin m, ∑ c : Fin q,
              w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v)
              = ∑ u : Fin m, ∑ c : Fin q, ∑ v : Fin m,
                  w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) *
                    (H c u - H c v) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      have hrew : ∀ u v : Fin m,
          w u v * (3 * ∑ c : Fin q,
            (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v)) =
          3 * ∑ c : Fin q,
            w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) := by
        intro u v
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      simp_rw [hrew, ← Finset.mul_sum, hcomm]
      ring
    linarith
  -- Step 3: bound each color by its terminal flux.
  have hcolor : ∀ c : Fin q,
      (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m,
        w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v) ≤
      (Real.log ((q : ℝ) + 1) + 1) *
        ∑ t ∈ T, if χ t = c then ∑ u : Fin m, w t u * (1 - H c u) else 0 := by
    intro c
    rw [sum_by_parts_symm hw_sym]
    have hsplit : ∑ v : Fin m, entropyPsi (q : ℝ) (H c v) * ∑ u : Fin m, w v u * (H c v - H c u) =
        (∑ v ∈ T, entropyPsi (q : ℝ) (H c v) * ∑ u : Fin m, w v u * (H c v - H c u)) +
        (∑ v ∈ Tᶜ, entropyPsi (q : ℝ) (H c v) * ∑ u : Fin m, w v u * (H c v - H c u)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
    have hnonT : ∑ v ∈ Tᶜ, entropyPsi (q : ℝ) (H c v) * ∑ u : Fin m, w v u * (H c v - H c u) ≤ 0 :=
      Finset.sum_nonpos (fun v hv =>
        mul_nonpos_of_nonneg_of_nonpos
          (entropyPsi_nonneg hq_pos (hH_nn c v))
          (hH_harm c v (Finset.mem_compl.mp hv)))
    have hT : ∑ t ∈ T, entropyPsi (q : ℝ) (H c t) * ∑ u : Fin m, w t u * (H c t - H c u) ≤
        (Real.log ((q : ℝ) + 1) + 1) *
          ∑ t ∈ T, if χ t = c then ∑ u : Fin m, w t u * (1 - H c u) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      rw [hH_bdry c t ht]
      by_cases hχ : χ t = c
      · rw [if_pos hχ, if_pos hχ]
        have hflux_nn : 0 ≤ ∑ u : Fin m, w t u * (1 - H c u) := by
          apply Finset.sum_nonneg
          intro u _
          have hle1 : H c u ≤ 1 := by
            have hsingle : H c u ≤ ∑ c' : Fin q, H c' u :=
              Finset.single_le_sum (fun c' _ => hH_nn c' u) (Finset.mem_univ c)
            linarith [hH_sum u]
          exact mul_nonneg (hw_nn t u) (by linarith)
        exact mul_le_mul_of_nonneg_right (entropyPsi_le_at_one hq_pos) hflux_nn
      · rw [if_neg hχ, if_neg hχ, entropyPsi_zero, zero_mul, mul_zero]
    linarith
  have hsum_colors :
      ∑ c : Fin q,
        ((1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m,
          w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v)) ≤
      (Real.log ((q : ℝ) + 1) + 1) *
        ∑ t ∈ T, ∑ u : Fin m, w t u * (1 - H (χ t) u) := by
    calc
      ∑ c : Fin q,
          ((1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m,
            w u v * (entropyPsi (q : ℝ) (H c u) - entropyPsi (q : ℝ) (H c v)) * (H c u - H c v))
          ≤ ∑ c : Fin q, (Real.log ((q : ℝ) + 1) + 1) *
              ∑ t ∈ T, if χ t = c then ∑ u : Fin m, w t u * (1 - H c u) else 0 :=
            Finset.sum_le_sum (fun c _ => hcolor c)
      _ = (Real.log ((q : ℝ) + 1) + 1) *
            ∑ c : Fin q, ∑ t ∈ T, if χ t = c then ∑ u : Fin m, w t u * (1 - H c u) else 0 :=
            (Finset.mul_sum _ _ _).symm
      _ = (Real.log ((q : ℝ) + 1) + 1) *
            ∑ t ∈ T, ∑ u : Fin m, w t u * (1 - H (χ t) u) := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_eq_single (χ t)]
            · simp
            · intro c _ hc
              simp [Ne.symm hc]
            · intro h
              exact absurd (Finset.mem_univ _) h
  linarith

/-! ## 3. SDP Minimax Equality: `lambda2Star Γ π = lambda2Rayleigh Γ π` -/

open scoped Matrix in
/-- Normalized weighted Laplacian matrix `Π⁻¹/² L_w Π⁻¹/²` for symmetric edge weights `w`. -/
private noncomputable def normLaplacian {n : ℕ} (π : ProbMeasure n)
    (w : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v =>
    (if u = v then (∑ x : Fin n, w u x) / π u else 0) -
      w u v / (Real.sqrt (π u) * Real.sqrt (π v))

open scoped Matrix in
private theorem normLaplacian_transpose {n : ℕ} (π : ProbMeasure n)
    {w : Fin n → Fin n → ℝ} (hsym : ∀ u v, w u v = w v u) :
    (normLaplacian π w)ᵀ = normLaplacian π w := by
  ext u v
  simp only [Matrix.transpose_apply, normLaplacian, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte, zero_sub, neg_inj]
    rw [hsym v u, mul_comm (Real.sqrt (π v))]

private theorem normLaplacian_quadForm {n : ℕ} (π : ProbMeasure n)
    {w : Fin n → Fin n → ℝ} (hsym : ∀ u v, w u v = w v u) (g : Fin n → ℝ) :
    ∑ u : Fin n, ∑ v : Fin n,
        (Real.sqrt (π u) * g u) * normLaplacian π w u v * (Real.sqrt (π v) * g v) =
      dirichletEnergy1D w g := by
  have hsq : ∀ u : Fin n, Real.sqrt (π u) * Real.sqrt (π u) = π u := fun u =>
    Real.mul_self_sqrt (le_of_lt (π.pos u))
  have hne : ∀ u : Fin n, Real.sqrt (π u) ≠ 0 := fun u =>
    ne_of_gt (Real.sqrt_pos.mpr (π.pos u))
  have hpi_ne : ∀ u : Fin n, π u ≠ 0 := fun u => ne_of_gt (π.pos u)
  have hterm : ∀ u v : Fin n,
      (Real.sqrt (π u) * g u) * normLaplacian π w u v * (Real.sqrt (π v) * g v) =
        (if u = v then (∑ x : Fin n, w u x) * (g u) ^ 2 else 0) - w u v * g u * g v := by
    intro u v
    simp only [normLaplacian, Matrix.of_apply]
    have h2 : (Real.sqrt (π u) * g u) * (w u v / (Real.sqrt (π u) * Real.sqrt (π v))) *
        (Real.sqrt (π v) * g v) = w u v * g u * g v := by
      field_simp [hne u, hne v]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have h1 : (Real.sqrt (π u) * g u) * ((∑ x : Fin n, w u x) / π u) *
          (Real.sqrt (π u) * g u) = (∑ x : Fin n, w u x) * (g u) ^ 2 := by
        have hmul : (Real.sqrt (π u) * g u) * ((∑ x : Fin n, w u x) / π u) *
            (Real.sqrt (π u) * g u) =
            ((Real.sqrt (π u) * Real.sqrt (π u)) / π u) * ((∑ x : Fin n, w u x) * (g u) ^ 2) := by
          ring
        rw [hmul, hsq u, div_self (hpi_ne u), one_mul]
      linarith [show (Real.sqrt (π u) * g u) * ((∑ x : Fin n, w u x) / π u -
          w u u / (Real.sqrt (π u) * Real.sqrt (π u))) * (Real.sqrt (π u) * g u) =
          (Real.sqrt (π u) * g u) * ((∑ x : Fin n, w u x) / π u) * (Real.sqrt (π u) * g u) -
          (Real.sqrt (π u) * g u) * (w u u / (Real.sqrt (π u) * Real.sqrt (π u))) *
            (Real.sqrt (π u) * g u) by ring]
    · simp only [huv, ↓reduceIte, zero_sub]
      linarith [show (Real.sqrt (π u) * g u) * -(w u v / (Real.sqrt (π u) * Real.sqrt (π v))) *
          (Real.sqrt (π v) * g v) = -((Real.sqrt (π u) * g u) *
          (w u v / (Real.sqrt (π u) * Real.sqrt (π v))) * (Real.sqrt (π v) * g v)) by ring]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hdiag : ∑ u : Fin n, ∑ v : Fin n,
      (if u = v then (∑ x : Fin n, w u x) * (g u) ^ 2 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * (g u) ^ 2 := by
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_ite_eq Finset.univ u]
    simp [Finset.sum_mul]
  rw [hdiag]
  have hswap : ∑ u : Fin n, ∑ v : Fin n, w u v * (g v) ^ 2 =
      ∑ u : Fin n, ∑ v : Fin n, w u v * (g u) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [hsym v u]
  unfold dirichletEnergy1D
  have hexpand : ∑ u : Fin n, ∑ v : Fin n, w u v * (g u - g v) ^ 2 =
      (∑ u : Fin n, ∑ v : Fin n, w u v * (g u) ^ 2) +
        (∑ u : Fin n, ∑ v : Fin n, w u v * (g v) ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * g u * g v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  linarith

open scoped Matrix in
private theorem normLaplacian_mulVec_sqrt {n : ℕ} (π : ProbMeasure n)
    {w : Fin n → Fin n → ℝ} (hsym : ∀ u v, w u v = w v u) :
    normLaplacian π w *ᵥ (fun v => Real.sqrt (π v)) = 0 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, normLaplacian, Matrix.of_apply]
  have hne : ∀ v : Fin n, Real.sqrt (π v) ≠ 0 := fun v =>
    ne_of_gt (Real.sqrt_pos.mpr (π.pos v))
  have hsq : Real.sqrt (π u) * Real.sqrt (π u) = π u := Real.mul_self_sqrt (le_of_lt (π.pos u))
  have hterm : ∀ v : Fin n,
      ((if u = v then (∑ x : Fin n, w u x) / π u else 0) -
        w u v / (Real.sqrt (π u) * Real.sqrt (π v))) * Real.sqrt (π v) =
      (if u = v then (∑ x : Fin n, w u x) / Real.sqrt (π u) else 0) - w u v / Real.sqrt (π u) := by
    intro v
    have h2 : w u v / (Real.sqrt (π u) * Real.sqrt (π v)) * Real.sqrt (π v) =
        w u v / Real.sqrt (π u) := by
      field_simp [hne u, hne v]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have h1 : (∑ x : Fin n, w u x) / π u * Real.sqrt (π u) =
          (∑ x : Fin n, w u x) / Real.sqrt (π u) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt (π.pos u)) (hne u), mul_assoc, hsq]
      linarith [show ((∑ x : Fin n, w u x) / π u -
          w u u / (Real.sqrt (π u) * Real.sqrt (π u))) * Real.sqrt (π u) =
          (∑ x : Fin n, w u x) / π u * Real.sqrt (π u) -
          w u u / (Real.sqrt (π u) * Real.sqrt (π u)) * Real.sqrt (π u) by ring]
    · simp only [huv, ↓reduceIte, zero_sub]
      linarith [show -(w u v / (Real.sqrt (π u) * Real.sqrt (π v))) * Real.sqrt (π v) =
          -(w u v / (Real.sqrt (π u) * Real.sqrt (π v)) * Real.sqrt (π v)) by ring]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ u, if_pos (Finset.mem_univ u),
    ← Finset.sum_div]
  ring

private theorem lambda2Rayleigh_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (hn : 2 ≤ n) :
    0 ≤ lambda2Rayleigh Γ π := by
  have hne : { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = lambda2OfWeight π w }.Nonempty :=
    ⟨lambda2OfWeight π (fun _ _ => 0), fun _ _ => 0, zero_mem_admissibleWeights Γ π, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = lambda2OfWeight π w } := by
    refine ⟨2, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := fun h => by
      have := congrArg Fin.val h; simp [v0, v1] at this
    have hp : 0 < π.measure ({v0} : Finset (Fin n)) :=
      π.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
    have hq : 0 < π.measure (({v0} : Finset (Fin n))ᶜ) :=
      π.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
    have hbdd_w : BddBelow { r : ℝ | ∃ g : Fin n → ℝ,
        (∑ v : Fin n, π v * g v = 0) ∧ (∑ v : Fin n, π v * (g v) ^ 2 = 1) ∧
        r = dirichletEnergy1D w g } :=
      ⟨0, by rintro r ⟨g, _, _, rfl⟩; exact dirichletEnergy1D_nonneg hw.nonneg g⟩
    have hle := csInf_le hbdd_w ⟨cutIndicator1D π {v0},
      cutIndicator1D_centred π {v0} hp hq, cutIndicator1D_normSq π {v0} hp hq, rfl⟩
    have hE2 : dirichletEnergy1D w (cutIndicator1D π {v0}) ≤ 2 := by
      have hsq : ∀ u v : Fin n,
          (cutIndicator1D π {v0} u - cutIndicator1D π {v0} v) ^ 2 ≤
            2 * (cutIndicator1D π {v0} u) ^ 2 + 2 * (cutIndicator1D π {v0} v) ^ 2 := fun u v => by
        nlinarith [sq_nonneg (cutIndicator1D π {v0} u + cutIndicator1D π {v0} v)]
      have h1 : ∑ u : Fin n, ∑ v : Fin n,
          w u v * (cutIndicator1D π {v0} u - cutIndicator1D π {v0} v) ^ 2 ≤
          ∑ u : Fin n, ∑ v : Fin n,
            w u v * (2 * (cutIndicator1D π {v0} u) ^ 2 + 2 * (cutIndicator1D π {v0} v) ^ 2) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_left (hsq u v) (hw.nonneg u v)))
      have h2 : ∑ u : Fin n, ∑ v : Fin n,
          w u v * (2 * (cutIndicator1D π {v0} u) ^ 2 + 2 * (cutIndicator1D π {v0} v) ^ 2) =
          4 * ∑ u : Fin n, (∑ v : Fin n, w u v) * (cutIndicator1D π {v0} u) ^ 2 := by
        have hsp : ∀ u : Fin n,
            ∑ v : Fin n, w u v * (2 * (cutIndicator1D π {v0} u) ^ 2 +
              2 * (cutIndicator1D π {v0} v) ^ 2) =
            2 * ((∑ v : Fin n, w u v) * (cutIndicator1D π {v0} u) ^ 2) +
              2 * ∑ v : Fin n, w u v * (cutIndicator1D π {v0} v) ^ 2 := by
          intro u
          have : ∀ v : Fin n, w u v * (2 * (cutIndicator1D π {v0} u) ^ 2 +
              2 * (cutIndicator1D π {v0} v) ^ 2) =
              w u v * (2 * (cutIndicator1D π {v0} u) ^ 2) +
              2 * (w u v * (cutIndicator1D π {v0} v) ^ 2) := fun v => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsw : ∑ u : Fin n, ∑ v : Fin n, w u v * (cutIndicator1D π {v0} v) ^ 2 =
            ∑ v : Fin n, (∑ u : Fin n, w v u) * (cutIndicator1D π {v0} v) ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun u _ => by rw [hw.symm u v])
        rw [hsw]; ring
      have h3 : ∑ u : Fin n, (∑ v : Fin n, w u v) * (cutIndicator1D π {v0} u) ^ 2 ≤ 1 := by
        rw [← cutIndicator1D_normSq π {v0} hp hq]
        apply Finset.sum_le_sum
        intro u _
        have hsy : ∑ v : Fin n, w u v = ∑ v : Fin n, w v u :=
          Finset.sum_congr rfl (fun v _ => hw.symm u v)
        rw [hsy]
        exact mul_le_mul_of_nonneg_right (hw.deg_le u) (sq_nonneg _)
      unfold dirichletEnergy1D; linarith
    exact hle.trans hE2
  have h0 : (0 : ℝ) ≤ lambda2OfWeight π (fun _ _ => 0) := by
    unfold lambda2OfWeight
    by_cases hne0 : { r : ℝ | ∃ g : Fin n → ℝ,
        (∑ v : Fin n, π v * g v = 0) ∧ (∑ v : Fin n, π v * (g v) ^ 2 = 1) ∧
        r = dirichletEnergy1D (fun _ _ => 0) g }.Nonempty
    · refine le_csInf hne0 ?_
      rintro r ⟨g, _, _, rfl⟩
      simp [dirichletEnergy1D]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne0, Real.sInf_empty]
  exact h0.trans (le_csSup hbdd ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ π, rfl⟩)

open scoped Matrix in
/-- **SDP Minimax Theorem**: for every simple graph `Γ` on `Fin n` (`n ≥ 2`) and positive
probability measure `π`, the vector/SDP reweighted second eigenvalue equals the primal
Rayleigh-quotient supremum: `λ₂*(Γ, π) = sup_{w admissible} λ₂(Π⁻¹/² L_w Π⁻¹/²)`. -/
theorem lambda2Star_le_lambda2Rayleigh {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (hn : 2 ≤ n) :
    lambda2Star Γ π ≤ lambda2Rayleigh Γ π := by
  -- It suffices to show `lambda2Star Γ π ≤ s` for every `s > lambda2Rayleigh Γ π`.
  apply le_of_forall_pos_le_add
  intro ε hε
  set s : ℝ := lambda2Rayleigh Γ π + ε
  have hs_gt : lambda2Rayleigh Γ π < s := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (lambda2Rayleigh_nonneg Γ π hn) hs_gt
  -- Ambient real vector space `Fin n → Fin n → ℝ` (identified with `Matrix (Fin n) (Fin n) ℝ`).
  let normLapFun : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun w u v => normLaplacian π w u v
  let C₁ : Set (Fin n → Fin n → ℝ) := normLapFun '' AdmissibleWeights Γ π
  let C₂ : Set (Fin n → Fin n → ℝ) :=
    { M | (∀ u v : Fin n, M v u = M u v) ∧
        ∀ v : Fin n → ℝ, (∑ u : Fin n, Real.sqrt (π u) * v u = 0) →
          s * (∑ u : Fin n, (v u) ^ 2) ≤ ∑ u : Fin n, ∑ x : Fin n, v u * M u x * v x }
  -- `AdmissibleWeights Γ π` is compact and convex.
  have hW_conv : Convex ℝ (AdmissibleWeights Γ π) := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun u v => add_nonneg (mul_nonneg ha (hw₁.nonneg u v)) (mul_nonneg hb (hw₂.nonneg u v)),
      fun u v => by simp [hw₁.symm u v, hw₂.symm u v],
      fun u v huv => by simp [hw₁.support u v huv, hw₂.support u v huv],
      fun v => ?_⟩
    have hsplit : ∑ u : Fin n, (a • w₁ + b • w₂) u v =
        a * ∑ u : Fin n, w₁ u v + b * ∑ u : Fin n, w₂ u v := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left (hw₁.deg_le v) ha
    have h2 := mul_le_mul_of_nonneg_left (hw₂.deg_le v) hb
    have h3 : a * π v + b * π v = π v := by rw [← add_mul, hab, one_mul]
    linarith
  have hW_compact : IsCompact (AdmissibleWeights Γ π) := by
    let Box : Set (Fin n → Fin n → ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    have hBox_comp : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hW_sub : AdmissibleWeights Γ π ⊆ Box := by
      intro w hw u _ v _
      refine ⟨hw.nonneg u v, ?_⟩
      have hsingle : w u v ≤ ∑ x : Fin n, w x v :=
        Finset.single_le_sum (fun x _ => hw.nonneg x v) (Finset.mem_univ u)
      exact hsingle.trans ((hw.deg_le v).trans (π.le_one v))
    have hW_closed : IsClosed (AdmissibleWeights Γ π) := by
      have hcoord : ∀ u v : Fin n, Continuous (fun w : Fin n → Fin n → ℝ => w u v) := fun u v =>
        (continuous_apply v).comp (continuous_apply u)
      have hcl1 : IsClosed (⋂ u : Fin n, ⋂ v : Fin n, { w : Fin n → Fin n → ℝ | 0 ≤ w u v }) :=
        isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le continuous_const (hcoord u v)
      have hcl2 : IsClosed (⋂ u : Fin n, ⋂ v : Fin n, { w : Fin n → Fin n → ℝ | w u v = w v u }) :=
        isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (hcoord u v) (hcoord v u)
      have hcl3 : IsClosed (⋂ u : Fin n, ⋂ v : Fin n, ⋂ _ : ¬ Γ.Adj u v,
          { w : Fin n → Fin n → ℝ | w u v = 0 }) :=
        isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (hcoord u v) continuous_const
      have hcl4 : IsClosed (⋂ v : Fin n, { w : Fin n → Fin n → ℝ | ∑ u : Fin n, w u v ≤ π v }) :=
        isClosed_iInter fun v =>
          isClosed_le (continuous_finset_sum Finset.univ fun u _ => hcoord u v) continuous_const
      have heq : AdmissibleWeights Γ π =
          ((⋂ u : Fin n, ⋂ v : Fin n, { w : Fin n → Fin n → ℝ | 0 ≤ w u v }) ∩
           (⋂ u : Fin n, ⋂ v : Fin n, { w : Fin n → Fin n → ℝ | w u v = w v u })) ∩
          ((⋂ u : Fin n, ⋂ v : Fin n, ⋂ _ : ¬ Γ.Adj u v, { w : Fin n → Fin n → ℝ | w u v = 0 }) ∩
           (⋂ v : Fin n, { w : Fin n → Fin n → ℝ | ∑ u : Fin n, w u v ≤ π v })) := by
        ext w
        simp only [AdmissibleWeights, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun hw => ⟨⟨hw.nonneg, hw.symm⟩, ⟨hw.support, hw.deg_le⟩⟩,
          fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
      rw [heq]
      exact (hcl1.inter hcl2).inter (hcl3.inter hcl4)
    exact hBox_comp.of_isClosed_subset hW_closed hW_sub
  have hNL_lin : ∀ (w₁ w₂ : Fin n → Fin n → ℝ) (a b : ℝ),
      normLapFun (a • w₁ + b • w₂) =
        a • normLapFun w₁ + b • normLapFun w₂ := by
    intro w₁ w₂ a b
    funext u v
    simp only [normLapFun, normLaplacian, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    split_ifs <;> ring
  have hNL_cont : Continuous normLapFun := by
    rw [continuous_pi_iff]
    intro u
    rw [continuous_pi_iff]
    intro v
    dsimp [normLapFun, normLaplacian]
    have h1 : Continuous (fun w : Fin n → Fin n → ℝ =>
        if u = v then (∑ x : Fin n, w u x) / π u else 0) := by
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        exact (continuous_finset_sum _ fun x _ =>
          (continuous_apply x).comp (continuous_apply u)).div_const _
      · simp only [huv, ↓reduceIte]
        exact continuous_const
    have h2 : Continuous (fun w : Fin n → Fin n → ℝ =>
        w u v / (Real.sqrt (π u) * Real.sqrt (π v))) :=
      ((continuous_apply v).comp (continuous_apply u)).div_const _
    exact h1.sub h2
  have hC₁_conv : Convex ℝ C₁ := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    exact ⟨a • w₁ + b • w₂, hW_conv hw₁ hw₂ ha hb hab, hNL_lin w₁ w₂ a b⟩
  have hC₁_comp : IsCompact C₁ := hW_compact.image hNL_cont
  have hC₂_conv : Convex ℝ C₂ := by
    rintro M₁ ⟨hM₁T, hM₁q⟩ M₂ ⟨hM₂T, hM₂q⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · intro u v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM₁T u v, hM₂T u v]
    · intro v hv
      have hsplit : ∑ u : Fin n, ∑ x : Fin n, v u * (a • M₁ + b • M₂) u x * v x =
          a * (∑ u : Fin n, ∑ x : Fin n, v u * M₁ u x * v x) +
          b * (∑ u : Fin n, ∑ x : Fin n, v u * M₂ u x * v x) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left (hM₁q v hv) ha
      have h2 := mul_le_mul_of_nonneg_left (hM₂q v hv) hb
      have h3 : a * (s * ∑ u : Fin n, (v u) ^ 2) + b * (s * ∑ u : Fin n, (v u) ^ 2) =
          s * ∑ u : Fin n, (v u) ^ 2 := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hC₂_closed : IsClosed C₂ := by
    have hcoord : ∀ u x : Fin n, Continuous (fun M : Fin n → Fin n → ℝ => M u x) := fun u x =>
      (continuous_apply x).comp (continuous_apply u)
    have hcl1 : IsClosed (⋂ u : Fin n, ⋂ v : Fin n,
        { M : Fin n → Fin n → ℝ | M v u = M u v }) :=
      isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (hcoord v u) (hcoord u v)
    have hcl2 : IsClosed (⋂ v : Fin n → ℝ, ⋂ _ : ∑ u : Fin n, Real.sqrt (π u) * v u = 0,
        { M : Fin n → Fin n → ℝ |
          s * ∑ u : Fin n, (v u) ^ 2 ≤ ∑ u : Fin n, ∑ x : Fin n, v u * M u x * v x }) :=
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_le continuous_const
          (continuous_finset_sum Finset.univ fun u _ =>
            continuous_finset_sum Finset.univ fun x _ =>
              (continuous_const.mul (hcoord u x)).mul continuous_const)
    have heq : C₂ =
        (⋂ u : Fin n, ⋂ v : Fin n, { M : Fin n → Fin n → ℝ | M v u = M u v }) ∩
        (⋂ v : Fin n → ℝ, ⋂ _ : ∑ u : Fin n, Real.sqrt (π u) * v u = 0,
          { M : Fin n → Fin n → ℝ |
            s * ∑ u : Fin n, (v u) ^ 2 ≤ ∑ u : Fin n, ∑ x : Fin n, v u * M u x * v x }) := by
      ext M
      simp only [C₂, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    exact hcl1.inter hcl2
  have hdisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    rintro M ⟨w, hw, rfl⟩ ⟨_, hMq⟩
    have hlam_ge : s ≤ lambda2OfWeight π w := by
      -- Build a witness `g₀` so the `sInf` set is nonempty.
      let v0 : Fin n := ⟨0, by omega⟩
      let v1 : Fin n := ⟨1, by omega⟩
      have hv01 : v0 ≠ v1 := fun h => by
        have := congrArg Fin.val h; simp [v0, v1] at this
      have hp : 0 < π.measure ({v0} : Finset (Fin n)) :=
        π.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
      have hq : 0 < π.measure (({v0} : Finset (Fin n))ᶜ) :=
        π.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
      unfold lambda2OfWeight
      refine le_csInf ⟨dirichletEnergy1D w (cutIndicator1D π {v0}), cutIndicator1D π {v0},
        cutIndicator1D_centred π {v0} hp hq, cutIndicator1D_normSq π {v0} hp hq, rfl⟩ ?_
      rintro r ⟨g, hcent, hunit, rfl⟩
      let v : Fin n → ℝ := fun u => Real.sqrt (π u) * g u
      have hv_orth : ∑ u : Fin n, Real.sqrt (π u) * v u = 0 := by
        have : ∑ u : Fin n, Real.sqrt (π u) * v u = ∑ u : Fin n, π u * g u := by
          apply Finset.sum_congr rfl; intro u _
          dsimp [v]; rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos u))]
        rw [this, hcent]
      have hv_norm : ∑ u : Fin n, (v u) ^ 2 = 1 := by
        have : ∑ u : Fin n, (v u) ^ 2 = ∑ u : Fin n, π u * (g u) ^ 2 := by
          apply Finset.sum_congr rfl; intro u _
          dsimp [v]; rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos u))]
        rw [this, hunit]
      have hq' := hMq v hv_orth
      rw [hv_norm, mul_one, normLaplacian_quadForm π hw.symm g] at hq'
      exact hq'
    have hbdd_R : BddAbove { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = lambda2OfWeight π w } := by
      refine ⟨2, ?_⟩
      rintro r ⟨w', hw', rfl⟩
      -- Same bound as in `lambda2Rayleigh_nonneg` via `two_lambda2Rayleigh_le_gammaInfty` or `lambda2Star_le_two`.
      have hle_star : lambda2OfWeight π w' ≤ lambda2Star Γ π := by
        let v0 : Fin n := ⟨0, by omega⟩
        let v1 : Fin n := ⟨1, by omega⟩
        have hv01 : v0 ≠ v1 := fun h => by
          have := congrArg Fin.val h; simp [v0, v1] at this
        have hp : 0 < π.measure ({v0} : Finset (Fin n)) :=
          π.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
        have hq : 0 < π.measure (({v0} : Finset (Fin n))ᶜ) :=
          π.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
        have hf0 : IsUnitEmbedding π (cutIndicator π {v0}) :=
          ⟨isCentred_embed1D π _ (cutIndicator1D_centred π {v0} hp hq),
            by rw [cutIndicator, normSq_embed1D]; exact cutIndicator1D_normSq π {v0} hp hq⟩
        have hbdd_w' : BddBelow { r : ℝ | ∃ g : Fin n → ℝ,
            (∑ v : Fin n, π v * g v = 0) ∧ (∑ v : Fin n, π v * (g v) ^ 2 = 1) ∧
            r = dirichletEnergy1D w' g } :=
          ⟨0, by rintro r ⟨g, _, _, rfl⟩; exact dirichletEnergy1D_nonneg hw'.nonneg g⟩
        unfold lambda2Star
        refine le_csInf ⟨supDirichletEnergy Γ π (cutIndicator π {v0}), cutIndicator π {v0}, hf0, rfl⟩ ?_
        rintro r ⟨f, hf, rfl⟩
        have hle_E : lambda2OfWeight π w' ≤ dirichletEnergy w' f := by
          rw [dirichletEnergy_eq_sum_coords]
          have hcoord : ∀ j : Fin n,
              (∑ v : Fin n, π v * (f v j) ^ 2) * lambda2OfWeight π w' ≤
                dirichletEnergy1D w' (fun v => f v j) := by
            intro j
            set sj : ℝ := ∑ v : Fin n, π v * (f v j) ^ 2
            have hsj_nn : 0 ≤ sj :=
              Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
            rcases eq_or_lt_of_le hsj_nn with hsj0 | hsj_pos
            · rw [← hsj0, zero_mul]; exact dirichletEnergy1D_nonneg hw'.nonneg _
            · let g : Fin n → ℝ := fun v => f v j / Real.sqrt sj
              have hg_c : ∑ v : Fin n, π v * g v = 0 := by
                have : ∑ v : Fin n, π v * g v = (∑ v : Fin n, π v * f v j) / Real.sqrt sj := by
                  rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun v _ => by dsimp [g]; ring)
                rw [this, hf.1 j, zero_div]
              have hg_u : ∑ v : Fin n, π v * (g v) ^ 2 = 1 := by
                have : ∑ v : Fin n, π v * (g v) ^ 2 = sj / sj := by
                  dsimp only [sj]
                  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _
                  dsimp [g]; rw [div_pow, Real.sq_sqrt (le_of_lt hsj_pos)]; ring
                rw [this, div_self (ne_of_gt hsj_pos)]
              have hsc : dirichletEnergy1D w' (fun v => f v j) = sj * dirichletEnergy1D w' g := by
                unfold dirichletEnergy1D; rw [← mul_assoc, mul_comm sj (1 / 2 : ℝ), mul_assoc]
                congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
                dsimp [g]; rw [← sub_div, div_pow, Real.sq_sqrt (le_of_lt hsj_pos)]
                field_simp [ne_of_gt hsj_pos]
              rw [hsc]
              exact mul_le_mul_of_nonneg_left
                (csInf_le hbdd_w' ⟨g, hg_c, hg_u, rfl⟩) (le_of_lt hsj_pos)
          have hsum_sj : ∑ j : Fin n, ∑ v : Fin n, π v * (f v j) ^ 2 = 1 := by
            rw [Finset.sum_comm]
            have : ∑ v : Fin n, ∑ j : Fin n, π v * (f v j) ^ 2 = normSq π f := by
              unfold normSq vecNormSq
              exact Finset.sum_congr rfl (fun v _ => (Finset.mul_sum _ _ _).symm)
            rw [this, hf.2]
          calc
            lambda2OfWeight π w' = (∑ j : Fin n, ∑ v : Fin n, π v * (f v j) ^ 2) * lambda2OfWeight π w' := by
              rw [hsum_sj, one_mul]
            _ = ∑ j : Fin n, (∑ v : Fin n, π v * (f v j) ^ 2) * lambda2OfWeight π w' := Finset.sum_mul _ _ _
            _ ≤ ∑ j : Fin n, dirichletEnergy1D w' (fun v => f v j) := Finset.sum_le_sum (fun j _ => hcoord j)
        exact hle_E.trans (le_csSup (supDirichletEnergy_set_bddAbove Γ π f) ⟨w', hw', rfl⟩)
      exact hle_star.trans (lambda2Star_le_two Γ π)
    have hle_R : lambda2OfWeight π w ≤ lambda2Rayleigh Γ π :=
      le_csSup hbdd_R ⟨w, hw, rfl⟩
    linarith
  -- Apply Hahn–Banach separation between compact convex `C₁` and closed convex `C₂`.
  obtain ⟨φ, a, b, hφ₁, hab, hφ₂⟩ :=
    geometric_hahn_banach_compact_closed hC₁_conv hC₁_comp hC₂_conv hC₂_closed hdisj
  -- Represent `φ` on symmetric matrices by a symmetric matrix `Y`.
  let eMat (i j : Fin n) : Fin n → Fin n → ℝ := fun u v => if u = i ∧ v = j then 1 else 0
  let Yraw : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => φ (eMat i j)
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (Yraw i j + Yraw j i) / 2
  have hφ_eq : ∀ M : Fin n → Fin n → ℝ,
      φ M = ∑ i : Fin n, ∑ j : Fin n, Yraw i j * M i j := by
    intro M
    have hM_decomp : M = ∑ i : Fin n, ∑ j : Fin n, M i j • eMat i j := by
      funext u v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eMat]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hM_decomp]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp [Yraw, mul_comm]
  have hφ_symm : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M →
      φ (fun u v => M u v) = (Y * M).trace := by
    intro M hMT
    rw [hφ_eq (fun u v => M u v)]
    have htr : (Y * M).trace = ∑ i : Fin n, ∑ j : Fin n, Y i j * M j i := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [htr]
    have hMji : ∀ i j : Fin n, M j i = M i j := fun i j => congrFun (congrFun hMT i) j
    have hswap : ∑ i : Fin n, ∑ j : Fin n, Yraw j i * M i j =
        ∑ i : Fin n, ∑ j : Fin n, Yraw i j * M i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hMji j i]
    have havg : ∑ i : Fin n, ∑ j : Fin n, Y i j * M j i =
        ((∑ i : Fin n, ∑ j : Fin n, Yraw i j * M i j) +
         (∑ i : Fin n, ∑ j : Fin n, Yraw j i * M i j)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      simp only [Y, Matrix.of_apply, hMji i j]; ring
    linarith
  -- Orthogonal projection `P = I - (√π)(√π)ᵀ` onto `(√π)⊥`.
  let uπ : Fin n → ℝ := fun u => Real.sqrt (π u)
  have huπ_norm : ∑ u : Fin n, uπ u * uπ u = 1 := by
    have : ∑ u : Fin n, uπ u * uπ u = ∑ u : Fin n, π u :=
      Finset.sum_congr rfl (fun u _ => Real.mul_self_sqrt (le_of_lt (π.pos u)))
    rw [this, π.sum_eq_one]
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.of (fun i j => uπ i * uπ j)
  have hPT : Pᵀ = P := by
    ext i j
    simp [P, Matrix.one_apply, eq_comm, mul_comm]
  have hPP : P * P = P := by
    dsimp only [P]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    have hprod : ∑ k : Fin n, uπ i * uπ k * (uπ k * uπ j) = uπ i * uπ j := by
      have : ∀ k : Fin n, uπ i * uπ k * (uπ k * uπ j) = (uπ i * uπ j) * (uπ k * uπ k) := fun k => by ring
      simp_rw [this, ← Finset.mul_sum, huπ_norm, mul_one]
    rw [hprod]; ring
  have hPuπ : P *ᵥ uπ = 0 := by
    dsimp only [P]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have : ∑ j : Fin n, uπ i * uπ j * uπ j = uπ i := by
      have : ∀ j : Fin n, uπ i * uπ j * uπ j = uπ i * (uπ j * uπ j) := fun j => by ring
      simp_rw [this, ← Finset.mul_sum, huπ_norm, mul_one]
    rw [this, sub_self]
  let Y₀ : Matrix (Fin n) (Fin n) ℝ := P * Y * P
  have hY_herm : Y.IsHermitian := by
    ext i j; simp [Y, Matrix.conjTranspose_apply, add_comm]
  have hY₀_herm : Y₀.IsHermitian := by
    ext i j
    have hYT : Yᵀ = Y := by ext a b; simp [Y, add_comm]
    have hT : Y₀ᵀ = Y₀ := by
      dsimp [Y₀]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPT, hYT, Matrix.mul_assoc]
    exact congrFun (congrFun hT i) j
  have hY₀_uπ : Y₀ *ᵥ uπ = 0 := by
    dsimp [Y₀]
    rw [← Matrix.mulVec_mulVec, hPuπ, Matrix.mulVec_zero]
  -- `Y₀` is positive semidefinite!
  have hY₀_psd : Y₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hY₀_herm, fun v => ?_⟩
    let w : Fin n → ℝ := P *ᵥ v
    have hw_orth : ∑ u : Fin n, uπ u * w u = 0 := by
      have h1 : ∑ u : Fin n, uπ u * w u = dotProduct uπ (P *ᵥ v) := rfl
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT, hPuπ, zero_dotProduct]
    have hquad_eq : star v ⬝ᵥ (Y₀ *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, w i * Y i j * w j := by
      have h1 : star v ⬝ᵥ (Y₀ *ᵥ v) = dotProduct w (Y *ᵥ w) := by
        dsimp [Y₀, w]
        simp only [star_trivial]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hPT]
      rw [h1]
      change ∑ i : Fin n, w i * ∑ j : Fin n, Y i j * w j = _
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hquad_eq]
    by_contra hneg
    push Not at hneg
    set qv : ℝ := ∑ i : Fin n, ∑ j : Fin n, w i * Y i j * w j
    -- For every `t ≥ 0`, `M_t = s • 1 + t • (w wᵀ) ∈ C₂`.
    let Rw : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => w i * w j
    have hRwT : Rwᵀ = Rw := by ext i j; simp [Rw, mul_comm]
    have hMt_mem : ∀ t : ℝ, 0 ≤ t →
        (fun u v => (s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Rw) u v) ∈ C₂ := by
      intro t ht
      refine ⟨?_, fun z _ => ?_⟩
      · intro i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, eq_comm, Rw, Matrix.of_apply, mul_comm]
      · have hsplit : ∑ u : Fin n, ∑ x : Fin n,
            z u * (s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Rw) u x * z x =
            s * ∑ u : Fin n, (z u) ^ 2 + t * (∑ u : Fin n, z u * w u) ^ 2 := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have h1 : ∑ u : Fin n, ∑ x : Fin n, z u * (s * (1 : Matrix (Fin n) (Fin n) ℝ) u x) * z x =
              s * ∑ u : Fin n, (z u) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_eq_single u]
            · simp [sq]; ring
            · intro x _ hx; simp [Matrix.one_apply, Ne.symm hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : ∑ u : Fin n, ∑ x : Fin n, z u * (t * Rw u x) * z x =
              t * (∑ u : Fin n, z u * w u) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            simp [Rw]; ring
          have hadd : ∀ u x : Fin n,
              z u * (s * (1 : Matrix (Fin n) (Fin n) ℝ) u x + t * Rw u x) * z x =
              z u * (s * (1 : Matrix (Fin n) (Fin n) ℝ) u x) * z x + z u * (t * Rw u x) * z x :=
            fun _ _ => by ring
          simp_rw [hadd, Finset.sum_add_distrib, h1, h2]
        rw [hsplit]
        nlinarith [sq_nonneg (∑ u : Fin n, z u * w u)]
    -- Pick `t` large enough to violate `b < φ (M_t)`.
    set c0 : ℝ := φ (fun u v => (s • (1 : Matrix (Fin n) (Fin n) ℝ)) u v)
    let t : ℝ := max 0 ((b - c0 - 1) / qv)
    have ht_nn : 0 ≤ t := le_max_left _ _
    have hlt := hφ₂ _ (hMt_mem t ht_nn)
    have hφRw : φ (fun u v => Rw u v) = qv := by
      rw [hφ_symm Rw hRwT]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Rw, Matrix.of_apply, qv]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    have hval : φ (fun u v => (s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Rw) u v) = c0 + t * qv := by
      have heq_fn : (fun u v => (s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Rw) u v) =
          (fun u v => (s • (1 : Matrix (Fin n) (Fin n) ℝ)) u v) + t • (fun u v => Rw u v) := by
        funext u v; simp
      rw [heq_fn, map_add, map_smul, smul_eq_mul, hφRw]
    have ht_ge : (b - c0 - 1) / qv ≤ t := le_max_right _ _
    have hmul : t * qv ≤ b - c0 - 1 := by
      have h1 := mul_le_mul_of_nonpos_right ht_ge (le_of_lt hneg)
      rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at h1
    linarith
  -- `0 ∈ C₁` gives `0 < a`, and `s • P ∈ C₂` gives `b < s * Y₀.trace`.
  have h0_mem : (0 : Fin n → Fin n → ℝ) ∈ C₁ := by
    refine ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ π, ?_⟩
    funext u v; simp [normLapFun, normLaplacian]
  have ha_pos : 0 < a := by
    have := hφ₁ 0 h0_mem
    rwa [map_zero] at this
  have hsP_mem : (fun u v => (s • P) u v) ∈ C₂ := by
    refine ⟨?_, fun v hv => ?_⟩
    · intro i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hPji : P j i = P i j := congrFun (congrFun hPT i) j
      rw [hPji]
    · have hquad : ∑ u : Fin n, ∑ x : Fin n, v u * (s • P) u x * v x =
          s * ∑ u : Fin n, (v u) ^ 2 := by
        have hPv : P *ᵥ v = v := by
          dsimp only [P]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
          ext u
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          have : ∑ x : Fin n, uπ u * uπ x * v x = uπ u * ∑ x : Fin n, uπ x * v x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
          rw [this, hv, mul_zero, sub_zero]
        have h1 : ∑ u : Fin n, ∑ x : Fin n, v u * (s • P) u x * v x =
            s * dotProduct v (P *ᵥ v) := by
          simp only [Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro x _; ring
        rw [h1, hPv]
        simp only [dotProduct, sq]
      rw [hquad]
  have hφ_sP : φ (fun u v => (s • P) u v) = s * Y₀.trace := by
    have hsPT : (s • P)ᵀ = s • P := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      have hPji : P j i = P i j := congrFun (congrFun hPT i) j
      rw [hPji]
    rw [hφ_symm (s • P) hsPT, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc
      (Y * P).trace = (Y * (P * P)).trace := by rw [hPP]
      _ = ((Y * P) * P).trace := by rw [Matrix.mul_assoc]
      _ = (P * (Y * P)).trace := Matrix.trace_mul_comm _ _
      _ = Y₀.trace := by rw [← Matrix.mul_assoc]
  have htr_gt : b < s * Y₀.trace := by
    have := hφ₂ _ hsP_mem
    rwa [hφ_sP] at this
  have htr_pos : 0 < Y₀.trace := by
    by_contra hle; push Not at hle
    have : s * Y₀.trace ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) hle
    linarith
  -- Normalize `Y₁ := (Y₀.trace)⁻¹ • Y₀` and extract a unit centred embedding `f` via spectral theorem.
  let Y₁ : Matrix (Fin n) (Fin n) ℝ := (Y₀.trace)⁻¹ • Y₀
  have hY₁_psd : Y₁.PosSemidef := hY₀_psd.smul (inv_nonneg.mpr (le_of_lt htr_pos))
  have hY₁_tr : Y₁.trace = 1 := by
    simp [Y₁, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt htr_pos)]
  let U : Matrix (Fin n) (Fin n) ℝ := hY₁_psd.1.eigenvectorUnitary
  let lam : Fin n → ℝ := hY₁_psd.1.eigenvalues
  have hspec : Y₁ = U * Matrix.diagonal lam * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hY₁_psd.1.spectral_theorem
  have hlam_nn : ∀ j : Fin n, 0 ≤ lam j := fun j => hY₁_psd.eigenvalues_nonneg j
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hlam_sum : ∑ j : Fin n, lam j = 1 := by
    have htr : Y₁.trace = ∑ j : Fin n, lam j := by
      calc
        Y₁.trace = (U * Matrix.diagonal lam * star U).trace := by rw [hspec]
        _ = (U * (Matrix.diagonal lam * star U)).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal lam * star U * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal lam * (star U * U)).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal lam).trace := by rw [hUsU, Matrix.mul_one]
        _ = ∑ j : Fin n, lam j := by simp [Matrix.trace, Matrix.diag_apply]
    linarith
  -- Every eigenvector with `lam j > 0` is orthogonal to `uπ`.
  have hcol_orth : ∀ j : Fin n, Real.sqrt (lam j) * ∑ u : Fin n, uπ u * U u j = 0 := by
    have h0 : dotProduct uπ (Y₁ *ᵥ uπ) = 0 := by
      simp [Y₁, Matrix.smul_mulVec, hY₀_uπ]
    have hquad : dotProduct uπ (Y₁ *ᵥ uπ) = ∑ j : Fin n, lam j * (∑ u : Fin n, uπ u * U u j) ^ 2 := by
      rw [hspec]
      have h1 : ∀ u v : Fin n, (U * Matrix.diagonal lam * star U) u v =
          ∑ j : Fin n, lam j * U u j * U v j := by
        intro u v
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
          Matrix.transpose_apply]
        calc
          ∑ x : Fin n, (∑ j : Fin n, U u j * if j = x then lam j else 0) * U v x
              = ∑ x : Fin n, (U u x * lam x) * U v x := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.sum_eq_single x]
                · simp
                · intro j _ hj; simp [hj]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ j : Fin n, lam j * U u j * U v j :=
                Finset.sum_congr rfl (fun j _ => by ring)
      simp only [dotProduct, Matrix.mulVec, h1, Finset.mul_sum]
      calc
        ∑ u : Fin n, ∑ v : Fin n, uπ u * ((∑ j : Fin n, lam j * U u j * U v j) * uπ v)
            = ∑ u : Fin n, ∑ v : Fin n, ∑ j : Fin n, lam j * (uπ u * U u j) * (uπ v * U v j) := by
              apply Finset.sum_congr rfl; intro u _
              apply Finset.sum_congr rfl; intro v _
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ u : Fin n, ∑ j : Fin n, ∑ v : Fin n, lam j * (uπ u * U u j) * (uπ v * U v j) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ j : Fin n, ∑ u : Fin n, ∑ v : Fin n, lam j * (uπ u * U u j) * (uπ v * U v j) :=
              Finset.sum_comm
        _ = ∑ j : Fin n, lam j * (∑ u : Fin n, uπ u * U u j) ^ 2 := by
              apply Finset.sum_congr rfl; intro j _
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro u _
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [hquad] at h0
    have hterm0 : ∀ j ∈ Finset.univ, lam j * (∑ u : Fin n, uπ u * U u j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hlam_nn j) (sq_nonneg _))).mp h0
    intro j
    have hj := hterm0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with hlj | hsqj
    · rw [hlj, Real.sqrt_zero, zero_mul]
    · rw [sq_eq_zero_iff.mp hsqj, mul_zero]
  -- Define the centred unit embedding `f u j = √(lam j) * U u j / √(π u)`.
  let f : Fin n → Fin n → ℝ := fun u j => Real.sqrt (lam j) * U u j / uπ u
  have hf_unit : IsUnitEmbedding π f := by
    refine ⟨fun j => ?_, ?_⟩
    · have : ∑ u : Fin n, π u * f u j = Real.sqrt (lam j) * ∑ u : Fin n, uπ u * U u j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        dsimp [f, uπ]
        have hne : Real.sqrt (π u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (π.pos u))
        have hsq : Real.sqrt (π u) * Real.sqrt (π u) = π u := Real.mul_self_sqrt (le_of_lt (π.pos u))
        have hdiv : π u / Real.sqrt (π u) = Real.sqrt (π u) := by
          rw [div_eq_iff hne, hsq]
        calc
          π u * (Real.sqrt (lam j) * U u j / Real.sqrt (π u))
              = (π u / Real.sqrt (π u)) * (Real.sqrt (lam j) * U u j) := by ring
          _ = Real.sqrt (lam j) * (Real.sqrt (π u) * U u j) := by rw [hdiv]; ring
      rw [this, hcol_orth j]
    · unfold normSq vecNormSq
      have h1 : ∑ u : Fin n, π u * ∑ j : Fin n, (f u j) ^ 2 =
          ∑ j : Fin n, lam j * ∑ u : Fin n, U u j * U u j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro u _
        dsimp [f, uπ]
        rw [div_pow, mul_pow, Real.sq_sqrt (hlam_nn j), Real.sq_sqrt (le_of_lt (π.pos u))]
        field_simp [ne_of_gt (π.pos u)]
      rw [h1]
      have hcol_norm : ∀ j : Fin n, ∑ u : Fin n, U u j * U u j = 1 := by
        intro j
        have hjj := congrFun (congrFun hUsU j) j
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hjj
      simp_rw [hcol_norm, mul_one, hlam_sum]
  -- Bound `dirichletEnergy w f ≤ s` for every `w ∈ AdmissibleWeights Γ π`.
  have hsup_le : supDirichletEnergy Γ π f ≤ s := by
    apply csSup_le (supDirichletEnergy_set_nonempty Γ π f)
    rintro r ⟨w, hw, rfl⟩
    have hE_eq : dirichletEnergy w f = (Y₁ * normLaplacian π w).trace := by
      rw [dirichletEnergy_eq_sum_coords]
      have hcoord : ∀ j : Fin n,
          dirichletEnergy1D w (fun u => f u j) =
            lam j * ∑ u : Fin n, ∑ v : Fin n, U u j * normLaplacian π w u v * U v j := by
        intro j
        rw [← normLaplacian_quadForm π hw.symm (fun u => f u j)]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        dsimp [f]
        have hneu : uπ u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (π.pos u))
        have hnev : uπ v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (π.pos v))
        have hfu : uπ u * (Real.sqrt (lam j) * U u j / uπ u) = Real.sqrt (lam j) * U u j :=
          mul_div_cancel₀ _ hneu
        have hfv : uπ v * (Real.sqrt (lam j) * U v j / uπ v) = Real.sqrt (lam j) * U v j :=
          mul_div_cancel₀ _ hnev
        change (uπ u * (Real.sqrt (lam j) * U u j / uπ u)) * normLaplacian π w u v *
            (uπ v * (Real.sqrt (lam j) * U v j / uπ v)) = _
        rw [hfu, hfv]
        have hsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j := Real.mul_self_sqrt (hlam_nn j)
        calc
          Real.sqrt (lam j) * U u j * normLaplacian π w u v * (Real.sqrt (lam j) * U v j)
              = (Real.sqrt (lam j) * Real.sqrt (lam j)) * (U u j * normLaplacian π w u v * U v j) := by ring
          _ = lam j * (U u j * normLaplacian π w u v * U v j) := by rw [hsq]
      simp_rw [hcoord]
      have htr : (Y₁ * normLaplacian π w).trace =
          ∑ j : Fin n, lam j * ∑ u : Fin n, ∑ v : Fin n, U u j * normLaplacian π w u v * U v j := by
        calc
          (Y₁ * normLaplacian π w).trace
              = (U * Matrix.diagonal lam * star U * normLaplacian π w).trace := by rw [hspec]
          _ = (U * (Matrix.diagonal lam * star U * normLaplacian π w)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal lam * star U * normLaplacian π w * U).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal lam * (star U * normLaplacian π w * U)).trace := by
                simp only [Matrix.mul_assoc]
          _ = ∑ j : Fin n, lam j * (star U * normLaplacian π w * U) j j := by
                simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
          _ = ∑ j : Fin n, lam j * ∑ u : Fin n, ∑ v : Fin n, U u j * normLaplacian π w u v * U v j := by
                apply Finset.sum_congr rfl; intro j _
                congr 1
                simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.transpose_apply,
                  Finset.sum_mul]
                rw [Finset.sum_comm]
      exact htr.symm
    rw [hE_eq]
    have hPML : P * normLaplacian π w = normLaplacian π w := by
      dsimp only [P]
      rw [Matrix.sub_mul, Matrix.one_mul]
      ext u v
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
      have h0 : ∑ k : Fin n, uπ u * uπ k * normLaplacian π w k v = 0 := by
        have hsymL := normLaplacian_transpose π hw.symm
        have : ∑ k : Fin n, uπ u * uπ k * normLaplacian π w k v =
            uπ u * (normLaplacian π w *ᵥ uπ) v := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          have hk := congrFun (congrFun hsymL v) k
          simp only [Matrix.transpose_apply] at hk
          rw [hk]; ring
        rw [this, normLaplacian_mulVec_sqrt π hw.symm, Pi.zero_apply, mul_zero]
      rw [h0, sub_zero]
    have htr_Y₀ : (Y₀ * normLaplacian π w).trace = φ (normLapFun w) := by
      rw [hφ_symm (normLaplacian π w) (normLaplacian_transpose π hw.symm)]
      calc
        (Y₀ * normLaplacian π w).trace = (P * (Y * (P * normLaplacian π w))).trace := by
              simp only [Y₀, Matrix.mul_assoc]
        _ = (P * (Y * normLaplacian π w)).trace := by rw [hPML]
        _ = ((Y * normLaplacian π w) * P).trace := Matrix.trace_mul_comm _ _
        _ = (Y * (normLaplacian π w * P)).trace := by rw [Matrix.mul_assoc]
        _ = (Y * normLaplacian π w).trace := by
              have hLMP : normLaplacian π w * P = normLaplacian π w := by
                have hT := congrArg Matrix.transpose hPML
                rw [Matrix.transpose_mul, hPT, normLaplacian_transpose π hw.symm] at hT
                exact hT
              rw [hLMP]
    have hlt_a : φ (normLapFun w) < a := hφ₁ _ ⟨w, hw, rfl⟩
    have hY₁_val : (Y₁ * normLaplacian π w).trace = (Y₀.trace)⁻¹ * φ (normLapFun w) := by
      simp [Y₁, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_Y₀]
    rw [hY₁_val]
    have h1 : (Y₀.trace)⁻¹ * φ (normLapFun w) ≤ (Y₀.trace)⁻¹ * (s * Y₀.trace) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt htr_pos))
    have h2 : (Y₀.trace)⁻¹ * (s * Y₀.trace) = s := by
      field_simp [ne_of_gt htr_pos]
    linarith
  have hbdd_star : BddBelow { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsUnitEmbedding π f ∧ r = supDirichletEnergy Γ π f } := by
    refine ⟨0, ?_⟩
    rintro r ⟨f', _, rfl⟩
    exact le_csSup (supDirichletEnergy_set_bddAbove Γ π f')
      ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ π, by simp [dirichletEnergy]⟩
  exact (csInf_le hbdd_star ⟨f, hf_unit, rfl⟩).trans hsup_le

/-! ## 4. Grounded Capacity and Connected Capacity Chain -/

/-- Grounded Dirichlet energy `E_{wt}(f) + α ∑_v μ(v) f(v)²`. -/
private noncomputable def groundedEnergy {n : ℕ} (w : Fin n → Fin n → ℝ)
    (μ : Fin n → ℝ) (α : ℝ) (f : Fin n → ℝ) : ℝ :=
  dirichletEnergy1D w f + α * ∑ v : Fin n, μ v * (f v) ^ 2

/-- Associated symmetric bilinear form of `groundedEnergy`. -/
private noncomputable def groundedBilin {n : ℕ} (w : Fin n → Fin n → ℝ)
    (μ : Fin n → ℝ) (α : ℝ) (f h : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) * (h u - h v) +
    α * ∑ v : Fin n, μ v * f v * h v

private theorem groundedEnergy_nonneg {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) (f : Fin n → ℝ) :
    0 ≤ groundedEnergy w μ α f := by
  unfold groundedEnergy
  exact add_nonneg (dirichletEnergy1D_nonneg hw f)
    (mul_nonneg hα (Finset.sum_nonneg (fun v _ => mul_nonneg (hμ v) (sq_nonneg _))))

private theorem groundedEnergy_add_smul {n : ℕ} (w : Fin n → Fin n → ℝ)
    (μ : Fin n → ℝ) (α : ℝ) (f h : Fin n → ℝ) (t : ℝ) :
    groundedEnergy w μ α (fun v => f v + t * h v) =
      groundedEnergy w μ α f + 2 * t * groundedBilin w μ α f h +
        t ^ 2 * groundedEnergy w μ α h := by
  unfold groundedEnergy groundedBilin dirichletEnergy1D
  have h1 : ∑ u : Fin n, ∑ v : Fin n, w u v * ((f u + t * h u) - (f v + t * h v)) ^ 2 =
      (∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) ^ 2) +
        2 * t * (∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) * (h u - h v)) +
        t ^ 2 * (∑ u : Fin n, ∑ v : Fin n, w u v * (h u - h v) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  have h2 : ∑ v : Fin n, μ v * (f v + t * h v) ^ 2 =
      (∑ v : Fin n, μ v * (f v) ^ 2) +
        2 * t * (∑ v : Fin n, μ v * f v * h v) +
        t ^ 2 * (∑ v : Fin n, μ v * (h v) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [h1, h2]; ring

/-- Elementary submodularity of squared differences under `max` and `min`. -/
private theorem sq_sub_max_add_sq_sub_min_le (a b c d : ℝ) :
    (max a b - max c d) ^ 2 + (min a b - min c d) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · simp [max_eq_right hab, max_eq_right hcd, min_eq_left hab, min_eq_left hcd]; linarith
  · simp [max_eq_right hab, max_eq_left hdc, min_eq_left hab, min_eq_right hdc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc)]
  · simp [max_eq_left hba, max_eq_right hcd, min_eq_right hba, min_eq_left hcd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hcd)]
  · simp [max_eq_left hba, max_eq_left hdc, min_eq_right hba, min_eq_right hdc]

private theorem groundedEnergy_max_add_min_le {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (f g : Fin n → ℝ) :
    groundedEnergy w μ α (fun v => max (f v) (g v)) +
      groundedEnergy w μ α (fun v => min (f v) (g v)) ≤
      groundedEnergy w μ α f + groundedEnergy w μ α g := by
  unfold groundedEnergy dirichletEnergy1D
  have h1 : ∑ u : Fin n, ∑ v : Fin n,
      (w u v * (max (f u) (g u) - max (f v) (g v)) ^ 2 +
       w u v * (min (f u) (g u) - min (f v) (g v)) ^ 2) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        (w u v * (f u - f v) ^ 2 + w u v * (g u - g v) ^ 2) := by
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    have h := sq_sub_max_add_sq_sub_min_le (f u) (g u) (f v) (g v)
    have hmul := mul_le_mul_of_nonneg_left h (hw u v)
    linarith
  have h2 : ∑ v : Fin n, μ v * (max (f v) (g v)) ^ 2 +
      ∑ v : Fin n, μ v * (min (f v) (g v)) ^ 2 =
      ∑ v : Fin n, μ v * (f v) ^ 2 + ∑ v : Fin n, μ v * (g v) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    rcases le_total (f v) (g v) with hfg | hgf
    · simp [max_eq_right hfg, min_eq_left hfg]; ring
    · simp [max_eq_left hgf, min_eq_right hgf]
  simp_rw [Finset.sum_add_distrib] at h1
  have h2' : α * ∑ v : Fin n, μ v * (max (f v) (g v)) ^ 2 +
      α * ∑ v : Fin n, μ v * (min (f v) (g v)) ^ 2 =
      α * ∑ v : Fin n, μ v * (f v) ^ 2 + α * ∑ v : Fin n, μ v * (g v) ^ 2 := by
    linarith [congrArg (α * ·) h2]
  dsimp only
  linarith

/-- Clamping a function to `[a, b]` (`a ≤ 0 ≤ b`) decreases `groundedEnergy`. -/
private theorem groundedEnergy_clamp_le {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (f : Fin n → ℝ) :
    groundedEnergy w μ α (fun v => max a (min b (f v))) ≤ groundedEnergy w μ α f := by
  unfold groundedEnergy dirichletEnergy1D
  have hlip : ∀ x y : ℝ, (max a (min b x) - max a (min b y)) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y
    have h1 : |min b x - min b y| ≤ |x - y| := by
      rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
      · simp [min_eq_left hbx, min_eq_left hby]
      · simp only [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (sub_nonneg.mpr hyb),
          abs_of_nonneg (by linarith : 0 ≤ x - y)]; linarith
      · simp only [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (sub_nonpos.mpr hxb),
          abs_of_nonpos (by linarith : x - y ≤ 0)]; linarith
      · simp [min_eq_right hxb, min_eq_right hyb]
    have h2 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
      rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
      · simp [max_eq_right hax, max_eq_right hay]
      · simp only [max_eq_right hax, max_eq_left hya, abs_of_nonneg (sub_nonneg.mpr hax),
          abs_of_nonneg (by linarith : 0 ≤ min b x - min b y)]; linarith
      · simp only [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (sub_nonpos.mpr hay),
          abs_of_nonpos (by linarith : min b x - min b y ≤ 0)]; linarith
      · simp [max_eq_left hxa, max_eq_left hya]
    have h3 : |max a (min b x) - max a (min b y)| ≤ |x - y| := h2.trans h1
    nlinarith [sq_abs (max a (min b x) - max a (min b y)), sq_abs (x - y),
      abs_nonneg (max a (min b x) - max a (min b y)), abs_nonneg (x - y)]
  have hsq : ∀ x : ℝ, (max a (min b x)) ^ 2 ≤ x ^ 2 := by
    intro x
    have h0 : max a (min b (0 : ℝ)) = 0 := by rw [min_eq_right hb, max_eq_right ha]
    have := hlip x 0
    rwa [h0, sub_zero, sub_zero] at this
  have hE : ∑ u : Fin n, ∑ v : Fin n, w u v * (max a (min b (f u)) - max a (min b (f v))) ^ 2 ≤
      ∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) ^ 2 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hlip (f u) (f v)) (hw u v)
  have hG : ∑ v : Fin n, μ v * (max a (min b (f v))) ^ 2 ≤ ∑ v : Fin n, μ v * (f v) ^ 2 :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hsq (f v)) (hμ v)
  linarith [mul_le_mul_of_nonneg_left hG hα]

/-- Grounded capacity of a vertex set `U ⊆ Fin n`:
`cap(U) = inf { E_w(f) + α ∑_v μ(v) f(v)² | f|_U ≡ 1 }`. -/
private noncomputable def groundedCap {n : ℕ} (w : Fin n → Fin n → ℝ)
    (μ : Fin n → ℝ) (α : ℝ) (U : Finset (Fin n)) : ℝ :=
  sInf { r : ℝ | ∃ f : Fin n → ℝ, (∀ u ∈ U, f u = 1) ∧ r = groundedEnergy w μ α f }

private theorem groundedCap_bddBelow {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) (U : Finset (Fin n)) :
    BddBelow { r : ℝ | ∃ f : Fin n → ℝ, (∀ u ∈ U, f u = 1) ∧ r = groundedEnergy w μ α f } := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, rfl⟩
  exact groundedEnergy_nonneg hw hμ hα f

private theorem groundedCap_le {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) {U : Finset (Fin n)} {f : Fin n → ℝ} (hf : ∀ u ∈ U, f u = 1) :
    groundedCap w μ α U ≤ groundedEnergy w μ α f :=
  csInf_le (groundedCap_bddBelow hw hμ hα U) ⟨f, hf, rfl⟩

private theorem groundedCap_empty {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) :
    groundedCap w μ α ∅ = 0 := by
  apply le_antisymm
  · have h0 := groundedCap_le hw hμ hα (U := ∅) (f := fun _ => 0) (by simp)
    simpa [groundedEnergy, dirichletEnergy1D] using h0
  · refine le_csInf ⟨0, fun _ => 0, by simp, by simp [groundedEnergy, dirichletEnergy1D]⟩ ?_
    rintro r ⟨f, _, rfl⟩
    exact groundedEnergy_nonneg hw hμ hα f

private theorem groundedCap_mono {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) {U₁ U₂ : Finset (Fin n)} (hsub : U₁ ⊆ U₂) :
    groundedCap w μ α U₁ ≤ groundedCap w μ α U₂ := by
  refine le_csInf ⟨groundedEnergy w μ α (fun _ => 1), fun _ => 1, fun _ _ => rfl, rfl⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  exact groundedCap_le hw hμ hα (fun u hu => hf u (hsub hu))

/-- Attainment of `groundedCap`: there exists `f : Fin n → [0, 1]` with `f|_U ≡ 1`
attaining `groundedCap w μ α U`. -/
private theorem exists_groundedCap_minimizer {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v)
    (hα : 0 ≤ α) (U : Finset (Fin n)) :
    ∃ f : Fin n → ℝ,
      (∀ v : Fin n, 0 ≤ f v ∧ f v ≤ 1) ∧
      (∀ u ∈ U, f u = 1) ∧
      groundedEnergy w μ α f = groundedCap w μ α U ∧
      (∀ g : Fin n → ℝ, (∀ u ∈ U, g u = 1) → groundedEnergy w μ α f ≤ groundedEnergy w μ α g) := by
  let K : Set (Fin n → ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ∩ { f | ∀ u ∈ U, f u = 1 }
  have hK_comp : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcl : IsClosed { f : Fin n → ℝ | ∀ u ∈ U, f u = 1 } := by
      have heq : { f : Fin n → ℝ | ∀ u ∈ U, f u = 1 } =
          ⋂ u : Fin n, ⋂ _ : u ∈ U, { f : Fin n → ℝ | f u = 1 } := by
        ext f; simp
      rw [heq]
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply u) continuous_const
    exact hbox.inter_right hcl
  have hK_ne : K.Nonempty := ⟨fun _ => 1, ⟨fun _ _ => ⟨by norm_num, le_rfl⟩, fun _ _ => rfl⟩⟩
  have hQ_cont : Continuous (groundedEnergy w μ α) := by
    unfold groundedEnergy dirichletEnergy1D
    refine (continuous_const.mul (continuous_finset_sum Finset.univ fun u _ =>
      continuous_finset_sum Finset.univ fun v _ =>
        continuous_const.mul (((continuous_apply u).sub (continuous_apply v)).pow 2))).add
      (continuous_const.mul (continuous_finset_sum Finset.univ fun v _ =>
        continuous_const.mul ((continuous_apply v).pow 2)))
  obtain ⟨f, hfK, hfmin⟩ := hK_comp.exists_isMinOn hK_ne hQ_cont.continuousOn
  have hf_le_all : ∀ g : Fin n → ℝ, (∀ u ∈ U, g u = 1) →
      groundedEnergy w μ α f ≤ groundedEnergy w μ α g := by
    intro g hg
    let g' : Fin n → ℝ := fun v => max 0 (min 1 (g v))
    have hg'K : g' ∈ K := by
      refine ⟨fun v _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
      intro u hu
      dsimp [g']; rw [hg u hu]; norm_num
    exact (hfmin hg'K).trans (groundedEnergy_clamp_le hw hμ hα le_rfl (by norm_num) g)
  have hf_eq : groundedEnergy w μ α f = groundedCap w μ α U := by
    apply le_antisymm
    · refine le_csInf ⟨groundedEnergy w μ α f, f, hfK.2, rfl⟩ ?_
      rintro r ⟨g, hg, rfl⟩
      exact hf_le_all g hg
    · exact groundedCap_le hw hμ hα hfK.2
  exact ⟨f, fun v => hfK.1 v (Set.mem_univ v), hfK.2, hf_eq, hf_le_all⟩

/-- First-order optimality: any minimizer `f` of `groundedEnergy` on `{g | g|_U ≡ 1}` is
`groundedBilin`-orthogonal to every `h` vanishing on `U`. -/
private theorem groundedCap_minimizer_orth {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v) (hα : 0 ≤ α)
    {U : Finset (Fin n)} {f : Fin n → ℝ} (hfU : ∀ u ∈ U, f u = 1)
    (hfmin : ∀ g : Fin n → ℝ, (∀ u ∈ U, g u = 1) → groundedEnergy w μ α f ≤ groundedEnergy w μ α g)
    {h : Fin n → ℝ} (hhU : ∀ u ∈ U, h u = 0) :
    groundedBilin w μ α f h = 0 := by
  by_contra hne
  set B := groundedBilin w μ α f h
  set Q := groundedEnergy w μ α h
  have hQ_nn : 0 ≤ Q := groundedEnergy_nonneg hw hμ hα h
  let t : ℝ := -B / (Q + 1)
  have hft : ∀ u ∈ U, f u + t * h u = 1 := fun u hu => by rw [hfU u hu, hhU u hu]; ring
  have hle := hfmin (fun v => f v + t * h v) hft
  rw [groundedEnergy_add_smul] at hle
  have hQ1 : 0 < Q + 1 := by linarith
  have hcalc : 2 * t * B + t ^ 2 * Q = -B ^ 2 * (Q + 2) / (Q + 1) ^ 2 := by
    dsimp only [t]
    field_simp [ne_of_gt hQ1]
    ring
  have hneg : 2 * t * B + t ^ 2 * Q < 0 := by
    rw [hcalc]
    have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hne
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hQ1)
  linarith

/-- Uniqueness of the `groundedCap` minimizer when `α > 0` and `μ > 0`. -/
private theorem groundedCap_minimizer_unique {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 < μ v) (hα : 0 < α)
    {U : Finset (Fin n)} {f₁ f₂ : Fin n → ℝ}
    (hf₁U : ∀ u ∈ U, f₁ u = 1) (hf₂U : ∀ u ∈ U, f₂ u = 1)
    (hf₁min : ∀ g : Fin n → ℝ, (∀ u ∈ U, g u = 1) → groundedEnergy w μ α f₁ ≤ groundedEnergy w μ α g)
    (hf₂min : ∀ g : Fin n → ℝ, (∀ u ∈ U, g u = 1) → groundedEnergy w μ α f₂ ≤ groundedEnergy w μ α g) :
    f₁ = f₂ := by
  let h : Fin n → ℝ := fun v => f₂ v - f₁ v
  have hhU : ∀ u ∈ U, h u = 0 := fun u hu => by simp [h, hf₁U u hu, hf₂U u hu]
  have horth := groundedCap_minimizer_orth hw (fun v => le_of_lt (hμ v)) (le_of_lt hα)
    hf₁U hf₁min hhU
  have heq : groundedEnergy w μ α f₂ = groundedEnergy w μ α f₁ + groundedEnergy w μ α h := by
    have h1 := groundedEnergy_add_smul w μ α f₁ h 1
    have hf2 : (fun v => f₁ v + 1 * h v) = f₂ := by funext v; simp [h]
    rw [hf2, horth] at h1
    linarith
  have hQeq : groundedEnergy w μ α f₁ = groundedEnergy w μ α f₂ :=
    le_antisymm (hf₁min f₂ hf₂U) (hf₂min f₁ hf₁U)
  have hQh0 : groundedEnergy w μ α h = 0 := by linarith
  have hG0 : ∑ v : Fin n, μ v * (h v) ^ 2 = 0 := by
    have hE_nn : 0 ≤ dirichletEnergy1D w h := dirichletEnergy1D_nonneg hw h
    have hG_nn : 0 ≤ ∑ v : Fin n, μ v * (h v) ^ 2 :=
      Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (hμ v)) (sq_nonneg _))
    unfold groundedEnergy at hQh0
    nlinarith
  have hv0 : ∀ v ∈ Finset.univ, μ v * (h v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg (le_of_lt (hμ v)) (sq_nonneg _))).mp hG0
  funext v
  have hv := hv0 v (Finset.mem_univ v)
  have hh0 : h v = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left (ne_of_gt (hμ v)))
  dsimp [h] at hh0
  linarith

/-- Pythagorean identity for `groundedCap`: if `U ⊆ U'` and `f, g` minimize on `U, U'`,
then `cap(U') - cap(U) = groundedEnergy(g - f)`. -/
private theorem groundedCap_diff_eq {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 ≤ μ v) (hα : 0 ≤ α)
    {U U' : Finset (Fin n)} (hsub : U ⊆ U') {f g : Fin n → ℝ}
    (hfU : ∀ u ∈ U, f u = 1) (hgU' : ∀ u ∈ U', g u = 1)
    (hf_eq : groundedEnergy w μ α f = groundedCap w μ α U)
    (hg_eq : groundedEnergy w μ α g = groundedCap w μ α U')
    (hfmin : ∀ h : Fin n → ℝ, (∀ u ∈ U, h u = 1) → groundedEnergy w μ α f ≤ groundedEnergy w μ α h) :
    groundedCap w μ α U' - groundedCap w μ α U = groundedEnergy w μ α (fun v => g v - f v) := by
  have horth := groundedCap_minimizer_orth hw hμ hα hfU hfmin
    (h := fun v => g v - f v) (fun u hu => by rw [hgU' u (hsub hu), hfU u hu, sub_self])
  have h1 := groundedEnergy_add_smul w μ α f (fun v => g v - f v) 1
  have hfg : (fun v => f v + 1 * (g v - f v)) = g := by funext v; ring
  rw [hfg, horth, hf_eq, hg_eq] at h1
  linarith

/-- Monotonicity of equilibrium potentials: if `U ⊆ U'` and `f, g` minimize `groundedEnergy`
on `U, U'` (with `α > 0`, `μ > 0`), then `f v ≤ g v` for every vertex `v`. -/
private theorem groundedCap_minimizer_mono {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ} (hw : ∀ u v, 0 ≤ w u v) (hμ : ∀ v, 0 < μ v) (hα : 0 < α)
    {U U' : Finset (Fin n)} (hsub : U ⊆ U') {f g : Fin n → ℝ}
    (hfU : ∀ u ∈ U, f u = 1) (hgU' : ∀ u ∈ U', g u = 1)
    (hfmin : ∀ h : Fin n → ℝ, (∀ u ∈ U, h u = 1) → groundedEnergy w μ α f ≤ groundedEnergy w μ α h)
    (hgmin : ∀ h : Fin n → ℝ, (∀ u ∈ U', h u = 1) → groundedEnergy w μ α g ≤ groundedEnergy w μ α h)
    (hf_le1 : ∀ v, f v ≤ 1) :
    ∀ v : Fin n, f v ≤ g v := by
  let mx : Fin n → ℝ := fun v => max (f v) (g v)
  let mn : Fin n → ℝ := fun v => min (f v) (g v)
  have hmxU' : ∀ u ∈ U', mx u = 1 := fun u hu => by
    dsimp [mx]; rw [hgU' u hu]; exact max_eq_right (hf_le1 u)
  have hmnU : ∀ u ∈ U, mn u = 1 := fun u hu => by
    dsimp [mn]; rw [hfU u hu, hgU' u (hsub hu), min_self]
  have hsubmod := groundedEnergy_max_add_min_le (μ := μ) (α := α) hw f g
  have hle_mx := hgmin mx hmxU'
  have hle_mn := hfmin mn hmnU
  have hmx_eq : groundedEnergy w μ α mx = groundedEnergy w μ α g := by linarith
  have hmx_min : ∀ h : Fin n → ℝ, (∀ u ∈ U', h u = 1) →
      groundedEnergy w μ α mx ≤ groundedEnergy w μ α h := fun h hh => by
    rw [hmx_eq]; exact hgmin h hh
  have heq : mx = g := groundedCap_minimizer_unique hw hμ hα hmxU' hgU' hmx_min hgmin
  intro v
  have hv : max (f v) (g v) = g v := congrFun heq v
  exact le_max_left (f v) (g v) |>.trans_eq hv

/-- Adding a single vertex increases `groundedCap` by at most `3` (when `deg_w ≤ 1`,
`μ ≤ 1`, and `α ≤ 2`). -/
private theorem groundedCap_insert_le {n : ℕ} {w : Fin n → Fin n → ℝ}
    {μ : Fin n → ℝ} {α : ℝ}
    (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (hw_deg : ∀ v, ∑ u : Fin n, w u v ≤ 1)
    (hμ_nn : ∀ v, 0 ≤ μ v) (hμ_le : ∀ v, μ v ≤ 1)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 2)
    (U : Finset (Fin n)) (v₀ : Fin n) :
    groundedCap w μ α (insert v₀ U) ≤ groundedCap w μ α U + 3 := by
  classical
  obtain ⟨f, hf01, hfU, hf_eq, _⟩ := exists_groundedCap_minimizer hw_nn hμ_nn hα_nn U
  let f' : Fin n → ℝ := fun v => if v = v₀ then 1 else f v
  have hf'U : ∀ u ∈ insert v₀ U, f' u = 1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huU
    · simp [f']
    · dsimp [f']; split_ifs <;> [rfl; exact hfU u huU]
  have hcap_le := groundedCap_le hw_nn hμ_nn hα_nn hf'U
  -- Bound `dirichletEnergy1D w f' - dirichletEnergy1D w f ≤ ∑ u, w u v₀ ≤ 1`.
  have hE_diff : dirichletEnergy1D w f' - dirichletEnergy1D w f ≤ 1 := by
    have hpt : ∀ u v : Fin n,
        w u v * (f' u - f' v) ^ 2 - w u v * (f u - f v) ^ 2 ≤
          (if u = v₀ then w u v else 0) + (if v = v₀ then w u v else 0) := by
      intro u v
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · rw [hu, hv]
        simp only [f', ↓reduceIte, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub]
        have h1 : 0 ≤ w v₀ v₀ * (f v₀ - f v₀) ^ 2 := mul_nonneg (hw_nn v₀ v₀) (sq_nonneg _)
        linarith [hw_nn v₀ v₀]
      · subst hu
        simp only [f', ↓reduceIte, hv, add_zero]
        have hf0 := (hf01 v).1; have hf1 := (hf01 v).2
        have hsq1 : (1 - f v) ^ 2 ≤ 1 := by nlinarith
        have h1 : w u v * (1 - f v) ^ 2 ≤ w u v * 1 := mul_le_mul_of_nonneg_left hsq1 (hw_nn u v)
        have h2 : 0 ≤ w u v * (f u - f v) ^ 2 := mul_nonneg (hw_nn u v) (sq_nonneg _)
        linarith
      · subst hv
        simp only [f', ↓reduceIte, hu, zero_add]
        have hf0 := (hf01 u).1; have hf1 := (hf01 u).2
        have hsq1 : (f u - 1) ^ 2 ≤ 1 := by nlinarith
        have h1 : w u v * (f u - 1) ^ 2 ≤ w u v * 1 := mul_le_mul_of_nonneg_left hsq1 (hw_nn u v)
        have h2 : 0 ≤ w u v * (f u - f v) ^ 2 := mul_nonneg (hw_nn u v) (sq_nonneg _)
        linarith
      · simp [f', hu, hv]
    have hsum : ∑ u : Fin n, ∑ v : Fin n,
        (w u v * (f' u - f' v) ^ 2 - w u v * (f u - f v) ^ 2) ≤
        ∑ u : Fin n, ∑ v : Fin n,
          ((if u = v₀ then w u v else 0) + (if v = v₀ then w u v else 0)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
    have hrhs : ∑ u : Fin n, ∑ v : Fin n,
        ((if u = v₀ then w u v else 0) + (if v = v₀ then w u v else 0)) =
        (∑ v : Fin n, w v₀ v) + (∑ u : Fin n, w u v₀) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single v₀]
        · simp
        · intro u _ hu; simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm, Finset.sum_eq_single v₀]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsym_deg : ∑ v : Fin n, w v₀ v = ∑ u : Fin n, w u v₀ :=
      Finset.sum_congr rfl fun u _ => hw_sym v₀ u
    simp_rw [Finset.sum_sub_distrib] at hsum
    unfold dirichletEnergy1D
    linarith [hw_deg v₀]
  have hG_diff : α * ∑ v : Fin n, μ v * (f' v) ^ 2 - α * ∑ v : Fin n, μ v * (f v) ^ 2 ≤ 2 := by
    have hsum : ∑ v : Fin n, μ v * (f' v) ^ 2 - ∑ v : Fin n, μ v * (f v) ^ 2 =
        μ v₀ * (1 - (f v₀) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v₀]
      · simp [f']; ring
      · intro v _ hv; simp [f', hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : μ v₀ * (1 - (f v₀) ^ 2) ≤ 1 := by
      have hf0 := (hf01 v₀).1
      have hle1 : 1 - (f v₀) ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hle1 (hμ_nn v₀)).trans (by linarith [hμ_le v₀])
    have hmul := mul_le_mul_of_nonneg_left h1 hα_nn
    rw [← mul_sub, hsum]
    linarith
  unfold groundedEnergy at hcap_le hf_eq
  linarith

/-- Adding one neighbor across a cut preserves connectedness of an induced subgraph. -/
private theorem connected_insert_of_adj {n : ℕ} (Γ : SimpleGraph (Fin n))
    {B : Finset (Fin n)} (hB : (Γ.induce {v : Fin n | v ∈ B}).Connected)
    {u v : Fin n} (hu : u ∈ B) (huv : Γ.Adj u v) :
    (Γ.induce {x : Fin n | x ∈ insert v B}).Connected := by
  have hne : Nonempty ↑({x : Fin n | x ∈ insert v B} : Set (Fin n)) :=
    ⟨⟨v, Finset.mem_insert_self v B⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hne
  have hreach_u : ∀ x : ↑({x : Fin n | x ∈ insert v B} : Set (Fin n)),
      (Γ.induce {y : Fin n | y ∈ insert v B}).Reachable ⟨u, Finset.mem_insert_of_mem hu⟩ x := by
    intro x
    rcases Finset.mem_insert.mp x.2 with hx | hxB
    · have hsub : x = ⟨v, Finset.mem_insert_self v B⟩ := Subtype.ext hx
      rw [hsub]
      exact SimpleGraph.Adj.reachable huv
    · obtain ⟨p⟩ := hB.preconnected ⟨u, hu⟩ ⟨x.1, hxB⟩
      let emb : (Γ.induce {y : Fin n | y ∈ B}) →g (Γ.induce {y : Fin n | y ∈ insert v B}) :=
        { toFun := fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩
          map_rel' := fun hadj => hadj }
      exact ⟨p.map emb⟩
  exact (hreach_u a).symm.trans (hreach_u b)

/-- Carving a connected block `B ⊆ F` with `groundedCap` increment in `[1, 4]`. -/
private theorem exists_connected_prefix_cap_step {n : ℕ} (Γ : SimpleGraph (Fin n))
    {w : Fin n → Fin n → ℝ} {μ : Fin n → ℝ} {α : ℝ}
    (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (hw_deg : ∀ v, ∑ u : Fin n, w u v ≤ 1)
    (hμ_nn : ∀ v, 0 ≤ μ v) (hμ_le : ∀ v, μ v ≤ 1)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 2)
    (U F : Finset (Fin n)) (hF_ne : F.Nonempty)
    (hF_conn : (Γ.induce {v : Fin n | v ∈ F}).Connected)
    (hcap_ge : 1 ≤ groundedCap w μ α (U ∪ F) - groundedCap w μ α U) :
    ∃ B : Finset (Fin n), B ⊆ F ∧ B.Nonempty ∧
      (Γ.induce {v : Fin n | v ∈ B}).Connected ∧
      1 ≤ groundedCap w μ α (U ∪ B) - groundedCap w μ α U ∧
      groundedCap w μ α (U ∪ B) - groundedCap w μ α U ≤ 4 := by
  classical
  -- Grow `B ⊆ F` starting from `{v₀}` by one adjacent vertex at a time until increment ≥ 1.
  have hgrow : ∀ (k : ℕ) (B : Finset (Fin n)), B ⊆ F → B.Nonempty →
      (Γ.induce {v : Fin n | v ∈ B}).Connected →
      groundedCap w μ α (U ∪ B) - groundedCap w μ α U < 1 →
      (F \ B).card ≤ k →
      ∃ B' : Finset (Fin n), B' ⊆ F ∧ B'.Nonempty ∧
        (Γ.induce {v : Fin n | v ∈ B'}).Connected ∧
        1 ≤ groundedCap w μ α (U ∪ B') - groundedCap w μ α U ∧
        groundedCap w μ α (U ∪ B') - groundedCap w μ α U ≤ 4 := by
    intro k
    induction k with
    | zero =>
      intro B hBF _ _ hlt hcard0
      have hFB : F \ B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      have heq : B = F := Finset.Subset.antisymm hBF (Finset.sdiff_eq_empty_iff_subset.mp hFB)
      subst heq; linarith
    | succ k ih =>
      intro B hBF hBne hBconn hlt hcard
      by_cases hFB_ne : (F \ B).Nonempty
      · -- Since `F` is connected, find an edge between `B` and `F \ B`.
        obtain ⟨u₀, hu₀B⟩ := hBne
        obtain ⟨v₀, hv₀FB⟩ := hFB_ne
        have hv₀F : v₀ ∈ F := (Finset.mem_sdiff.mp hv₀FB).1
        obtain ⟨p⟩ := hF_conn.preconnected ⟨u₀, hBF hu₀B⟩ ⟨v₀, hv₀F⟩
        have hedge : ∀ {a b : {x : Fin n // x ∈ F}}
            (q : (Γ.induce {x : Fin n | x ∈ F}).Walk a b),
            a.1 ∈ B → b.1 ∉ B → ∃ u ∈ B, ∃ v ∈ F \ B, Γ.Adj u v := by
          intro a b q
          induction q with
          | nil => intro ha hnb; exact absurd ha hnb
          | @cons a b c hab q' ihq =>
            intro ha hnc
            by_cases hb : b.1 ∈ B
            · exact ihq hb hnc
            · exact ⟨a.1, ha, b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩, hab⟩
        obtain ⟨u, huB, v, hvFB, huv⟩ := hedge p hu₀B (Finset.mem_sdiff.mp hv₀FB).2
        have hvF : v ∈ F := (Finset.mem_sdiff.mp hvFB).1
        have hvB : v ∉ B := (Finset.mem_sdiff.mp hvFB).2
        let B1 : Finset (Fin n) := insert v B
        have hB1F : B1 ⊆ F := Finset.insert_subset_iff.mpr ⟨hvF, hBF⟩
        have hB1ne : B1.Nonempty := ⟨v, Finset.mem_insert_self v B⟩
        have hB1conn : (Γ.induce {x : Fin n | x ∈ B1}).Connected :=
          connected_insert_of_adj Γ hBconn huB huv
        have hstep : groundedCap w μ α (U ∪ B1) ≤ groundedCap w μ α (U ∪ B) + 3 := by
          have hunion : U ∪ B1 = insert v (U ∪ B) := by ext x; simp [B1]
          rw [hunion]
          exact groundedCap_insert_le hw_nn hw_sym hw_deg hμ_nn hμ_le hα_nn hα_le (U ∪ B) v
        by_cases hreach : 1 ≤ groundedCap w μ α (U ∪ B1) - groundedCap w μ α U
        · exact ⟨B1, hB1F, hB1ne, hB1conn, hreach, by linarith⟩
        · push Not at hreach
          have hcard1 : (F \ B1).card ≤ k := by
            have hss : F \ B1 ⊂ F \ B := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
              · intro x hx
                exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
                  fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem h)⟩
              · intro heq
                have : v ∈ F \ B1 := heq ▸ hvFB
                exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self v B)
            have hlt_c := Finset.card_lt_card hss
            omega
          exact ih B1 hB1F hB1ne hB1conn hreach hcard1
      · have hFB : F \ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFB_ne
        have heq : B = F := Finset.Subset.antisymm hBF (Finset.sdiff_eq_empty_iff_subset.mp hFB)
        subst heq; linarith
  obtain ⟨v₀, hv₀F⟩ := hF_ne
  let B0 : Finset (Fin n) := {v₀}
  have hB0F : B0 ⊆ F := Finset.singleton_subset_iff.mpr hv₀F
  have hB0ne : B0.Nonempty := Finset.singleton_nonempty v₀
  have hB0conn : (Γ.induce {x : Fin n | x ∈ B0}).Connected := by
    have hne0 : Nonempty ↑({x : Fin n | x ∈ B0} : Set (Fin n)) :=
      ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hne0
    have ha : a.1 = v₀ := Finset.mem_singleton.mp a.2
    have hb : b.1 = v₀ := Finset.mem_singleton.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab; exact SimpleGraph.Reachable.refl _
  by_cases h0 : 1 ≤ groundedCap w μ α (U ∪ B0) - groundedCap w μ α U
  · have hstep0 : groundedCap w μ α (U ∪ B0) ≤ groundedCap w μ α U + 3 := by
      have hunion : U ∪ B0 = insert v₀ U := by ext x; simp [B0, or_comm]
      rw [hunion]
      exact groundedCap_insert_le hw_nn hw_sym hw_deg hμ_nn hμ_le hα_nn hα_le U v₀
    exact ⟨B0, hB0F, hB0ne, hB0conn, h0, by linarith⟩
  · push Not at h0
    exact hgrow (F \ B0).card B0 hB0F hB0ne hB0conn h0 le_rfl

/-- Single greedy step of the connected capacity chain (for `λ₂`):
given `U ⊆ Fin n` with `groundedCap U < (α / b) / 256` and `32 ≤ α / b`, finds a
nonempty connected block `B ⊆ Fin n` disjoint from `U` such that `f_U < 1 / 4` on `B` and
`1 ≤ cap(U ∪ B) - cap(U) ≤ 4`. -/
private theorem connected_capacity_chain_step {n : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {b : ℝ} (hb_pos : 0 < b) (hb_le : ∀ v : Fin n, π v ≤ b)
    {w : Fin n → Fin n → ℝ} (hw : IsAdmissibleWeight Γ π w)
    {α : ℝ} (hα_pos : 0 < α) (hα_le2 : α ≤ 2)
    (hα_rayleigh : ∀ g : Fin n → ℝ, (∑ v : Fin n, π v * g v = 0) →
      α * ∑ v : Fin n, π v * (g v) ^ 2 ≤ dirichletEnergy1D w g)
    (hαb : 32 ≤ α / b)
    (U : Finset (Fin n))
    (hcap_lt : groundedCap (fun u v => w u v / b) (fun v => π v / b) α U < (α / b) / 256)
    {f : Fin n → ℝ} (hf01 : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hfU : ∀ u ∈ U, f u = 1)
    (hf_eq : groundedEnergy (fun u v => w u v / b) (fun v => π v / b) α f =
      groundedCap (fun u v => w u v / b) (fun v => π v / b) α U)
    (hfmin : ∀ g : Fin n → ℝ, (∀ u ∈ U, g u = 1) →
      groundedEnergy (fun u v => w u v / b) (fun v => π v / b) α f ≤
        groundedEnergy (fun u v => w u v / b) (fun v => π v / b) α g) :
    ∃ B : Finset (Fin n),
      Disjoint B U ∧ B.Nonempty ∧
      (Γ.induce {v : Fin n | v ∈ B}).Connected ∧
      (∀ v ∈ B, f v < 1 / 4) ∧
      1 ≤ groundedCap (fun u v => w u v / b) (fun v => π v / b) α (U ∪ B) -
          groundedCap (fun u v => w u v / b) (fun v => π v / b) α U ∧
      groundedCap (fun u v => w u v / b) (fun v => π v / b) α (U ∪ B) -
          groundedCap (fun u v => w u v / b) (fun v => π v / b) α U ≤ 4 := by
  classical
  let wt : Fin n → Fin n → ℝ := fun u v => w u v / b
  let μ : Fin n → ℝ := fun v => π v / b
  have hwt_nn : ∀ u v, 0 ≤ wt u v := fun u v => div_nonneg (hw.nonneg u v) (le_of_lt hb_pos)
  have hwt_sym : ∀ u v, wt u v = wt v u := fun u v => by simp [wt, hw.symm u v]
  have hwt_deg : ∀ v, ∑ u : Fin n, wt u v ≤ 1 := fun v => by
    dsimp [wt]; rw [← Finset.sum_div, div_le_one hb_pos]; exact (hw.deg_le v).trans (hb_le v)
  have hμ_pos : ∀ v, 0 < μ v := fun v => div_pos (π.pos v) hb_pos
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => le_of_lt (hμ_pos v)
  have hμ_le : ∀ v, μ v ≤ 1 := fun v => (div_le_one hb_pos).mpr (hb_le v)
  -- Step 1: define cutoff `ψ(v) = max (1 - 4 f(v)) 0` supported on `R = {v | f v < 1/4}`.
  let ψ : Fin n → ℝ := fun v => max (1 - 4 * f v) 0
  let R : Finset (Fin n) := Finset.univ.filter (fun v => f v < 1 / 4)
  have hψ_lip : ∀ u v : Fin n, (ψ u - ψ v) ^ 2 ≤ 16 * (f u - f v) ^ 2 := by
    intro u v
    have h1 : |ψ u - ψ v| ≤ 4 * |f u - f v| := by
      dsimp [ψ]
      rcases le_total (1 - 4 * f u) 0 with hu | hu <;> rcases le_total (1 - 4 * f v) 0 with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · simp only [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv]
        have hle : 1 - 4 * f v ≤ 4 * (f u - f v) := by linarith
        have hpos : 0 ≤ f u - f v := by linarith
        rw [abs_of_nonneg hpos]; linarith
      · simp only [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu]
        have hle : 1 - 4 * f u ≤ 4 * (f v - f u) := by linarith
        have hneg : f u - f v ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]; linarith
      · simp only [max_eq_left hu, max_eq_left hv]
        rw [show (1 - 4 * f u) - (1 - 4 * f v) = (-4) * (f u - f v) by ring, abs_mul]
        norm_num
    nlinarith [sq_abs (ψ u - ψ v), sq_abs (f u - f v), abs_nonneg (ψ u - ψ v), abs_nonneg (f u - f v)]
  have hEψ_lt : dirichletEnergy1D w ψ < α / 16 := by
    have hEwt_ψ : dirichletEnergy1D wt ψ ≤ 16 * dirichletEnergy1D wt f := by
      unfold dirichletEnergy1D
      have hsum : ∑ u : Fin n, ∑ v : Fin n, wt u v * (ψ u - ψ v) ^ 2 ≤
          ∑ u : Fin n, ∑ v : Fin n, wt u v * (16 * (f u - f v) ^ 2) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hψ_lip u v) (hwt_nn u v)
      have hpull : ∑ u : Fin n, ∑ v : Fin n, wt u v * (16 * (f u - f v) ^ 2) =
          16 * ∑ u : Fin n, ∑ v : Fin n, wt u v * (f u - f v) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
      linarith
    have hEf_le : dirichletEnergy1D wt f ≤ groundedCap wt μ α U := by
      rw [← hf_eq]; unfold groundedEnergy
      have hG : 0 ≤ α * ∑ v : Fin n, μ v * (f v) ^ 2 :=
        mul_nonneg (le_of_lt hα_pos) (Finset.sum_nonneg fun v _ => mul_nonneg (hμ_nn v) (sq_nonneg _))
      linarith
    have hEw_eq : dirichletEnergy1D w ψ = b * dirichletEnergy1D wt ψ := by
      unfold dirichletEnergy1D wt
      have : ∑ u : Fin n, ∑ v : Fin n, (w u v / b) * (ψ u - ψ v) ^ 2 =
          (∑ u : Fin n, ∑ v : Fin n, w u v * (ψ u - ψ v) ^ 2) / b := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _; ring
      rw [this]; field_simp [ne_of_gt hb_pos]
    rw [hEw_eq]
    have h1 : dirichletEnergy1D wt ψ < (α / b) / 16 := by linarith
    have hmul := mul_lt_mul_of_pos_left h1 hb_pos
    have h2 : b * ((α / b) / 16) = α / 16 := by field_simp [ne_of_gt hb_pos]
    linarith
  have hnormψ_gt : 1 / 2 < ∑ v : Fin n, π v * (ψ v) ^ 2 := by
    have hf2_lt : ∑ v : Fin n, π v * (f v) ^ 2 < 1 / 256 := by
      have hG_le : α * ∑ v : Fin n, μ v * (f v) ^ 2 ≤ groundedCap wt μ α U := by
        rw [← hf_eq]; unfold groundedEnergy
        linarith [dirichletEnergy1D_nonneg hwt_nn f]
      have hμf2_lt : ∑ v : Fin n, μ v * (f v) ^ 2 < 1 / (256 * b) := by
        have h1 : α * ∑ v : Fin n, μ v * (f v) ^ 2 < (α / b) / 256 := lt_of_le_of_lt hG_le hcap_lt
        have h2 : (α / b) / 256 = α * (1 / (256 * b)) := by ring
        rw [h2] at h1
        exact lt_of_mul_lt_mul_left h1 (le_of_lt hα_pos)
      have hπ_eq : ∑ v : Fin n, π v * (f v) ^ 2 = b * ∑ v : Fin n, μ v * (f v) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        dsimp [μ]; field_simp [ne_of_gt hb_pos]
      rw [hπ_eq]
      have hmul := mul_lt_mul_of_pos_left hμf2_lt hb_pos
      have h3 : b * (1 / (256 * b)) = 1 / 256 := by field_simp [ne_of_gt hb_pos]
      linarith
    have hf1_lt : ∑ v : Fin n, π v * f v < 1 / 16 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : Fin n => Real.sqrt (π v))
        (fun v : Fin n => Real.sqrt (π v) * f v)
      have hlhs : ∑ v : Fin n, Real.sqrt (π v) * (Real.sqrt (π v) * f v) = ∑ v : Fin n, π v * f v := by
        apply Finset.sum_congr rfl; intro v _
        rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
      have hr1 : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = 1 := by
        have : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = ∑ v : Fin n, π v :=
          Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (le_of_lt (π.pos v)))
        rw [this, π.sum_eq_one]
      have hr2 : ∑ v : Fin n, (Real.sqrt (π v) * f v) ^ 2 = ∑ v : Fin n, π v * (f v) ^ 2 := by
        apply Finset.sum_congr rfl; intro v _
        rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
      rw [hlhs, hr1, hr2, one_mul] at hcs
      have hnn : 0 ≤ ∑ v : Fin n, π v * f v :=
        Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (hf01 v).1)
      nlinarith
    have hpt : ∀ v : Fin n, 1 - 8 * f v ≤ (ψ v) ^ 2 := by
      intro v; dsimp [ψ]
      rcases le_total (1 - 4 * f v) 0 with h | h
      · rw [max_eq_right h]; nlinarith only [h]
      · rw [max_eq_left h]; nlinarith only [sq_nonneg (4 * f v)]
    have hsum_ge : ∑ v : Fin n, π v * (1 - 8 * f v) ≤ ∑ v : Fin n, π v * (ψ v) ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (le_of_lt (π.pos v))
    have hlin : ∑ v : Fin n, π v * (1 - 8 * f v) = 1 - 8 * ∑ v : Fin n, π v * f v := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, π.sum_eq_one]
      congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    linarith
  have hEψ_rel : dirichletEnergy1D w ψ < (α / 8) * ∑ v : Fin n, π v * (ψ v) ^ 2 := by
    nlinarith
  -- Step 2: decompose `ψ` over connected components of `Γ[R]`.
  let HR := Γ.induce {v : Fin n | v ∈ R}
  let comps : Finset HR.ConnectedComponent := Finset.univ.image HR.connectedComponentMk
  let ψc : HR.ConnectedComponent → Fin n → ℝ :=
    fun c v => if v ∈ inducedCompVerts Γ R c then ψ v else 0
  have hdisj_c : ∀ c₁ c₂ : HR.ConnectedComponent, c₁ ≠ c₂ →
      Disjoint (inducedCompVerts Γ R c₁) (inducedCompVerts Γ R c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
  have hnoedge_c : ∀ c₁ c₂ : HR.ConnectedComponent, c₁ ≠ c₂ →
      ∀ u ∈ inducedCompVerts Γ R c₁, ∀ v ∈ inducedCompVerts Γ R c₂, ¬ Γ.Adj u v := by
    intro c₁ c₂ hne u hu v hv huv
    obtain ⟨huR, hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvR, hcv⟩ := (Finset.mem_filter.mp hv).2
    have hreach : HR.Reachable ⟨u, huR⟩ ⟨v, hvR⟩ := SimpleGraph.Adj.reachable huv
    exact hne (hcu.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hcv))
  have hbiUnion_R : comps.biUnion (inducedCompVerts Γ R) = R := by
    ext v; simp only [Finset.mem_biUnion, inducedCompVerts, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hvR, _⟩; exact hvR
    · intro hvR; exact ⟨HR.connectedComponentMk ⟨v, hvR⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), hvR, hvR, rfl⟩
  have hψ_zero_out : ∀ v : Fin n, v ∉ R → ψ v = 0 := by
    intro v hv
    have hge : 1 / 4 ≤ f v := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv; exact hv
    dsimp [ψ]; exact max_eq_right (by linarith)
  have hnorm_decomp : ∑ v : Fin n, π v * (ψ v) ^ 2 =
      ∑ c ∈ comps, ∑ v : Fin n, π v * (ψc c v) ^ 2 := by
    have hc_eq : ∀ c ∈ comps, ∑ v : Fin n, π v * (ψc c v) ^ 2 =
        ∑ v ∈ inducedCompVerts Γ R c, π v * (ψ v) ^ 2 := by
      intro c _
      rw [← Finset.sum_subset (Finset.subset_univ (inducedCompVerts Γ R c))]
      · apply Finset.sum_congr rfl; intro v hv; simp [ψc, hv]
      · intro v _ hv; simp [ψc, hv]
    rw [Finset.sum_congr rfl hc_eq,
      ← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_c c₁ c₂ hne), hbiUnion_R]
    symm
    apply Finset.sum_subset (Finset.subset_univ R)
    intro v _ hv; rw [hψ_zero_out v hv]; ring
  have hE_decomp : dirichletEnergy1D w ψ = ∑ c ∈ comps, dirichletEnergy1D w (ψc c) := by
    unfold dirichletEnergy1D
    rw [← Finset.mul_sum]
    congr 1
    have hpair : ∀ u v : Fin n,
        w u v * (ψ u - ψ v) ^ 2 = ∑ c ∈ comps, w u v * (ψc c u - ψc c v) ^ 2 := by
      intro u v
      by_cases huv : Γ.Adj u v
      · by_cases huR : u ∈ R
        · let cu := HR.connectedComponentMk ⟨u, huR⟩
          have hcu_mem : cu ∈ comps := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hucu : u ∈ inducedCompVerts Γ R cu := Finset.mem_filter.mpr ⟨huR, huR, rfl⟩
          rw [Finset.sum_eq_single cu]
          · by_cases hvR : v ∈ R
            · have hvcu : v ∈ inducedCompVerts Γ R cu := by
                refine Finset.mem_filter.mpr ⟨hvR, hvR, ?_⟩
                have huvH : HR.Adj ⟨u, huR⟩ ⟨v, hvR⟩ := huv
                exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huvH)).symm
              simp [ψc, hucu, hvcu]
            · have hvncu : v ∉ inducedCompVerts Γ R cu := fun h => hvR (Finset.mem_filter.mp h).1
              simp [ψc, hucu, hvncu, hψ_zero_out v hvR]
          · intro c _ hne
            have hunc : u ∉ inducedCompVerts Γ R c := Finset.disjoint_left.mp (hdisj_c cu c hne.symm) hucu
            have hvnc : v ∉ inducedCompVerts Γ R c := by
              intro hvc
              exact hnoedge_c cu c hne.symm u hucu v hvc huv
            simp [ψc, hunc, hvnc]
          · intro h; exact absurd hcu_mem h
        · by_cases hvR : v ∈ R
          · let cv := HR.connectedComponentMk ⟨v, hvR⟩
            have hcv_mem : cv ∈ comps := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hvcv : v ∈ inducedCompVerts Γ R cv := Finset.mem_filter.mpr ⟨hvR, hvR, rfl⟩
            rw [Finset.sum_eq_single cv]
            · have huncv : u ∉ inducedCompVerts Γ R cv := fun h => huR (Finset.mem_filter.mp h).1
              simp [ψc, huncv, hvcv, hψ_zero_out u huR]
            · intro c _ hne
              have hunc : u ∉ inducedCompVerts Γ R c := fun h => huR (Finset.mem_filter.mp h).1
              have hvnc : v ∉ inducedCompVerts Γ R c := Finset.disjoint_left.mp (hdisj_c cv c hne.symm) hvcv
              simp [ψc, hunc, hvnc]
            · intro h; exact absurd hcv_mem h
          · simp only [hψ_zero_out u huR, hψ_zero_out v hvR, sub_self, zero_pow (by norm_num : 2 ≠ 0),
              mul_zero]
            symm; apply Finset.sum_eq_zero; intro c _
            have hunc : u ∉ inducedCompVerts Γ R c := fun h => huR (Finset.mem_filter.mp h).1
            have hvnc : v ∉ inducedCompVerts Γ R c := fun h => hvR (Finset.mem_filter.mp h).1
            simp [ψc, hunc, hvnc]
      · rw [hw.support u v huv]; simp
    calc
      ∑ u : Fin n, ∑ v : Fin n, w u v * (ψ u - ψ v) ^ 2
          = ∑ u : Fin n, ∑ v : Fin n, ∑ c ∈ comps, w u v * (ψc c u - ψc c v) ^ 2 :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hpair u v))
      _ = ∑ u : Fin n, ∑ c ∈ comps, ∑ v : Fin n, w u v * (ψc c u - ψc c v) ^ 2 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ c ∈ comps, ∑ u : Fin n, ∑ v : Fin n, w u v * (ψc c u - ψc c v) ^ 2 := Finset.sum_comm
  -- Step 3: at most one component of `Γ[R]` is low-energy (`E(ψc) < (α/4) ‖ψc‖²_π`).
  let lowComps : Finset HR.ConnectedComponent :=
    comps.filter (fun c => dirichletEnergy1D w (ψc c) < (α / 4) * ∑ v : Fin n, π v * (ψc c v) ^ 2)
  have hlow_at_most_one : ∀ c₁ ∈ lowComps, ∀ c₂ ∈ lowComps, c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂
    by_contra hne
    have hlt₁ : dirichletEnergy1D w (ψc c₁) < (α / 4) * ∑ v : Fin n, π v * (ψc c₁ v) ^ 2 :=
      (Finset.mem_filter.mp hc₁).2
    have hlt₂ : dirichletEnergy1D w (ψc c₂) < (α / 4) * ∑ v : Fin n, π v * (ψc c₂ v) ^ 2 :=
      (Finset.mem_filter.mp hc₂).2
    set N₁ := ∑ v : Fin n, π v * (ψc c₁ v) ^ 2
    set N₂ := ∑ v : Fin n, π v * (ψc c₂ v) ^ 2
    have hN₁_pos : 0 < N₁ := by
      have h0 : 0 ≤ dirichletEnergy1D w (ψc c₁) := dirichletEnergy1D_nonneg hw.nonneg _
      nlinarith
    have hN₂_pos : 0 < N₂ := by
      have h0 : 0 ≤ dirichletEnergy1D w (ψc c₂) := dirichletEnergy1D_nonneg hw.nonneg _
      nlinarith
    set s₁ := ∑ v : Fin n, π v * ψc c₁ v
    set s₂ := ∑ v : Fin n, π v * ψc c₂ v
    have hψc_01 : ∀ c v, 0 ≤ ψc c v ∧ ψc c v ≤ 1 := by
      intro c v; dsimp [ψc, ψ]
      split_ifs
      · exact ⟨le_max_right _ _, max_le (by linarith [(hf01 v).1]) (by norm_num)⟩
      · exact ⟨le_rfl, by norm_num⟩
    have hs₁_pos : 0 < s₁ := by
      have hle : N₁ ≤ s₁ := Finset.sum_le_sum fun v _ => by
        have h0 := (hψc_01 c₁ v).1; have h1 := (hψc_01 c₁ v).2
        have : (ψc c₁ v) ^ 2 ≤ ψc c₁ v := by nlinarith
        exact mul_le_mul_of_nonneg_left this (le_of_lt (π.pos v))
      linarith
    have hs₂_pos : 0 < s₂ := by
      have hle : N₂ ≤ s₂ := Finset.sum_le_sum fun v _ => by
        have h0 := (hψc_01 c₂ v).1; have h1 := (hψc_01 c₂ v).2
        have : (ψc c₂ v) ^ 2 ≤ ψc c₂ v := by nlinarith
        exact mul_le_mul_of_nonneg_left this (le_of_lt (π.pos v))
      linarith
    -- Linear combination `g = s₂ ψc c₁ - s₁ ψc c₂` is `π`-centred and violates `hα_rayleigh`.
    let g : Fin n → ℝ := fun v => s₂ * ψc c₁ v - s₁ * ψc c₂ v
    have hg_cent : ∑ v : Fin n, π v * g v = 0 := by
      have h1 : ∑ v : Fin n, π v * g v = s₂ * s₁ - s₁ * s₂ := by
        simp only [g, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
      linarith
    have hprod0 : ∀ v : Fin n, ψc c₁ v * ψc c₂ v = 0 := by
      intro v; dsimp [ψc]
      by_cases hv₁ : v ∈ inducedCompVerts Γ R c₁
      · have hv₂ : v ∉ inducedCompVerts Γ R c₂ := Finset.disjoint_left.mp (hdisj_c c₁ c₂ hne) hv₁
        simp [hv₁, hv₂]
      · simp [hv₁]
    have hg_norm : ∑ v : Fin n, π v * (g v) ^ 2 = s₂ ^ 2 * N₁ + s₁ ^ 2 * N₂ := by
      have hpt : ∀ v : Fin n, π v * (g v) ^ 2 =
          s₂ ^ 2 * (π v * (ψc c₁ v) ^ 2) + s₁ ^ 2 * (π v * (ψc c₂ v) ^ 2) := by
        intro v; dsimp [g]
        have h0 := hprod0 v
        linear_combination -2 * π v * s₂ * s₁ * h0
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hg_E : dirichletEnergy1D w g =
        s₂ ^ 2 * dirichletEnergy1D w (ψc c₁) + s₁ ^ 2 * dirichletEnergy1D w (ψc c₂) := by
      unfold dirichletEnergy1D
      have hpt : ∀ u v : Fin n, w u v * (g u - g v) ^ 2 =
          s₂ ^ 2 * (w u v * (ψc c₁ u - ψc c₁ v) ^ 2) +
          s₁ ^ 2 * (w u v * (ψc c₂ u - ψc c₂ v) ^ 2) := by
        intro u v
        by_cases huv : Γ.Adj u v
        · have hcross : (ψc c₁ u - ψc c₁ v) * (ψc c₂ u - ψc c₂ v) = 0 := by
            have h0u := hprod0 u; have h0v := hprod0 v
            have h12 : ψc c₁ u * ψc c₂ v = 0 := by
              by_cases hu : u ∈ inducedCompVerts Γ R c₁
              · have hv : v ∉ inducedCompVerts Γ R c₂ := fun h => hnoedge_c c₁ c₂ hne u hu v h huv
                simp [ψc, hv]
              · simp [ψc, hu]
            have h21 : ψc c₁ v * ψc c₂ u = 0 := by
              by_cases hv : v ∈ inducedCompVerts Γ R c₁
              · have hu : u ∉ inducedCompVerts Γ R c₂ := fun h => hnoedge_c c₁ c₂ hne v hv u h huv.symm
                simp [ψc, hu]
              · simp [ψc, hv]
            linear_combination h0u - h12 - h21 + h0v
          dsimp [g]
          linear_combination -2 * w u v * s₂ * s₁ * hcross
        · rw [hw.support u v huv]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hray := hα_rayleigh g hg_cent
    rw [hg_norm, hg_E] at hray
    have h1 : s₂ ^ 2 * dirichletEnergy1D w (ψc c₁) < s₂ ^ 2 * ((α / 4) * N₁) :=
      mul_lt_mul_of_pos_left hlt₁ (sq_pos_of_pos hs₂_pos)
    have h2 : s₁ ^ 2 * dirichletEnergy1D w (ψc c₂) < s₁ ^ 2 * ((α / 4) * N₂) :=
      mul_lt_mul_of_pos_left hlt₂ (sq_pos_of_pos hs₁_pos)
    have htot_pos : 0 < s₂ ^ 2 * N₁ + s₁ ^ 2 * N₂ := by positivity
    nlinarith only [hray, h1, h2, htot_pos, hα_pos]
  -- Step 4: non-low-energy components carry < (1/2) ‖ψ‖²_π, so `lowComps` is a singleton `{c*}`.
  have hhigh_lt : ∑ c ∈ comps \ lowComps, ∑ v : Fin n, π v * (ψc c v) ^ 2 <
      (1 / 2 : ℝ) * ∑ v : Fin n, π v * (ψ v) ^ 2 := by
    have h1 : (α / 4) * ∑ c ∈ comps \ lowComps, ∑ v : Fin n, π v * (ψc c v) ^ 2 ≤
        ∑ c ∈ comps \ lowComps, dirichletEnergy1D w (ψc c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro c hc
      have hge : ¬ dirichletEnergy1D w (ψc c) < (α / 4) * ∑ v : Fin n, π v * (ψc c v) ^ 2 := by
        intro hlt
        exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1, hlt⟩)
      exact not_lt.mp hge
    have h2 : ∑ c ∈ comps \ lowComps, dirichletEnergy1D w (ψc c) ≤ dirichletEnergy1D w ψ := by
      rw [hE_decomp]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun c _ _ => dirichletEnergy1D_nonneg hw.nonneg _)
    nlinarith
  have hlow_gt : (1 / 2 : ℝ) * ∑ v : Fin n, π v * (ψ v) ^ 2 <
      ∑ c ∈ lowComps, ∑ v : Fin n, π v * (ψc c v) ^ 2 := by
    have hsplit : ∑ c ∈ comps, ∑ v : Fin n, π v * (ψc c v) ^ 2 =
        (∑ c ∈ lowComps, ∑ v : Fin n, π v * (ψc c v) ^ 2) +
        (∑ c ∈ comps \ lowComps, ∑ v : Fin n, π v * (ψc c v) ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    linarith
  have hlow_ne : lowComps.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hlow_gt
    linarith
  obtain ⟨cStar, hcStar⟩ := hlow_ne
  have hlow_eq : lowComps = {cStar} := by
    ext c; simp only [Finset.mem_singleton]
    exact ⟨fun hc => hlow_at_most_one c hc cStar hcStar, fun h => h ▸ hcStar⟩
  rw [hlow_eq, Finset.sum_singleton] at hlow_gt
  let F : Finset (Fin n) := inducedCompVerts Γ R cStar
  have hF_mass : 1 / 4 < π.measure F := by
    have hle : ∑ v : Fin n, π v * (ψc cStar v) ^ 2 ≤ π.measure F := by
      have heq : ∑ v : Fin n, π v * (ψc cStar v) ^ 2 = ∑ v ∈ F, π v * (ψ v) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ F)]
        · exact Finset.sum_congr rfl (fun v hv => by simp [ψc, F, hv])
        · intro v _ hv; simp [ψc, F, hv]
      rw [heq]; unfold ProbMeasure.measure
      apply Finset.sum_le_sum; intro v _
      have hψ0 : 0 ≤ ψ v := le_max_right _ _
      have hψ1 : ψ v ≤ 1 := max_le (by linarith [(hf01 v).1]) (by norm_num)
      have hsq : (ψ v) ^ 2 ≤ 1 := by nlinarith
      nlinarith [π.pos v]
    linarith
  have hF_ne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp] at hF_mass
    simp [ProbMeasure.measure] at hF_mass
    linarith
  have hF_lt : ∀ v ∈ F, f v < 1 / 4 := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hF_disj : Disjoint F U := by
    rw [Finset.disjoint_left]; intro v hvF hvU
    have h1 := hF_lt v hvF
    have h2 := hfU v hvU
    linarith
  have hF_conn : (Γ.induce {v : Fin n | v ∈ F}).Connected := by
    obtain ⟨v₀, hv₀F⟩ := hF_ne
    have hneF : Nonempty ↑({v : Fin n | v ∈ F} : Set (Fin n)) := ⟨⟨v₀, hv₀F⟩⟩
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hneF
    have haF : a.1 ∈ F := a.2
    have hbF : b.1 ∈ F := b.2
    obtain ⟨haR, hca⟩ := (Finset.mem_filter.mp haF).2
    obtain ⟨hbR, hcb⟩ := (Finset.mem_filter.mp hbF).2
    have hreach_HR : HR.Reachable ⟨a.1, haR⟩ ⟨b.1, hbR⟩ :=
      SimpleGraph.ConnectedComponent.exact (hca.trans hcb.symm)
    obtain ⟨p⟩ := hreach_HR
    have hstay : ∀ x : {v : Fin n // v ∈ R}, HR.Reachable ⟨a.1, haR⟩ x → x.1 ∈ F := fun x hrx =>
      Finset.mem_filter.mpr ⟨x.2, x.2, (SimpleGraph.ConnectedComponent.sound hrx).symm.trans hca⟩
    have hwalk : ∀ {x y : {v : Fin n // v ∈ R}} (q : HR.Walk x y)
        (hx : HR.Reachable ⟨a.1, haR⟩ x),
        (Γ.induce {v : Fin n | v ∈ F}).Reachable ⟨x.1, hstay x hx⟩ ⟨y.1, hstay y (hx.trans ⟨q⟩)⟩ := by
      intro x y q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q' ihq =>
        intro hx
        have hy : HR.Reachable ⟨a.1, haR⟩ y := hx.trans (SimpleGraph.Adj.reachable hxy)
        have hxyF : (Γ.induce {v : Fin n | v ∈ F}).Adj ⟨x.1, hstay x hx⟩ ⟨y.1, hstay y hy⟩ := hxy
        exact (SimpleGraph.Adj.reachable hxyF).trans (ihq hy)
    exact hwalk p (SimpleGraph.Reachable.refl _)
  -- Step 5: `cap(U ∪ F) - cap(U) ≥ (9/16) α μ(F) > 1` by Pythagorean identity.
  have hcap_UF : 1 ≤ groundedCap wt μ α (U ∪ F) - groundedCap wt μ α U := by
    obtain ⟨g, _, hgUF, hg_eq, _⟩ := exists_groundedCap_minimizer hwt_nn hμ_nn (le_of_lt hα_pos) (U ∪ F)
    have hdiff := groundedCap_diff_eq hwt_nn hμ_nn (le_of_lt hα_pos) Finset.subset_union_left
      hfU hgUF hf_eq hg_eq hfmin
    rw [hdiff]
    unfold groundedEnergy
    have hE_nn : 0 ≤ dirichletEnergy1D wt (fun v => g v - f v) := dirichletEnergy1D_nonneg hwt_nn _
    have hG_ge : (9 / 16 : ℝ) * (α * ∑ v ∈ F, μ v) ≤ α * ∑ v : Fin n, μ v * (g v - f v) ^ 2 := by
      have h1 : (9 / 16 : ℝ) * ∑ v ∈ F, μ v ≤ ∑ v ∈ F, μ v * (g v - f v) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v hv
        have hg1 : g v = 1 := hgUF v (Finset.mem_union_right U hv)
        have hfv : f v < 1 / 4 := hF_lt v hv
        have hsq : 9 / 16 ≤ (g v - f v) ^ 2 := by rw [hg1]; nlinarith only [hfv]
        nlinarith only [hsq, hμ_pos v]
      have h2 : ∑ v ∈ F, μ v * (g v - f v) ^ 2 ≤ ∑ v : Fin n, μ v * (g v - f v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          (fun v _ _ => mul_nonneg (hμ_nn v) (sq_nonneg _))
      nlinarith only [h1, h2, hα_pos]
    have hαμF : 8 < α * ∑ v ∈ F, μ v := by
      have heq : α * ∑ v ∈ F, μ v = (α / b) * π.measure F := by
        unfold ProbMeasure.measure μ
        rw [← Finset.sum_div]; ring
      rw [heq]; nlinarith only [hαb, hF_mass]
    linarith
  -- Step 6: carve connected prefix `B ⊆ F` with increment in `[1, 4]`.
  obtain ⟨B, hBF, hBne, hBconn, hinc1, hinc4⟩ :=
    exists_connected_prefix_cap_step Γ hwt_nn hwt_sym hwt_deg hμ_nn hμ_le (le_of_lt hα_pos) hα_le2
      U F hF_ne hF_conn hcap_UF
  exact ⟨B, hF_disj.mono_left hBF, hBne, hBconn, fun v hv => hF_lt v (hBF hv), hinc1, hinc4⟩

/-- **Connected Capacity Chain**: whenever `32 ≤ α / b`, greedily extracts `r` nonempty
pairwise disjoint connected subsets `B 0, ..., B (r-1)` of `Γ` such that, writing
`W k = ⋃_{j < k} B j`:
- `1 ≤ cap(W_{i+1}) - cap(W_i) ≤ 4` for every `i : Fin r`,
- the equilibrium potential `f_{W_i}` satisfies `f_{W_i}(v) < 1 / 4` on `B i`,
- `cap(W_r) ≥ (α / b) / 256` and `r ≤ cap(W_r) ≤ 4 r`. -/
private theorem exists_connected_capacity_chain {n : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {b : ℝ} (hb_pos : 0 < b) (hb_le : ∀ v : Fin n, π v ≤ b)
    {w : Fin n → Fin n → ℝ} (hw : IsAdmissibleWeight Γ π w)
    {α : ℝ} (hα_pos : 0 < α) (hα_le2 : α ≤ 2)
    (hα_rayleigh : ∀ g : Fin n → ℝ, (∑ v : Fin n, π v * g v = 0) →
      α * ∑ v : Fin n, π v * (g v) ^ 2 ≤ dirichletEnergy1D w g)
    (hαb : 32 ≤ α / b) :
    let wt : Fin n → Fin n → ℝ := fun u v => w u v / b
    let μ : Fin n → ℝ := fun v => π v / b
    ∃ (r : ℕ) (B : Fin r → Finset (Fin n)),
      (∀ i : Fin r, (B i).Nonempty) ∧
      (∀ i : Fin r, (Γ.induce {v : Fin n | v ∈ B i}).Connected) ∧
      (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i : Fin r,
        let Wi := (Finset.univ.filter (fun j : Fin r => j.val < i.val)).biUnion B
        let Wi1 := Wi ∪ B i
        1 ≤ groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ∧
        groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ≤ 4 ∧
        ∃ f : Fin n → ℝ,
          (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ (∀ u ∈ Wi, f u = 1) ∧
          groundedEnergy wt μ α f = groundedCap wt μ α Wi ∧
          (∀ g : Fin n → ℝ, (∀ u ∈ Wi, g u = 1) → groundedEnergy wt μ α f ≤ groundedEnergy wt μ α g) ∧
          (∀ v ∈ B i, f v < 1 / 4)) ∧
      (α / b) / 256 ≤ groundedCap wt μ α (Finset.univ.biUnion B) ∧
      (r : ℝ) ≤ groundedCap wt μ α (Finset.univ.biUnion B) ∧
      groundedCap wt μ α (Finset.univ.biUnion B) ≤ 4 * (r : ℝ) := by
  classical
  let wt : Fin n → Fin n → ℝ := fun u v => w u v / b
  let μ : Fin n → ℝ := fun v => π v / b
  have hwt_nn : ∀ u v, 0 ≤ wt u v := fun u v => div_nonneg (hw.nonneg u v) (le_of_lt hb_pos)
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => div_nonneg (le_of_lt (π.pos v)) (le_of_lt hb_pos)
  -- Helper: grow a list of disjoint connected blocks by induction on remaining vertices `n - |W|`.
  have hbuild : ∀ (rem : ℕ) (r : ℕ) (B : Fin r → Finset (Fin n)),
      (Finset.univ \ Finset.univ.biUnion B).card ≤ rem →
      (∀ i : Fin r, (B i).Nonempty) →
      (∀ i : Fin r, (Γ.induce {v : Fin n | v ∈ B i}).Connected) →
      (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i : Fin r,
        let Wi := (Finset.univ.filter (fun j : Fin r => j.val < i.val)).biUnion B
        let Wi1 := Wi ∪ B i
        1 ≤ groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ∧
        groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ≤ 4 ∧
        ∃ f : Fin n → ℝ,
          (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ (∀ u ∈ Wi, f u = 1) ∧
          groundedEnergy wt μ α f = groundedCap wt μ α Wi ∧
          (∀ g : Fin n → ℝ, (∀ u ∈ Wi, g u = 1) → groundedEnergy wt μ α f ≤ groundedEnergy wt μ α g) ∧
          (∀ v ∈ B i, f v < 1 / 4)) →
      ∃ (r' : ℕ) (B' : Fin r' → Finset (Fin n)),
        (∀ i : Fin r', (B' i).Nonempty) ∧
        (∀ i : Fin r', (Γ.induce {v : Fin n | v ∈ B' i}).Connected) ∧
        (∀ i j : Fin r', i ≠ j → Disjoint (B' i) (B' j)) ∧
        (∀ i : Fin r',
          let Wi := (Finset.univ.filter (fun j : Fin r' => j.val < i.val)).biUnion B'
          let Wi1 := Wi ∪ B' i
          1 ≤ groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ∧
          groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ≤ 4 ∧
          ∃ f : Fin n → ℝ,
            (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ (∀ u ∈ Wi, f u = 1) ∧
            groundedEnergy wt μ α f = groundedCap wt μ α Wi ∧
            (∀ g : Fin n → ℝ, (∀ u ∈ Wi, g u = 1) → groundedEnergy wt μ α f ≤ groundedEnergy wt μ α g) ∧
            (∀ v ∈ B' i, f v < 1 / 4)) ∧
        (α / b) / 256 ≤ groundedCap wt μ α (Finset.univ.biUnion B') := by
    intro rem
    induction rem with
    | zero =>
      intro r B hrem hne hconn hdisj hchain
      have hfull : Finset.univ.biUnion B = Finset.univ := by
        have h0 : Finset.univ \ Finset.univ.biUnion B = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
        exact Finset.Subset.antisymm (Finset.subset_univ _)
          (Finset.sdiff_eq_empty_iff_subset.mp h0)
      have hcap_all : groundedCap wt μ α Finset.univ = α / b := by
        apply le_antisymm
        · have h1 := groundedCap_le hwt_nn hμ_nn (le_of_lt hα_pos)
            (U := Finset.univ) (f := fun _ => 1) (fun _ _ => rfl)
          have hE1 : groundedEnergy wt μ α (fun _ => 1) = α / b := by
            unfold groundedEnergy dirichletEnergy1D μ
            simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero,
              zero_add, one_pow, mul_one, ← Finset.sum_div, π.sum_eq_one]
            ring
          linarith
        · refine le_csInf ⟨groundedEnergy wt μ α (fun _ => 1), fun _ => 1, fun _ _ => rfl, rfl⟩ ?_
          rintro val ⟨f, hf, rfl⟩
          have hf1 : f = fun _ => 1 := funext fun v => hf v (Finset.mem_univ v)
          rw [hf1]
          unfold groundedEnergy dirichletEnergy1D μ
          simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero,
            zero_add, one_pow, mul_one, ← Finset.sum_div, π.sum_eq_one]
          ring_nf; exact le_rfl
      refine ⟨r, B, hne, hconn, hdisj, hchain, ?_⟩
      rw [hfull, hcap_all]
      have : 0 < α / b := div_pos hα_pos hb_pos
      linarith
    | succ rem ih =>
      intro r B hrem hne hconn hdisj hchain
      let W := Finset.univ.biUnion B
      by_cases hdone : (α / b) / 256 ≤ groundedCap wt μ α W
      · exact ⟨r, B, hne, hconn, hdisj, hchain, hdone⟩
      · push Not at hdone
        obtain ⟨fW, hfW01, hfW1, hfWeq, hfWmin⟩ :=
          exists_groundedCap_minimizer hwt_nn hμ_nn (le_of_lt hα_pos) W
        obtain ⟨Bnew, hBdisj, hBne, hBconn, hBlt, hinc1, hinc4⟩ :=
          connected_capacity_chain_step Γ π hb_pos hb_le hw hα_pos hα_le2 hα_rayleigh hαb
            W hdone hfW01 hfW1 hfWeq hfWmin
        let B' : Fin (r + 1) → Finset (Fin n) := Fin.snoc B Bnew
        have hW' : Finset.univ.biUnion B' = W ∪ Bnew := by
          ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, W]
          constructor
          · rintro ⟨i, hi⟩
            refine Fin.lastCases ?_ ?_ i hi
            · intro h; simp [B'] at h; exact Or.inr h
            · intro j h; simp [B'] at h; exact Or.inl ⟨j, h⟩
          · rintro (⟨j, hj⟩ | hv)
            · exact ⟨j.castSucc, by simp [B', hj]⟩
            · exact ⟨Fin.last r, by simp [B', hv]⟩
        have hrem' : (Finset.univ \ Finset.univ.biUnion B').card ≤ rem := by
          rw [hW']
          obtain ⟨v₀, hv₀⟩ := hBne
          have hv₀W : v₀ ∉ W := Finset.disjoint_left.mp hBdisj hv₀
          have hss : Finset.univ \ (W ∪ Bnew) ⊂ Finset.univ \ W := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
            · intro heq
              have hv_in : v₀ ∈ Finset.univ \ (W ∪ Bnew) :=
                heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀W⟩
              exact (Finset.mem_sdiff.mp hv_in).2 (Finset.mem_union_right _ hv₀)
          have hlt_c := Finset.card_lt_card hss
          change (Finset.univ \ W).card ≤ rem + 1 at hrem
          omega
        refine ih (r + 1) B' hrem' ?_ ?_ ?_ ?_
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [B'] using hBne
          · intro j; simpa [B'] using hne j
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [show B' (Fin.last r) = Bnew by simp [B']]; exact hBconn
          · intro j; rw [show B' j.castSucc = B j by simp [B']]; exact hconn j
        · intro i j
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases ?_ ?_ j
            · intro hij; exact absurd rfl hij
            · intro j' _
              simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
              exact hBdisj.mono_right (Finset.subset_biUnion_of_mem B (Finset.mem_univ j'))
          · intro i'
            refine Fin.lastCases ?_ ?_ j
            · intro _
              simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
              exact (hBdisj.mono_right (Finset.subset_biUnion_of_mem B (Finset.mem_univ i'))).symm
            · intro j' hij
              have hne' : i' ≠ j' := fun h => hij (by rw [h])
              simp only [B', Fin.snoc_castSucc]
              exact hdisj i' j' hne'
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · have hpref_last :
                (Finset.univ.filter (fun j : Fin (r + 1) => j.val < (Fin.last r).val)).biUnion B' = W := by
              ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.val_last, W]
              constructor
              · rintro ⟨j, hjlt, hvj⟩
                refine ⟨⟨j.val, hjlt⟩, ?_⟩
                have hj : j = (⟨j.val, hjlt⟩ : Fin r).castSucc := by ext; rfl
                have hsn : B' j = B ⟨j.val, hjlt⟩ := by
                  have h1 := congrArg B' hj; dsimp only [B'] at h1; rwa [Fin.snoc_castSucc] at h1
                rwa [hsn] at hvj
              · rintro ⟨j, hvj⟩
                exact ⟨j.castSucc, j.isLt, by simpa [B'] using hvj⟩
            dsimp only
            rw [hpref_last]
            simp only [B', Fin.snoc_last]
            exact ⟨hinc1, hinc4, fW, hfW01, hfW1, hfWeq, hfWmin, hBlt⟩
          · intro j
            have hpref_j :
                (Finset.univ.filter (fun k : Fin (r + 1) => k.val < j.castSucc.val)).biUnion B' =
                  (Finset.univ.filter (fun k : Fin r => k.val < j.val)).biUnion B := by
              ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.val_castSucc]
              constructor
              · rintro ⟨k, hklt, hvk⟩
                have hk_lt_r : k.val < r := lt_trans hklt j.isLt
                refine ⟨⟨k.val, hk_lt_r⟩, hklt, ?_⟩
                have hk : k = (⟨k.val, hk_lt_r⟩ : Fin r).castSucc := by ext; rfl
                have hsn : B' k = B ⟨k.val, hk_lt_r⟩ := by
                  have h1 := congrArg B' hk; dsimp only [B'] at h1; rwa [Fin.snoc_castSucc] at h1
                rwa [hsn] at hvk
              · rintro ⟨k, hklt, hvk⟩
                exact ⟨k.castSucc, hklt, by simpa [B'] using hvk⟩
            dsimp only
            rw [hpref_j]
            simp only [B', Fin.snoc_castSucc]
            exact hchain j
  obtain ⟨r, B, hne, hconn, hdisj, hchain, hcap_ge⟩ :=
    hbuild n 0 Fin.elim0 (by simp) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  -- Telescope `r ≤ cap(W_r) ≤ 4 r`.
  let Wk : ℕ → Finset (Fin n) := fun k =>
    (Finset.univ.filter (fun j : Fin r => j.val < k)).biUnion B
  have htele : ∀ k ≤ r,
      (k : ℝ) ≤ groundedCap wt μ α (Wk k) ∧ groundedCap wt μ α (Wk k) ≤ 4 * (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hW0 : Wk 0 = ∅ := by ext v; simp [Wk]
      rw [hW0, groundedCap_empty hwt_nn hμ_nn (le_of_lt hα_pos)]
      norm_num
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      let ik : Fin r := ⟨k, hk⟩
      have hWk1 : Wk (k + 1) = Wk k ∪ B ik := by
        ext v; simp only [Wk, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · rintro ⟨j, hj, hv⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact Or.inl ⟨j, hlt, hv⟩
          · have : j = ik := Fin.ext heq
            exact Or.inr (this ▸ hv)
        · rintro (⟨j, hj, hv⟩ | hv)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hv⟩
          · exact ⟨ik, Nat.lt_succ_self k, hv⟩
      have hstep := hchain ik
      dsimp only at hstep
      have hWk_eq : (Finset.univ.filter (fun j : Fin r => j.val < ik.val)).biUnion B = Wk k := rfl
      rw [hWk_eq, ← hWk1] at hstep
      push_cast
      exact ⟨by linarith [hstep.1], by linarith [hstep.2.1]⟩
  have hWr : Wk r = Finset.univ.biUnion B := by
    ext v; simp [Wk, Fin.isLt]
  have hbounds := htele r le_rfl
  rw [hWr] at hbounds
  exact ⟨r, B, hne, hconn, hdisj, hchain, hcap_ge, hbounds.1, hbounds.2⟩

/-! ## 5. Contraction Quotients, Ungrounded Harmonic Extensions, and Schur Complement -/

/-- A simple graph `Γ'` on `Fin m` is a contraction quotient of `Γ` on `Fin n` if there is a
surjection `φ : Fin n → Fin m` whose fibers are connected in `Γ`, such that distinct
vertices `y₁ ≠ y₂` are adjacent in `Γ'` iff some edge of `Γ` joins their fibers. -/
def IsContractionQuotient {n m : ℕ} (Γ : SimpleGraph (Fin n))
    (Γ' : SimpleGraph (Fin m)) : Prop :=
  ∃ φ : Fin n → Fin m,
    Function.Surjective φ ∧
    (∀ y : Fin m, (Γ.induce {v : Fin n | φ v = y}).Connected) ∧
    (∀ y₁ y₂ : Fin m,
      Γ'.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : Fin n, φ u = y₁ ∧ φ v = y₂ ∧ Γ.Adj u v)

/-- Every minor (contraction quotient of an induced subgraph) of `Γ` satisfies the
cost-weighted balanced separator theorem with parameter `C_sep`. -/
def HasMinorClosedCostWeightedSeparator {n : ℕ} (Γ : SimpleGraph (Fin n)) (C_sep : ℝ) : Prop :=
  ∀ (k m : ℕ) (ι : Fin k ↪ Fin n) (Γ' : SimpleGraph (Fin m)),
    IsContractionQuotient (Γ.comap ι) Γ' → HasCostWeightedSeparator Γ' C_sep

theorem HasMinorClosedCostWeightedSeparator.comap {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    {C_sep : ℝ} (h : HasMinorClosedCostWeightedSeparator Γ C_sep) (ι₀ : Fin k ↪ Fin n) :
    HasMinorClosedCostWeightedSeparator (Γ.comap ι₀) C_sep := by
  intro k' m' ι' Γ' hq
  have hcomp : (Γ.comap ι₀).comap ι' = Γ.comap (ι'.trans ι₀) := rfl
  rw [hcomp] at hq
  exact h k' m' (ι'.trans ι₀) Γ' hq

/-! ### 5a. Ungrounded Harmonic Extensions and Schur Complement -/

/-- Bilinear Dirichlet form `(1 / 2) ∑_{u, v} w u v (f u - f v) (h u - h v)`. -/
private noncomputable def dirichletBilin {m : ℕ} (w : Fin m → Fin m → ℝ) (f h : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, w u v * (f u - f v) * (h u - h v)

private theorem dirichletEnergy1D_add_smul {m : ℕ} (w : Fin m → Fin m → ℝ)
    (f h : Fin m → ℝ) (t : ℝ) :
    dirichletEnergy1D w (fun v => f v + t * h v) =
      dirichletEnergy1D w f + 2 * t * dirichletBilin w f h + t ^ 2 * dirichletEnergy1D w h := by
  have h0 := groundedEnergy_add_smul w (fun _ => 0) 0 f h t
  simpa [groundedEnergy, groundedBilin, dirichletBilin] using h0

private theorem dirichletEnergy1D_max_add_min_le {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (f g : Fin m → ℝ) :
    dirichletEnergy1D w (fun v => max (f v) (g v)) +
      dirichletEnergy1D w (fun v => min (f v) (g v)) ≤
      dirichletEnergy1D w f + dirichletEnergy1D w g := by
  have h0 := groundedEnergy_max_add_min_le (μ := fun _ => 0) (α := 0) hw f g
  simpa [groundedEnergy] using h0

private theorem dirichletEnergy1D_clamp_le {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {a b : ℝ} (hab : a ≤ b) (f : Fin m → ℝ) :
    dirichletEnergy1D w (fun v => max a (min b (f v))) ≤ dirichletEnergy1D w f := by
  unfold dirichletEnergy1D
  have hlip : ∀ x y : ℝ, (max a (min b x) - max a (min b y)) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y
    have h1 : |min b x - min b y| ≤ |x - y| := by
      rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
      · simp [min_eq_left hbx, min_eq_left hby]
      · simp only [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (sub_nonneg.mpr hyb),
          abs_of_nonneg (by linarith : 0 ≤ x - y)]; linarith
      · simp only [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (sub_nonpos.mpr hxb),
          abs_of_nonpos (by linarith : x - y ≤ 0)]; linarith
      · simp [min_eq_right hxb, min_eq_right hyb]
    have h2 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
      rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
      · simp [max_eq_right hax, max_eq_right hay]
      · simp only [max_eq_right hax, max_eq_left hya, abs_of_nonneg (sub_nonneg.mpr hax),
          abs_of_nonneg (by linarith : 0 ≤ min b x - min b y)]; linarith
      · simp only [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (sub_nonpos.mpr hay),
          abs_of_nonpos (by linarith : min b x - min b y ≤ 0)]; linarith
      · simp [max_eq_left hxa, max_eq_left hya]
    have h3 : |max a (min b x) - max a (min b y)| ≤ |x - y| := h2.trans h1
    nlinarith only [h3, sq_abs (max a (min b x) - max a (min b y)), sq_abs (x - y),
      abs_nonneg (max a (min b x) - max a (min b y)), abs_nonneg (x - y)]
  have hsum : ∑ u : Fin m, ∑ v : Fin m, w u v * (max a (min b (f u)) - max a (min b (f v))) ^ 2 ≤
      ∑ u : Fin m, ∑ v : Fin m, w u v * (f u - f v) ^ 2 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hlip (f u) (f v)) (hw u v)
  linarith

/-- Existence of an ungrounded harmonic extension minimizing `dirichletEnergy1D w h`
subject to `h|_T = x|_T`, satisfying discrete harmonicity on `Tᶜ`. -/
private theorem exists_ungrounded_harmonic {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (T : Finset (Fin m)) (hT_ne : T.Nonempty) (x : Fin m → ℝ) :
    ∃ U : Fin m → ℝ,
      (∀ t ∈ T, U t = x t) ∧
      (∀ h : Fin m → ℝ, (∀ t ∈ T, h t = x t) → dirichletEnergy1D w U ≤ dirichletEnergy1D w h) ∧
      (∀ v ∉ T, ∑ u : Fin m, w v u * (U v - U u) = 0) := by
  let M : ℝ := ∑ t ∈ T, |x t|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun t _ => abs_nonneg _)
  have hx_bd : ∀ t ∈ T, -M ≤ x t ∧ x t ≤ M := by
    intro t ht
    have h1 : |x t| ≤ M := Finset.single_le_sum (fun s _ => abs_nonneg (x s)) ht
    exact abs_le.mp h1
  let K : Set (Fin m → ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc (-M) M) ∩ { h | ∀ t ∈ T, h t = x t }
  have hK_comp : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (-M) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcl : IsClosed { h : Fin m → ℝ | ∀ t ∈ T, h t = x t } := by
      have heq : { h : Fin m → ℝ | ∀ t ∈ T, h t = x t } =
          ⋂ t : Fin m, ⋂ _ : t ∈ T, { h : Fin m → ℝ | h t = x t } := by ext h; simp
      rw [heq]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply t) continuous_const
    exact hbox.inter_right hcl
  have hK_ne : K.Nonempty := by
    classical
    refine ⟨fun v => if v ∈ T then x v else 0, fun v _ => ?_, fun t ht => by simp [ht]⟩
    dsimp only
    split_ifs with hv
    · exact hx_bd v hv
    · exact ⟨by linarith, hM_nn⟩
  have hE_cont : Continuous (dirichletEnergy1D w) := by
    unfold dirichletEnergy1D
    exact continuous_const.mul (continuous_finset_sum Finset.univ fun u _ =>
      continuous_finset_sum Finset.univ fun v _ =>
        continuous_const.mul (((continuous_apply u).sub (continuous_apply v)).pow 2))
  obtain ⟨U, hUK, hUmin⟩ := hK_comp.exists_isMinOn hK_ne hE_cont.continuousOn
  have hU_min_all : ∀ h : Fin m → ℝ, (∀ t ∈ T, h t = x t) →
      dirichletEnergy1D w U ≤ dirichletEnergy1D w h := by
    intro h hh
    let h' : Fin m → ℝ := fun v => max (-M) (min M (h v))
    have hh'K : h' ∈ K := by
      refine ⟨fun v _ => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
      intro t ht
      dsimp [h']; rw [hh t ht, min_eq_right (hx_bd t ht).2, max_eq_right (hx_bd t ht).1]
    exact (hUmin hh'K).trans (dirichletEnergy1D_clamp_le hw_nn (by linarith) h)
  have hU_orth : ∀ φ : Fin m → ℝ, (∀ t ∈ T, φ t = 0) → dirichletBilin w U φ = 0 := by
    intro φ hφT
    by_contra hne
    set B := dirichletBilin w U φ
    set Q := dirichletEnergy1D w φ
    have hQ_nn : 0 ≤ Q := dirichletEnergy1D_nonneg hw_nn φ
    let t : ℝ := -B / (Q + 1)
    have hle := hU_min_all (fun v => U v + t * φ v) (fun s hs => by rw [hUK.2 s hs, hφT s hs]; ring)
    rw [dirichletEnergy1D_add_smul] at hle
    have hQ1 : 0 < Q + 1 := by linarith
    have hcalc : 2 * t * B + t ^ 2 * Q = -B ^ 2 * (Q + 2) / (Q + 1) ^ 2 := by
      dsimp only [t]; field_simp [ne_of_gt hQ1]; ring
    have hneg : 2 * t * B + t ^ 2 * Q < 0 := by
      rw [hcalc]
      exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hne]) (sq_pos_of_pos hQ1)
    linarith
  refine ⟨U, hUK.2, hU_min_all, fun v hvT => ?_⟩
  classical
  let ev : Fin m → ℝ := fun y => if y = v then 1 else 0
  have hevT : ∀ t ∈ T, ev t = 0 := fun t ht => by
    dsimp [ev]; rw [if_neg (fun h : t = v => hvT (h ▸ ht))]
  have h0 := hU_orth ev hevT
  have hsym_b : dirichletBilin w U ev = dirichletBilin w ev U := by
    unfold dirichletBilin; congr 1
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro y _; ring
  rw [hsym_b] at h0
  unfold dirichletBilin at h0
  rw [sum_by_parts_symm hw_sym ev U] at h0
  rw [Finset.sum_eq_single v] at h0
  · simpa [ev] using h0
  · intro y _ hy; simp [ev, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniqueness of ungrounded harmonic extensions when `dirichletEnergy1D w d = 0` forces
`d` to be constant (i.e., the positive-weight support of `w` is connected). -/
private theorem ungrounded_harmonic_unique {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw_sym : ∀ u v, w u v = w v u)
    (hconn : ∀ d : Fin m → ℝ, dirichletEnergy1D w d = 0 → ∀ u v : Fin m, d u = d v)
    (T : Finset (Fin m)) (hT_ne : T.Nonempty)
    {U₁ U₂ : Fin m → ℝ}
    (hbdry : ∀ t ∈ T, U₁ t = U₂ t)
    (hharm₁ : ∀ v ∉ T, ∑ u : Fin m, w v u * (U₁ v - U₁ u) = 0)
    (hharm₂ : ∀ v ∉ T, ∑ u : Fin m, w v u * (U₂ v - U₂ u) = 0) :
    U₁ = U₂ := by
  let d : Fin m → ℝ := fun v => U₁ v - U₂ v
  have hd_E : dirichletEnergy1D w d = 0 := by
    have h1 : dirichletEnergy1D w d = dirichletBilin w d d := by
      unfold dirichletEnergy1D dirichletBilin; congr 1
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _; ring
    rw [h1]
    unfold dirichletBilin
    rw [sum_by_parts_symm hw_sym d d]
    apply Finset.sum_eq_zero; intro v _
    by_cases hv : v ∈ T
    · simp [d, hbdry v hv]
    · have hsub : ∑ u : Fin m, w v u * (d v - d u) =
          (∑ u : Fin m, w v u * (U₁ v - U₁ u)) - (∑ u : Fin m, w v u * (U₂ v - U₂ u)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; dsimp [d]; ring
      rw [hsub, hharm₁ v hv, hharm₂ v hv, sub_self, mul_zero]
  obtain ⟨t₀, ht₀⟩ := hT_ne
  funext v
  have hconst := hconn d hd_E v t₀
  dsimp [d] at hconst
  rw [hbdry t₀ ht₀, sub_self] at hconst
  linarith

/-- Comparison principle for ungrounded harmonic extensions: `x ≤ y` on `T` implies
`U₁ ≤ U₂` everywhere. -/
private theorem ungrounded_harmonic_mono {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (hconn : ∀ d : Fin m → ℝ, dirichletEnergy1D w d = 0 → ∀ u v : Fin m, d u = d v)
    (T : Finset (Fin m)) (hT_ne : T.Nonempty)
    {U₁ U₂ : Fin m → ℝ}
    (hbdry : ∀ t ∈ T, U₁ t ≤ U₂ t)
    (hmin₁ : ∀ h : Fin m → ℝ, (∀ t ∈ T, h t = U₁ t) → dirichletEnergy1D w U₁ ≤ dirichletEnergy1D w h)
    (hmin₂ : ∀ h : Fin m → ℝ, (∀ t ∈ T, h t = U₂ t) → dirichletEnergy1D w U₂ ≤ dirichletEnergy1D w h) :
    ∀ v : Fin m, U₁ v ≤ U₂ v := by
  let mx : Fin m → ℝ := fun v => max (U₁ v) (U₂ v)
  let mn : Fin m → ℝ := fun v => min (U₁ v) (U₂ v)
  have hmxT : ∀ t ∈ T, mx t = U₂ t := fun t ht => max_eq_right (hbdry t ht)
  have hmnT : ∀ t ∈ T, mn t = U₁ t := fun t ht => min_eq_left (hbdry t ht)
  have hsubmod := dirichletEnergy1D_max_add_min_le hw_nn U₁ U₂
  have hle_mx := hmin₂ mx hmxT
  have hle_mn := hmin₁ mn hmnT
  have hmx_eq : dirichletEnergy1D w mx = dirichletEnergy1D w U₂ := by linarith
  -- Any minimizer satisfies the discrete harmonic equation on `Tᶜ`, hence equals `U₂` by uniqueness.
  have hharm_of_min : ∀ {U : Fin m → ℝ},
      (∀ h : Fin m → ℝ, (∀ t ∈ T, h t = U t) → dirichletEnergy1D w U ≤ dirichletEnergy1D w h) →
      ∀ v ∉ T, ∑ u : Fin m, w v u * (U v - U u) = 0 := by
    intro U hUmin v hvT
    classical
    let ev : Fin m → ℝ := fun y => if y = v then 1 else 0
    have hevT : ∀ t ∈ T, ev t = 0 := fun t ht => by
      dsimp [ev]; rw [if_neg (fun h : t = v => hvT (h ▸ ht))]
    have horth : dirichletBilin w U ev = 0 := by
      by_contra hne
      set B := dirichletBilin w U ev
      set Q := dirichletEnergy1D w ev
      have hQ_nn : 0 ≤ Q := dirichletEnergy1D_nonneg hw_nn ev
      let t : ℝ := -B / (Q + 1)
      have hle := hUmin (fun y => U y + t * ev y) (fun s hs => by rw [hevT s hs]; ring)
      rw [dirichletEnergy1D_add_smul] at hle
      have hQ1 : 0 < Q + 1 := by linarith
      have hcalc : 2 * t * B + t ^ 2 * Q = -B ^ 2 * (Q + 2) / (Q + 1) ^ 2 := by
        dsimp only [t]; field_simp [ne_of_gt hQ1]; ring
      have hneg : 2 * t * B + t ^ 2 * Q < 0 := by
        rw [hcalc]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hne]) (sq_pos_of_pos hQ1)
      linarith
    have hsym_b : dirichletBilin w U ev = dirichletBilin w ev U := by
      unfold dirichletBilin; congr 1
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hsym_b] at horth
    unfold dirichletBilin at horth
    rw [sum_by_parts_symm hw_sym ev U] at horth
    rw [Finset.sum_eq_single v] at horth
    · simpa [ev] using horth
    · intro y _ hy; simp [ev, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmx_min : ∀ h : Fin m → ℝ, (∀ t ∈ T, h t = mx t) →
      dirichletEnergy1D w mx ≤ dirichletEnergy1D w h := fun h hh => by
    rw [hmx_eq]; exact hmin₂ h (fun t ht => (hh t ht).trans (hmxT t ht))
  have heq : mx = U₂ := ungrounded_harmonic_unique hw_sym hconn T hT_ne hmxT
    (hharm_of_min hmx_min) (hharm_of_min hmin₂)
  intro v
  exact le_max_left (U₁ v) (U₂ v) |>.trans_eq (congrFun heq v)

/-! ### 5b. Codimension-1 Sign Balancing Lemma -/

/-- Given nonnegative weights `λ : Fin k → ℝ`, there exist coefficients `a : Fin k → [-1, 1]`
orthogonal to `λ` (`∑ j, a j * λ j = 0`) with `a j² = 1` for all `j` outside a subset
`S` of cardinality at most `1`. -/
private theorem exists_balanced_sign_weights {k : ℕ} (lam : Fin k → ℝ)
    (hlam : ∀ j : Fin k, 0 ≤ lam j) :
    ∃ (a : Fin k → ℝ) (S : Finset (Fin k)),
      S.card ≤ 1 ∧
      (∀ j : Fin k, -1 ≤ a j ∧ a j ≤ 1) ∧
      (∑ j : Fin k, a j * lam j = 0) ∧
      (∀ j : Fin k, j ∉ S → (a j) ^ 2 = 1) := by
  classical
  set Λ : ℝ := ∑ j : Fin k, lam j
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg (fun j _ => hlam j)
  rcases eq_or_lt_of_le hΛ_nn with hΛ0 | hΛ_pos
  · refine ⟨fun _ => 1, ∅, by simp, fun _ => ⟨by norm_num, le_rfl⟩, ?_, fun _ _ => by norm_num⟩
    simpa [Λ] using hΛ0.symm
  · -- Prefix sums `P(t) = ∑_{j < t} lam j` satisfy `P(0) = 0 ≤ Λ/2 < Λ = P(k)`.
    let P : ℕ → ℝ := fun t => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < t), lam j
    have hP0 : P 0 = 0 := by simp [P]
    have hPk : P k = Λ := by
      have : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
        ext j; simp [j.isLt]
      simp [P, this, Λ]
    -- Find first `p : Fin k` such that `P p ≤ Λ / 2 < P (p + 1)`.
    have hex_p : ∃ p : Fin k, P p.val ≤ Λ / 2 ∧ Λ / 2 < P (p.val + 1) := by
      have hfind : ∀ t ≤ k, Λ / 2 < P t → ∃ p : Fin k, P p.val ≤ Λ / 2 ∧ Λ / 2 < P (p.val + 1) := by
        intro t
        induction t with
        | zero => intro _ hlt; rw [hP0] at hlt; linarith
        | succ t ih =>
          intro htk hgt
          by_cases hprev : P t ≤ Λ / 2
          · exact ⟨⟨t, htk⟩, hprev, hgt⟩
          · exact ih (Nat.le_of_succ_le htk) (not_le.mp hprev)
      exact hfind k le_rfl (by rw [hPk]; linarith)
    obtain ⟨p, hPle, hPgt⟩ := hex_p
    have hPsucc : P (p.val + 1) = P p.val + lam p := by
      have hfilt : Finset.univ.filter (fun j : Fin k => j.val < p.val + 1) =
          insert p (Finset.univ.filter (fun j : Fin k => j.val < p.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt h
      have hp_not : p ∉ Finset.univ.filter (fun j : Fin k => j.val < p.val) := by simp
      dsimp [P]
      rw [hfilt, Finset.sum_insert hp_not, add_comm]
    have hlam_p_pos : 0 < lam p := by linarith
    let ap : ℝ := (Λ - 2 * P p.val - lam p) / lam p
    have hap_bd : -1 ≤ ap ∧ ap ≤ 1 := by
      constructor
      · rw [le_div_iff₀ hlam_p_pos]; linarith
      · rw [div_le_iff₀ hlam_p_pos]; linarith
    let a : Fin k → ℝ := fun j =>
      if j.val < p.val then 1 else if j = p then ap else -1
    refine ⟨a, {p}, by simp, ?_, ?_, ?_⟩
    · intro j; dsimp [a]
      split_ifs
      · exact ⟨by norm_num, le_rfl⟩
      · exact hap_bd
      · exact ⟨le_rfl, by norm_num⟩
    · -- Split `Finset.univ` into `{j < p}`, `{p}`, and `{j > p}`.
      let LT := Finset.univ.filter (fun j : Fin k => j.val < p.val)
      let GT := Finset.univ.filter (fun j : Fin k => p.val < j.val)
      have hdisj1 : Disjoint LT {p} := by simp [LT]
      have hdisj2 : Disjoint (LT ∪ {p}) GT := by
        rw [Finset.disjoint_left]; intro j hj hgt
        simp only [Finset.mem_union, LT, GT, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hj hgt
        rcases hj with h | rfl <;> omega
      have hunion : LT ∪ {p} ∪ GT = Finset.univ := by
        ext j; simp only [Finset.mem_union, LT, GT, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true]
        rcases lt_trichotomy j.val p.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      have hsum_lam : Λ = P p.val + lam p + ∑ j ∈ GT, lam j := by
        change ∑ j : Fin k, lam j = _
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have hsum_a : ∑ j : Fin k, a j * lam j =
          (∑ j ∈ LT, a j * lam j) + a p * lam p + ∑ j ∈ GT, a j * lam j := by
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have h1 : ∑ j ∈ LT, a j * lam j = P p.val := by
        apply Finset.sum_congr rfl; intro j hj
        have hlt : j.val < p.val := (Finset.mem_filter.mp hj).2
        dsimp only [a]; rw [if_pos hlt, one_mul]
      have h2 : a p * lam p = Λ - 2 * P p.val - lam p := by
        have hnot : ¬ p.val < p.val := lt_irrefl _
        simp only [a, hnot, ↓reduceIte, ap]
        exact div_mul_cancel₀ _ (ne_of_gt hlam_p_pos)
      have h3 : ∑ j ∈ GT, a j * lam j = -(∑ j ∈ GT, lam j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j hj
        have hgt : p.val < j.val := (Finset.mem_filter.mp hj).2
        have hnot1 : ¬ j.val < p.val := by omega
        have hnot2 : j ≠ p := fun h => by subst h; omega
        dsimp only [a]; rw [if_neg hnot1, if_neg hnot2]; ring
      rw [hsum_a, h1, h2, h3]
      linarith
    · intro j hj
      have hne : j ≠ p := by simpa using hj
      dsimp [a]
      split_ifs <;> norm_num

/-! ### 5c. Random Coloring Boundary Flux Lower Bound -/

/-- Exact uniform-average boundary flux lower bound over all `q`-colorings `χ : T → Fin q`:
for any component `C` of `G' - Z` containing `T_C := T ∩ C` with `2 * T_C.card ≤ q`,
`(1/4) E_{w'}(U_{1_{T_C}}) ≤ E_χ [ ∑_{u ∈ C} ∑_{v ∈ Z} w' u v ∑_c |U_{χ,c}(u) - U_{χ,c}(v)| ]`. -/
private theorem random_coloring_boundary_flux_lower_bound {m q : ℕ} (hq : 2 ≤ q)
    {w : Fin m → Fin m → ℝ} (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (T Z C : Finset (Fin m)) (hT_ne : T.Nonempty)
    (hCZ : Disjoint C Z)
    (hC_comp : ∀ u ∈ C, ∀ v ∉ C, v ∉ Z → w u v = 0)
    (hTC_le : 2 * (T ∩ C).card ≤ q)
    (U : (Fin m → ℝ) → Fin m → ℝ)
    (hU_bdry : ∀ x, ∀ t ∈ T, U x t = x t)
    (hU_harm : ∀ x, ∀ v ∉ T, ∑ u : Fin m, w v u * (U x v - U x u) = 0)
    (hU_add : ∀ x y v, U (fun t => x t + y t) v = U x v + U y v)
    (hU_smul : ∀ (c : ℝ) x v, U (fun t => c * x t) v = c * U x v)
    (hU_one : ∀ v, U (fun _ => 1) v = 1)
    (hU_ext : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t = y t) → U x = U y) :
    let Ω := { t : Fin m // t ∈ T } → Fin q
    let indC : Fin m → ℝ := fun v => if v ∈ T ∩ C then 1 else 0
    let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
      if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
    (1 / 4 : ℝ) * dirichletEnergy1D w (U indC) ≤
      (1 / (Fintype.card Ω : ℝ)) *
        ∑ χ : Ω, ∑ u ∈ C, ∑ v ∈ Z, w u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| := by
  classical
  let Ω := { t : Fin m // t ∈ T } → Fin q
  let TC : Finset (Fin m) := T ∩ C
  let indC : Fin m → ℝ := fun v => if v ∈ TC then 1 else 0
  let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
    if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    exact_mod_cast Fintype.card_pos (α := Ω)
  -- When `TC = ∅`, `indC = 0`, so `U indC = 0` and LHS = 0 ≤ RHS trivially!
  by_cases hTC_empty : TC = ∅
  · have hind0 : indC = fun _ => 0 := by funext v; simp [indC, hTC_empty]
    have hU0 : U indC = fun _ => 0 := by
      funext v
      have h := hU_smul 0 indC v
      have h0 : (fun t => (0 : ℝ) * indC t) = indC := by funext t; simp [hind0]
      rw [h0, zero_mul] at h; exact h
    have hE0 : dirichletEnergy1D w (U indC) = 0 := by
      simp [dirichletEnergy1D, hU0]
    dsimp only
    rw [show (fun v => if v ∈ T ∩ C then (1 : ℝ) else 0) = indC from rfl, hE0, mul_zero]
    exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hΩ_pos))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hw_nn _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  -- Otherwise `TC` is nonempty.
  have hTC_ne : TC.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTC_empty
  -- Terminal flux identity out of `C` for ANY `x`:
  -- `∑_{v ∈ C} ∑_{u ∈ Z} w v u (U x v - U x u) = ∑_{t ∈ TC} ∑_{u : Fin m} w t u (U x t - U x u)`.
  have hflux_C : ∀ x : Fin m → ℝ,
      ∑ v ∈ C, ∑ u ∈ Z, w v u * (U x v - U x u) =
        ∑ t ∈ TC, ∑ u : Fin m, w t u * (U x t - U x u) := by
    intro x
    have hcancel : ∑ v ∈ C, ∑ u ∈ C, w v u * (U x v - U x u) = 0 := by
      have hswap : ∑ v ∈ C, ∑ u ∈ C, w v u * (U x v - U x u) =
          -(∑ v ∈ C, ∑ u ∈ C, w v u * (U x v - U x u)) := by
        calc
          ∑ v ∈ C, ∑ u ∈ C, w v u * (U x v - U x u)
              = ∑ u ∈ C, ∑ v ∈ C, w v u * (U x v - U x u) := Finset.sum_comm
          _ = ∑ u ∈ C, ∑ v ∈ C, -(w u v * (U x u - U x v)) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                  rw [hw_sym v u]; ring
          _ = -(∑ u ∈ C, ∑ v ∈ C, w u v * (U x u - U x v)) := by
                simp [Finset.sum_neg_distrib]
      linarith
    have hrow : ∀ v ∈ C,
        ∑ u : Fin m, w v u * (U x v - U x u) =
          (∑ u ∈ C, w v u * (U x v - U x u)) + (∑ u ∈ Z, w v u * (U x v - U x u)) := by
      intro v hvC
      rw [← Finset.sum_union hCZ]
      symm
      apply Finset.sum_subset (Finset.subset_univ (C ∪ Z))
      intro u _ huCZ
      have huC : u ∉ C := fun h => huCZ (Finset.mem_union_left _ h)
      have huZ : u ∉ Z := fun h => huCZ (Finset.mem_union_right _ h)
      rw [hC_comp v hvC u huC huZ, zero_mul]
    have htot : ∑ v ∈ C, ∑ u : Fin m, w v u * (U x v - U x u) =
        ∑ v ∈ C, ∑ u ∈ Z, w v u * (U x v - U x u) := by
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, hcancel, zero_add]
    rw [← htot]
    symm
    apply Finset.sum_subset (Finset.inter_subset_right : TC ⊆ C)
    intro v hvC hvTC
    have hvT : v ∉ T := fun h => hvTC (Finset.mem_inter.mpr ⟨h, hvC⟩)
    exact hU_harm x v hvT
  -- Linear functional `F(x) := ∑_{t ∈ TC} ∑_u w t u (U x t - U x u)`!
  let F : (Fin m → ℝ) → ℝ := fun x => ∑ t ∈ TC, ∑ u : Fin m, w t u * (U x t - U x u)
  have hF_indC : F indC = dirichletEnergy1D w (U indC) := by
    have h1 : dirichletEnergy1D w (U indC) = dirichletBilin w (U indC) (U indC) := by
      unfold dirichletEnergy1D dirichletBilin; congr 1
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _; ring
    rw [h1]; unfold dirichletBilin
    rw [sum_by_parts_symm hw_sym (U indC) (U indC)]
    symm
    have hTC_sub : TC ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hTC_sub]
    · apply Finset.sum_congr rfl; intro t ht
      have htT : t ∈ T := (Finset.mem_inter.mp ht).1
      rw [hU_bdry indC t htT]; simp [indC, ht]
    · intro v _ hvTC
      by_cases hvT : v ∈ T
      · rw [hU_bdry indC v hvT]; simp [indC, hvTC]
      · rw [hU_harm indC v hvT, mul_zero]
  have hF_one : F (fun _ => 1) = 0 := by
    dsimp [F]; apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro u _
    rw [hU_one t, hU_one u, sub_self, mul_zero]
  have hF_add : ∀ x y, F (fun v => x v + y v) = F x + F y := by
    intro x y; dsimp [F]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [hU_add x y t, hU_add x y u]; ring
  have hF_smul : ∀ (c : ℝ) x, F (fun v => c * x v) = c * F x := by
    intro c x; dsimp [F]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
    rw [hU_smul c x t, hU_smul c x u]; ring
  have hF_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Fin m → ℝ),
      F (fun v => ∑ i ∈ s, g i v) = ∑ i ∈ s, F (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty =>
      have h0 : F (fun _ => 0) = 0 := by
        have := hF_smul 0 (fun _ => 1); simpa using this
      simpa using h0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [hF_add (g a) (fun v => ∑ i ∈ s, g i v), ih]
  -- For each `t ∈ TC`, define the uniqueness event `E t ⊆ Finset.univ : Finset Ω`.
  let E : Fin m → Finset Ω := fun t =>
    Finset.univ.filter (fun χ : Ω =>
      ∀ s : { s : Fin m // s ∈ T }, s.1 ∈ TC → s.1 ≠ t →
        ∀ ht : t ∈ T, χ s ≠ χ ⟨t, ht⟩)
  -- Pointwise lower bound for every fixed coloring `χ : Ω`:
  -- terminals `t ∈ TC` with `χ ∈ E t` have pairwise distinct colors `χ t`, so their fluxes
  -- sum to at most `∑_{u ∈ C} ∑_{v ∈ Z} w u v ∑_c |U_{χ,c}(u) - U_{χ,c}(v)|`.
  let fluxCol : Ω → Fin q → ℝ := fun χ c =>
    ∑ u ∈ C, ∑ v ∈ Z, w u v * |U (indCol χ c) u - U (indCol χ c) v|
  have hF_le_fluxCol : ∀ (χ : Ω) (c : Fin q), F (indCol χ c) ≤ fluxCol χ c := by
    intro χ c
    dsimp only [F]
    rw [← hflux_C (indCol χ c)]
    dsimp [fluxCol]
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw_nn u v)
  have hsum_unique_le : ∀ χ : Ω,
      ∑ t ∈ TC.attach,
        (if χ ∈ E t.1 then F (indCol χ (χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩)) else 0) ≤
      ∑ u ∈ C, ∑ v ∈ Z, w u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| := by
    intro χ
    have hrhs_eq : ∑ u ∈ C, ∑ v ∈ Z, w u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| =
        ∑ c : Fin q, fluxCol χ c := by
      dsimp [fluxCol]
      calc
        ∑ u ∈ C, ∑ v ∈ Z, w u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
            = ∑ u ∈ C, ∑ v ∈ Z, ∑ c : Fin q, w u v * |U (indCol χ c) u - U (indCol χ c) v| :=
              Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => Finset.mul_sum _ _ _))
        _ = ∑ u ∈ C, ∑ c : Fin q, ∑ v ∈ Z, w u v * |U (indCol χ c) u - U (indCol χ c) v| :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ c : Fin q, ∑ u ∈ C, ∑ v ∈ Z, w u v * |U (indCol χ c) u - U (indCol χ c) v| :=
              Finset.sum_comm
    rw [hrhs_eq]
    let active : Finset { t : Fin m // t ∈ TC } := TC.attach.filter (fun t => χ ∈ E t.1)
    have hcol_inj : Set.InjOn (fun t : { t : Fin m // t ∈ TC } => χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩)
        (active : Set { t : Fin m // t ∈ TC }) := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have hne1 : t₁.1 ≠ t₂.1 := fun h => hne (Subtype.ext h)
      have hE₂ : χ ∈ E t₂.1 := (Finset.mem_filter.mp ht₂).2
      have huniq := (Finset.mem_filter.mp hE₂).2 ⟨t₁.1, (Finset.mem_inter.mp t₁.2).1⟩
        t₁.2 hne1 (Finset.mem_inter.mp t₂.2).1
      exact huniq heq
    have hle1 : ∑ t ∈ TC.attach,
        (if χ ∈ E t.1 then F (indCol χ (χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩)) else 0) ≤
        ∑ t ∈ active, fluxCol χ (χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum fun t _ => hF_le_fluxCol χ _
    have hle2 : ∑ t ∈ active, fluxCol χ (χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩) ≤
        ∑ c : Fin q, fluxCol χ c := by
      rw [← Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => hcol_inj ht₁ ht₂ h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro c _ _
      exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (hw_nn u v) (abs_nonneg _)
    exact hle1.trans hle2
  -- Now evaluate the EXACT sum over `χ : Ω` of the LHS of `hsum_unique_le`!
  -- Transport `ZMod q` additive group structure onto `Fin q` via `ZMod.finEquiv`.
  haveI : NeZero q := ⟨by omega⟩
  let eqZ : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv
  let shiftC : ZMod q → Fin q → Fin q := fun d c => eqZ.symm (eqZ c + d)
  have hshiftC_add : ∀ d₁ d₂ c, shiftC d₁ (shiftC d₂ c) = shiftC (d₂ + d₁) c := by
    intro d₁ d₂ c; simp [shiftC, add_assoc]
  have hshiftC_zero : ∀ c, shiftC 0 c = c := fun c => by simp [shiftC]
  have hshiftC_inj : ∀ d, Function.Injective (shiftC d) := fun d c₁ c₂ h => by
    have h1 := congrArg eqZ h
    simp only [shiftC, Equiv.apply_symm_apply] at h1
    exact eqZ.injective (add_right_cancel h1)
  -- Key counting lemmas for `E t`:
  -- (1) For any `t ∈ TC` and `s ∈ T \ TC`, `q * |{χ ∈ E t | χ s = χ t}| = |E t|`.
  have hcount_out : ∀ (t : Fin m) (ht : t ∈ TC) (s : Fin m) (hsT : s ∈ T) (hsC : s ∉ TC),
      (q : ℝ) * ∑ χ ∈ E t, (if χ ⟨s, hsT⟩ = χ ⟨t, (Finset.mem_inter.mp ht).1⟩ then (1 : ℝ) else 0) =
        ((E t).card : ℝ) := by
    intro t ht s hsT hsC
    let t' : { v : Fin m // v ∈ T } := ⟨t, (Finset.mem_inter.mp ht).1⟩
    let s' : { v : Fin m // v ∈ T } := ⟨s, hsT⟩
    have hst_ne : s' ≠ t' := fun h => hsC (by
      have hval : s = t := congrArg Subtype.val h
      exact hval ▸ ht)
    -- For any `d : ZMod q`, shifting `χ s'` by `-d` maps `E t` bijectively to `E t`!
    have hshift : ∀ d : ZMod q,
        ∑ χ ∈ E t, (if χ s' = shiftC d (χ t') then (1 : ℝ) else 0) =
          ∑ χ ∈ E t, (if χ s' = χ t' then (1 : ℝ) else 0) := by
      intro d
      refine Finset.sum_bij (fun χ _ => Function.update χ s' (shiftC (-d) (χ s'))) ?_ ?_ ?_ ?_
      · intro χ hχ
        rw [Finset.mem_filter] at hχ ⊢
        refine ⟨Finset.mem_univ _, fun v hvTC hvt htT => ?_⟩
        have hvs : v ≠ s' := fun h => hsC (by have hv1 : v.1 = s := congrArg Subtype.val h; rwa [← hv1])
        have hts : (⟨t, htT⟩ : { v : Fin m // v ∈ T }) ≠ s' := hst_ne.symm
        rw [Function.update_of_ne hvs, Function.update_of_ne hts]
        exact hχ.2 v hvTC hvt htT
      · intro χ₁ _ χ₂ _ heq
        funext v
        by_cases hvs : v = s'
        · subst hvs
          have h1 := congrFun heq s'
          simp only [Function.update_self] at h1
          exact hshiftC_inj (-d) h1
        · have h1 := congrFun heq v
          simpa [Function.update_of_ne hvs] using h1
      · intro χ hχ
        refine ⟨Function.update χ s' (shiftC d (χ s')), ?_, ?_⟩
        · rw [Finset.mem_filter] at hχ ⊢
          refine ⟨Finset.mem_univ _, fun v hvTC hvt htT => ?_⟩
          have hvs : v ≠ s' := fun h => hsC (by have hv1 : v.1 = s := congrArg Subtype.val h; rwa [← hv1])
          have hts : (⟨t, htT⟩ : { v : Fin m // v ∈ T }) ≠ s' := hst_ne.symm
          rw [Function.update_of_ne hvs, Function.update_of_ne hts]
          exact hχ.2 v hvTC hvt htT
        · funext v
          by_cases hvs : v = s'
          · subst hvs
            simp only [Function.update_self, hshiftC_add, add_neg_cancel, hshiftC_zero]
          · simp [Function.update_of_ne hvs]
      · intro χ _
        have hts : t' ≠ s' := hst_ne.symm
        simp only [Function.update_self, Function.update_of_ne hts]
        have hiff : (χ s' = shiftC d (χ t')) ↔ (shiftC (-d) (χ s') = χ t') := by
          constructor
          · intro h; rw [h, hshiftC_add, add_neg_cancel, hshiftC_zero]
          · intro h; rw [← h, hshiftC_add, neg_add_cancel, hshiftC_zero]
        simp [hiff]
    have hsum_d : ∑ d : ZMod q, ∑ χ ∈ E t, (if χ s' = shiftC d (χ t') then (1 : ℝ) else 0) =
        ((E t).card : ℝ) := by
      rw [Finset.sum_comm]
      have hinner : ∀ χ ∈ E t, ∑ d : ZMod q, (if χ s' = shiftC d (χ t') then (1 : ℝ) else 0) = 1 := by
        intro χ _
        rw [Finset.sum_eq_single (eqZ (χ s') - eqZ (χ t'))]
        · simp [shiftC, add_sub_cancel]
        · intro d _ hd
          rw [if_neg]
          intro heq
          have h1 := congrArg eqZ heq
          simp only [shiftC, Equiv.apply_symm_apply] at h1
          exact hd (eq_sub_of_add_eq' h1.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl hinner]
      simp
    calc
      (q : ℝ) * ∑ χ ∈ E t, (if χ s' = χ t' then (1 : ℝ) else 0)
          = ∑ _d : ZMod q, ∑ χ ∈ E t, (if χ s' = χ t' then (1 : ℝ) else 0) := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ d : ZMod q, ∑ χ ∈ E t, (if χ s' = shiftC d (χ t') then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun d _ => (hshift d).symm)
      _ = ((E t).card : ℝ) := hsum_d
  -- (2) `(E t).card` is the same for every `t ∈ TC` (by swapping `t₁` and `t₂`!).
  have hcard_eq : ∀ t₁ ∈ TC, ∀ t₂ ∈ TC, (E t₁).card = (E t₂).card := by
    intro t₁ ht₁ t₂ ht₂
    let p₁ : { v : Fin m // v ∈ T } := ⟨t₁, (Finset.mem_inter.mp ht₁).1⟩
    let p₂ : { v : Fin m // v ∈ T } := ⟨t₂, (Finset.mem_inter.mp ht₂).1⟩
    let σ := Equiv.swap p₁ p₂
    refine Finset.card_bij (fun χ _ => χ ∘ σ) ?_ ?_ ?_
    · intro χ hχ
      rw [Finset.mem_filter] at hχ ⊢
      refine ⟨Finset.mem_univ _, fun s hsTC hst₂ ht₂T => ?_⟩
      have h2 : σ ⟨t₂, ht₂T⟩ = p₁ := by
        have : (⟨t₂, ht₂T⟩ : { v : Fin m // v ∈ T }) = p₂ := rfl
        rw [this]; exact Equiv.swap_apply_right p₁ p₂
      change χ (σ s) ≠ χ (σ ⟨t₂, ht₂T⟩)
      rw [h2]
      have hs_ne : σ s ≠ p₁ := by
        intro h
        have h' := congrArg σ h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
        exact hst₂ (congrArg Subtype.val h')
      have hs_in : (σ s).1 ∈ TC := by
        by_cases h1 : s = p₁
        · rw [h1]; simp [σ, Equiv.swap_apply_left, p₂, ht₂]
        · by_cases h2' : s = p₂
          · exact absurd (congrArg Subtype.val h2') hst₂
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2']; exact hsTC
      exact hχ.2 (σ s) hs_in (fun h => hs_ne (Subtype.ext h)) (Finset.mem_inter.mp ht₁).1
    · intro χ₁ _ χ₂ _ heq
      funext v
      have := congrFun heq (σ v)
      simpa [Function.comp, σ] using this
    · intro χ hχ
      refine ⟨χ ∘ σ, ?_, by funext v; simp [Function.comp, σ]⟩
      rw [Finset.mem_filter] at hχ ⊢
      refine ⟨Finset.mem_univ _, fun s hsTC hst₁ ht₁T => ?_⟩
      have h1 : σ ⟨t₁, ht₁T⟩ = p₂ := by
        have : (⟨t₁, ht₁T⟩ : { v : Fin m // v ∈ T }) = p₁ := rfl
        rw [this]; exact Equiv.swap_apply_left p₁ p₂
      change χ (σ s) ≠ χ (σ ⟨t₁, ht₁T⟩)
      rw [h1]
      have hs_ne : σ s ≠ p₂ := by
        intro h
        have h' := congrArg σ h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
        exact hst₁ (congrArg Subtype.val h')
      have hs_in : (σ s).1 ∈ TC := by
        by_cases h2' : s = p₂
        · rw [h2']; simp [σ, Equiv.swap_apply_right, p₁, ht₁]
        · by_cases h1' : s = p₁
          · exact absurd (congrArg Subtype.val h1') hst₁
          · rw [Equiv.swap_apply_of_ne_of_ne h1' h2']; exact hsTC
      exact hχ.2 (σ s) hs_in (fun h => hs_ne (Subtype.ext h)) (Finset.mem_inter.mp ht₂).1
  -- (3) Union bound: `(1/2) * |Ω| ≤ (E t).card` for every `t ∈ TC`.
  have hcard_ge : ∀ t ∈ TC, (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) ≤ ((E t).card : ℝ) := by
    intro t ht
    let t' : { v : Fin m // v ∈ T } := ⟨t, (Finset.mem_inter.mp ht).1⟩
    let bad : Fin m → Finset Ω := fun s =>
      if hs : s ∈ T then Finset.univ.filter (fun χ : Ω => χ ⟨s, hs⟩ = χ t') else ∅
    have hcompl_sub : Finset.univ \ E t ⊆ (TC.erase t).biUnion bad := by
      intro χ hχ
      have hnot : χ ∉ E t := (Finset.mem_sdiff.mp hχ).2
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
      obtain ⟨s, hsTC, hst, htT, heq⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨s.1, Finset.mem_erase.mpr ⟨hst, hsTC⟩, ?_⟩
      simp only [bad, s.2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact heq
    have hbad_card : ∀ s ∈ TC.erase t, ((bad s).card : ℝ) * (q : ℝ) = (Fintype.card Ω : ℝ) := by
      intro s hs
      have hsT : s ∈ T := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hs)).1
      have hst : s ≠ t := (Finset.mem_erase.mp hs).1
      let s' : { v : Fin m // v ∈ T } := ⟨s, hsT⟩
      have hst' : s' ≠ t' := fun h => hst (congrArg Subtype.val h)
      have hshift : ∀ d : ZMod q,
          (Finset.univ.filter (fun χ : Ω => χ s' = shiftC d (χ t'))).card =
            (Finset.univ.filter (fun χ : Ω => χ s' = χ t')).card := by
        intro d
        refine Finset.card_bij (fun χ _ => Function.update χ s' (shiftC (-d) (χ s'))) ?_ ?_ ?_
        · intro χ hχ
          have heq := (Finset.mem_filter.mp hχ).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Function.update_self, Function.update_of_ne hst'.symm, heq, hshiftC_add,
            add_neg_cancel, hshiftC_zero]
        · intro χ₁ _ χ₂ _ heq
          funext v
          by_cases hvs : v = s'
          · subst hvs; have h1 := congrFun heq s'; simp only [Function.update_self] at h1
            exact hshiftC_inj (-d) h1
          · have h1 := congrFun heq v; simpa [Function.update_of_ne hvs] using h1
        · intro χ hχ
          have heq := (Finset.mem_filter.mp hχ).2
          refine ⟨Function.update χ s' (shiftC d (χ s')), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [Function.update_self, Function.update_of_ne hst'.symm, heq]
          · funext v
            by_cases hvs : v = s'
            · subst hvs; simp only [Function.update_self, hshiftC_add, add_neg_cancel, hshiftC_zero]
            · simp [Function.update_of_ne hvs]
      have hpart : ∑ d : ZMod q, ((Finset.univ.filter (fun χ : Ω => χ s' = shiftC d (χ t'))).card : ℝ) =
          (Fintype.card Ω : ℝ) := by
        have hnat : ∑ d : ZMod q, (Finset.univ.filter (fun χ : Ω => χ s' = shiftC d (χ t'))).card =
            Fintype.card Ω := by
          rw [← Finset.card_biUnion]
          · congr 1; ext χ
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
            exact ⟨eqZ (χ s') - eqZ (χ t'), by simp [shiftC, add_sub_cancel]⟩
          · intro d₁ _ d₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro χ h₁ h₂
            have e₁ := congrArg eqZ (Finset.mem_filter.mp h₁).2
            have e₂ := congrArg eqZ (Finset.mem_filter.mp h₂).2
            simp only [shiftC, Equiv.apply_symm_apply] at e₁ e₂
            exact hne (add_left_cancel (e₁.symm.trans e₂))
        exact_mod_cast hnat
      have hconst : ∑ d : ZMod q, ((Finset.univ.filter (fun χ : Ω => χ s' = shiftC d (χ t'))).card : ℝ) =
          ((bad s).card : ℝ) * (q : ℝ) := by
        have hbad_eq : bad s = Finset.univ.filter (fun χ : Ω => χ s' = χ t') := by simp [bad, hsT, s']
        rw [hbad_eq]
        have : ∀ d : ZMod q, ((Finset.univ.filter (fun χ : Ω => χ s' = shiftC d (χ t'))).card : ℝ) =
            ((Finset.univ.filter (fun χ : Ω => χ s' = χ t')).card : ℝ) :=
          fun d => by exact_mod_cast hshift d
        simp_rw [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
      linarith
    have hcompl_le : ((Finset.univ \ E t).card : ℝ) ≤ ((TC.erase t).card : ℝ) * ((Fintype.card Ω : ℝ) / (q : ℝ)) := by
      have h1 : (Finset.univ \ E t).card ≤ ∑ s ∈ TC.erase t, (bad s).card :=
        (Finset.card_le_card hcompl_sub).trans Finset.card_biUnion_le
      have h1r : ((Finset.univ \ E t).card : ℝ) ≤ ∑ s ∈ TC.erase t, ((bad s).card : ℝ) := by
        exact_mod_cast h1
      have h2 : ∑ s ∈ TC.erase t, ((bad s).card : ℝ) =
          ((TC.erase t).card : ℝ) * ((Fintype.card Ω : ℝ) / (q : ℝ)) := by
        have hterm : ∀ s ∈ TC.erase t, ((bad s).card : ℝ) = (Fintype.card Ω : ℝ) / (q : ℝ) := by
          intro s hs; rw [eq_div_iff hq_ne]; exact hbad_card s hs
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hcard_split : ((E t).card : ℝ) + ((Finset.univ \ E t).card : ℝ) = (Fintype.card Ω : ℝ) := by
      have hnat : (E t).card + (Finset.univ \ E t).card = Fintype.card Ω := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff),
          Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      exact_mod_cast hnat
    have herase_le : ((TC.erase t).card : ℝ) ≤ (q : ℝ) / 2 := by
      have h1 : (TC.erase t).card ≤ (T ∩ C).card := Finset.card_erase_le
      have h2 : (2 * (TC.erase t).card : ℕ) ≤ q := by omega
      have h2r : 2 * ((TC.erase t).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
      linarith
    have hmul := mul_le_mul_of_nonneg_right herase_le (div_nonneg (le_of_lt hΩ_pos) (le_of_lt hq_pos))
    have hhalf : (q : ℝ) / 2 * ((Fintype.card Ω : ℝ) / (q : ℝ)) = (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by
      field_simp [hq_ne]
    linarith
  -- (4) Exact evaluation of `∑ χ ∈ E t, F (indCol χ (χ t))` for each `t ∈ TC`!
  let eVert : Fin m → Fin m → ℝ := fun t v => if v = t then 1 else 0
  have hF_eq_of_T : ∀ x y : Fin m → ℝ, (∀ v ∈ T, x v = y v) → F x = F y := fun x y hxy => by
    simp [F, hU_ext x y hxy]
  have hsum_Et : ∀ (t : Fin m) (ht : t ∈ TC),
      ∑ χ ∈ E t, F (indCol χ (χ ⟨t, (Finset.mem_inter.mp ht).1⟩)) =
        ((E t).card : ℝ) * (F (eVert t) + (1 / (q : ℝ)) * ∑ s ∈ T \ TC, F (eVert s)) := by
    intro t ht
    let t' : { v : Fin m // v ∈ T } := ⟨t, (Finset.mem_inter.mp ht).1⟩
    have hterm_χ : ∀ χ ∈ E t,
        F (indCol χ (χ t')) =
          F (eVert t) + ∑ s ∈ (T \ TC).attach,
            (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) * F (eVert s.1) := by
      intro χ hχ
      let rhsFun : Fin m → ℝ := fun v =>
        eVert t v + ∑ s ∈ (T \ TC).attach,
          (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) * eVert s.1 v
      have hagreeT : ∀ v ∈ T, indCol χ (χ t') v = rhsFun v := by
        intro v hvT
        dsimp [indCol, rhsFun, eVert]
        rw [dif_pos hvT]
        by_cases hvt : v = t
        · subst hvt
          simp only [↓reduceIte]
          have h0 : ∑ s ∈ (T \ TC).attach,
              (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) *
                (if v = s.1 then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro s _
            have hne : v ≠ s.1 := fun h => (Finset.mem_sdiff.mp s.2).2 (h ▸ ht)
            simp [hne]
          rw [h0, add_zero]
          have hpt : (⟨v, hvT⟩ : { x : Fin m // x ∈ T }) = t' := rfl
          simp [hpt]
        · rw [if_neg hvt, zero_add]
          by_cases hvTC : v ∈ TC
          · have hneq : χ ⟨v, hvT⟩ ≠ χ t' :=
              (Finset.mem_filter.mp hχ).2 ⟨v, hvT⟩ hvTC hvt (Finset.mem_inter.mp ht).1
            rw [if_neg hneq]
            symm; apply Finset.sum_eq_zero; intro s _
            have hne : v ≠ s.1 := fun h => (Finset.mem_sdiff.mp s.2).2 (h ▸ hvTC)
            simp [hne]
          · have hvsdiff : v ∈ T \ TC := Finset.mem_sdiff.mpr ⟨hvT, hvTC⟩
            rw [Finset.sum_eq_single ⟨v, hvsdiff⟩]
            · simp
            · intro s _ hne
              have hne1 : v ≠ s.1 := fun h => hne (Subtype.ext h.symm)
              simp [hne1]
            · intro h; exact absurd (Finset.mem_attach _ _) h
      rw [hF_eq_of_T _ _ hagreeT]
      dsimp [rhsFun]
      rw [hF_add]
      rw [hF_sum (T \ TC).attach (fun s v =>
        (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) * eVert s.1 v)]
      congr 1; apply Finset.sum_congr rfl; intro s _
      exact hF_smul _ _
    rw [Finset.sum_congr rfl hterm_χ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm]
    have hsum_s : ∑ s ∈ (T \ TC).attach, ∑ χ ∈ E t,
        (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) * F (eVert s.1) =
        ((E t).card : ℝ) * ((1 / (q : ℝ)) * ∑ s ∈ T \ TC, F (eVert s)) := by
      have hterm_s : ∀ s ∈ (T \ TC).attach,
          ∑ χ ∈ E t,
            (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) * F (eVert s.1) =
          ((E t).card : ℝ) * (1 / (q : ℝ)) * F (eVert s.1) := by
        intro s _
        rw [← Finset.sum_mul]
        congr 1
        have hcnt := hcount_out t ht s.1 (Finset.mem_sdiff.mp s.2).1 (Finset.mem_sdiff.mp s.2).2
        have : ∑ χ ∈ E t, (if χ ⟨s.1, (Finset.mem_sdiff.mp s.2).1⟩ = χ t' then (1 : ℝ) else 0) =
            ((E t).card : ℝ) / (q : ℝ) := by
          rw [eq_div_iff hq_ne, mul_comm]; exact hcnt
        rw [this]; ring
      rw [Finset.sum_congr rfl hterm_s, ← Finset.mul_sum]
      have hattach : ∑ s ∈ (T \ TC).attach, F (eVert s.1) = ∑ s ∈ T \ TC, F (eVert s) :=
        Finset.sum_attach (T \ TC) (fun s => F (eVert s))
      rw [hattach]; ring
    rw [hsum_s]; ring
  -- (5) Sum over `t ∈ TC` and combine with `hF_indC` and `hF_one`!
  obtain ⟨t₀, ht₀⟩ := hTC_ne
  set pC : ℝ := ((E t₀).card : ℝ)
  have hpC_ge : (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) ≤ pC := hcard_ge t₀ ht₀
  have hsum_TC_F : ∑ t ∈ TC, F (eVert t) = F indC := by
    rw [← hF_sum TC eVert]
    apply hF_eq_of_T
    intro v _
    dsimp [indC, eVert]
    by_cases hv : v ∈ TC
    · rw [if_pos hv, Finset.sum_eq_single v]
      · simp
      · intro t _ htv; simp [Ne.symm htv]
      · intro h; exact absurd hv h
    · rw [if_neg hv]
      apply Finset.sum_eq_zero; intro t ht
      have hvt : v ≠ t := fun h => hv (h ▸ ht)
      simp [hvt]
  have hsum_out_F : ∑ s ∈ T \ TC, F (eVert s) = -F indC := by
    have hT_all : (∑ t ∈ TC, F (eVert t)) + (∑ s ∈ T \ TC, F (eVert s)) = F (fun _ => 1) := by
      have hdisj : Disjoint TC (T \ TC) := Finset.disjoint_sdiff
      have hunion : TC ∪ (T \ TC) = T := Finset.union_sdiff_of_subset Finset.inter_subset_left
      rw [← Finset.sum_union hdisj, hunion, ← hF_sum T eVert]
      apply hF_eq_of_T
      intro v hvT
      dsimp [eVert]
      rw [Finset.sum_eq_single v]
      · simp
      · intro t _ htv; simp [Ne.symm htv]
      · intro h; exact absurd hvT h
    linarith [hsum_TC_F, hF_one]
  have hLHS_eq : ∑ χ : Ω, ∑ t ∈ TC.attach,
      (if χ ∈ E t.1 then F (indCol χ (χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩)) else 0) =
      pC * (1 - (TC.card : ℝ) / (q : ℝ)) * dirichletEnergy1D w (U indC) := by
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ TC.attach,
        ∑ χ : Ω, (if χ ∈ E t.1 then F (indCol χ (χ ⟨t.1, (Finset.mem_inter.mp t.2).1⟩)) else 0) =
        pC * (F (eVert t.1) - (1 / (q : ℝ)) * F indC) := by
      intro t _
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun χ : Ω => χ ∈ E t.1) = E t.1 := by ext χ; simp
      rw [hfilt, hsum_Et t.1 t.2, hsum_out_F]
      have hcard_t : ((E t.1).card : ℝ) = pC := by
        dsimp only [pC]; exact_mod_cast hcard_eq t.1 t.2 t₀ ht₀
      rw [hcard_t]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hattach : ∑ t ∈ TC.attach, (F (eVert t.1) - (1 / (q : ℝ)) * F indC) =
        ∑ t ∈ TC, (F (eVert t) - (1 / (q : ℝ)) * F indC) :=
      Finset.sum_attach TC (fun t => F (eVert t) - (1 / (q : ℝ)) * F indC)
    rw [hattach, Finset.sum_sub_distrib, hsum_TC_F, Finset.sum_const, nsmul_eq_mul, hF_indC]
    ring
  have hsum_ineq : pC * (1 - (TC.card : ℝ) / (q : ℝ)) * dirichletEnergy1D w (U indC) ≤
      ∑ χ : Ω, ∑ u ∈ C, ∑ v ∈ Z, w u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| := by
    rw [← hLHS_eq]
    exact Finset.sum_le_sum (fun χ _ => hsum_unique_le χ)
  have hfac_ge : (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) ≤ pC * (1 - (TC.card : ℝ) / (q : ℝ)) := by
    have hTCr : 2 * (TC.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hTC_le
    have hdiv_le : (TC.card : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hpC_nn : 0 ≤ pC := by positivity
    nlinarith only [hpC_ge, hdiv_le, hpC_nn]
  have hE_nn : 0 ≤ dirichletEnergy1D w (U indC) := dirichletEnergy1D_nonneg hw_nn _
  have hstep1 : (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) * dirichletEnergy1D w (U indC) ≤
      ∑ χ : Ω, ∑ u ∈ C, ∑ v ∈ Z, w u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| :=
    (mul_le_mul_of_nonneg_right hfac_ge hE_nn).trans hsum_ineq
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (div_nonneg zero_le_one (le_of_lt hΩ_pos))
  have hcancel : (1 / (Fintype.card Ω : ℝ)) * ((1 / 4 : ℝ) * (Fintype.card Ω : ℝ) *
      dirichletEnergy1D w (U indC)) = (1 / 4 : ℝ) * dirichletEnergy1D w (U indC) := by
    field_simp [ne_of_gt hΩ_pos]
  dsimp only
  rw [show (fun v => if v ∈ T ∩ C then (1 : ℝ) else 0) = indC from rfl]
  linarith

/-! ### 5d. Self-Bounding Logarithm Closure Lemma -/

/-- Elementary closure of `X ≤ A * (ln(X + 1) + 1)`: for `X > 0` and `A ≥ 1`,
`X ≤ 8 * A * ln(2 + A)`. -/
private theorem le_of_le_mul_log_add_one {X A : ℝ} (hX : 0 < X) (hA : 1 ≤ A)
    (h : X ≤ A * (Real.log (X + 1) + 1)) :
    X ≤ 8 * A * Real.log (2 + A) := by
  by_contra hgt
  push Not at hgt
  have hlog3 : 1 < Real.log (2 + A) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlt : Real.exp 1 < 2 + A := by linarith
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at this
  have hA_pos : 0 < A := by linarith
  set t : ℝ := X / (8 * A)
  have ht_gt : Real.log (2 + A) < t := by
    dsimp only [t]; rw [lt_div_iff₀ (by linarith)]; linarith
  have ht1 : 1 < t := lt_trans hlog3 ht_gt
  have hX_eq : X = 8 * A * t := by
    dsimp only [t]; field_simp [ne_of_gt hA_pos]
  have hX1_le : X + 1 ≤ 9 * A * t := by
    rw [hX_eq]; nlinarith only [hA, ht1]
  have hlog_le : Real.log (X + 1) ≤ Real.log 9 + Real.log A + Real.log t := by
    have h1 : Real.log (X + 1) ≤ Real.log (9 * A * t) := Real.log_le_log (by linarith) hX1_le
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (ne_of_gt hA_pos)] at h1
    exact h1
  have hlog9_lt : Real.log 9 < 3 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h9 : (9 : ℝ) < Real.exp 3 := by
      have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have := Real.log_lt_log (by norm_num) h9
    rwa [Real.log_exp] at this
  have hlogA_le : Real.log A ≤ Real.log (2 + A) := Real.log_le_log hA_pos (by linarith)
  have hlogt_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have htot : Real.log (X + 1) + 1 < 6 * t := by linarith
  have hmul : A * (Real.log (X + 1) + 1) < A * (6 * t) := mul_lt_mul_of_pos_left htot hA_pos
  linarith [show A * (6 * t) = 6 * A * t by ring]

/-! ### 5e. Contraction Quotient, Picone Grounded Bound, and Eigenvalue Assembly -/

/-- Contraction of pairwise disjoint nonempty connected blocks `B : Fin r → Finset (Fin n)`
of `Γ` into `r` terminal vertices `T ⊆ Fin m`, leaving every vertex outside `W = ⋃ B_i`
as an uncontracted singleton fiber with total incident weight `≤ 1`. -/
private theorem contractionQuotient_of_blocks {n r : ℕ}
    (Γ : SimpleGraph (Fin n))
    {wt : Fin n → Fin n → ℝ} (hwt_nn : ∀ u v, 0 ≤ wt u v) (hwt_sym : ∀ u v, wt u v = wt v u)
    (hwt_supp : ∀ u v, ¬ Γ.Adj u v → wt u v = 0)
    (hwt_deg : ∀ u, ∑ v : Fin n, wt u v ≤ 1)
    {μ : Fin n → ℝ} (hμ_nn : ∀ v, 0 ≤ μ v) {α : ℝ} (hα_nn : 0 ≤ α)
    (B : Fin r → Finset (Fin n))
    (hBne : ∀ i, (B i).Nonempty)
    (hBconn : ∀ i, (Γ.induce {v : Fin n | v ∈ B i}).Connected)
    (hBdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ (m : ℕ) (Γ' : SimpleGraph (Fin m)) (φ : Fin n → Fin m)
      (term : Fin r → Fin m) (T : Finset (Fin m))
      (w' : Fin m → Fin m → ℝ) (g' : Fin m → ℝ),
      IsContractionQuotient Γ Γ' ∧
      Function.Surjective φ ∧
      Function.Injective term ∧
      T = Finset.univ.image term ∧
      T.card = r ∧
      (∀ v i, φ v = term i ↔ v ∈ B i) ∧
      (∀ y, y ∉ T → ∃ v₀ : Fin n, ∀ v, φ v = y ↔ v = v₀) ∧
      (∀ u v, 0 ≤ w' u v) ∧
      (∀ u v, w' u v = w' v u) ∧
      (∀ u v, ¬ Γ'.Adj u v → w' u v = 0) ∧
      (∀ y, y ∉ T → ∑ x : Fin m, w' y x ≤ 1) ∧
      (∀ y, 0 ≤ g' y) ∧
      (∀ h : Fin m → ℝ, dirichletEnergy1D w' h = dirichletEnergy1D wt (fun v => h (φ v))) ∧
      (∀ h : Fin m → ℝ, ∑ y : Fin m, g' y * (h y) ^ 2 = α * ∑ v : Fin n, μ v * (h (φ v)) ^ 2) ∧
      (∀ f : Fin n → ℝ, (∀ i, ∀ u ∈ B i, ∀ v ∈ B i, f u = f v) →
        ∃ h : Fin m → ℝ, ∀ v : Fin n, h (φ v) = f v) := by
  classical
  let W : Finset (Fin n) := Finset.univ.biUnion B
  let R : Finset (Fin n) := Finset.univ \ W
  let m : ℕ := r + R.card
  let eR : Fin R.card ≃ { v : Fin n // v ∈ R } :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card { v : Fin n // v ∈ R } = R.card)).symm
  let term : Fin r → Fin m := Fin.castAdd R.card
  let φ : Fin n → Fin m := fun v =>
    if hv : v ∈ W then
      term (Classical.choose (Finset.mem_biUnion.mp hv))
    else
      Fin.natAdd r (eR.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  have hterm_inj : Function.Injective term := Fin.castAdd_injective r R.card
  have hterm_ne_natAdd : ∀ (i : Fin r) (j : Fin R.card), term i ≠ Fin.natAdd r j := by
    intro i j h
    have hv := congrArg Fin.val h
    simp only [term, Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hφ_term : ∀ v i, φ v = term i ↔ v ∈ B i := by
    intro v i
    constructor
    · intro h
      by_cases hv : v ∈ W
      · dsimp only [φ] at h
        rw [dif_pos hv] at h
        have hi : Classical.choose (Finset.mem_biUnion.mp hv) = i := hterm_inj h
        have hspec := (Classical.choose_spec (Finset.mem_biUnion.mp hv)).2
        rwa [hi] at hspec
      · dsimp only [φ] at h
        rw [dif_neg hv] at h
        exact absurd h.symm (hterm_ne_natAdd i _)
    · intro hvi
      have hvW : v ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
      dsimp only [φ]; rw [dif_pos hvW]
      have hspec := (Classical.choose_spec (Finset.mem_biUnion.mp hvW)).2
      have heq : Classical.choose (Finset.mem_biUnion.mp hvW) = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hBdisj _ _ hne) hspec hvi
      rw [heq]
  have hφ_natAdd : ∀ v (j : Fin R.card), φ v = Fin.natAdd r j ↔ v = (eR j).1 := by
    intro v j
    constructor
    · intro h
      by_cases hv : v ∈ W
      · dsimp only [φ] at h; rw [dif_pos hv] at h
        exact absurd h (hterm_ne_natAdd _ j)
      · dsimp only [φ] at h; rw [dif_neg hv] at h
        have hj : eR.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ = j :=
          Fin.natAdd_injective R.card r h
        have := congrArg eR hj
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Subtype.val this
    · intro hv
      subst hv
      have hvR : (eR j).1 ∈ R := (eR j).2
      have hvW : (eR j).1 ∉ W := (Finset.mem_sdiff.mp hvR).2
      dsimp only [φ]; rw [dif_neg hvW]
      congr 1
      have hsub : (⟨(eR j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩⟩ : { v : Fin n // v ∈ R }) =
          eR j := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
  have hφ_surj : Function.Surjective φ := by
    intro y
    by_cases hy : y.val < r
    · let i : Fin r := ⟨y.val, hy⟩
      obtain ⟨v, hv⟩ := hBne i
      refine ⟨v, ?_⟩
      rw [(hφ_term v i).mpr hv]
      exact Fin.ext (by simp [term, i])
    · let j : Fin R.card := ⟨y.val - r, by omega⟩
      refine ⟨(eR j).1, ?_⟩
      rw [(hφ_natAdd (eR j).1 j).mpr rfl]
      exact Fin.ext (by dsimp [j]; omega)
  let T : Finset (Fin m) := Finset.univ.image term
  have hT_card : T.card = r := by
    rw [Finset.card_image_of_injective _ hterm_inj, Finset.card_univ, Fintype.card_fin]
  have hnotT_sing : ∀ y, y ∉ T → ∃ v₀ : Fin n, ∀ v, φ v = y ↔ v = v₀ := by
    intro y hyT
    have hyge : ¬ y.val < r := by
      intro hlt
      apply hyT
      refine Finset.mem_image.mpr ⟨⟨y.val, hlt⟩, Finset.mem_univ _, Fin.ext (by simp [term])⟩
    let j : Fin R.card := ⟨y.val - r, by omega⟩
    have hy_eq : y = Fin.natAdd r j := Fin.ext (by dsimp [j]; omega)
    rw [hy_eq]
    exact ⟨(eR j).1, fun v => hφ_natAdd v j⟩
  let Γ' : SimpleGraph (Fin m) :=
    { Adj := fun y₁ y₂ => y₁ ≠ y₂ ∧ ∃ u v : Fin n, φ u = y₁ ∧ φ v = y₂ ∧ Γ.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hquot : IsContractionQuotient Γ Γ' := by
    refine ⟨φ, hφ_surj, ?_, fun y₁ y₂ => Iff.rfl⟩
    intro y
    by_cases hy : y ∈ T
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      have hset : ({v : Fin n | φ v = term i} : Set (Fin n)) = {v : Fin n | v ∈ B i} := by
        ext v; exact hφ_term v i
      rw [hset]
      exact hBconn i
    · obtain ⟨v₀, hv₀⟩ := hnotT_sing y hy
      refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨v₀, (hv₀ v₀).mpr rfl⟩⟩
      have ha : a.1 = v₀ := (hv₀ a.1).mp a.2
      have hb : b.1 = v₀ := (hv₀ b.1).mp b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      rw [hab]
  let fib : Fin m → Finset (Fin n) := fun y => Finset.univ.filter (fun v => φ v = y)
  let w' : Fin m → Fin m → ℝ := fun y₁ y₂ =>
    if y₁ = y₂ then 0 else ∑ u ∈ fib y₁, ∑ v ∈ fib y₂, wt u v
  let g' : Fin m → ℝ := fun y => α * ∑ u ∈ fib y, μ u
  have hw'_nn : ∀ y₁ y₂, 0 ≤ w' y₁ y₂ := by
    intro y₁ y₂; dsimp only [w']
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hwt_nn _ _
  have hw'_sym : ∀ y₁ y₂, w' y₁ y₂ = w' y₂ y₁ := by
    intro y₁ y₂; dsimp only [w']
    by_cases h : y₁ = y₂
    · simp [h]
    · have h' : y₂ ≠ y₁ := Ne.symm h
      rw [if_neg h, if_neg h', Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hwt_sym u v
  have hw'_supp : ∀ y₁ y₂, ¬ Γ'.Adj y₁ y₂ → w' y₁ y₂ = 0 := by
    intro y₁ y₂ hnadj
    dsimp only [w']
    by_cases h : y₁ = y₂
    · exact if_pos h
    · rw [if_neg h]
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v hv
      have hu' : φ u = y₁ := (Finset.mem_filter.mp hu).2
      have hv' : φ v = y₂ := (Finset.mem_filter.mp hv).2
      apply hwt_supp u v
      intro hadj
      exact hnadj ⟨h, u, v, hu', hv', hadj⟩
  have hw'_deg : ∀ y, y ∉ T → ∑ x : Fin m, w' y x ≤ 1 := by
    intro y hyT
    obtain ⟨v₀, hv₀⟩ := hnotT_sing y hyT
    have hfib_y : fib y = {v₀} := by
      ext v; simp [fib, hv₀]
    have hle : ∑ x : Fin m, w' y x ≤ ∑ x : Fin m, ∑ v ∈ fib x, wt v₀ v := by
      apply Finset.sum_le_sum; intro x _
      dsimp only [w']
      split_ifs
      · exact Finset.sum_nonneg fun v _ => hwt_nn v₀ v
      · rw [hfib_y, Finset.sum_singleton]
    have hpart : ∑ x : Fin m, ∑ v ∈ fib x, wt v₀ v = ∑ v : Fin n, wt v₀ v := by
      exact Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (φ v)) _
    exact hle.trans (hpart.le.trans (hwt_deg v₀))
  have hg'_nn : ∀ y, 0 ≤ g' y := fun y =>
    mul_nonneg hα_nn (Finset.sum_nonneg fun u _ => hμ_nn u)
  have hE_eq : ∀ h : Fin m → ℝ,
      dirichletEnergy1D w' h = dirichletEnergy1D wt (fun v => h (φ v)) := by
    intro h
    unfold dirichletEnergy1D
    congr 1
    have h1 : ∑ u : Fin n, ∑ v : Fin n, wt u v * (h (φ u) - h (φ v)) ^ 2 =
        ∑ y₁ : Fin m, ∑ u ∈ fib y₁, ∑ y₂ : Fin m, ∑ v ∈ fib y₂, wt u v * (h (φ u) - h (φ v)) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro y₁ _
      apply Finset.sum_congr rfl; intro u _
      exact (Finset.sum_fiberwise_of_maps_to (g := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) _).symm
    rw [h1]
    apply Finset.sum_congr rfl; intro y₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₂ _
    by_cases h12 : y₁ = y₂
    · subst h12
      simp only [w', ↓reduceIte, zero_mul]
      symm
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      rw [hu', hv', sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    · simp only [w', if_neg h12, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u hu
      apply Finset.sum_congr rfl; intro v hv
      rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
  have hG_eq : ∀ h : Fin m → ℝ,
      ∑ y : Fin m, g' y * (h y) ^ 2 = α * ∑ v : Fin n, μ v * (h (φ v)) ^ 2 := by
    intro h
    have h1 : ∑ v : Fin n, μ v * (h (φ v)) ^ 2 =
        ∑ y : Fin m, ∑ v ∈ fib y, μ v * (h (φ v)) ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (g := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) _).symm
    rw [h1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    dsimp only [g']
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  have hdesc : ∀ f : Fin n → ℝ, (∀ i, ∀ u ∈ B i, ∀ v ∈ B i, f u = f v) →
      ∃ h : Fin m → ℝ, ∀ v : Fin n, h (φ v) = f v := by
    intro f hf
    refine ⟨fun y => f (Classical.choose (hφ_surj y)), fun v => ?_⟩
    set u := Classical.choose (hφ_surj (φ v))
    have hu : φ u = φ v := Classical.choose_spec (hφ_surj (φ v))
    by_cases hy : φ v ∈ T
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      have hvB : v ∈ B i := (hφ_term v i).mp hi.symm
      have huB : u ∈ B i := (hφ_term u i).mp (hu.trans hi.symm)
      exact hf i u huB v hvB
    · obtain ⟨v₀, hv₀⟩ := hnotT_sing (φ v) hy
      have hv1 : v = v₀ := (hv₀ v).mp rfl
      have hu1 : u = v₀ := (hv₀ u).mp hu
      change f u = f v
      rw [hu1, hv1]
  exact ⟨m, Γ', φ, term, T, w', g', hquot, hφ_surj, hterm_inj, rfl, hT_card,
    hφ_term, hnotT_sing, hw'_nn, hw'_sym, hw'_supp, hw'_deg, hg'_nn, hE_eq, hG_eq, hdesc⟩

/-- **Picone Grounded Lower Bound**: if `H₁ : Fin m → [0, 1]` equals `1` on `T` and satisfies
the grounded harmonic equation `∑_u w v u (H₁ v - H₁ u) + g v * H₁ v = 0` for all `v ∉ T`,
on a connected weighted graph `w` with `T.Nonempty`, then `H₁ v > 0` everywhere and for EVERY
function `h : Fin m → ℝ`,
`∑_{t ∈ T} κ_t * (h t)^2 ≤ dirichletEnergy1D w h + ∑_v g v * (h v)^2`,
where `κ_t := ∑_u w t u * (1 - H₁ u) + g t`. -/
private theorem picone_grounded_lower_bound {m : ℕ}
    {w : Fin m → Fin m → ℝ} (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (hconn : ∀ d : Fin m → ℝ, dirichletEnergy1D w d = 0 → ∀ u v : Fin m, d u = d v)
    {g : Fin m → ℝ} (hg_nn : ∀ v, 0 ≤ g v)
    (T : Finset (Fin m)) (hT_ne : T.Nonempty)
    (H₁ : Fin m → ℝ) (hH₁_nn : ∀ v, 0 ≤ H₁ v)
    (hH₁_T : ∀ t ∈ T, H₁ t = 1)
    (hH₁_harm : ∀ v ∉ T, (∑ u : Fin m, w v u * (H₁ v - H₁ u)) + g v * H₁ v = 0)
    (h : Fin m → ℝ) :
    ∑ t ∈ T, ((∑ u : Fin m, w t u * (1 - H₁ u)) + g t) * (h t) ^ 2 ≤
      dirichletEnergy1D w h + ∑ v : Fin m, g v * (h v) ^ 2 := by
  classical
  -- Step 1: `H₁ v > 0` for all `v` (by connectedness of `w` and `H₁ = 1` on `T`).
  have hH₁_pos : ∀ v : Fin m, 0 < H₁ v := by
    let d : Fin m → ℝ := fun v => if H₁ v = 0 then 0 else 1
    have hzero_prop : ∀ u v : Fin m, 0 < w u v → H₁ u = 0 → H₁ v = 0 := by
      intro u v hwuv hHu
      have huT : u ∉ T := fun h => by linarith [hH₁_T u h]
      have hharm := hH₁_harm u huT
      rw [hHu, mul_zero, add_zero] at hharm
      have hsum0 : ∑ y : Fin m, w u y * H₁ y = 0 := by
        have : ∑ y : Fin m, w u y * (0 - H₁ y) = -(∑ y : Fin m, w u y * H₁ y) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => mul_nonneg (hw_nn u y) (hH₁_nn y))).mp hsum0 v (Finset.mem_univ v)
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwuv)
    have hd_E : dirichletEnergy1D w d = 0 := by
      unfold dirichletEnergy1D
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      rcases eq_or_lt_of_le (hw_nn u v) with hw0 | hwpos
      · rw [← hw0, zero_mul]
      · by_cases hHu : H₁ u = 0
        · have hHv := hzero_prop u v hwpos hHu
          simp [d, hHu, hHv]
        · have hHv : H₁ v ≠ 0 := fun hv0 => hHu (hzero_prop v u (hw_sym u v ▸ hwpos) hv0)
          simp [d, hHu, hHv]
    obtain ⟨t₀, ht₀⟩ := hT_ne
    intro v
    have hconst := hconn d hd_E v t₀
    have ht0_ne : H₁ t₀ ≠ 0 := by rw [hH₁_T t₀ ht₀]; norm_num
    have hd_t0 : d t₀ = 1 := if_neg ht0_ne
    rw [hd_t0] at hconst
    have hHv_ne : H₁ v ≠ 0 := by
      intro h0; simp [d, h0] at hconst
    exact lt_of_le_of_ne (hH₁_nn v) hHv_ne.symm
  -- Step 2: Pointwise Picone inequality `(a²/p - b²/q) * (p - q) ≤ (a - b)²`.
  let q : Fin m → ℝ := fun v => (h v) ^ 2 / H₁ v
  have hpicone : ∀ u v : Fin m, (q u - q v) * (H₁ u - H₁ v) ≤ (h u - h v) ^ 2 := by
    intro u v
    have hpu : 0 < H₁ u := hH₁_pos u
    have hpv : 0 < H₁ v := hH₁_pos v
    have hdiff : (h u - h v) ^ 2 - (q u - q v) * (H₁ u - H₁ v) =
        (h u * H₁ v - h v * H₁ u) ^ 2 / (H₁ u * H₁ v) := by
      dsimp only [q]
      field_simp [ne_of_gt hpu, ne_of_gt hpv]
      ring
    have hnn : 0 ≤ (h u * H₁ v - h v * H₁ u) ^ 2 / (H₁ u * H₁ v) :=
      div_nonneg (sq_nonneg _) (mul_pos hpu hpv).le
    linarith
  -- Step 3: Sum over edges and apply `sum_by_parts_symm`.
  have hbilin_le : (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, w u v * (q u - q v) * (H₁ u - H₁ v) ≤
      dirichletEnergy1D w h := by
    unfold dirichletEnergy1D
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    have h1 := mul_le_mul_of_nonneg_left (hpicone u v) (hw_nn u v)
    linarith
  rw [sum_by_parts_symm hw_sym q H₁] at hbilin_le
  have hsplit_L : ∑ v : Fin m, q v * ∑ u : Fin m, w v u * (H₁ v - H₁ u) =
      (∑ t ∈ T, (h t) ^ 2 * ∑ u : Fin m, w t u * (1 - H₁ u)) -
        ∑ v ∈ Finset.univ \ T, g v * (h v) ^ 2 := by
    have hpart : ∑ v : Fin m, q v * ∑ u : Fin m, w v u * (H₁ v - H₁ u) =
        (∑ v ∈ T, q v * ∑ u : Fin m, w v u * (H₁ v - H₁ u)) +
          ∑ v ∈ Finset.univ \ T, q v * ∑ u : Fin m, w v u * (H₁ v - H₁ u) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ T)]
    rw [hpart, sub_eq_add_neg]
    congr 1
    · apply Finset.sum_congr rfl; intro t ht
      simp only [q, hH₁_T t ht, div_one]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro v hv
      have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
      have hharm : ∑ u : Fin m, w v u * (H₁ v - H₁ u) = -(g v * H₁ v) := by
        linarith [hH₁_harm v hvT]
      rw [hharm]
      dsimp only [q]
      field_simp [ne_of_gt (hH₁_pos v)]
  have hsplit_G : ∑ v : Fin m, g v * (h v) ^ 2 =
      (∑ t ∈ T, g t * (h t) ^ 2) + ∑ v ∈ Finset.univ \ T, g v * (h v) ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  have hLHS_eq : ∑ t ∈ T, ((∑ u : Fin m, w t u * (1 - H₁ u)) + g t) * (h t) ^ 2 =
      (∑ t ∈ T, (h t) ^ 2 * ∑ u : Fin m, w t u * (1 - H₁ u)) + ∑ t ∈ T, g t * (h t) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- **Schur Complement Laplacian Representation & Component Sum Bound**:
for the ungrounded harmonic extension operator `U` on a connected weighted graph `w` with
terminal set `T`, the Schur complement `S₀(x) := E_w(U x)` is a nonnegative Laplacian form
on `T`, so for any pairwise disjoint subsets `T_j ⊆ T` and weights `a_j ∈ [-1, 1]`,
`S₀(∑_j a_j 1_{T_j}) ≤ 2 ∑_j S₀(1_{T_j})`. -/
private theorem schur_laplacian_component_bound {m k : ℕ}
    {w : Fin m → Fin m → ℝ} (hw_nn : ∀ u v, 0 ≤ w u v) (hw_sym : ∀ u v, w u v = w v u)
    (T : Finset (Fin m))
    (U : (Fin m → ℝ) → Fin m → ℝ)
    (hU_bdry : ∀ x, ∀ t ∈ T, U x t = x t)
    (hU_harm : ∀ x, ∀ v ∉ T, ∑ u : Fin m, w v u * (U x v - U x u) = 0)
    (hU_add : ∀ x y v, U (fun t => x t + y t) v = U x v + U y v)
    (hU_smul : ∀ (c : ℝ) x v, U (fun t => c * x t) v = c * U x v)
    (hU_one : ∀ v, U (fun _ => 1) v = 1)
    (hU_ext : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t = y t) → U x = U y)
    (hU_nn : ∀ x : Fin m → ℝ, (∀ t ∈ T, 0 ≤ x t) → ∀ v, 0 ≤ U x v)
    (Tj : Fin k → Finset (Fin m))
    (hTj_sub : ∀ j, Tj j ⊆ T)
    (hTj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Tj j₁) (Tj j₂))
    (a : Fin k → ℝ) (ha : ∀ j, -1 ≤ a j ∧ a j ≤ 1) :
    let indT : Fin k → Fin m → ℝ := fun j v => if v ∈ Tj j then 1 else 0
    let x : Fin m → ℝ := fun v => ∑ j : Fin k, a j * indT j v
    dirichletEnergy1D w (U x) ≤ 2 * ∑ j : Fin k, dirichletEnergy1D w (U (indT j)) := by
  classical
  let eVert : Fin m → Fin m → ℝ := fun t v => if v = t then 1 else 0
  let L : Fin m → Fin m → ℝ := fun t₁ t₂ =>
    if t₁ = t₂ then 0 else -(dirichletBilin w (U (eVert t₁)) (U (eVert t₂)))
  -- Bilinear form `dirichletBilin w (U y) (U z) = ∑_{t ∈ T} y t * ∑_u w t u (U z t - U z u)`.
  have hB_eq' : ∀ y z : Fin m → ℝ,
      dirichletBilin w (U y) (U z) = ∑ t ∈ T, y t * ∑ u : Fin m, w t u * (U z t - U z u) := by
    intro y z
    unfold dirichletBilin
    rw [sum_by_parts_symm hw_sym (U y) (U z)]
    have hsub : ∑ v : Fin m, U y v * ∑ u : Fin m, w v u * (U z v - U z u) =
        ∑ t ∈ T, U y t * ∑ u : Fin m, w t u * (U z t - U z u) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ T)
      intro v _ hvT; rw [hU_harm z v hvT, mul_zero]
    rw [hsub]
    exact Finset.sum_congr rfl fun t ht => by rw [hU_bdry y t ht]
  have hL_nn : ∀ t₁ ∈ T, ∀ t₂ ∈ T, 0 ≤ L t₁ t₂ := by
    intro t₁ ht₁ t₂ ht₂
    dsimp only [L]
    split_ifs with h12
    · exact le_rfl
    · rw [neg_nonneg, hB_eq']
      rw [Finset.sum_eq_single t₁]
      · simp only [eVert, ↓reduceIte, one_mul]
        rw [hU_bdry (eVert t₂) t₁ ht₁]
        have h0 : eVert t₂ t₁ = 0 := if_neg h12
        rw [h0]
        have hle : ∑ u : Fin m, w t₁ u * (0 - U (eVert t₂) u) ≤ 0 :=
          Finset.sum_nonpos fun u _ => by
            have hu_nn : 0 ≤ U (eVert t₂) u := hU_nn (eVert t₂) (fun s _ => by
              dsimp [eVert]; split_ifs <;> norm_num) u
            nlinarith [hw_nn t₁ u]
        exact hle
      · intro t _ htt₁; simp [eVert, htt₁]
      · intro h; exact absurd ht₁ h
  have hL_sym : ∀ t₁ t₂, L t₁ t₂ = L t₂ t₁ := by
    intro t₁ t₂; dsimp only [L]
    by_cases h : t₁ = t₂
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h)]
      congr 1; unfold dirichletBilin; congr 1
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _; ring
  have hU_sum : ∀ (s : Finset (Fin m)) (g : Fin m → Fin m → ℝ) (v : Fin m),
      U (fun y => ∑ t ∈ s, g t y) v = ∑ t ∈ s, U (g t) v := by
    intro s g v
    induction s using Finset.induction_on with
    | empty =>
      have h0 := hU_smul 0 (fun _ => 1) v
      simpa using h0
    | @insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      rw [hU_add (g t) (fun y => ∑ t' ∈ s, g t' y) v, ih]
  -- Exact Laplacian representation: for EVERY `y : Fin m → ℝ`,
  -- `dirichletEnergy1D w (U y) = (1 / 2) * ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁ - y t₂)^2`!
  have hS0_lap : ∀ y : Fin m → ℝ,
      dirichletEnergy1D w (U y) =
        (1 / 2 : ℝ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁ - y t₂) ^ 2 := by
    intro y
    -- First expand `U y = ∑_{t ∈ T} y t * U (eVert t)`.
    have hUy_exp : ∀ v : Fin m, U y v = ∑ t ∈ T, y t * U (eVert t) v := by
      intro v
      have hT_eq : ∀ s ∈ T, y s = ∑ t ∈ T, y t * eVert t s := by
        intro s hs
        rw [Finset.sum_eq_single s]
        · simp [eVert]
        · intro t _ hts; simp [eVert, Ne.symm hts]
        · intro h; exact absurd hs h
      rw [hU_ext y (fun s => ∑ t ∈ T, y t * eVert t s) hT_eq]
      rw [hU_sum T (fun t s => y t * eVert t s) v]
      exact Finset.sum_congr rfl fun t _ => hU_smul (y t) (eVert t) v
    -- Compute `dirichletEnergy1D w (U y) = ∑_{t₁, t₂ ∈ T} y t₁ * y t₂ * B(t₁, t₂)`.
    have hE_bilin : dirichletEnergy1D w (U y) =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, y t₁ * y t₂ * dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) := by
      have h1 : dirichletEnergy1D w (U y) = dirichletBilin w (U y) (U y) := by
        unfold dirichletEnergy1D dirichletBilin; congr 1
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; ring
      rw [h1, hB_eq']
      apply Finset.sum_congr rfl; intro t₁ ht₁
      have hinner : ∑ u : Fin m, w t₁ u * (U y t₁ - U y u) =
          ∑ t₂ ∈ T, y t₂ * dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) := by
        have hstep1 : ∀ u : Fin m, w t₁ u * (U y t₁ - U y u) =
            ∑ t₂ ∈ T, y t₂ * (w t₁ u * (U (eVert t₂) t₁ - U (eVert t₂) u)) := by
          intro u
          rw [hUy_exp t₁, hUy_exp u, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t₂ _ => by ring
        rw [Finset.sum_congr rfl (fun u _ => hstep1 u), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t₂ _
        rw [← Finset.mul_sum]
        congr 1
        symm
        rw [hB_eq']
        rw [Finset.sum_eq_single t₁]
        · simp [eVert]
        · intro t _ htt₁; simp [eVert, htt₁]
        · intro h; exact absurd ht₁ h
      rw [hinner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t₂ _ => by ring
    -- Row sum `∑_{t₂ ∈ T} B(t₁, t₂) = 0`, hence `B(t₁, t₁) = ∑_{t₂ ∈ T} L t₁ t₂`.
    have hrow : ∀ t₁ ∈ T,
        dirichletBilin w (U (eVert t₁)) (U (eVert t₁)) = ∑ t₂ ∈ T, L t₁ t₂ := by
      intro t₁ ht₁
      have hsum0 : ∑ t₂ ∈ T, dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) = 0 := by
        have h1 : ∀ t₂ : Fin m,
            dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) =
              ∑ u : Fin m, w t₁ u * (U (eVert t₂) t₁ - U (eVert t₂) u) := by
          intro t₂; rw [hB_eq', Finset.sum_eq_single t₁]
          · simp [eVert]
          · intro t _ htt₁; simp [eVert, htt₁]
          · intro h; exact absurd ht₁ h
        rw [Finset.sum_congr rfl (fun t₂ _ => h1 t₂), Finset.sum_comm]
        apply Finset.sum_eq_zero; intro u _
        have hsum_one : ∀ v : Fin m, ∑ t₂ ∈ T, U (eVert t₂) v = 1 := by
          intro v
          rw [← hU_sum T eVert v]
          have hT1 : ∀ s ∈ T, (∑ t₂ ∈ T, eVert t₂ s) = (1 : ℝ) := by
            intro s hs
            rw [Finset.sum_eq_single s]
            · simp [eVert]
            · intro t₂ _ ht₂; simp [eVert, Ne.symm ht₂]
            · intro h; exact absurd hs h
          rw [hU_ext (fun s => ∑ t₂ ∈ T, eVert t₂ s) (fun _ => 1) hT1]
          exact hU_one v
        have hsub : ∑ t₂ ∈ T, w t₁ u * (U (eVert t₂) t₁ - U (eVert t₂) u) =
            w t₁ u * ((∑ t₂ ∈ T, U (eVert t₂) t₁) - (∑ t₂ ∈ T, U (eVert t₂) u)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [hsub, hsum_one t₁, hsum_one u, sub_self, mul_zero]
      have hsplit : ∑ t₂ ∈ T, dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) =
          dirichletBilin w (U (eVert t₁)) (U (eVert t₁)) - ∑ t₂ ∈ T, L t₁ t₂ := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        have hadd : dirichletBilin w (U (eVert t₁)) (U (eVert t₁)) =
            ∑ t₂ ∈ T, if t₁ = t₂ then dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) else 0 := by
          rw [Finset.sum_eq_single t₁]
          · simp
          · intro t₂ _ h2; simp [Ne.symm h2]
          · intro h; exact absurd ht₁ h
        rw [hadd, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t₂ _
        dsimp only [L]
        split_ifs <;> ring
      linarith
    -- Now expand `(1/2) ∑_{t₁, t₂ ∈ T} L t₁ t₂ (y t₁ - y t₂)²`!
    have hexpand : (1 / 2 : ℝ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁ - y t₂) ^ 2 =
        (∑ t₁ ∈ T, (y t₁) ^ 2 * ∑ t₂ ∈ T, L t₁ t₂) -
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * y t₁ * y t₂ := by
      have hterm : ∀ t₁ t₂ : Fin m,
          L t₁ t₂ * (y t₁ - y t₂) ^ 2 =
            L t₁ t₂ * (y t₁) ^ 2 + L t₁ t₂ * (y t₂) ^ 2 - 2 * (L t₁ t₂ * y t₁ * y t₂) := by
        intro t₁ t₂; ring
      have hsym_sq : ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₂) ^ 2 =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t₁ _
        apply Finset.sum_congr rfl; intro t₂ _
        rw [hL_sym t₂ t₁]
      have hfac : ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁) ^ 2 =
          ∑ t₁ ∈ T, (y t₁) ^ 2 * ∑ t₂ ∈ T, L t₁ t₂ := by
        apply Finset.sum_congr rfl; intro t₁ _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t₂ _ => by ring
      calc
        (1 / 2 : ℝ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁ - y t₂) ^ 2
            = (1 / 2 : ℝ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T,
                (L t₁ t₂ * (y t₁) ^ 2 + L t₁ t₂ * (y t₂) ^ 2 - 2 * (L t₁ t₂ * y t₁ * y t₂)) := by
              congr 1; apply Finset.sum_congr rfl; intro t₁ _
              exact Finset.sum_congr rfl fun t₂ _ => hterm t₁ t₂
        _ = (1 / 2 : ℝ) * ((∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₁) ^ 2) +
              (∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (y t₂) ^ 2) -
              2 * ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * y t₁ * y t₂) := by
              congr 1
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ t₁ ∈ T, (y t₁) ^ 2 * ∑ t₂ ∈ T, L t₁ t₂) -
              ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * y t₁ * y t₂ := by
              rw [hsym_sq, hfac]; ring
    rw [hexpand, hE_bilin]
    have hdiag_split : ∑ t₁ ∈ T, ∑ t₂ ∈ T, y t₁ * y t₂ * dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) =
        (∑ t₁ ∈ T, (y t₁) ^ 2 * dirichletBilin w (U (eVert t₁)) (U (eVert t₁))) -
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * y t₁ * y t₂ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t₁ ht₁
      rw [← Finset.sum_neg_distrib]
      have h1 : (y t₁) ^ 2 * dirichletBilin w (U (eVert t₁)) (U (eVert t₁)) =
          ∑ t₂ ∈ T, if t₁ = t₂ then (y t₁) ^ 2 * dirichletBilin w (U (eVert t₁)) (U (eVert t₂)) else 0 := by
        rw [Finset.sum_eq_single t₁]
        · simp
        · intro t₂ _ h2; simp [Ne.symm h2]
        · intro h; exact absurd ht₁ h
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t₂ _
      dsimp only [L]
      split_ifs with h12
      · subst h12; ring
      · ring
    rw [hdiag_split]
    congr 1
    exact Finset.sum_congr rfl fun t₁ ht₁ => by rw [hrow t₁ ht₁]
  -- Now apply `hS0_lap` to `x` and each `indT j`!
  dsimp only
  let indT : Fin k → Fin m → ℝ := fun j v => if v ∈ Tj j then 1 else 0
  let x : Fin m → ℝ := fun v => ∑ j : Fin k, a j * indT j v
  rw [hS0_lap x]
  have hrhs : 2 * ∑ j : Fin k, dirichletEnergy1D w (U (indT j)) =
      (1 / 2 : ℝ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T,
        L t₁ t₂ * (2 * ∑ j : Fin k, (indT j t₁ - indT j t₂) ^ 2) := by
    have h1 : ∑ j : Fin k, dirichletEnergy1D w (U (indT j)) =
        ∑ j : Fin k, (1 / 2 : ℝ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (indT j t₁ - indT j t₂) ^ 2 :=
      Finset.sum_congr rfl fun j _ => hS0_lap (indT j)
    rw [h1, ← Finset.mul_sum]
    have h2 : ∑ j : Fin k, ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * (indT j t₁ - indT j t₂) ^ 2 =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, L t₁ t₂ * ∑ j : Fin k, (indT j t₁ - indT j t₂) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t₂ _
      rw [← Finset.mul_sum]
    rw [h2, ← mul_assoc, mul_comm (2 : ℝ) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro t₁ _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₂ _ => by ring
  rw [hrhs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro t₁ ht₁
  apply Finset.sum_le_sum; intro t₂ ht₂
  apply mul_le_mul_of_nonneg_left _ (hL_nn t₁ ht₁ t₂ ht₂)
  -- Pointwise check: `(x t₁ - x t₂)^2 ≤ 2 * ∑ j, (indT j t₁ - indT j t₂)^2`!
  have hval : ∀ t : Fin m,
      (∃ j₀ : Fin k, t ∈ Tj j₀ ∧ x t = a j₀ ∧ ∀ j, indT j t = if j = j₀ then 1 else 0) ∨
      ((∀ j, t ∉ Tj j) ∧ x t = 0 ∧ ∀ j, indT j t = 0) := by
    intro t
    by_cases hex : ∃ j₀ : Fin k, t ∈ Tj j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      left
      refine ⟨j₀, hj₀, ?_, ?_⟩
      · dsimp only [x]
        rw [Finset.sum_eq_single j₀]
        · simp [indT, hj₀]
        · intro j _ hne
          have hnot : t ∉ Tj j := Finset.disjoint_left.mp (hTj_disj j₀ j hne.symm) hj₀
          simp [indT, hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j
        by_cases hjj : j = j₀
        · subst hjj; simp [indT, hj₀]
        · have hnot : t ∉ Tj j := Finset.disjoint_left.mp (hTj_disj j₀ j (Ne.symm hjj)) hj₀
          simp [indT, hnot, hjj]
    · push Not at hex
      right
      refine ⟨hex, ?_, fun j => by simp [indT, hex j]⟩
      dsimp only [x]; apply Finset.sum_eq_zero; intro j _; simp [indT, hex j]
  rcases hval t₁ with ⟨j₁, _, hx1, hi1⟩ | ⟨_, hx1, hi1⟩ <;>
    rcases hval t₂ with ⟨j₂, _, hx2, hi2⟩ | ⟨_, hx2, hi2⟩
  · rw [hx1, hx2]
    by_cases h12 : j₁ = j₂
    · subst h12; rw [sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hsum_ge : (2 : ℝ) ≤ ∑ j : Fin k, (indT j t₁ - indT j t₂) ^ 2 := by
        have hsub : ({j₁, j₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (indT j t₁ - indT j t₂) ^ 2)
          hsub (fun j _ _ => sq_nonneg _)
        rw [Finset.sum_pair h12] at hle
        rw [hi1 j₁, hi2 j₁, hi1 j₂, hi2 j₂] at hle
        simp only [↓reduceIte, if_neg h12, if_neg (Ne.symm h12)] at hle
        norm_num at hle; exact hle
      have ha1 := ha j₁; have ha2 := ha j₂
      nlinarith only [ha1, ha2, hsum_ge]
  · rw [hx1, hx2, sub_zero]
    have hsum_ge : (1 : ℝ) ≤ ∑ j : Fin k, (indT j t₁ - indT j t₂) ^ 2 := by
      have hle := Finset.single_le_sum (f := fun j => (indT j t₁ - indT j t₂) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j₁)
      rw [hi1 j₁, hi2 j₁] at hle; simp at hle; exact hle
    have ha1 := ha j₁
    nlinarith only [ha1, hsum_ge]
  · rw [hx1, hx2, zero_sub, neg_sq]
    have hsum_ge : (1 : ℝ) ≤ ∑ j : Fin k, (indT j t₁ - indT j t₂) ^ 2 := by
      have hle := Finset.single_le_sum (f := fun j => (indT j t₁ - indT j t₂) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j₂)
      rw [hi1 j₂, hi2 j₂] at hle; simp at hle; exact hle
    have ha2 := ha j₂
    nlinarith only [ha2, hsum_ge]
  · rw [hx1, hx2, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 2-Lipschitz cutoff `φcut(z) = min 1 (max 0 (2 (z - 1/4)))` used to isolate each block
`B i` of a connected capacity chain from all other blocks `B j` (`j ≠ i`). -/
private noncomputable def cutoff2Lip (z : ℝ) : ℝ :=
  min 1 (max 0 (2 * (z - 1 / 4)))

private theorem cutoff2Lip_lip (z₁ z₂ : ℝ) :
    (cutoff2Lip z₁ - cutoff2Lip z₂) ^ 2 ≤ 4 * (z₁ - z₂) ^ 2 := by
  have h1 : |min (1 : ℝ) (max 0 (2 * (z₁ - 1 / 4))) - min 1 (max 0 (2 * (z₂ - 1 / 4)))| ≤
      |max (0 : ℝ) (2 * (z₁ - 1 / 4)) - max 0 (2 * (z₂ - 1 / 4))| := by
    set a := max (0 : ℝ) (2 * (z₁ - 1 / 4))
    set b := max (0 : ℝ) (2 * (z₂ - 1 / 4))
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · simp only [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (by linarith : 0 ≤ a - b)]; linarith
    · simp only [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonpos (by linarith : a - b ≤ 0)]; linarith
    · simp [min_eq_right ha, min_eq_right hb]
  have h2 : |max (0 : ℝ) (2 * (z₁ - 1 / 4)) - max 0 (2 * (z₂ - 1 / 4))| ≤
      |2 * (z₁ - 1 / 4) - 2 * (z₂ - 1 / 4)| := by
    set a := 2 * (z₁ - 1 / 4)
    set b := 2 * (z₂ - 1 / 4)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · simp only [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith : 0 ≤ a - b)]; linarith
    · simp only [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith : a - b ≤ 0)]; linarith
    · simp [max_eq_left ha, max_eq_left hb]
  have h3 : |2 * (z₁ - 1 / 4) - 2 * (z₂ - 1 / 4)| = 2 * |z₁ - z₂| := by
    rw [show 2 * (z₁ - 1 / 4) - 2 * (z₂ - 1 / 4) = 2 * (z₁ - z₂) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have habs : |cutoff2Lip z₁ - cutoff2Lip z₂| ≤ 2 * |z₁ - z₂| := h1.trans (h2.trans_eq h3)
  have hsq : |cutoff2Lip z₁ - cutoff2Lip z₂| ^ 2 ≤ (2 * |z₁ - z₂|) ^ 2 := by
    nlinarith only [habs, abs_nonneg (cutoff2Lip z₁ - cutoff2Lip z₂), abs_nonneg (z₁ - z₂)]
  rw [sq_abs, mul_pow, sq_abs] at hsq
  linarith

private theorem cutoff2Lip_sq_le (z : ℝ) : (cutoff2Lip z) ^ 2 ≤ 4 * z ^ 2 := by
  have h0 : 0 ≤ cutoff2Lip z := le_min (by norm_num) (le_max_left _ _)
  rcases le_total z (1 / 4) with hz | hz
  · have : cutoff2Lip z = 0 := by
      unfold cutoff2Lip
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    rw [this, zero_pow (by norm_num : 2 ≠ 0)]; positivity
  · have hle : cutoff2Lip z ≤ 2 * z := by
      unfold cutoff2Lip
      have h1 : min 1 (max 0 (2 * (z - 1 / 4))) ≤ max 0 (2 * (z - 1 / 4)) := min_le_right _ _
      have h2 : max 0 (2 * (z - 1 / 4)) ≤ 2 * z := max_le (by linarith) (by linarith)
      exact h1.trans h2
    nlinarith only [h0, hle]

/-- Terminal charge and Schur diagonal upper bounds from a connected capacity chain:
for each terminal `term i`, both `κ (term i) ≤ 16` and `S₀(e_{term i}) ≤ 16`, and
`∑ t ∈ T, S₀(e_t) ≤ 4 * cap(W)`. -/
private theorem capacity_chain_terminal_bounds {n r m : ℕ}
    {wt : Fin n → Fin n → ℝ} (hwt_nn : ∀ u v, 0 ≤ wt u v)
    {μ : Fin n → ℝ} (hμ_pos : ∀ v, 0 < μ v) {α : ℝ} (hα_pos : 0 < α)
    (B : Fin r → Finset (Fin n)) (hBne : ∀ i, (B i).Nonempty)
    (hchain : ∀ i : Fin r,
      let Wi := (Finset.univ.filter (fun j : Fin r => j.val < i.val)).biUnion B
      let Wi1 := Wi ∪ B i
      1 ≤ groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ∧
      groundedCap wt μ α Wi1 - groundedCap wt μ α Wi ≤ 4 ∧
      ∃ f : Fin n → ℝ,
        (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ (∀ u ∈ Wi, f u = 1) ∧
        groundedEnergy wt μ α f = groundedCap wt μ α Wi ∧
        (∀ g : Fin n → ℝ, (∀ u ∈ Wi, g u = 1) → groundedEnergy wt μ α f ≤ groundedEnergy wt μ α g) ∧
        (∀ v ∈ B i, f v < 1 / 4))
    (φ : Fin n → Fin m) (term : Fin r → Fin m) (T : Finset (Fin m))
    (hterm_inj : Function.Injective term) (hT_eq : T = Finset.univ.image term)
    (hφ_term : ∀ v i, φ v = term i ↔ v ∈ B i)
    {w' : Fin m → Fin m → ℝ} {g' : Fin m → ℝ}
    (hg'_nn : ∀ y, 0 ≤ g' y)
    (hE_eq : ∀ h : Fin m → ℝ, dirichletEnergy1D w' h = dirichletEnergy1D wt (fun v => h (φ v)))
    (hG_eq : ∀ h : Fin m → ℝ, ∑ y : Fin m, g' y * (h y) ^ 2 = α * ∑ v : Fin n, μ v * (h (φ v)) ^ 2)
    (hdesc : ∀ f : Fin n → ℝ, (∀ i, ∀ u ∈ B i, ∀ v ∈ B i, f u = f v) →
      ∃ h : Fin m → ℝ, ∀ v : Fin n, h (φ v) = f v)
    (κ : Fin m → ℝ)
    (hpicone : ∀ h : Fin m → ℝ,
      ∑ t ∈ T, κ t * (h t) ^ 2 ≤ dirichletEnergy1D w' h + ∑ y : Fin m, g' y * (h y) ^ 2)
    (U : (Fin m → ℝ) → Fin m → ℝ)
    (hU_min : ∀ x h : Fin m → ℝ, (∀ t ∈ T, h t = x t) →
      dirichletEnergy1D w' (U x) ≤ dirichletEnergy1D w' h) :
    let eVert : Fin m → Fin m → ℝ := fun t v => if v = t then 1 else 0
    (∀ t ∈ T, κ t ≤ 16) ∧
    (∀ t ∈ T, dirichletEnergy1D w' (U (eVert t)) ≤ 16) ∧
    (∑ t ∈ T, dirichletEnergy1D w' (U (eVert t)) ≤ 4 * groundedCap wt μ α (Finset.univ.biUnion B)) := by
  classical
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => le_of_lt (hμ_pos v)
  have hα_nn : 0 ≤ α := le_of_lt hα_pos
  let eVert : Fin m → Fin m → ℝ := fun t v => if v = t then 1 else 0
  let Wk : ℕ → Finset (Fin n) := fun k =>
    (Finset.univ.filter (fun j : Fin r => j.val < k)).biUnion B
  -- Per-index bound: both `κ (term i)` and `S₀(eVert (term i))` are `≤ 4 * (cap(Wk (i+1)) - cap(Wk i))`.
  have hper : ∀ i : Fin r,
      κ (term i) ≤ 4 * (groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val)) ∧
      dirichletEnergy1D w' (U (eVert (term i))) ≤
        4 * (groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val)) ∧
      groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val) ≤ 4 := by
    intro i
    have hWk1 : Wk (i.val + 1) = Wk i.val ∪ B i := by
      ext v; simp only [Wk, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl ⟨j, hlt, hv⟩
        · exact Or.inr (Fin.ext heq ▸ hv)
      · rintro (⟨j, hj, hv⟩ | hv)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hv⟩
        · exact ⟨i, Nat.lt_succ_self _, hv⟩
    obtain ⟨_, hinc4, f_i, hf_i01, hf_i1, hf_ieq, hf_imin, hf_ilt⟩ := hchain i
    rw [show (Finset.univ.filter (fun j : Fin r => j.val < i.val)).biUnion B = Wk i.val from rfl,
      ← hWk1] at hinc4
    obtain ⟨f_i1, hf_i1_01, hf_i1_1, hf_i1_eq, hf_i1_min⟩ :=
      exists_groundedCap_minimizer hwt_nn hμ_nn hα_nn (Wk (i.val + 1))
    have hsub_i : Wk i.val ⊆ Wk (i.val + 1) := by rw [hWk1]; exact Finset.subset_union_left
    have hdiff_E : groundedEnergy wt μ α (fun v => f_i1 v - f_i v) =
        groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val) :=
      (groundedCap_diff_eq hwt_nn hμ_nn hα_nn hsub_i hf_i1 hf_i1_1 hf_ieq hf_i1_eq hf_imin).symm
    let ψ : Fin n → ℝ := fun v => cutoff2Lip (f_i1 v - f_i v)
    have hψ_E : groundedEnergy wt μ α ψ ≤
        4 * (groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val)) := by
      rw [← hdiff_E]
      unfold groundedEnergy dirichletEnergy1D
      have h1 : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wt u v * (ψ u - ψ v) ^ 2 ≤
          4 * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
            wt u v * ((f_i1 u - f_i u) - (f_i1 v - f_i v)) ^ 2) := by
        rw [← mul_assoc, mul_comm (4 : ℝ) (1 / 2 : ℝ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v _
        have hlip := cutoff2Lip_lip (f_i1 u - f_i u) (f_i1 v - f_i v)
        have := mul_le_mul_of_nonneg_left hlip (hwt_nn u v)
        linarith
      have h2 : α * ∑ v : Fin n, μ v * (ψ v) ^ 2 ≤
          4 * (α * ∑ v : Fin n, μ v * (f_i1 v - f_i v) ^ 2) := by
        rw [← mul_assoc, mul_comm (4 : ℝ) α, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hα_nn
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v _
        have hsq := cutoff2Lip_sq_le (f_i1 v - f_i v)
        have := mul_le_mul_of_nonneg_left hsq (hμ_nn v)
        linarith
      linarith
    -- Check `ψ` on every block `B j`: `1` if `j = i`, `0` if `j ≠ i`.
    have hψ_block : ∀ j : Fin r, ∀ v ∈ B j, ψ v = if j = i then 1 else 0 := by
      intro j v hvj
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · have hji : j ≠ i := fun h => by subst h; omega
        rw [if_neg hji]
        have hvWi : v ∈ Wk i.val := Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hvj⟩
        have h1 : f_i v = 1 := hf_i1 v hvWi
        have h2 : f_i1 v = 1 := hf_i1_1 v (hsub_i hvWi)
        simp only [ψ, cutoff2Lip, h1, h2, sub_self]
        norm_num
      · have hji : j = i := Fin.ext heq
        subst hji
        rw [if_pos rfl]
        have hvWi1 : v ∈ Wk (j.val + 1) := by rw [hWk1]; exact Finset.mem_union_right _ hvj
        have h1 : f_i1 v = 1 := hf_i1_1 v hvWi1
        have h2 : f_i v < 1 / 4 := hf_ilt v hvj
        dsimp only [ψ, cutoff2Lip]
        have hgt1 : 1 < 2 * (f_i1 v - f_i v - 1 / 4) := by linarith
        rw [max_eq_right (by linarith), min_eq_left (le_of_lt hgt1)]
      · have hji : j ≠ i := fun h => by subst h; omega
        rw [if_neg hji]
        obtain ⟨_, _, f_j, _, hf_j1, hf_jeq, hf_jmin, hf_jlt⟩ := hchain j
        have hsub_ij : Wk (i.val + 1) ⊆ Wk j.val := by
          intro x hx
          simp only [Wk, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨l, hl, hxl⟩ := hx
          exact ⟨l, by omega, hxl⟩
        have hmono := groundedCap_minimizer_mono hwt_nn hμ_pos hα_pos hsub_ij
          hf_i1_1 hf_j1 hf_i1_min hf_jmin (fun x => (hf_i1_01 x).2) v
        have hfj : f_j v < 1 / 4 := hf_jlt v hvj
        have hfi_nn : 0 ≤ f_i v := (hf_i01 v).1
        have hle : f_i1 v - f_i v ≤ 1 / 4 := by linarith
        dsimp only [ψ, cutoff2Lip]
        rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    obtain ⟨ψ', hψ'⟩ := hdesc ψ (fun j u hu v hv => by rw [hψ_block j u hu, hψ_block j v hv])
    have hψ'_T : ∀ t ∈ T, ψ' t = eVert (term i) t := by
      intro t ht
      rw [hT_eq] at ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, hv⟩ := hBne j
      have hφv : φ v = term j := (hφ_term v j).mpr hv
      calc
        ψ' (term j) = ψ' (φ v) := by rw [hφv]
        _ = ψ v := hψ' v
        _ = if j = i then 1 else 0 := hψ_block j v hv
        _ = eVert (term i) (term j) := by
          dsimp only [eVert]
          by_cases hji : j = i
          · subst hji; simp
          · have hne : term j ≠ term i := fun h => hji (hterm_inj h)
            simp [hji, hne]
    have hE_ψ' : dirichletEnergy1D w' ψ' + ∑ y : Fin m, g' y * (ψ' y) ^ 2 = groundedEnergy wt μ α ψ := by
      simp only [groundedEnergy, hE_eq ψ', hG_eq ψ', hψ']
    have hκ_le : κ (term i) ≤ groundedEnergy wt μ α ψ := by
      have hp := hpicone ψ'
      rw [hE_ψ'] at hp
      have hterm_i : ∑ t ∈ T, κ t * (ψ' t) ^ 2 = κ (term i) := by
        rw [Finset.sum_eq_single (term i)]
        · rw [hψ'_T (term i) (hT_eq ▸ Finset.mem_image_of_mem term (Finset.mem_univ i))]
          simp [eVert]
        · intro t ht hne
          rw [hψ'_T t ht]; simp [eVert, hne]
        · intro h; exact absurd (hT_eq ▸ Finset.mem_image_of_mem term (Finset.mem_univ i)) h
      linarith
    have hS0_le : dirichletEnergy1D w' (U (eVert (term i))) ≤ groundedEnergy wt μ α ψ := by
      have h1 := hU_min (eVert (term i)) ψ' hψ'_T
      have hG_nn : 0 ≤ ∑ y : Fin m, g' y * (ψ' y) ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hg'_nn y) (sq_nonneg _)
      linarith
    exact ⟨hκ_le.trans hψ_E, hS0_le.trans hψ_E, hinc4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [hT_eq] at ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have ⟨h1, _, h4⟩ := hper i; linarith
  · intro t ht
    rw [hT_eq] at ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have ⟨_, h2, h4⟩ := hper i; linarith
  · rw [hT_eq, Finset.sum_image (fun i _ j _ h => hterm_inj h)]
    have hle : ∑ i : Fin r, dirichletEnergy1D w' (U (eVert (term i))) ≤
        ∑ i : Fin r, 4 * (groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val)) :=
      Finset.sum_le_sum fun i _ => (hper i).2.1
    have htele : ∀ k ≤ r,
        ∑ i ∈ Finset.univ.filter (fun j : Fin r => j.val < k),
          (groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val)) =
          groundedCap wt μ α (Wk k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hW0 : Wk 0 = ∅ := by ext v; simp [Wk]
        rw [hW0, groundedCap_empty hwt_nn hμ_nn hα_nn]
        simp
      | succ k ih =>
        intro hk
        let ik : Fin r := ⟨k, hk⟩
        have hfilt : Finset.univ.filter (fun j : Fin r => j.val < k + 1) =
            insert ik (Finset.univ.filter (fun j : Fin r => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr h
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | h)
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt h
        have hik : ik ∉ Finset.univ.filter (fun j : Fin r => j.val < k) := by simp [ik]
        rw [hfilt, Finset.sum_insert hik, ih (Nat.le_of_succ_le hk)]
        dsimp [ik]; ring
    have hall : ∑ i : Fin r, (groundedCap wt μ α (Wk (i.val + 1)) - groundedCap wt μ α (Wk i.val)) =
        groundedCap wt μ α (Finset.univ.biUnion B) := by
      have h1 := htele r le_rfl
      have hfilt : Finset.univ.filter (fun j : Fin r => j.val < r) = Finset.univ := by
        ext j; simp [j.isLt]
      have hWr : Wk r = Finset.univ.biUnion B := by ext v; simp [Wk, Fin.isLt]
      rw [hfilt, hWr] at h1
      exact h1
    rw [← Finset.mul_sum, hall] at hle
    exact hle

/-- Upper bound `∑ v, (γ v)^2 ≤ 456 * (ln(q + 1) + 1) * K` for the coloring-averaged vertex
cost function `γ` on the contracted graph `Γ'`. -/
private theorem coloring_cost_l2_bound {m q : ℕ} (hq : 2 ≤ q)
    {w' : Fin m → Fin m → ℝ} (hw'_nn : ∀ u v, 0 ≤ w' u v) (hw'_sym : ∀ u v, w' u v = w' v u)
    (T : Finset (Fin m))
    (hw'_deg : ∀ y, y ∉ T → ∑ x : Fin m, w' y x ≤ 1)
    (U : (Fin m → ℝ) → Fin m → ℝ)
    (hU_bdry : ∀ x, ∀ t ∈ T, U x t = x t)
    (hU_harm : ∀ x, ∀ v ∉ T, ∑ u : Fin m, w' v u * (U x v - U x u) = 0)
    (hU_add : ∀ x y v, U (fun t => x t + y t) v = U x v + U y v)
    (hU_smul : ∀ (c : ℝ) x v, U (fun t => c * x t) v = c * U x v)
    (hU_one : ∀ v, U (fun _ => 1) v = 1)
    (hU_ext : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t = y t) → U x = U y)
    (hU_mono : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t ≤ y t) → ∀ v, U x v ≤ U y v)
    (κ : Fin m → ℝ) {K : ℝ} (hK_nn : 0 ≤ K)
    (hκ_nn : ∀ t ∈ T, 0 ≤ κ t) (hκ_le16 : ∀ t ∈ T, κ t ≤ 16) (hκ_sum : ∑ t ∈ T, κ t = K)
    (hS0_le16 : ∀ t ∈ T, dirichletEnergy1D w' (U (fun v => if v = t then 1 else 0)) ≤ 16)
    (hS0_sum : ∑ t ∈ T, dirichletEnergy1D w' (U (fun v => if v = t then 1 else 0)) ≤ 4 * K) :
    let Ω := { t : Fin m // t ∈ T } → Fin q
    let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
      if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
    let edgeFlux : Fin m → ℝ := fun v =>
      (1 / (Fintype.card Ω : ℝ)) *
        ∑ χ : Ω, ∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
    let γ : Fin m → ℝ := fun v => edgeFlux v + if v ∈ T then κ v else 0
    ∑ v : Fin m, (γ v) ^ 2 ≤ 456 * (Real.log ((q : ℝ) + 1) + 1) * K := by
  classical
  let Ω := { t : Fin m // t ∈ T } → Fin q
  let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
    if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
  let edgeFlux : Fin m → ℝ := fun v =>
    (1 / (Fintype.card Ω : ℝ)) *
      ∑ χ : Ω, ∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
  let γ : Fin m → ℝ := fun v => edgeFlux v + if v ∈ T then κ v else 0
  let eVert : Fin m → Fin m → ℝ := fun t v => if v = t then 1 else 0
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hU_zero : ∀ v, U (fun _ => 0) v = 0 := fun v => by
    have := hU_smul 0 (fun _ => 1) v; simpa using this
  have hU_sum_q : ∀ (g : Fin q → Fin m → ℝ) (v : Fin m),
      U (fun y => ∑ c : Fin q, g c y) v = ∑ c : Fin q, U (g c) v := by
    intro g v
    have hgen : ∀ (s : Finset (Fin q)), U (fun y => ∑ c ∈ s, g c y) v = ∑ c ∈ s, U (g c) v := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hU_zero v
      | @insert c s hc ih =>
        simp only [Finset.sum_insert hc]
        rw [hU_add (g c) (fun y => ∑ c' ∈ s, g c' y) v, ih]
    exact hgen Finset.univ
  have hUcol_nn : ∀ (χ : Ω) (c : Fin q) (v : Fin m), 0 ≤ U (indCol χ c) v := fun χ c v => by
    rw [← hU_zero v]
    exact hU_mono _ _ (fun t ht => by dsimp [indCol]; rw [dif_pos ht]; split_ifs <;> norm_num) v
  have hUcol_sum1 : ∀ (χ : Ω) (v : Fin m), ∑ c : Fin q, U (indCol χ c) v = 1 := by
    intro χ v
    rw [← hU_sum_q (indCol χ) v]
    have hT1 : ∀ t ∈ T, (∑ c : Fin q, indCol χ c t) = 1 := by
      intro t ht
      rw [Finset.sum_eq_single (χ ⟨t, ht⟩)]
      · simp [indCol, ht]
      · intro c _ hc; simp [indCol, ht, Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hU_ext (fun y => ∑ c : Fin q, indCol χ c y) (fun _ => 1) hT1]
    exact hU_one v
  have hUcol_le1 : ∀ (χ : Ω) (c : Fin q) (v : Fin m), U (indCol χ c) v ≤ 1 := fun χ c v => by
    have hle := Finset.single_le_sum (f := fun c' => U (indCol χ c') v)
      (fun c' _ => hUcol_nn χ c' v) (Finset.mem_univ c)
    linarith [hUcol_sum1 χ v]
  -- For any `t ∈ T`, `∑_u w' t u (1 - U (indCol χ (χ t)) u) ≤ S₀(eVert t)`.
  have hS0_eq_flux : ∀ t ∈ T,
      dirichletEnergy1D w' (U (eVert t)) = ∑ u : Fin m, w' t u * (1 - U (eVert t) u) := by
    intro t ht
    have h1 : dirichletEnergy1D w' (U (eVert t)) = dirichletBilin w' (U (eVert t)) (U (eVert t)) := by
      unfold dirichletEnergy1D dirichletBilin; congr 1
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [h1]; unfold dirichletBilin
    rw [sum_by_parts_symm hw'_sym (U (eVert t)) (U (eVert t))]
    rw [Finset.sum_eq_single t]
    · rw [hU_bdry (eVert t) t ht]; simp [eVert]
    · intro v _ hvt
      by_cases hvT : v ∈ T
      · rw [hU_bdry (eVert t) v hvT]; simp [eVert, hvt]
      · rw [hU_harm (eVert t) v hvT, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hflux_le_S0 : ∀ (χ : Ω) (t : Fin m) (ht : t ∈ T),
      ∑ u : Fin m, w' t u * (1 - U (indCol χ (χ ⟨t, ht⟩)) u) ≤
        dirichletEnergy1D w' (U (eVert t)) := by
    intro χ t ht
    rw [hS0_eq_flux t ht]
    apply Finset.sum_le_sum; intro u _
    have hmono : U (eVert t) u ≤ U (indCol χ (χ ⟨t, ht⟩)) u :=
      hU_mono _ _ (fun s hs => by
        dsimp [eVert, indCol]; rw [dif_pos hs]
        by_cases hst : s = t
        · subst hst; simp
        · rw [if_neg hst]; split_ifs <;> norm_num) u
    exact mul_le_mul_of_nonneg_left (by linarith) (hw'_nn t u)
  -- Part 1: Non-terminals `v ∉ T`.
  have hnonT : ∑ v ∈ Finset.univ \ T, (γ v) ^ 2 ≤ 24 * (Real.log ((q : ℝ) + 1) + 1) * K := by
    have hpt : ∀ v ∈ Finset.univ \ T,
        (γ v) ^ 2 ≤ (1 / (Fintype.card Ω : ℝ)) *
          ∑ χ : Ω, ∑ u : Fin m, w' u v * (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := by
      intro v hv
      have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
      have hγ_eq : γ v = edgeFlux v := by simp [γ, hvT]
      rw [hγ_eq]
      -- Step 1a: Jensen on `∑_χ` via Cauchy–Schwarz.
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) (fun _ => (1 : ℝ))
        (fun χ => ∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs1
      have hstep1 : (edgeFlux v) ^ 2 ≤ (1 / (Fintype.card Ω : ℝ)) *
          ∑ χ : Ω, (∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := by
        dsimp only [edgeFlux]
        rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hΩ_pos)]
        have hrhs : (Fintype.card Ω : ℝ)⁻¹ *
            (∑ χ : Ω, (∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2) *
            (Fintype.card Ω : ℝ) ^ 2 =
            (Fintype.card Ω : ℝ) *
              ∑ χ : Ω, (∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := by
          field_simp [ne_of_gt hΩ_pos]
        linarith
      -- Step 1b: Cauchy–Schwarz on `∑_u w' u v * A u` using `∑_u w' u v ≤ 1`.
      have hstep2 : ∀ χ : Ω,
          (∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 ≤
            ∑ u : Fin m, w' u v * (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := by
        intro χ
        let A : Fin m → ℝ := fun u => ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun u => Real.sqrt (w' u v)) (fun u => Real.sqrt (w' u v) * A u)
        have hlhs : ∑ u : Fin m, Real.sqrt (w' u v) * (Real.sqrt (w' u v) * A u) =
            ∑ u : Fin m, w' u v * A u :=
          Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw'_nn u v)]
        have hf1 : ∑ u : Fin m, Real.sqrt (w' u v) ^ 2 ≤ 1 := by
          have : ∑ u : Fin m, Real.sqrt (w' u v) ^ 2 = ∑ u : Fin m, w' v u :=
            Finset.sum_congr rfl fun u _ => by rw [Real.sq_sqrt (hw'_nn u v), hw'_sym u v]
          rw [this]; exact hw'_deg v hvT
        have hf2 : ∑ u : Fin m, (Real.sqrt (w' u v) * A u) ^ 2 = ∑ u : Fin m, w' u v * (A u) ^ 2 :=
          Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (hw'_nn u v)]
        rw [hlhs, hf2] at hcs2
        have hnn2 : 0 ≤ ∑ u : Fin m, w' u v * (A u) ^ 2 :=
          Finset.sum_nonneg fun u _ => mul_nonneg (hw'_nn u v) (sq_nonneg _)
        exact hcs2.trans (by nlinarith)
      exact hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hstep2 χ)
        (div_nonneg zero_le_one (le_of_lt hΩ_pos)))
    have hsum1 : ∑ v ∈ Finset.univ \ T, (γ v) ^ 2 ≤
        (1 / (Fintype.card Ω : ℝ)) *
          ∑ χ : Ω, ∑ u : Fin m, ∑ v : Fin m,
            w' u v * (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := by
      calc
        ∑ v ∈ Finset.univ \ T, (γ v) ^ 2
            ≤ ∑ v ∈ Finset.univ \ T, (1 / (Fintype.card Ω : ℝ)) *
                ∑ χ : Ω, ∑ u : Fin m, w' u v *
                  (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 :=
              Finset.sum_le_sum hpt
        _ ≤ ∑ v : Fin m, (1 / (Fintype.card Ω : ℝ)) *
                ∑ χ : Ω, ∑ u : Fin m, w' u v *
                  (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
                mul_nonneg (div_nonneg zero_le_one (le_of_lt hΩ_pos))
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    mul_nonneg (hw'_nn _ _) (sq_nonneg _)))
        _ = (1 / (Fintype.card Ω : ℝ)) *
              ∑ v : Fin m, ∑ χ : Ω, ∑ u : Fin m, w' u v *
                (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (1 / (Fintype.card Ω : ℝ)) *
              ∑ χ : Ω, ∑ u : Fin m, ∑ v : Fin m, w' u v *
                (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 := by
              congr 1
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun χ _ => Finset.sum_comm
    -- Apply `harmonic_variation_entropy_bound` for every `χ : Ω`.
    have hper_χ : ∀ χ : Ω,
        ∑ u : Fin m, ∑ v : Fin m, w' u v * (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 ≤
          24 * (Real.log ((q : ℝ) + 1) + 1) * K := by
      intro χ
      let χext : Fin m → Fin q := fun v => if hv : v ∈ T then χ ⟨v, hv⟩ else ⟨0, by omega⟩
      have hharm := harmonic_variation_entropy_bound (by omega : 1 ≤ q) hw'_nn hw'_sym T χext
        (fun c => U (indCol χ c))
        (fun c v => hUcol_nn χ c v)
        (fun v => le_of_eq (hUcol_sum1 χ v))
        (fun c t ht => by rw [hU_bdry (indCol χ c) t ht]; simp [indCol, χext, ht])
        (fun c v hv => le_of_eq (hU_harm (indCol χ c) v hv))
      have hsum_T : ∑ t ∈ T, ∑ u : Fin m, w' t u * (1 - U (indCol χ (χext t)) u) ≤ 4 * K := by
        calc
          ∑ t ∈ T, ∑ u : Fin m, w' t u * (1 - U (indCol χ (χext t)) u)
              = ∑ t ∈ T.attach, ∑ u : Fin m, w' t.1 u * (1 - U (indCol χ (χ ⟨t.1, t.2⟩)) u) := by
                rw [← Finset.sum_attach T (fun t => ∑ u : Fin m, w' t u * (1 - U (indCol χ (χext t)) u))]
                exact Finset.sum_congr rfl fun t _ => by simp [χext, t.2]
          _ ≤ ∑ t ∈ T.attach, dirichletEnergy1D w' (U (eVert t.1)) :=
                Finset.sum_le_sum fun t _ => hflux_le_S0 χ t.1 t.2
          _ = ∑ t ∈ T, dirichletEnergy1D w' (U (eVert t)) :=
                Finset.sum_attach T (fun t => dirichletEnergy1D w' (U (eVert t)))
          _ ≤ 4 * K := hS0_sum
      have hlog_nn : 0 ≤ Real.log ((q : ℝ) + 1) + 1 := by
        have : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by norm_cast; omega)
        linarith
      nlinarith only [hharm, hsum_T, hlog_nn]
    have havg : (1 / (Fintype.card Ω : ℝ)) *
        ∑ χ : Ω, ∑ u : Fin m, ∑ v : Fin m,
          w' u v * (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2 ≤
        24 * (Real.log ((q : ℝ) + 1) + 1) * K := by
      calc
        (1 / (Fintype.card Ω : ℝ)) *
            ∑ χ : Ω, ∑ u : Fin m, ∑ v : Fin m,
              w' u v * (∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|) ^ 2
            ≤ (1 / (Fintype.card Ω : ℝ)) * ∑ _χ : Ω, (24 * (Real.log ((q : ℝ) + 1) + 1) * K) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hper_χ χ)
                (div_nonneg zero_le_one (le_of_lt hΩ_pos))
        _ = 24 * (Real.log ((q : ℝ) + 1) + 1) * K := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [ne_of_gt hΩ_pos]
    exact hsum1.trans havg
  -- Part 2: Terminals `t ∈ T`.
  have htermT : ∑ t ∈ T, (γ t) ^ 2 ≤ 432 * K := by
    have hflux_t : ∀ t ∈ T, edgeFlux t ≤ 2 * dirichletEnergy1D w' (U (eVert t)) := by
      intro t ht
      have hper_χ : ∀ χ : Ω,
          ∑ u : Fin m, w' u t * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) t| ≤
            2 * dirichletEnergy1D w' (U (eVert t)) := by
        intro χ
        have hcol_abs : ∀ u : Fin m,
            ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) t| =
              2 * (1 - U (indCol χ (χ ⟨t, ht⟩)) u) := by
          intro u
          let c0 := χ ⟨t, ht⟩
          have hsplit : ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) t| =
              |U (indCol χ c0) u - U (indCol χ c0) t| +
                ∑ c ∈ Finset.univ.erase c0, |U (indCol χ c) u - U (indCol χ c) t| := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
          have hc0_t : U (indCol χ c0) t = 1 := by
            rw [hU_bdry (indCol χ c0) t ht]; simp [indCol, ht, c0]
          have hc0_abs : |U (indCol χ c0) u - U (indCol χ c0) t| = 1 - U (indCol χ c0) u := by
            rw [hc0_t, abs_of_nonpos (by linarith [hUcol_le1 χ c0 u])]; ring
          have hrest : ∑ c ∈ Finset.univ.erase c0, |U (indCol χ c) u - U (indCol χ c) t| =
              ∑ c ∈ Finset.univ.erase c0, U (indCol χ c) u := by
            apply Finset.sum_congr rfl; intro c hc
            have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
            have hct : U (indCol χ c) t = 0 := by
              rw [hU_bdry (indCol χ c) t ht]; simp [indCol, ht, Ne.symm hne, c0]
            rw [hct, sub_zero, abs_of_nonneg (hUcol_nn χ c u)]
          have hrest_val : ∑ c ∈ Finset.univ.erase c0, U (indCol χ c) u = 1 - U (indCol χ c0) u := by
            have htot := hUcol_sum1 χ u
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)] at htot
            linarith
          rw [hsplit, hc0_abs, hrest, hrest_val]; ring
        have hsum_eq : ∑ u : Fin m, w' u t * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) t| =
            2 * ∑ u : Fin m, w' t u * (1 - U (indCol χ (χ ⟨t, ht⟩)) u) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [hcol_abs u, hw'_sym u t]; ring
        rw [hsum_eq]
        linarith [hflux_le_S0 χ t ht]
      dsimp only [edgeFlux]
      calc
        (1 / (Fintype.card Ω : ℝ)) *
            ∑ χ : Ω, ∑ u : Fin m, w' u t * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) t|
            ≤ (1 / (Fintype.card Ω : ℝ)) * ∑ _χ : Ω, (2 * dirichletEnergy1D w' (U (eVert t))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hper_χ χ)
                (div_nonneg zero_le_one (le_of_lt hΩ_pos))
        _ = 2 * dirichletEnergy1D w' (U (eVert t)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [ne_of_gt hΩ_pos]
    have hγ_nn : ∀ t ∈ T, 0 ≤ γ t := fun t ht => by
      dsimp only [γ]; rw [if_pos ht]
      exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hΩ_pos))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hw'_nn _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (hκ_nn t ht)
    have hγ_le : ∀ t ∈ T, γ t ≤ 2 * dirichletEnergy1D w' (U (eVert t)) + κ t := fun t ht => by
      dsimp only [γ]; rw [if_pos ht]; linarith [hflux_t t ht]
    have hγ_48 : ∀ t ∈ T, γ t ≤ 48 := fun t ht => by
      linarith [hγ_le t ht, hS0_le16 t ht, hκ_le16 t ht]
    calc
      ∑ t ∈ T, (γ t) ^ 2
          ≤ ∑ t ∈ T, 48 * γ t := Finset.sum_le_sum fun t ht => by
            nlinarith only [hγ_nn t ht, hγ_48 t ht]
      _ = 48 * ∑ t ∈ T, γ t := (Finset.mul_sum _ _ _).symm
      _ ≤ 48 * ∑ t ∈ T, (2 * dirichletEnergy1D w' (U (eVert t)) + κ t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hγ_le) (by norm_num)
      _ = 48 * (2 * (∑ t ∈ T, dirichletEnergy1D w' (U (eVert t))) + ∑ t ∈ T, κ t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 48 * (2 * (4 * K) + K) := by linarith [hS0_sum, hκ_sum]
      _ = 432 * K := by ring
  -- Combine both parts.
  have hsplit : ∑ v : Fin m, (γ v) ^ 2 = (∑ t ∈ T, (γ t) ^ 2) + ∑ v ∈ Finset.univ \ T, (γ v) ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  have hlog_ge : (1 : ℝ) ≤ Real.log ((q : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by norm_cast; omega)
    linarith
  dsimp only
  change ∑ v : Fin m, (γ v) ^ 2 ≤ 456 * (Real.log ((q : ℝ) + 1) + 1) * K
  rw [hsplit]
  nlinarith only [htermT, hnonT, hlog_ge, hK_nn]

/-- Arithmetic closure of the separator-capacity bootstrap:
`(3/64) K ≤ 800 C_sep √(456 (ln(K + 1) + 1) K)` (`K > 0`, `C_sep ≥ 1`) implies
`K ≤ 4.8e13 * C_sep² * ln(2 + C_sep)`. -/
private theorem close_log_eigenvalue_loop {K C_sep : ℝ} (hK_pos : 0 < K) (hC : 1 ≤ C_sep)
    (hγZ_le : (3 / 64 : ℝ) * K ≤ 800 * C_sep * Real.sqrt (456 * (Real.log (K + 1) + 1) * K)) :
    K ≤ 4.8e13 * C_sep ^ 2 * Real.log (2 + C_sep) := by
  have hlogK_nn : 0 ≤ Real.log (K + 1) + 1 := by
    have : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
    linarith
  have hRHS_nn : 0 ≤ 800 * C_sep * Real.sqrt (456 * (Real.log (K + 1) + 1) * K) := by positivity
  have hsq : ((3 / 64 : ℝ) * K) ^ 2 ≤
      (800 * C_sep * Real.sqrt (456 * (Real.log (K + 1) + 1) * K)) ^ 2 := by
    nlinarith only [hγZ_le, hRHS_nn, hK_pos]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  set A : ℝ := 2e11 * C_sep ^ 2
  have hA_ge1 : (1 : ℝ) ≤ A := by
    dsimp only [A]; nlinarith only [hC]
  have hK_ineq : K ≤ A * (Real.log (K + 1) + 1) := by
    have hcoeff : (800 * C_sep) ^ 2 * 456 ≤ (9 / 4096 : ℝ) * A := by
      dsimp only [A]; nlinarith only [sq_nonneg C_sep]
    have h1 : (9 / 4096 : ℝ) * K ^ 2 ≤ (9 / 4096 : ℝ) * A * (Real.log (K + 1) + 1) * K := by
      have hsq' : (9 / 4096 : ℝ) * K ^ 2 ≤ (800 * C_sep) ^ 2 * 456 * (Real.log (K + 1) + 1) * K := by
        linarith
      have hnn : 0 ≤ (Real.log (K + 1) + 1) * K := mul_nonneg hlogK_nn (le_of_lt hK_pos)
      nlinarith only [hsq', hcoeff, hnn]
    nlinarith only [h1, hK_pos]
  have hK_closed : K ≤ 8 * A * Real.log (2 + A) := le_of_le_mul_log_add_one hK_pos hA_ge1 hK_ineq
  have hlogA_le : Real.log (2 + A) ≤ 30 * Real.log (2 + C_sep) := by
    have hpow : 2 + A ≤ (2 + C_sep) ^ (30 : ℕ) := by
      have h28 : (3 : ℝ) ^ (28 : ℕ) ≤ (2 + C_sep) ^ (28 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 28
      have h3_28 : (2e13 : ℝ) ≤ (3 : ℝ) ^ (28 : ℕ) := by norm_num
      have hfac : (2 + C_sep) ^ (30 : ℕ) = (2 + C_sep) ^ (28 : ℕ) * (2 + C_sep) ^ (2 : ℕ) := by ring
      rw [hfac]
      dsimp only [A]
      nlinarith only [h28, h3_28, hC]
    have h1 := Real.log_le_log (by linarith) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have h1 : 8 * A * Real.log (2 + A) ≤ 8 * A * (30 * Real.log (2 + C_sep)) :=
    mul_le_mul_of_nonneg_left hlogA_le (by positivity)
  have h2 : 8 * A * (30 * Real.log (2 + C_sep)) = 4.8e13 * C_sep ^ 2 * Real.log (2 + C_sep) := by
    dsimp only [A]; ring
  linarith

/-- Lower bound `(3 / 64) * K ≤ ∑ v ∈ Z, γ v` combining balanced sign weights, Picone's
grounded lower bound, the Schur Laplacian component bound, and the random-coloring
boundary flux lower bound. -/
private theorem separator_flux_lower_bound {n m q r : ℕ} (hq_ge2 : 2 ≤ q)
    (π : ProbMeasure n) {M α K s : ℝ} (hM_pos : 0 < M)
    {w_n : Fin n → Fin n → ℝ}
    (hα_rayleigh : ∀ f : Fin n → ℝ, (∑ v : Fin n, π v * f v = 0) →
      α * ∑ v : Fin n, π v * (f v) ^ 2 ≤ dirichletEnergy1D (fun u v => M * w_n u v) f)
    (Γ' : SimpleGraph (Fin m)) (φ : Fin n → Fin m)
    (T Z : Finset (Fin m)) (hT_ne : T.Nonempty)
    {w' : Fin m → Fin m → ℝ} {g' : Fin m → ℝ}
    (hw'_nn : ∀ u v, 0 ≤ w' u v) (hw'_sym : ∀ u v, w' u v = w' v u)
    (hw'_supp : ∀ u v, ¬ Γ'.Adj u v → w' u v = 0)
    (hE_eq : ∀ h : Fin m → ℝ, dirichletEnergy1D w' h = dirichletEnergy1D w_n (fun v => h (φ v)))
    (hG_eq : ∀ h : Fin m → ℝ, ∑ y : Fin m, g' y * (h y) ^ 2 = α * ∑ v : Fin n, (π v / M) * (h (φ v)) ^ 2)
    (U : (Fin m → ℝ) → Fin m → ℝ)
    (hU_bdry : ∀ x, ∀ t ∈ T, U x t = x t)
    (hU_harm : ∀ x, ∀ v ∉ T, ∑ u : Fin m, w' v u * (U x v - U x u) = 0)
    (hU_add : ∀ x y v, U (fun t => x t + y t) v = U x v + U y v)
    (hU_smul : ∀ (c : ℝ) x v, U (fun t => c * x t) v = c * U x v)
    (hU_one : ∀ v, U (fun _ => 1) v = 1)
    (hU_ext : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t = y t) → U x = U y)
    (hU_nn : ∀ x : Fin m → ℝ, (∀ t ∈ T, 0 ≤ x t) → ∀ v, 0 ≤ U x v)
    (κ : Fin m → ℝ) (hκ_nn : ∀ t, 0 ≤ κ t) (hκ_le16 : ∀ t ∈ T, κ t ≤ 16) (hκ_sum : ∑ t ∈ T, κ t = K)
    (hpicone : ∀ h : Fin m → ℝ,
      ∑ t ∈ T, κ t * (h t) ^ 2 ≤ dirichletEnergy1D w' h + ∑ y : Fin m, g' y * (h y) ^ 2)
    (hs_eq : s = (r : ℝ) / 64) (hr_le_K : (r : ℝ) ≤ K) (h2s_le_q : 2 * s ≤ (q : ℝ))
    (hZ_comp : ∀ c : (Γ'.induce {v : Fin m | v ∉ Z}).ConnectedComponent,
      ∑ v ∈ compVerts Γ' Z c, (if v ∈ T then (1 : ℝ) else 0) ≤ s) :
    let Ω := { t : Fin m // t ∈ T } → Fin q
    let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
      if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
    let edgeFlux : Fin m → ℝ := fun v =>
      (1 / (Fintype.card Ω : ℝ)) *
        ∑ χ : Ω, ∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
    let γ : Fin m → ℝ := fun v => edgeFlux v + if v ∈ T then κ v else 0
    (3 / 64 : ℝ) * K ≤ ∑ v ∈ Z, γ v := by
  classical
  let Ω := { t : Fin m // t ∈ T } → Fin q
  let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
    if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
  let edgeFlux : Fin m → ℝ := fun v =>
    (1 / (Fintype.card Ω : ℝ)) *
      ∑ χ : Ω, ∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
  let γ : Fin m → ℝ := fun v => edgeFlux v + if v ∈ T then κ v else 0
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  let Comp := (Γ'.induce {v : Fin m | v ∉ Z}).ConnectedComponent
  let k := Fintype.card Comp
  let eComp : Fin k ≃ Comp := (Fintype.equivFin Comp).symm
  let Cj : Fin k → Finset (Fin m) := fun j => compVerts Γ' Z (eComp j)
  let Tj : Fin k → Finset (Fin m) := fun j => T ∩ Cj j
  let indT : Fin k → Fin m → ℝ := fun j v => if v ∈ Tj j then 1 else 0
  have hCj_disj_Z : ∀ j, Disjoint (Cj j) Z := fun j => by
    rw [Finset.disjoint_left]; intro v hv
    exact (Finset.mem_filter.mp hv).2.1
  have hCj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Cj j₁) (Cj j₂) := fun j₁ j₂ hne => by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hc1 := (Finset.mem_filter.mp h1).2.2
    have hc2 := (Finset.mem_filter.mp h2).2.2
    exact hne (eComp.injective (hc1.symm.trans hc2))
  have hTj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Tj j₁) (Tj j₂) := fun j₁ j₂ hne =>
    (hCj_disj j₁ j₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hCj_comp : ∀ j, ∀ u ∈ Cj j, ∀ v ∉ Cj j, v ∉ Z → w' u v = 0 := by
    intro j u hu v hvC hvZ
    apply hw'_supp u v
    intro hadj
    apply hvC
    have huZ : u ∉ Z := (Finset.mem_filter.mp hu).2.1
    have hcu : (Γ'.induce {x : Fin m | x ∉ Z}).connectedComponentMk ⟨u, huZ⟩ = eComp j :=
      (Finset.mem_filter.mp hu).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvZ, ?_⟩
    rw [← hcu]
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (Γ'.induce {x : Fin m | x ∉ Z}).Adj ⟨v, hvZ⟩ ⟨u, huZ⟩ from hadj.symm)))
  have hTj_card_le : ∀ j, ((Tj j).card : ℝ) ≤ s := by
    intro j
    have hmass := hZ_comp (eComp j)
    have hEq : ∑ v ∈ Cj j, (if v ∈ T then (1 : ℝ) else 0) = ((Tj j).card : ℝ) := by
      dsimp only [Tj]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      congr 2; ext v; simp [Finset.mem_inter, and_comm]
    linarith
  have hTj_2card_le : ∀ j, 2 * (Tj j).card ≤ q := by
    intro j
    have h1 : 2 * ((Tj j).card : ℝ) ≤ (q : ℝ) := by linarith [hTj_card_le j, h2s_le_q]
    exact_mod_cast h1
  let lam : Fin k → ℝ := fun j => ∑ v : Fin n, (π v / M) * U (indT j) (φ v)
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j =>
    Finset.sum_nonneg fun v _ => mul_nonneg (div_nonneg (le_of_lt (π.pos v)) (le_of_lt hM_pos))
      (hU_nn (indT j) (fun t _ => by dsimp [indT]; split_ifs <;> norm_num) (φ v))
  obtain ⟨a, Sbad, hSbad_card, ha_bd, ha_orth, ha_sq⟩ := exists_balanced_sign_weights lam hlam_nn
  let x : Fin m → ℝ := fun v => ∑ j : Fin k, a j * indT j v
  have hUx_eq : ∀ v : Fin m, U x v = ∑ j : Fin k, a j * U (indT j) v := by
    intro v
    have hU_sum_k : ∀ (sF : Finset (Fin k)) (g : Fin k → Fin m → ℝ),
        U (fun y => ∑ j ∈ sF, g j y) v = ∑ j ∈ sF, U (g j) v := by
      intro sF g
      induction sF using Finset.induction_on with
      | empty =>
        have := hU_smul 0 (fun _ => 1) v; simpa using this
      | @insert j sF hj ih =>
        simp only [Finset.sum_insert hj]
        rw [hU_add (g j) (fun y => ∑ j' ∈ sF, g j' y) v, ih]
    rw [hU_sum_k Finset.univ (fun j y => a j * indT j y)]
    exact Finset.sum_congr rfl fun j _ => hU_smul (a j) (indT j) v
  have hmean_Ux : ∑ v : Fin n, π v * U x (φ v) = 0 := by
    have h1 : ∑ v : Fin n, (π v / M) * U x (φ v) = 0 := by
      calc
        ∑ v : Fin n, (π v / M) * U x (φ v)
            = ∑ v : Fin n, ∑ j : Fin k, a j * ((π v / M) * U (indT j) (φ v)) :=
              Finset.sum_congr rfl fun v _ => by
                rw [hUx_eq (φ v), Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin k, a j * ∑ v : Fin n, (π v / M) * U (indT j) (φ v) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := ha_orth
    have h2 : ∑ v : Fin n, π v * U x (φ v) = M * ∑ v : Fin n, (π v / M) * U x (φ v) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
      field_simp [ne_of_gt hM_pos]
    rw [h2, h1, mul_zero]
  have hG_le_E : ∑ y : Fin m, g' y * (U x y) ^ 2 ≤ dirichletEnergy1D w' (U x) := by
    have hray := hα_rayleigh (fun v => U x (φ v)) hmean_Ux
    have hE_scale : dirichletEnergy1D (fun u v => M * w_n u v) (fun v => U x (φ v)) =
        M * dirichletEnergy1D w' (U x) := by
      rw [hE_eq (U x)]; unfold dirichletEnergy1D
      have : ∑ u : Fin n, ∑ v : Fin n, M * w_n u v * (U x (φ u) - U x (φ v)) ^ 2 =
          M * ∑ u : Fin n, ∑ v : Fin n, w_n u v * (U x (φ u) - U x (φ v)) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [this]; ring
    rw [hE_scale] at hray
    rw [hG_eq (U x)]
    have hμ_eq : α * ∑ v : Fin n, (π v / M) * (U x (φ v)) ^ 2 =
        (α * ∑ v : Fin n, π v * (U x (φ v)) ^ 2) / M := by
      rw [mul_div_assoc]; congr 1
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [hμ_eq, div_le_iff₀ hM_pos]
    linarith
  have hκx_le : ∑ t ∈ T, κ t * (x t) ^ 2 ≤ 2 * dirichletEnergy1D w' (U x) := by
    have hp := hpicone (U x)
    have hUx_T : ∑ t ∈ T, κ t * (U x t) ^ 2 = ∑ t ∈ T, κ t * (x t) ^ 2 :=
      Finset.sum_congr rfl fun t ht => by rw [hU_bdry x t ht]
    linarith
  have hT_part : (T ∩ Z) ∪ Finset.univ.biUnion Tj = T := by
    ext t; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Tj, Cj, compVerts, Finset.mem_filter]
    constructor
    · rintro (⟨ht, _⟩ | ⟨j, ht, _⟩) <;> exact ht
    · intro ht
      by_cases htZ : t ∈ Z
      · exact Or.inl ⟨ht, htZ⟩
      · refine Or.inr ⟨eComp.symm ((Γ'.induce {v : Fin m | v ∉ Z}).connectedComponentMk ⟨t, htZ⟩),
          ht, htZ, by simp⟩
  have hT_disj_Z : Disjoint (T ∩ Z) (Finset.univ.biUnion Tj) := by
    rw [Finset.disjoint_left]; intro t htZ htU
    obtain ⟨j, _, htj⟩ := Finset.mem_biUnion.mp htU
    exact Finset.disjoint_left.mp (hCj_disj_Z j) (Finset.mem_inter.mp htj).2 (Finset.mem_inter.mp htZ).2
  have hκ_split : K = (∑ t ∈ T ∩ Z, κ t) + ∑ j : Fin k, ∑ t ∈ Tj j, κ t := by
    calc
      K = ∑ t ∈ T, κ t := hκ_sum.symm
      _ = ∑ t ∈ (T ∩ Z) ∪ Finset.univ.biUnion Tj, κ t := by rw [hT_part]
      _ = (∑ t ∈ T ∩ Z, κ t) + ∑ t ∈ Finset.univ.biUnion Tj, κ t := Finset.sum_union hT_disj_Z
      _ = (∑ t ∈ T ∩ Z, κ t) + ∑ j : Fin k, ∑ t ∈ Tj j, κ t := by
            rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hTj_disj j₁ j₂ hne)]
  have hκx_eval : ∑ t ∈ T, κ t * (x t) ^ 2 = ∑ j : Fin k, (a j) ^ 2 * ∑ t ∈ Tj j, κ t := by
    have hpart_x : ∑ t ∈ T, κ t * (x t) ^ 2 =
        (∑ t ∈ T ∩ Z, κ t * (x t) ^ 2) + ∑ j : Fin k, ∑ t ∈ Tj j, κ t * (x t) ^ 2 := by
      calc
        ∑ t ∈ T, κ t * (x t) ^ 2
            = ∑ t ∈ (T ∩ Z) ∪ Finset.univ.biUnion Tj, κ t * (x t) ^ 2 := by rw [hT_part]
        _ = (∑ t ∈ T ∩ Z, κ t * (x t) ^ 2) + ∑ t ∈ Finset.univ.biUnion Tj, κ t * (x t) ^ 2 :=
              Finset.sum_union hT_disj_Z
        _ = (∑ t ∈ T ∩ Z, κ t * (x t) ^ 2) + ∑ j : Fin k, ∑ t ∈ Tj j, κ t * (x t) ^ 2 := by
              rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hTj_disj j₁ j₂ hne)]
    rw [hpart_x]
    have hZ0 : ∑ t ∈ T ∩ Z, κ t * (x t) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      have hx0 : x t = 0 := by
        dsimp only [x]; apply Finset.sum_eq_zero; intro j _
        have hnot : t ∉ Tj j := fun h =>
          Finset.disjoint_left.mp (hCj_disj_Z j) (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp ht).2
        simp [indT, hnot]
      rw [hx0]; ring
    rw [hZ0, zero_add]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t ht
    have hxt : x t = a j := by
      dsimp only [x]; rw [Finset.sum_eq_single j]
      · simp [indT, ht]
      · intro j' _ hne
        have hnot : t ∉ Tj j' := Finset.disjoint_left.mp (hTj_disj j j' hne.symm) ht
        simp [indT, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hxt]; ring
  have hbad_le : ∑ j ∈ Sbad, ∑ t ∈ Tj j, κ t ≤ K / 4 := by
    have hper_j : ∀ j ∈ Sbad, ∑ t ∈ Tj j, κ t ≤ 16 * s := fun j _ => by
      calc
        ∑ t ∈ Tj j, κ t ≤ ∑ _t ∈ Tj j, (16 : ℝ) :=
          Finset.sum_le_sum fun t ht => hκ_le16 t (Finset.mem_inter.mp ht).1
        _ = ((Tj j).card : ℝ) * 16 := by simp
        _ ≤ s * 16 := mul_le_mul_of_nonneg_right (hTj_card_le j) (by norm_num)
        _ = 16 * s := by ring
    have hs_nn : 0 ≤ s := by rw [hs_eq]; positivity
    calc
      ∑ j ∈ Sbad, ∑ t ∈ Tj j, κ t ≤ ∑ _j ∈ Sbad, (16 * s) := Finset.sum_le_sum hper_j
      _ = (Sbad.card : ℝ) * (16 * s) := by simp
      _ ≤ 1 * (16 * s) := mul_le_mul_of_nonneg_right (by exact_mod_cast hSbad_card) (by linarith)
      _ = (r : ℝ) / 4 := by rw [hs_eq]; ring
      _ ≤ K / 4 := by linarith
  have hκx_ge : (3 / 4 : ℝ) * K - ∑ t ∈ T ∩ Z, κ t ≤ ∑ t ∈ T, κ t * (x t) ^ 2 := by
    rw [hκx_eval]
    have hgood : ∑ j ∈ Finset.univ \ Sbad, ∑ t ∈ Tj j, κ t ≤
        ∑ j : Fin k, (a j) ^ 2 * ∑ t ∈ Tj j, κ t := by
      have h1 : ∑ j ∈ Finset.univ \ Sbad, ∑ t ∈ Tj j, κ t =
          ∑ j ∈ Finset.univ \ Sbad, (a j) ^ 2 * ∑ t ∈ Tj j, κ t :=
        Finset.sum_congr rfl fun j hj => by
          rw [ha_sq j (Finset.mem_sdiff.mp hj).2, one_mul]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t _ => hκ_nn t)
    have hsplit_S : ∑ j : Fin k, ∑ t ∈ Tj j, κ t =
        (∑ j ∈ Sbad, ∑ t ∈ Tj j, κ t) + ∑ j ∈ Finset.univ \ Sbad, ∑ t ∈ Tj j, κ t := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Sbad)]
    linarith
  have hS0_x : dirichletEnergy1D w' (U x) ≤ 2 * ∑ j : Fin k, dirichletEnergy1D w' (U (indT j)) :=
    schur_laplacian_component_bound hw'_nn hw'_sym T U hU_bdry hU_harm hU_add hU_smul hU_one
      hU_ext hU_nn Tj (fun _ => Finset.inter_subset_left) hTj_disj a ha_bd
  have hflux_sum : (1 / 4 : ℝ) * ∑ j : Fin k, dirichletEnergy1D w' (U (indT j)) ≤
      ∑ v ∈ Z, edgeFlux v := by
    have hper_j : ∀ j : Fin k,
        (1 / 4 : ℝ) * dirichletEnergy1D w' (U (indT j)) ≤
          (1 / (Fintype.card Ω : ℝ)) *
            ∑ χ : Ω, ∑ u ∈ Cj j, ∑ v ∈ Z,
              w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| :=
      fun j => random_coloring_boundary_flux_lower_bound hq_ge2 hw'_nn hw'_sym T Z (Cj j)
        hT_ne (hCj_disj_Z j) (hCj_comp j) (hTj_2card_le j)
        U hU_bdry hU_harm hU_add hU_smul hU_one hU_ext
    calc
      (1 / 4 : ℝ) * ∑ j : Fin k, dirichletEnergy1D w' (U (indT j))
          = ∑ j : Fin k, (1 / 4 : ℝ) * dirichletEnergy1D w' (U (indT j)) := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin k, (1 / (Fintype.card Ω : ℝ)) *
            ∑ χ : Ω, ∑ u ∈ Cj j, ∑ v ∈ Z,
              w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| :=
            Finset.sum_le_sum fun j _ => hper_j j
      _ = (1 / (Fintype.card Ω : ℝ)) *
            ∑ χ : Ω, ∑ u ∈ Finset.univ.biUnion Cj, ∑ v ∈ Z,
              w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun χ _ =>
              (Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hCj_disj j₁ j₂ hne)).symm
      _ ≤ (1 / (Fintype.card Ω : ℝ)) *
            ∑ χ : Ω, ∑ u : Fin m, ∑ v ∈ Z,
              w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| := by
            apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (le_of_lt hΩ_pos))
            apply Finset.sum_le_sum; intro χ _
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
              Finset.sum_nonneg fun v _ => mul_nonneg (hw'_nn u v)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = ∑ v ∈ Z, edgeFlux v := by
            dsimp only [edgeFlux]
            have hswap1 : ∑ χ : Ω, ∑ u : Fin m, ∑ v ∈ Z,
                w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| =
                ∑ χ : Ω, ∑ v ∈ Z, ∑ u : Fin m,
                  w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v| :=
              Finset.sum_congr rfl fun χ _ => Finset.sum_comm
            rw [hswap1, Finset.sum_comm, Finset.mul_sum]
  have hγZ_split : ∑ v ∈ Z, γ v = (∑ v ∈ Z, edgeFlux v) + ∑ t ∈ T ∩ Z, κ t := by
    dsimp only [γ]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    congr 1; ext v; simp [Finset.mem_inter, and_comm]
  have hκTZ_nn : 0 ≤ ∑ t ∈ T ∩ Z, κ t := Finset.sum_nonneg fun t _ => hκ_nn t
  dsimp only
  change (3 / 64 : ℝ) * K ≤ ∑ v ∈ Z, γ v
  linarith

/-- Universal constant in the reweighted second-eigenvalue upper bound from minor-closed
cost-weighted balanced separators: `λ₂*(Γ, π) ≤ minorFreeEigenConst * C_sep² * ln(2 + C_sep) * M`. -/
def minorFreeEigenConst : ℝ := 2e16

/-- Core per-weight eigenvalue bound: for every admissible symmetric edge weighting `w`
of a graph `Γ` whose minors satisfy `HasCostWeightedSeparator` with parameter `C_sep ≥ 1`,
`lambda2OfWeight π w ≤ minorFreeEigenConst * C_sep² * ln(2 + C_sep) * M`
where `M` is an upper bound on `π v`. -/
private theorem lambda2OfWeight_le_of_minorClosed_costWeightedSeparator {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {C_sep M : ℝ} (hC : 1 ≤ C_sep) (hM : ∀ v : Fin n, π v ≤ M)
    (hsep : HasMinorClosedCostWeightedSeparator Γ C_sep)
    {w : Fin n → Fin n → ℝ} (hw : IsAdmissibleWeight Γ π w) :
    lambda2OfWeight π w ≤ minorFreeEigenConst * C_sep ^ 2 * Real.log (2 + C_sep) * M := by
  classical
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at this; linarith
  have hlogC_ge1 : (1 : ℝ) ≤ Real.log (2 + C_sep) :=
    hlog3_ge1.trans (Real.log_le_log (by norm_num) (by linarith))
  have hM_pos : 0 < M := lt_of_lt_of_le (π.pos ⟨0, π.pos_n⟩) (hM _)
  set α : ℝ := lambda2OfWeight π w
  by_cases hsmall : α ≤ 65536 * M
  · have hC2 : (1 : ℝ) ≤ C_sep ^ 2 := by nlinarith only [hC]
    have hfac : (65536 : ℝ) ≤ minorFreeEigenConst * C_sep ^ 2 * Real.log (2 + C_sep) := by
      unfold minorFreeEigenConst
      nlinarith only [hC2, hlogC_ge1]
    exact hsmall.trans (mul_le_mul_of_nonneg_right hfac (le_of_lt hM_pos))
  push Not at hsmall
  have hα_pos : 0 < α := lt_trans (by positivity) hsmall
  have hαM : (65536 : ℝ) < α / M := (lt_div_iff₀ hM_pos).mpr hsmall
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by have := π.pos_n; omega
    have hα0 : α ≤ 0 := by
      unfold α lambda2OfWeight
      have hset_empty : { r : ℝ | ∃ f : Fin n → ℝ,
          (∑ v, π v * f v = 0) ∧ (∑ v, π v * (f v) ^ 2 = 1) ∧
          r = dirichletEnergy1D w f } = ∅ := by
        ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro f ⟨hmean, hnorm, _⟩
        have hv0 : ∀ v : Fin n, v = ⟨0, π.pos_n⟩ := fun v => Fin.ext (by omega)
        have hm : π ⟨0, π.pos_n⟩ * f ⟨0, π.pos_n⟩ = 0 := by
          have : ∑ v : Fin n, π v * f v = π ⟨0, π.pos_n⟩ * f ⟨0, π.pos_n⟩ := by
            rw [Finset.sum_eq_single ⟨0, π.pos_n⟩]
            · intro v _ hne; exact absurd (hv0 v) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
        have hf0 : f ⟨0, π.pos_n⟩ = 0 := (mul_eq_zero.mp hm).resolve_left (ne_of_gt (π.pos _))
        have h1 : ∑ v : Fin n, π v * (f v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v _ => by rw [hv0 v, hf0]; ring
        linarith
      rw [hset_empty, Real.sInf_empty]
    linarith
  -- Rayleigh inequality, `α ≤ 2`, and connectedness of `wt := w / M`.
  have hα_rayleigh : ∀ f : Fin n → ℝ, (∑ v : Fin n, π v * f v = 0) →
      α * ∑ v : Fin n, π v * (f v) ^ 2 ≤ dirichletEnergy1D w f := by
    intro f hmean
    set S := ∑ v : Fin n, π v * (f v) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, mul_zero]; exact dirichletEnergy1D_nonneg hw.nonneg f
    · let g : Fin n → ℝ := fun v => f v / Real.sqrt S
      have hg_mean : ∑ v : Fin n, π v * g v = 0 := by
        have : ∑ v : Fin n, π v * g v = (∑ v : Fin n, π v * f v) / Real.sqrt S := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by dsimp [g]; ring
        rw [this, hmean, zero_div]
      have hg_norm : ∑ v : Fin n, π v * (g v) ^ 2 = 1 := by
        have : ∑ v : Fin n, π v * (g v) ^ 2 = S / S := by
          dsimp only [S]; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by
            dsimp [g]; rw [div_pow, Real.sq_sqrt (le_of_lt hS_pos)]; ring
        rw [this, div_self (ne_of_gt hS_pos)]
      have hα_le : α ≤ dirichletEnergy1D w g := by
        refine csInf_le ⟨0, ?_⟩ ⟨g, hg_mean, hg_norm, rfl⟩
        rintro r ⟨_, _, _, rfl⟩; exact dirichletEnergy1D_nonneg hw.nonneg _
      have hEg : dirichletEnergy1D w g = dirichletEnergy1D w f / S := by
        unfold dirichletEnergy1D
        have : ∑ u : Fin n, ∑ v : Fin n, w u v * (g u - g v) ^ 2 =
            (∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) ^ 2) / S := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro v _
          dsimp [g]; rw [← sub_div, div_pow, Real.sq_sqrt (le_of_lt hS_pos)]; ring
        rw [this]; ring
      rw [hEg, le_div_iff₀ hS_pos] at hα_le
      exact hα_le
  have hw_deg_out : ∀ u : Fin n, ∑ v : Fin n, w u v ≤ π u := fun u => by
    have hsym : ∑ v : Fin n, w u v = ∑ v : Fin n, w v u :=
      Finset.sum_congr rfl fun v _ => hw.symm u v
    rw [hsym]; exact hw.deg_le u
  have hα_le2 : α ≤ 2 := by
    let v₀ : Fin n := ⟨0, π.pos_n⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    have hv01 : v₀ ≠ v₁ := fun h => by have := congrArg Fin.val h; simp [v₀, v₁] at this
    let f : Fin n → ℝ := fun v =>
      if v = v₀ then π v₁ else if v = v₁ then -(π v₀) else 0
    have hmean : ∑ v : Fin n, π v * f v = 0 := by
      rw [← Finset.sum_subset (show ({v₀, v₁} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)]
      · rw [Finset.sum_pair hv01]; simp only [f, ↓reduceIte, if_neg hv01.symm]; ring
      · intro v _ hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [f, hv.1, hv.2]
    have hnorm_pos : 0 < ∑ v : Fin n, π v * (f v) ^ 2 := by
      have hle := Finset.single_le_sum (f := fun v => π v * (f v) ^ 2)
        (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)) (Finset.mem_univ v₀)
      simp only [f, ↓reduceIte] at hle
      linarith [mul_pos (π.pos v₀) (sq_pos_of_pos (π.pos v₁))]
    have hE_le : dirichletEnergy1D w f ≤ 2 * ∑ v : Fin n, π v * (f v) ^ 2 := by
      have h1 : dirichletEnergy1D w f ≤ 2 * ∑ u : Fin n, (∑ v : Fin n, w u v) * (f u) ^ 2 := by
        unfold dirichletEnergy1D
        have hstep : ∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) ^ 2 ≤
            ∑ u : Fin n, ∑ v : Fin n, w u v * (2 * (f u) ^ 2 + 2 * (f v) ^ 2) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f u + f v)]) (hw.nonneg u v)
        have hsplit : ∑ u : Fin n, ∑ v : Fin n, w u v * (2 * (f u) ^ 2 + 2 * (f v) ^ 2) =
            4 * ∑ u : Fin n, (∑ v : Fin n, w u v) * (f u) ^ 2 := by
          have ha : ∀ u v, w u v * (2 * (f u) ^ 2 + 2 * (f v) ^ 2) =
              2 * (w u v * (f u) ^ 2) + 2 * (w u v * (f v) ^ 2) := fun u v => by ring
          simp_rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsym : ∑ u : Fin n, ∑ v : Fin n, w u v * (f v) ^ 2 =
              ∑ u : Fin n, ∑ v : Fin n, w u v * (f u) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hw.symm v u]
          rw [hsym]
          have hfac : ∑ u : Fin n, ∑ v : Fin n, w u v * (f u) ^ 2 =
              ∑ u : Fin n, (∑ v : Fin n, w u v) * (f u) ^ 2 :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
          rw [hfac]; ring
        linarith
      have h2 : 2 * ∑ u : Fin n, (∑ v : Fin n, w u v) * (f u) ^ 2 ≤
          2 * ∑ u : Fin n, π u * (f u) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_right (hw_deg_out u) (sq_nonneg _)) (by norm_num)
      exact h1.trans h2
    have hray := hα_rayleigh f hmean
    nlinarith only [hray, hE_le, hnorm_pos]
  let wt : Fin n → Fin n → ℝ := fun u v => w u v / M
  let μ : Fin n → ℝ := fun v => π v / M
  have hwt_nn : ∀ u v, 0 ≤ wt u v := fun u v => div_nonneg (hw.nonneg u v) (le_of_lt hM_pos)
  have hwt_sym : ∀ u v, wt u v = wt v u := fun u v => by simp [wt, hw.symm u v]
  have hwt_supp : ∀ u v, ¬ Γ.Adj u v → wt u v = 0 := fun u v h => by simp [wt, hw.support u v h]
  have hwt_deg : ∀ u, ∑ v : Fin n, wt u v ≤ 1 := fun u => by
    dsimp only [wt]; rw [← Finset.sum_div, div_le_one hM_pos]
    exact (hw_deg_out u).trans (hM u)
  have hμ_pos : ∀ v, 0 < μ v := fun v => div_pos (π.pos v) hM_pos
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => le_of_lt (hμ_pos v)
  have hE_wt : ∀ f : Fin n → ℝ, dirichletEnergy1D w f = M * dirichletEnergy1D wt f := fun f => by
    unfold dirichletEnergy1D; dsimp only [wt]
    have : ∑ u : Fin n, ∑ v : Fin n, w u v / M * (f u - f v) ^ 2 =
        (∑ u : Fin n, ∑ v : Fin n, w u v * (f u - f v) ^ 2) / M := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _; ring
    rw [this]; field_simp [ne_of_gt hM_pos]
  have hconn_wt : ∀ d : Fin n → ℝ, dirichletEnergy1D wt d = 0 → ∀ u v : Fin n, d u = d v := by
    intro d hd u v
    let c := ∑ y : Fin n, π y * d y
    let f : Fin n → ℝ := fun y => d y - c
    have hmean : ∑ y : Fin n, π y * f y = 0 := by
      have : ∑ y : Fin n, π y * f y = (∑ y : Fin n, π y * d y) - c * ∑ y : Fin n, π y := by
        simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      rw [this, π.sum_eq_one]; dsimp [c]; ring
    have hEf : dirichletEnergy1D w f = 0 := by
      have heq : dirichletEnergy1D w f = dirichletEnergy1D w d := by
        unfold dirichletEnergy1D; congr 1
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by dsimp [f]; ring
      rw [heq, hE_wt d, hd, mul_zero]
    have hray := hα_rayleigh f hmean
    rw [hEf] at hray
    have hsum_le : ∑ y : Fin n, π y * (f y) ^ 2 ≤ 0 := by nlinarith only [hray, hα_pos]
    have hsum0 : ∑ y : Fin n, π y * (f y) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun y _ => mul_nonneg (le_of_lt (π.pos y)) (sq_nonneg _))
    have hterm0 : ∀ y : Fin n, f y = 0 := fun y => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => mul_nonneg (le_of_lt (π.pos x)) (sq_nonneg _))).mp hsum0 y (Finset.mem_univ y)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt (π.pos y)))
    have hu := hterm0 u; have hv := hterm0 v; dsimp [f] at hu hv; linarith
  -- Step 1: Build the connected capacity chain!
  obtain ⟨r, B, hBne, hBconn, hBdisj, hchain, hK_ge, hr_le_K, hK_le_4r⟩ :=
    exists_connected_capacity_chain Γ π hM_pos hM hw hα_pos hα_le2 hα_rayleigh (by linarith : (32 : ℝ) ≤ α / M)
  set W : Finset (Fin n) := Finset.univ.biUnion B
  set K : ℝ := groundedCap wt μ α W
  have hK_gt256 : (256 : ℝ) < K := by linarith
  have hK_pos : 0 < K := by linarith
  have hr_gt64 : (64 : ℝ) < (r : ℝ) := by linarith
  have hr_ge65 : 65 ≤ r := by
    have : (64 : ℕ) < r := by exact_mod_cast hr_gt64
    omega
  -- Step 2: Contract `B_1, ..., B_r` into terminals `T` of a quotient graph `Γ'`.
  obtain ⟨m, Γ', φ, term, T, w', g', hquot, hφ_surj, hterm_inj, hT_eq, hT_card,
    hφ_term, hnotT_sing, hw'_nn, hw'_sym, hw'_supp, hw'_deg, hg'_nn, hE_eq, hG_eq, hdesc⟩ :=
    contractionQuotient_of_blocks Γ hwt_nn hwt_sym hwt_supp hwt_deg hμ_nn (le_of_lt hα_pos)
      B hBne hBconn hBdisj
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hconn' : ∀ d : Fin m → ℝ, dirichletEnergy1D w' d = 0 → ∀ y₁ y₂ : Fin m, d y₁ = d y₂ := by
    intro d hd y₁ y₂
    rw [hE_eq d] at hd
    obtain ⟨u₁, rfl⟩ := hφ_surj y₁
    obtain ⟨u₂, rfl⟩ := hφ_surj y₂
    exact hconn_wt (fun v => d (φ v)) hd u₁ u₂
  have hsep' : HasCostWeightedSeparator Γ' C_sep := by
    have hq' : IsContractionQuotient (Γ.comap (Function.Embedding.refl (Fin n))) Γ' := hquot
    exact hsep n m (Function.Embedding.refl (Fin n)) Γ' hq'
  -- Step 3: Canonical ungrounded harmonic extension operator `U` on `(w', T)`.
  let U : (Fin m → ℝ) → Fin m → ℝ := fun x =>
    Classical.choose (exists_ungrounded_harmonic hw'_nn hw'_sym T hT_ne x)
  have hU_spec : ∀ x : Fin m → ℝ,
      (∀ t ∈ T, U x t = x t) ∧
      (∀ h : Fin m → ℝ, (∀ t ∈ T, h t = x t) → dirichletEnergy1D w' (U x) ≤ dirichletEnergy1D w' h) ∧
      (∀ v ∉ T, ∑ u : Fin m, w' v u * (U x v - U x u) = 0) :=
    fun x => Classical.choose_spec (exists_ungrounded_harmonic hw'_nn hw'_sym T hT_ne x)
  have hU_bdry : ∀ x, ∀ t ∈ T, U x t = x t := fun x => (hU_spec x).1
  have hU_min : ∀ x h, (∀ t ∈ T, h t = x t) → dirichletEnergy1D w' (U x) ≤ dirichletEnergy1D w' h :=
    fun x => (hU_spec x).2.1
  have hU_harm : ∀ x, ∀ v ∉ T, ∑ u : Fin m, w' v u * (U x v - U x u) = 0 :=
    fun x => (hU_spec x).2.2
  have hU_ext : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t = y t) → U x = U y := fun x y hxy =>
    ungrounded_harmonic_unique hw'_sym hconn' T hT_ne
      (fun t ht => by rw [hU_bdry x t ht, hU_bdry y t ht, hxy t ht]) (hU_harm x) (hU_harm y)
  have hU_add : ∀ x y v, U (fun t => x t + y t) v = U x v + U y v := by
    intro x y
    have heq : U (fun t => x t + y t) = fun v => U x v + U y v :=
      ungrounded_harmonic_unique hw'_sym hconn' T hT_ne
        (fun t ht => by rw [hU_bdry _ t ht, hU_bdry x t ht, hU_bdry y t ht])
        (hU_harm _)
        (fun v hv => by
          have : ∑ u : Fin m, w' v u * (U x v + U y v - (U x u + U y u)) =
              (∑ u : Fin m, w' v u * (U x v - U x u)) + ∑ u : Fin m, w' v u * (U y v - U y u) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [this, hU_harm x v hv, hU_harm y v hv, add_zero])
    exact congrFun heq
  have hU_smul : ∀ (c : ℝ) x v, U (fun t => c * x t) v = c * U x v := by
    intro c x
    have heq : U (fun t => c * x t) = fun v => c * U x v :=
      ungrounded_harmonic_unique hw'_sym hconn' T hT_ne
        (fun t ht => by rw [hU_bdry _ t ht, hU_bdry x t ht])
        (hU_harm _)
        (fun v hv => by
          have : ∑ u : Fin m, w' v u * (c * U x v - c * U x u) =
              c * ∑ u : Fin m, w' v u * (U x v - U x u) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
          rw [this, hU_harm x v hv, mul_zero])
    exact congrFun heq
  have hU_one : ∀ v, U (fun _ => 1) v = 1 := by
    have heq : U (fun _ => 1) = fun _ => 1 :=
      ungrounded_harmonic_unique hw'_sym hconn' T hT_ne
        (fun t ht => hU_bdry _ t ht) (hU_harm _) (fun v _ => by simp)
    exact congrFun heq
  have hU_mono : ∀ x y : Fin m → ℝ, (∀ t ∈ T, x t ≤ y t) → ∀ v, U x v ≤ U y v :=
    fun x y hxy => ungrounded_harmonic_mono hw'_nn hw'_sym hconn' T hT_ne
      (fun t ht => by rw [hU_bdry x t ht, hU_bdry y t ht]; exact hxy t ht)
      (fun h hh => hU_min x h (fun t ht => (hh t ht).trans (hU_bdry x t ht)))
      (fun h hh => hU_min y h (fun t ht => (hh t ht).trans (hU_bdry y t ht)))
  have hU_nn : ∀ x : Fin m → ℝ, (∀ t ∈ T, 0 ≤ x t) → ∀ v, 0 ≤ U x v := fun x hx v => by
    have h0 : U (fun _ => 0) v = 0 := by have := hU_smul 0 (fun _ => 1) v; simpa using this
    rw [← h0]; exact hU_mono _ _ hx v
  -- Step 4: Grounded minimizer `f_W` descends to `H₁` on `Γ'`, yielding charges `κ` & Picone bound.
  obtain ⟨fW, hfW01, hfW1, hfWeq, hfWmin⟩ :=
    exists_groundedCap_minimizer hwt_nn hμ_nn (le_of_lt hα_pos) W
  obtain ⟨H₁, hH₁_pull⟩ := hdesc fW (fun i u hu v hv => by
    rw [hfW1 u (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩),
      hfW1 v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)])
  have hH₁_01 : ∀ y, 0 ≤ H₁ y ∧ H₁ y ≤ 1 := fun y => by
    obtain ⟨v, rfl⟩ := hφ_surj y; rw [hH₁_pull v]; exact hfW01 v
  have hH₁_T : ∀ t ∈ T, H₁ t = 1 := fun t ht => by
    rw [hT_eq] at ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v, hv⟩ := hBne i
    rw [← (hφ_term v i).mpr hv, hH₁_pull v]
    exact hfW1 v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  have hH₁_min : ∀ h : Fin m → ℝ, (∀ t ∈ T, h t = 1) →
      dirichletEnergy1D w' H₁ + ∑ y : Fin m, g' y * (H₁ y) ^ 2 ≤
        dirichletEnergy1D w' h + ∑ y : Fin m, g' y * (h y) ^ 2 := by
    intro h hh
    have hL : dirichletEnergy1D w' H₁ + ∑ y : Fin m, g' y * (H₁ y) ^ 2 = groundedEnergy wt μ α fW := by
      simp only [groundedEnergy, hE_eq H₁, hG_eq H₁, hH₁_pull]
    have hR : dirichletEnergy1D w' h + ∑ y : Fin m, g' y * (h y) ^ 2 =
        groundedEnergy wt μ α (fun v => h (φ v)) := by
      simp only [groundedEnergy, hE_eq h, hG_eq h]
    rw [hL, hR]
    exact hfWmin (fun v => h (φ v)) (fun v hvW => by
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvW
      rw [(hφ_term v i).mpr hvi]
      exact hh (term i) (hT_eq ▸ Finset.mem_image_of_mem term (Finset.mem_univ i)))
  have hH₁_harm : ∀ v ∉ T, (∑ u : Fin m, w' v u * (H₁ v - H₁ u)) + g' v * H₁ v = 0 := by
    intro v hvT
    let ev : Fin m → ℝ := fun y => if y = v then 1 else 0
    have hevT : ∀ t ∈ T, ev t = 0 := fun t ht => if_neg (fun h : t = v => hvT (h ▸ ht))
    -- First-order optimality of `Q(H₁ + t * ev) ≥ Q(H₁)`.
    set B := (∑ u : Fin m, w' v u * (H₁ v - H₁ u)) + g' v * H₁ v
    by_contra hBne0
    set Q := dirichletEnergy1D w' ev + ∑ y : Fin m, g' y * (ev y) ^ 2
    have hQ_nn : 0 ≤ Q := add_nonneg (dirichletEnergy1D_nonneg hw'_nn ev)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hg'_nn y) (sq_nonneg _))
    let s : ℝ := -B / (Q + 1)
    have hle := hH₁_min (fun y => H₁ y + s * ev y) (fun t ht => by rw [hH₁_T t ht, hevT t ht]; ring)
    have hexp : dirichletEnergy1D w' (fun y => H₁ y + s * ev y) +
        ∑ y : Fin m, g' y * (H₁ y + s * ev y) ^ 2 =
        (dirichletEnergy1D w' H₁ + ∑ y : Fin m, g' y * (H₁ y) ^ 2) + 2 * s * B + s ^ 2 * Q := by
      rw [dirichletEnergy1D_add_smul]
      have hB1 : dirichletBilin w' H₁ ev = ∑ u : Fin m, w' v u * (H₁ v - H₁ u) := by
        have hsym : dirichletBilin w' H₁ ev = dirichletBilin w' ev H₁ := by
          unfold dirichletBilin; congr 1
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hsym]; unfold dirichletBilin; rw [sum_by_parts_symm hw'_sym ev H₁]
        rw [Finset.sum_eq_single v]
        · simp [ev]
        · intro y _ hy; simp [ev, hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB2 : ∑ y : Fin m, g' y * (H₁ y + s * ev y) ^ 2 =
          (∑ y : Fin m, g' y * (H₁ y) ^ 2) + 2 * s * (g' v * H₁ v) +
            s ^ 2 * ∑ y : Fin m, g' y * (ev y) ^ 2 := by
        have hterm : ∀ y : Fin m, g' y * (H₁ y + s * ev y) ^ 2 =
            g' y * (H₁ y) ^ 2 + 2 * s * (g' y * H₁ y * ev y) + s ^ 2 * (g' y * (ev y) ^ 2) :=
          fun y => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcross : ∑ y : Fin m, g' y * H₁ y * ev y = g' v * H₁ v := by
          rw [Finset.sum_eq_single v]
          · simp [ev]
          · intro y _ hy; simp [ev, hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcross]
      rw [hB1, hB2]; dsimp only [B, Q]; ring
    rw [hexp] at hle
    have hQ1 : 0 < Q + 1 := by linarith
    have hcalc : 2 * s * B + s ^ 2 * Q = -B ^ 2 * (Q + 2) / (Q + 1) ^ 2 := by
      dsimp only [s]; field_simp [ne_of_gt hQ1]; ring
    have hneg : 2 * s * B + s ^ 2 * Q < 0 := by
      rw [hcalc]; exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hBne0]) (sq_pos_of_pos hQ1)
    linarith
  let κ : Fin m → ℝ := fun t => (∑ u : Fin m, w' t u * (1 - H₁ u)) + g' t
  have hκ_nn : ∀ t, 0 ≤ κ t := fun t =>
    add_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hw'_nn t u) (by linarith [(hH₁_01 u).2])) (hg'_nn t)
  have hκ_sum : ∑ t ∈ T, κ t = K := by
    have hE_H₁ : dirichletEnergy1D w' H₁ + ∑ y : Fin m, g' y * (H₁ y) ^ 2 = K := by
      have hL : dirichletEnergy1D w' H₁ + ∑ y : Fin m, g' y * (H₁ y) ^ 2 = groundedEnergy wt μ α fW := by
        simp only [groundedEnergy, hE_eq H₁, hG_eq H₁, hH₁_pull]
      rw [hL]; exact hfWeq
    rw [← hE_H₁]
    have h1 : dirichletEnergy1D w' H₁ = ∑ v : Fin m, H₁ v * ∑ u : Fin m, w' v u * (H₁ v - H₁ u) := by
      have : dirichletEnergy1D w' H₁ = (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m,
          w' u v * (H₁ u - H₁ v) * (H₁ u - H₁ v) := by
        unfold dirichletEnergy1D; congr 1
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [this, sum_by_parts_symm hw'_sym H₁ H₁]
    rw [h1, ← Finset.sum_add_distrib]
    symm
    have hsub : ∑ v : Fin m, (H₁ v * (∑ u : Fin m, w' v u * (H₁ v - H₁ u)) + g' v * (H₁ v) ^ 2) =
        ∑ t ∈ T, (H₁ t * (∑ u : Fin m, w' t u * (H₁ t - H₁ u)) + g' t * (H₁ t) ^ 2) := by
      symm; apply Finset.sum_subset (Finset.subset_univ T)
      intro v _ hvT
      have h0 := hH₁_harm v hvT
      calc
        H₁ v * (∑ u : Fin m, w' v u * (H₁ v - H₁ u)) + g' v * (H₁ v) ^ 2
            = H₁ v * ((∑ u : Fin m, w' v u * (H₁ v - H₁ u)) + g' v * H₁ v) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [hsub]
    apply Finset.sum_congr rfl; intro t ht
    rw [hH₁_T t ht]; dsimp only [κ]; ring
  have hpicone : ∀ h : Fin m → ℝ,
      ∑ t ∈ T, κ t * (h t) ^ 2 ≤ dirichletEnergy1D w' h + ∑ y : Fin m, g' y * (h y) ^ 2 :=
    fun h => picone_grounded_lower_bound hw'_nn hw'_sym hconn' hg'_nn T hT_ne H₁
      (fun v => (hH₁_01 v).1) hH₁_T hH₁_harm h
  -- Step 5: Terminal diagonal & charge bounds (`κ t ≤ 16`, `S₀(e_t) ≤ 16`, `∑ S₀(e_t) ≤ 4 K`).
  obtain ⟨hκ_le16, hS0_le16, hS0_sum⟩ :=
    capacity_chain_terminal_bounds hwt_nn hμ_pos hα_pos B hBne hchain φ term T
      hterm_inj hT_eq hφ_term hg'_nn hE_eq hG_eq hdesc κ hpicone U hU_min
  -- Step 6: Set up random `q`-coloring cost `γ` and apply `multiway_separator_of_costWeighted`!
  set s : ℝ := (r : ℝ) / 64
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  set q : ℕ := Nat.ceil (2 * s)
  have h2s_le_q : 2 * s ≤ (q : ℝ) := Nat.le_ceil (2 * s)
  have hq_ge2 : 2 ≤ q := by
    have : (2 : ℝ) < (q : ℝ) := by linarith
    have : 2 < q := by exact_mod_cast this
    omega
  have hq_le_K : (q : ℝ) ≤ K := by
    have hceil : (q : ℝ) < 2 * s + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [s] at hceil
    linarith
  let Ω := { t : Fin m // t ∈ T } → Fin q
  let indCol : Ω → Fin q → Fin m → ℝ := fun χ c v =>
    if hv : v ∈ T then (if χ ⟨v, hv⟩ = c then 1 else 0) else 0
  let edgeFlux : Fin m → ℝ := fun v =>
    (1 / (Fintype.card Ω : ℝ)) *
      ∑ χ : Ω, ∑ u : Fin m, w' u v * ∑ c : Fin q, |U (indCol χ c) u - U (indCol χ c) v|
  let γ : Fin m → ℝ := fun v => edgeFlux v + if v ∈ T then κ v else 0
  let β : Fin m → ℝ := fun v => if v ∈ T then 1 else 0
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hβ_nn : ∀ v, 0 ≤ β v := fun v => by dsimp [β]; split_ifs <;> norm_num
  have hγ_nn : ∀ v, 0 ≤ γ v := fun v => by
    dsimp only [γ, edgeFlux]
    refine add_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hΩ_pos))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hw'_nn _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))) ?_
    split_ifs
    · exact hκ_nn v
    · exact le_rfl
  obtain ⟨Z, hZ_comp, hZ_cost⟩ :=
    multiway_separator_of_costWeighted Γ' (by linarith : 0 ≤ C_sep) hsep' β γ hβ_nn hγ_nn hs_pos
  -- Step 7: Lower bound `(3 / 64) * K ≤ ∑ v ∈ Z, γ v`!
  have hα_rayleigh_wt : ∀ f : Fin n → ℝ, (∑ v : Fin n, π v * f v = 0) →
      α * ∑ v : Fin n, π v * (f v) ^ 2 ≤ dirichletEnergy1D (fun u v => M * wt u v) f := by
    intro f hmean
    have hEq : (fun u v => M * wt u v) = w := by
      funext u v; dsimp only [wt]; exact mul_div_cancel₀ _ (ne_of_gt hM_pos)
    rw [hEq]; exact hα_rayleigh f hmean
  have hγZ_ge : (3 / 64 : ℝ) * K ≤ ∑ v ∈ Z, γ v :=
    separator_flux_lower_bound hq_ge2 π hM_pos hα_rayleigh_wt Γ' φ T Z hT_ne
      hw'_nn hw'_sym hw'_supp hE_eq hG_eq U hU_bdry hU_harm hU_add hU_smul hU_one hU_ext hU_nn
      κ hκ_nn hκ_le16 hκ_sum hpicone rfl hr_le_K h2s_le_q hZ_comp
  -- Step 8: Upper bound `∑ v, (γ v)^2 ≤ 456 * (ln(q + 1) + 1) * K` and close the log loop!
  have hγ_l2 : ∑ v : Fin m, (γ v) ^ 2 ≤ 456 * (Real.log ((q : ℝ) + 1) + 1) * K :=
    coloring_cost_l2_bound hq_ge2 hw'_nn hw'_sym T hw'_deg U hU_bdry hU_harm hU_add hU_smul
      hU_one hU_ext hU_mono κ (le_of_lt hK_pos) (fun t _ => hκ_nn t) hκ_le16 hκ_sum hS0_le16 hS0_sum
  have hβ_sum : ∑ v : Fin m, β v = (r : ℝ) := by
    dsimp only [β]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have : Finset.univ.filter (fun v : Fin m => v ∈ T) = T := by ext v; simp
    rw [this, hT_card]
  have hratio : (∑ v : Fin m, β v) / s = 64 := by
    rw [hβ_sum]; dsimp only [s]; field_simp [show (r : ℝ) ≠ 0 by positivity]
  have hsqrt64 : Real.sqrt ((∑ v : Fin m, β v) / s) = 8 := by
    rw [hratio, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt64] at hZ_cost
  have hlog_mono : Real.log ((q : ℝ) + 1) + 1 ≤ Real.log (K + 1) + 1 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ) + 1) (by linarith : (q : ℝ) + 1 ≤ K + 1)
    linarith
  have hγ_l2' : ∑ v : Fin m, (γ v) ^ 2 ≤ 456 * (Real.log (K + 1) + 1) * K :=
    hγ_l2.trans (by nlinarith only [hlog_mono, hK_pos])
  have hγZ_le : (3 / 64 : ℝ) * K ≤ 800 * C_sep * Real.sqrt (456 * (Real.log (K + 1) + 1) * K) := by
    have h1 := hγZ_ge.trans hZ_cost
    have h2 : Real.sqrt (∑ v : Fin m, (γ v) ^ 2) ≤ Real.sqrt (456 * (Real.log (K + 1) + 1) * K) :=
      Real.sqrt_le_sqrt hγ_l2'
    have hC800 : 0 ≤ 800 * C_sep := by positivity
    nlinarith only [h1, h2, hC800]
  have hK_final : K ≤ 4.8e13 * C_sep ^ 2 * Real.log (2 + C_sep) :=
    close_log_eigenvalue_loop hK_pos hC hγZ_le
  have hα_div_M : α / M ≤ minorFreeEigenConst * C_sep ^ 2 * Real.log (2 + C_sep) := by
    unfold minorFreeEigenConst
    have hnn : 0 ≤ C_sep ^ 2 * Real.log (2 + C_sep) := by positivity
    nlinarith only [hK_ge, hK_final, hnn]
  exact (div_le_iff₀ hM_pos).mp hα_div_M

/-! ## 6. Master Reweighted Eigenvalue & `K_h`-Minor-Free Separator Theorems -/

/-- **Reweighted Second-Eigenvalue Bound from Minor-Closed Cost-Weighted Separators**:
if every minor (contraction quotient of an induced subgraph) of `Γ` satisfies the
cost-weighted balanced separator theorem with parameter `C_sep ≥ 1`, then for every
probability measure `μ` on `Fin n` with `μ v ≤ M` for all `v`,
`lambda2Star Γ μ ≤ minorFreeEigenConst * C_sep² * Real.log (2 + C_sep) * M`. -/
theorem lambda2Star_le_of_minorClosed_costWeightedSeparator {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {C_sep M : ℝ} (hC : 1 ≤ C_sep) (hM : ∀ v : Fin n, μ v ≤ M)
    (hsep : HasMinorClosedCostWeightedSeparator Γ C_sep) :
    lambda2Star Γ μ ≤ minorFreeEigenConst * C_sep ^ 2 * Real.log (2 + C_sep) * M := by
  have hM_pos : 0 < M := lt_of_lt_of_le (μ.pos ⟨0, μ.pos_n⟩) (hM _)
  have hlog_pos : 0 ≤ Real.log (2 + C_sep) := Real.log_nonneg (by linarith)
  have hRHS_nn : 0 ≤ minorFreeEigenConst * C_sep ^ 2 * Real.log (2 + C_sep) * M := by
    unfold minorFreeEigenConst; positivity
  by_cases hn2 : 2 ≤ n
  · refine (lambda2Star_le_lambda2Rayleigh Γ μ hn2).trans ?_
    unfold lambda2Rayleigh
    refine csSup_le ?_ ?_
    · exact ⟨lambda2OfWeight μ (fun _ _ => 0), fun _ _ => 0, zero_mem_admissibleWeights Γ μ, rfl⟩
    · rintro r ⟨w, hw, rfl⟩
      exact lambda2OfWeight_le_of_minorClosed_costWeightedSeparator Γ μ hC hM hsep hw
  · -- When `n = 1`, `lambda2Star Γ μ = 0 ≤ RHS` (since the set of unit embeddings is empty).
    have hn1 : n = 1 := by have := μ.pos_n; omega
    have hset_empty : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
        IsUnitEmbedding μ f ∧ r = supDirichletEnergy Γ μ f } = ∅ := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro f ⟨hf, _⟩
      have hv0 : ∀ v : Fin n, v = ⟨0, μ.pos_n⟩ := fun v => Fin.ext (by omega)
      have hcoord : ∀ j : Fin n, f ⟨0, μ.pos_n⟩ j = 0 := fun j => by
        have hm := hf.1 j
        have hsing : ∑ v : Fin n, μ v * f v j = μ ⟨0, μ.pos_n⟩ * f ⟨0, μ.pos_n⟩ j := by
          rw [Finset.sum_eq_single ⟨0, μ.pos_n⟩]
          · intro v _ hne; exact absurd (hv0 v) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at hm
        exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt (μ.pos _))
      have h0 : normSq μ f = 0 := by
        unfold normSq
        apply Finset.sum_eq_zero; intro v _
        rw [hv0 v]; unfold vecNormSq
        simp [hcoord]
      linarith [hf.2]
    unfold lambda2Star
    rw [hset_empty, Real.sInf_empty]
    exact hRHS_nn

/-- Specialization to `K_h`-minor-free graphs with cost-weighted separator constant
`C_sep = C₁ * h` (`3 ≤ h`, `1 ≤ C₁`):
`lambda2Star Γ μ ≤ (3 * minorFreeEigenConst * C₁² * (1 + ln C₁)) * h² * ln h * M`. -/
theorem lambda2Star_le_minorFree_of_costWeightedSeparator {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {h C₁ M : ℝ} (hh : 3 ≤ h) (hC₁ : 1 ≤ C₁) (hM : ∀ v : Fin n, μ v ≤ M)
    (hsep : HasMinorClosedCostWeightedSeparator Γ (C₁ * h)) :
    lambda2Star Γ μ ≤
      (3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)) * h ^ 2 * Real.log h * M := by
  have hCh : 1 ≤ C₁ * h := by nlinarith only [hh, hC₁]
  have hbase := lambda2Star_le_of_minorClosed_costWeightedSeparator Γ μ hCh hM hsep
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at this; linarith
  have hlogh_ge1 : (1 : ℝ) ≤ Real.log h :=
    hlog3_ge1.trans (Real.log_le_log (by norm_num) hh)
  have hlogC₁_nn : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlog_bound : Real.log (2 + C₁ * h) ≤ 3 * (1 + Real.log C₁) * Real.log h := by
    have hle : 2 + C₁ * h ≤ 3 * C₁ * h := by nlinarith only [hh, hC₁]
    have h1 := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog3_le : Real.log 3 ≤ Real.log h := Real.log_le_log (by norm_num) hh
    nlinarith only [h1, hlog3_le, hlogh_ge1, hlogC₁_nn]
  have hM_nn : 0 ≤ M := le_trans (le_of_lt (μ.pos ⟨0, μ.pos_n⟩)) (hM _)
  have hfac_nn : 0 ≤ minorFreeEigenConst * (C₁ * h) ^ 2 * M := by
    unfold minorFreeEigenConst; positivity
  calc
    lambda2Star Γ μ
        ≤ minorFreeEigenConst * (C₁ * h) ^ 2 * Real.log (2 + C₁ * h) * M := hbase
    _ = minorFreeEigenConst * (C₁ * h) ^ 2 * M * Real.log (2 + C₁ * h) := by ring
    _ ≤ minorFreeEigenConst * (C₁ * h) ^ 2 * M * (3 * (1 + Real.log C₁) * Real.log h) :=
          mul_le_mul_of_nonneg_left hlog_bound hfac_nn
    _ = (3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)) * h ^ 2 * Real.log h * M := by ring

/-- End-to-end `DirectedCutInput.accepts` corollary for minor-closed graph classes with
cost-weighted balanced separators (`C_sep = C₁ * h`) and Kostochka–Thomason edge sparsity:
any accepted output yields a constant-fraction balanced `O(h log h √n + n δ)` vertex separator
with explicit dependence on `C₁` and `C_e` and NO black-box eigenvalue hypothesis. -/
theorem accepts_minorFree_of_costWeightedSeparator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)}
    (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {h C_e C₁ : ℝ} (hh : 3 ≤ h) (hCe : 1 ≤ C_e) (hC₁ : 1 ≤ C₁)
    (hkt : ∑ v : Fin x.1.n, (deg Γ v : ℝ) ≤
      2 * C_e * h * Real.sqrt (Real.log h) * (x.1.n : ℝ))
    (hsep : HasMinorClosedCostWeightedSeparator Γ (C₁ * h)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let C_lam : ℝ := 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
          (h * Real.log h / Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
          (h * Real.log h * Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  let C_lam : ℝ := 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)
  have hC_lam_nn : 0 ≤ C_lam := by
    have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
    dsimp only [C_lam]; unfold minorFreeEigenConst; positivity
  refine accepts_minorFree_separator_simplified x y hacc hn4 hbi hπ hc hk hκ hh hCe hC_lam_nn hkt ?_
  intro k ι μ hμ
  have hμ_bd : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := fun i => by
    have h1 := hμ i
    rw [hπ (ι i)] at h1
    linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
  exact lambda2Star_le_minorFree_of_costWeightedSeparator (Γ.comap ι) μ hh hC₁ hμ_bd
    (hsep.comap ι)

/-- End-to-end Word-RAM `TDirectedSpectralCut` corollary for minor-closed graph classes
satisfying `HasMinorClosedCostWeightedSeparator Γ (C₁ * h)` and Kostochka–Thomason edge
sparsity: connects straight from the cost-weighted balanced separator theorem to a
near-linear-time Word-RAM solver producing constant-fraction balanced `O(h log h √n + n δ)`
vertex separators! -/
theorem tDirectedSpectralCut_minorFree_of_costWeightedSeparator
    (a : ℕ) (h_alg : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_cl C_e C₁ : ℝ}, 3 ≤ h_cl → 1 ≤ C_e → 1 ≤ C₁ →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
            2 * C_e * h_cl * Real.sqrt (Real.log h_cl) * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ (C₁ * h_cl) →
          let C_lam : ℝ := 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl / Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl * Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  (tDirectedSpectralCut_minorFree_separator a h_alg).mono (fun x y ⟨hacc, hspec⟩ =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_hcl _Ce C₁} hh hCe hC₁ hkt hsep => by
      have hClam_nn : 0 ≤ 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁) := by
        have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
        unfold minorFreeEigenConst; positivity
      exact hspec hn4 hbi hπ hc hk hκ hh hCe hClam_nn hkt (fun k ι μ hμ =>
        lambda2Star_le_minorFree_of_costWeightedSeparator (_Γ.comap ι) μ hh hC₁
          (fun i => by
            have h1 := hμ i; rw [hπ (ι i)] at h1
            linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring])
          (hsep.comap ι))⟩)

/-- End-to-end `DirectedCutInput.accepts` corollary for planar graphs satisfying Euler's
edge bound `∑ deg ≤ 6 n` and `HasMinorClosedCostWeightedSeparator Γ C_p` (`1 ≤ C_p`):
discharges the hereditary `λ₂*` bound via
`lambda2Star_le_of_minorClosed_costWeightedSeparator` and yields a constant-fraction
balanced `O(√(C_p² log(2 + C_p) · n) + n δ)` vertex separator with NO external eigenvalue
hypothesis. -/
theorem accepts_planar_of_costWeightedSeparator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)}
    (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {C_p : ℝ} (hCp : 1 ≤ C_p)
    (heuler : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ))
    (hsep : HasMinorClosedCostWeightedSeparator Γ C_p) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        7 * cutExpansionConst *
          Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        7 * cutExpansionConst *
          Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  let C_lam : ℝ := minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p)
  have hlog_nn : 0 ≤ Real.log (2 + C_p) := Real.log_nonneg (by linarith)
  have hC_lam_nn : 0 ≤ C_lam := by
    dsimp only [C_lam]; unfold minorFreeEigenConst; positivity
  refine accepts_planar_separator x y hacc hn4 hbi hπ hc hk hκ hC_lam_nn heuler ?_
  intro k ι μ hμ
  have hμ_bd : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := fun i => by
    have h1 := hμ i
    rw [hπ (ι i)] at h1
    linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
  exact lambda2Star_le_of_minorClosed_costWeightedSeparator (Γ.comap ι) μ hCp hμ_bd
    (hsep.comap ι)

/-- End-to-end Word-RAM `TDirectedSpectralCut` corollary for planar graphs satisfying
Euler's bound `∑ deg ≤ 6 n` and `HasMinorClosedCostWeightedSeparator Γ C_p` (`1 ≤ C_p`),
yielding constant-fraction balanced `O(√(C_p² log(2 + C_p) · n) + n δ)` vertex separators
with NO external eigenvalue hypothesis. -/
theorem tDirectedSpectralCut_planar_of_costWeightedSeparator
    (a : ℕ) (h_alg : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {C_p : ℝ}, 1 ≤ C_p →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ C_p →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst *
                Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst *
                Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h_alg.mono (fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_Cp} hCp heuler hsep =>
      accepts_planar_of_costWeightedSeparator x y hacc hn4 hbi hπ hc hk hκ hCp heuler hsep⟩)

/-- End-to-end `DirectedCutInput.accepts` corollary for bounded-genus graphs (`1 ≤ g ≤ n`)
satisfying Euler's bound `∑ deg ≤ 6 n + 12 g` and
`HasMinorClosedCostWeightedSeparator Γ (C_g * √g)` (`1 ≤ C_g`): discharges the hereditary
`λ₂*` bound via `lambda2Star_le_of_minorClosed_costWeightedSeparator` and yields a
constant-fraction balanced `O(C_g √(g log(2 + C_g √g) · n) + n δ)` vertex separator with
NO external eigenvalue hypothesis. -/
theorem accepts_boundedGenus_of_costWeightedSeparator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)}
    (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {g C_g : ℝ} (hg1 : 1 ≤ g) (hgn : g ≤ (x.1.n : ℝ)) (hCg : 1 ≤ C_g)
    (heuler : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g)
    (hsep : HasMinorClosedCostWeightedSeparator Γ (C_g * Real.sqrt g)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        7 * cutExpansionConst * C_g *
          Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        7 * cutExpansionConst * C_g *
          Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  have hsqrt_g_ge1 : (1 : ℝ) ≤ Real.sqrt g := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hg1
  have hCsep_ge1 : (1 : ℝ) ≤ C_g * Real.sqrt g := by nlinarith only [hCg, hsqrt_g_ge1]
  have hlog_nn : 0 ≤ Real.log (2 + C_g * Real.sqrt g) := Real.log_nonneg (by linarith)
  let C_lam : ℝ := minorFreeEigenConst * C_g ^ 2 * Real.log (2 + C_g * Real.sqrt g)
  have hC_lam_nn : 0 ≤ C_lam := by
    dsimp only [C_lam]; unfold minorFreeEigenConst; positivity
  have hres := accepts_boundedGenus_separator x y hacc hn4 hbi hπ hc hk hκ
    hg1 hgn hC_lam_nn heuler (fun k ι μ hμ => by
      have hμ_bd : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := fun i => by
        have h1 := hμ i
        rw [hπ (ι i)] at h1
        linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
      have hbase := lambda2Star_le_of_minorClosed_costWeightedSeparator (Γ.comap ι) μ
        hCsep_ge1 hμ_bd (hsep.comap ι)
      have hsq : (C_g * Real.sqrt g) ^ 2 = C_g ^ 2 * g := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have heq : minorFreeEigenConst * (C_g * Real.sqrt g) ^ 2 *
          Real.log (2 + C_g * Real.sqrt g) * (2 / (x.1.n : ℝ)) =
          C_lam * g * (2 / (x.1.n : ℝ)) := by
        dsimp only [C_lam]; rw [hsq]; ring
      exact hbase.trans_eq heq)
  have hCg_nn : 0 ≤ C_g := by linarith
  have hsqrt_div :
      Real.sqrt (C_lam * g / (x.1.n : ℝ)) =
        C_g * Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) /
          (x.1.n : ℝ)) := by
    have hrew : C_lam * g / (x.1.n : ℝ) =
        C_g ^ 2 * (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) / (x.1.n : ℝ)) := by
      dsimp only [C_lam]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg C_g), Real.sqrt_sq hCg_nn]
  have hsqrt_mul :
      Real.sqrt (C_lam * g * (x.1.n : ℝ)) =
        C_g * Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) *
          (x.1.n : ℝ)) := by
    have hrew : C_lam * g * (x.1.n : ℝ) =
        C_g ^ 2 * (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) * (x.1.n : ℝ)) := by
      dsimp only [C_lam]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg C_g), Real.sqrt_sq hCg_nn]
  refine ⟨hres.1, ?_, ?_⟩
  · have h := hres.2.1
    rw [hsqrt_div] at h
    linarith
  · have h := hres.2.2
    rw [hsqrt_mul] at h
    linarith

/-- End-to-end Word-RAM `TDirectedSpectralCut` corollary for bounded-genus graphs
(`1 ≤ g ≤ n`) satisfying Euler's bound `∑ deg ≤ 6 n + 12 g` and
`HasMinorClosedCostWeightedSeparator Γ (C_g * √g)` (`1 ≤ C_g`), yielding constant-fraction
balanced `O(C_g √(g log(2 + C_g √g) · n) + n δ)` vertex separators with NO external
eigenvalue hypothesis. -/
theorem tDirectedSpectralCut_boundedGenus_of_costWeightedSeparator
    (a : ℕ) (h_alg : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {g C_g : ℝ}, 1 ≤ g → g ≤ (x.1.n : ℝ) → 1 ≤ C_g →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g →
          HasMinorClosedCostWeightedSeparator Γ (C_g * Real.sqrt g) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * C_g *
                Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) /
                  (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * C_g *
                Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) *
                  (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h_alg.mono (fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_g _Cg} hg1 hgn hCg heuler hsep =>
      accepts_boundedGenus_of_costWeightedSeparator x y hacc hn4 hbi hπ hc hk hκ
        hg1 hgn hCg heuler hsep⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
