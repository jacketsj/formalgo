import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualCert
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallEntropy

set_option linter.all false

/-!
# Directed Spectral Rounding, Ball-Entropy Telescoping, and Cheeger Inequalities

Pure-mathematics formalization of `THEORY.md` §3.2 and Sections 7–9 of Spalding-Jamieson,
*Almost-Linear Time Convex Flows and Directed Spectral Cuts*:

- **Lemma 7.4** (`threshold_cut_exists`): 1D balanced threshold cut from a dual certificate
  for `|g(u) - g(v)|`, via purely finite telescoping sums over sorted breakpoints.
- **Lemma 8.1** (`rademacher_sq_expect`, `rademacher_abs_expect_ge`, `rademacher_excess_le`,
  `rademacher_tail`): Rademacher moment, Khintchine, excess, and sub-Gaussian tail bounds.
- **Lemma 8.2** (`reversible_walk_ballEntropy_bound`): `t² ≤ 4 e · Ξ_π(Γ)` for any family
  of `π`-reversible kernels supported on `Γ` (+ self-loops).
- **Lemma 8.3** (`projected_cost_expect_le`, `projected_moments`): expected projected
  certificate cost and `ℓ₁`/`ℓ₂` moments of `g_ξ(v) = ⟨ξ, f(v)⟩ + ‖f(v)‖₂² - ‖f‖_π²`.
- **Theorem 8.4** (`round_trial_success_prob`): `≥ 1/4096` single-trial rounding success
  probability with explicit balance `Ω(1/κ)` and expansion `O(√(cost · M · Ξ) + δ)`.
- **Corollary 5** (`directed_cheeger_general`, `directed_cheeger_vertex`,
  `directed_cheeger_edge`): directed Cheeger inequalities for mixed capacities, directed
  vertex expansion, and directed edge conductance (with `O(1)` factor, no `log(1/φ⃗)`).
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Lemma 7.4: 1D Balanced Threshold Cut from a Dual Certificate -/

/-- Finite telescoping sum of adjacent differences along `a : Fin m → ℝ`. -/
private theorem sum_diff_subrange {m : ℕ} (a : Fin m → ℝ)
    {p q : ℕ} (hpq : p ≤ q) (hq : q < m) :
    ∑ i ∈ (Finset.univ : Finset (Fin (m - 1))).filter (fun i => p ≤ i.val ∧ i.val < q),
      (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) =
      a ⟨q, hq⟩ - a ⟨p, by omega⟩ := by
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with heq | hlt
    · subst heq
      have hemp : (Finset.univ : Finset (Fin (m - 1))).filter
          (fun i => q + 1 ≤ i.val ∧ i.val < q + 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, sub_self]
    · have hpq' : p ≤ q := by omega
      have hq' : q < m := by omega
      let iq : Fin (m - 1) := ⟨q, by omega⟩
      have hsplit : (Finset.univ : Finset (Fin (m - 1))).filter
          (fun i => p ≤ i.val ∧ i.val < q + 1) =
          insert iq ((Finset.univ : Finset (Fin (m - 1))).filter
            (fun i => p ≤ i.val ∧ i.val < q)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, iq]
        omega
      have hnot : iq ∉ (Finset.univ : Finset (Fin (m - 1))).filter
          (fun i => p ≤ i.val ∧ i.val < q) := by
        simp [iq]
      rw [hsplit, Finset.sum_insert hnot, ih hpq' hq']
      dsimp only [iq]
      ring

/-- Upper bound on a sub-sum of nonnegative adjacent differences inside `[lo, hi]`. -/
private theorem sum_diff_filter_le {m : ℕ} (a : Fin m ↪o ℝ) {lo hi : ℝ}
    (hlo : ∃ p : Fin m, a p = lo) (hhi : ∃ q : Fin m, a q = hi) (hle : lo ≤ hi) :
    ∑ i ∈ (Finset.univ : Finset (Fin (m - 1))).filter
      (fun i => lo ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ hi),
      (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) = hi - lo := by
  obtain ⟨p, rfl⟩ := hlo
  obtain ⟨q, rfl⟩ := hhi
  have hpq : p.val ≤ q.val := by
    have : p ≤ q := a.le_iff_le.mp hle
    exact this
  have hfilt : (Finset.univ : Finset (Fin (m - 1))).filter
      (fun i => a p ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ a q) =
      (Finset.univ : Finset (Fin (m - 1))).filter (fun i => p.val ≤ i.val ∧ i.val < q.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a.le_iff_le, Fin.le_def]
    omega
  rw [hfilt]
  exact sum_diff_subrange a hpq q.isLt

/-- Step 1 of Lemma 7.4 for a single 1D function `h : Fin n → ℝ`:
the grid cut integral over `[tMed - W, tMed + W]` is at most `dualObj G c yV yE`. -/
private theorem single_sweep_cut_le {n m M : ℕ} (G : Digraph n m)
    (c : Capacities G) (h : Fin n → ℝ) {yV : Fin n → ℝ} {yE : Fin m → ℝ}
    (hyV_nn : ∀ v, 0 ≤ yV v) (hyE_nn : ∀ e, 0 ≤ yE e)
    (hyV_inf : ∀ v, c.cV v = none → yV v = 0)
    (hyE_inf : ∀ e, c.cE e = none → yE e = 0)
    (hcov : ∀ e : Fin m, h (G.head e) - h (G.tail e) ≤ yV (G.head e) + yE e)
    (tMed W : ℝ) (P : Finset ℝ) (a : Fin M ↪o ℝ)
    (hmem_a : ∀ x ∈ P, ∃ idx : Fin M, a idx = x)
    (hhv_P : ∀ v : Fin n, h v ∈ P) (hhy_P : ∀ v : Fin n, h v - yV v ∈ P)
    (ha_step : ∀ (i : Fin (M - 1)) (x : ℝ), x ∈ P →
      a ⟨i.val, by omega⟩ < x → a ⟨i.val + 1, by omega⟩ ≤ x)
    (hlen_pos : ∀ i : Fin (M - 1), 0 < a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) :
    (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => tMed - W ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed + W),
        (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
          cutCost G c (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))) ≤
      dualObj G c yV yE := by
  let S : Fin (M - 1) → Finset (Fin n) :=
    fun i => Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩)
  have hsub_le : ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
      (fun i => tMed - W ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed + W),
      (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) * cutCost G c (S i) ≤
      ∑ i : Fin (M - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) * cutCost G c (S i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => mul_nonneg (le_of_lt (hlen_pos i)) (cutCost_nonneg G c (S i)))
  have hper_i : ∀ i : Fin (M - 1), cutCost G c (S i) ≤
      (∑ v : Fin n, if h v - yV v ≤ a ⟨i.val, by omega⟩ ∧
          a ⟨i.val + 1, by omega⟩ ≤ h v then (c.cV v).toReal else 0) +
      (∑ e : Fin m, if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
          a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e) then
          (c.cE e).toReal else 0) := by
    intro i
    unfold cutCost
    have hterm : ∀ v ∈ (S i)ᶜ, (vertexCutCap G c (S i) v).toReal ≤
        (if h v - yV v ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v then
          (c.cV v).toReal else 0) +
        (∑ e ∈ G.inArcs v, if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
          a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then (c.cE e).toReal else 0) := by
      intro v hvSc
      have hv_gt : a ⟨i.val, by omega⟩ < h v := by
        have hnot : v ∉ S i := Finset.mem_compl.mp hvSc
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      have hv_ge_next : a ⟨i.val + 1, by omega⟩ ≤ h v := ha_step i (h v) (hhv_P v) hv_gt
      by_cases hvy : h v - yV v ≤ a ⟨i.val, by omega⟩
      · have hyV_pos : 0 < yV v := by linarith
        have hcV_some : (c.cV v).isSome := by
          cases hcv : c.cV v with
          | some _ => rfl
          | none => linarith [hyV_inf v hcv]
        have hleV : (vertexCutCap G c (S i) v).toReal ≤ (c.cV v).toReal :=
          Cap.toReal_min_le_left hcV_some
        have hsum_nn : 0 ≤ ∑ e ∈ G.inArcs v,
            if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then
              (c.cE e).toReal else 0 :=
          Finset.sum_nonneg (fun e _ => by
            split_ifs
            · exact Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e))
            · exact le_rfl)
        rw [if_pos ⟨hvy, hv_ge_next⟩]
        linarith
      · push Not at hvy
        have hvy_next : a ⟨i.val + 1, by omega⟩ ≤ h v - yV v :=
          ha_step i (h v - yV v) (hhy_P v) hvy
        have hall_some : ∀ e ∈ G.arcsTo (S i) v, (c.cE e).isSome := by
          intro e he
          simp only [Digraph.arcsTo, Finset.mem_filter, Finset.mem_univ, true_and, S] at he
          have hlt_e : h (G.tail e) < h v - yV v := lt_of_le_of_lt he.1 hvy
          have hyE_pos : 0 < yE e := by
            have hce := hcov e
            rw [he.2] at hce
            linarith
          cases hce' : c.cE e with
          | some _ => rfl
          | none => linarith [hyE_inf e hce']
        have hleE : (vertexCutCap G c (S i) v).toReal ≤
            ∑ e ∈ G.arcsTo (S i) v, (c.cE e).toReal := by
          unfold vertexCutCap
          rw [Cap.sum_eq_some hall_some]
          exact Cap.toReal_min_le_right rfl
        have hsubE : ∑ e ∈ G.arcsTo (S i) v, (c.cE e).toReal ≤
            ∑ e ∈ G.inArcs v, if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
              a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then (c.cE e).toReal else 0 := by
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            simp only [Digraph.arcsTo, Digraph.inArcs, Finset.mem_filter, Finset.mem_univ,
              true_and, S] at he ⊢
            exact ⟨he.2, he.1, hvy_next⟩
          · intro e _ _
            exact Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e))
        have hfirst_nn : 0 ≤ if h v - yV v ≤ a ⟨i.val, by omega⟩ ∧
            a ⟨i.val + 1, by omega⟩ ≤ h v then (c.cV v).toReal else 0 := by
          split_ifs
          · exact Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
          · exact le_rfl
        linarith
    have hsum_Sc := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum_Sc
    have hV_sub : ∑ v ∈ (S i)ᶜ, (if h v - yV v ≤ a ⟨i.val, by omega⟩ ∧
        a ⟨i.val + 1, by omega⟩ ≤ h v then (c.cV v).toReal else 0) ≤
        ∑ v : Fin n, (if h v - yV v ≤ a ⟨i.val, by omega⟩ ∧
          a ⟨i.val + 1, by omega⟩ ≤ h v then (c.cV v).toReal else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => by
        split_ifs
        · exact Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
        · exact le_rfl)
    have hE_sub : ∑ v ∈ (S i)ᶜ, ∑ e ∈ G.inArcs v,
        (if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then
          (c.cE e).toReal else 0) ≤
        ∑ e : Fin m, if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
          a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e) then
          (c.cE e).toReal else 0 := by
      have h1 : ∑ v ∈ (S i)ᶜ, ∑ e ∈ G.inArcs v,
          (if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then
            (c.cE e).toReal else 0) ≤
          ∑ v : Fin n, ∑ e ∈ G.inArcs v,
            (if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then
              (c.cE e).toReal else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          Finset.sum_nonneg (fun e _ => by
            split_ifs
            · exact Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e))
            · exact le_rfl))
      have h2 : ∑ v : Fin n, ∑ e ∈ G.inArcs v,
          (if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v - yV v then
            (c.cE e).toReal else 0) =
          ∑ e : Fin m, if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
            a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e) then
            (c.cE e).toReal else 0 := by
        simp_rw [Digraph.inArcs, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_eq_single (G.head e)]
        · simp
        · intro v _ hv
          simp [Ne.symm hv]
        · intro hab
          exact absurd (Finset.mem_univ _) hab
      linarith
    linarith
  have htotal : ∑ i : Fin (M - 1),
      (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) * cutCost G c (S i) ≤
      dualObj G c yV yE := by
    have h1 : ∑ i : Fin (M - 1),
        (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) * cutCost G c (S i) ≤
        (∑ v : Fin n, (c.cV v).toReal *
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => h v - yV v ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v),
            (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩)) +
        (∑ e : Fin m, (c.cE e).toReal *
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
              a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e)),
            (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩)) := by
      have hstep := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hper_i i) (le_of_lt (hlen_pos i)))
      simp_rw [mul_add, Finset.sum_add_distrib] at hstep
      have hVeq : ∑ i : Fin (M - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
          (∑ v : Fin n, if h v - yV v ≤ a ⟨i.val, by omega⟩ ∧
            a ⟨i.val + 1, by omega⟩ ≤ h v then (c.cV v).toReal else 0) =
          ∑ v : Fin n, (c.cV v).toReal *
            ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => h v - yV v ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v),
              (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      have hEeq : ∑ i : Fin (M - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
          (∑ e : Fin m, if h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
            a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e) then
            (c.cE e).toReal else 0) =
          ∑ e : Fin m, (c.cE e).toReal *
            ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
                a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e)),
              (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      linarith
    unfold dualObj
    have hV_tel : ∑ v : Fin n, (c.cV v).toReal *
        ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => h v - yV v ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v),
          (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) =
        ∑ v : Fin n, (c.cV v).toReal * yV v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [sum_diff_filter_le a (hmem_a _ (hhy_P v)) (hmem_a _ (hhv_P v)) (by linarith [hyV_nn v])]
      ring
    have hE_tel : ∑ e : Fin m, (c.cE e).toReal *
        ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
            a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e)),
          (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) ≤
        ∑ e : Fin m, (c.cE e).toReal * yE e := by
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e)))
      rcases le_or_gt (h (G.tail e)) (h (G.head e) - yV (G.head e)) with hle | hgt
      · rw [sum_diff_filter_le a (hmem_a _ (hhv_P (G.tail e)))
          (hmem_a _ (hhy_P (G.head e))) hle]
        linarith [hcov e]
      · have hemp : (Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => h (G.tail e) ≤ a ⟨i.val, by omega⟩ ∧
              a ⟨i.val + 1, by omega⟩ ≤ h (G.head e) - yV (G.head e)) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          linarith [hlen_pos i]
        rw [hemp, Finset.sum_empty]
        exact hyE_nn e
    linarith
  exact hsub_le.trans htotal

/-- Step 2 of Lemma 7.4 for a single 1D function `h : Fin n → ℝ`:
the grid balance integral over `[tMed - W, tMed + W]` equals `∑ v, π v * min |h v - tMed| W`. -/
private theorem single_sweep_bal_eq {n M : ℕ} (π : ProbMeasure n) (h : Fin n → ℝ)
    (tMed : ℝ) {W : ℝ} (hW : 0 ≤ W)
    (htMed_ge : (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => h v ≤ tMed)))
    (htMed_lt : ∀ t : ℝ, t < tMed →
      π.measure (Finset.univ.filter (fun v => h v ≤ t)) < 1 / 2)
    (P : Finset ℝ) (a : Fin M ↪o ℝ)
    (hmem_a : ∀ x ∈ P, ∃ idx : Fin M, a idx = x)
    (hhv_P : ∀ v : Fin n, h v ∈ P)
    (hlo_P : tMed - W ∈ P) (hmid_P : tMed ∈ P) (hhi_P : tMed + W ∈ P)
    (ha_step : ∀ (i : Fin (M - 1)) (x : ℝ), x ∈ P →
      a ⟨i.val, by omega⟩ < x → a ⟨i.val + 1, by omega⟩ ≤ x)
    (hlen_pos : ∀ i : Fin (M - 1), 0 < a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) :
    (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => tMed - W ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed + W),
        (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
          min (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩)))
            (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))ᶜ)) =
      ∑ v : Fin n, π v * min |h v - tMed| W := by
  let Win : Finset (Fin (M - 1)) := (Finset.univ : Finset (Fin (M - 1))).filter
    (fun i => tMed - W ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed + W)
  have hmu_eq : ∀ i ∈ Win,
      min (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩)))
        (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))ᶜ) =
      ∑ v : Fin n, if (a ⟨i.val + 1, by omega⟩ ≤ tMed ∧ h v ≤ a ⟨i.val, by omega⟩) ∨
          (tMed ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v) then π v else 0 := by
    intro i _
    by_cases hlt : a ⟨i.val, by omega⟩ < tMed
    · have hle_med : a ⟨i.val + 1, by omega⟩ ≤ tMed := ha_step i tMed hmid_P hlt
      have hlt_half := htMed_lt (a ⟨i.val, by omega⟩) hlt
      have hcomp_gt :
          1 / 2 < π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))ᶜ := by
        linarith [π.measure_add_compl (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))]
      rw [min_eq_left (by linarith)]
      unfold ProbMeasure.measure
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      have hnot_ge : ¬ tMed ≤ a ⟨i.val, by omega⟩ := not_le_of_gt hlt
      simp [hle_med, hnot_ge]
    · push Not at hlt
      have hge_half :
          (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩)) := by
        have hsub : Finset.univ.filter (fun v => h v ≤ tMed) ⊆
            Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          linarith
        exact htMed_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun v _ _ => le_of_lt (π.pos v)))
      have hcomp_le :
          π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))ᶜ ≤ 1 / 2 := by
        linarith [π.measure_add_compl (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))]
      rw [min_eq_right (by linarith)]
      unfold ProbMeasure.measure
      have hcompl_eq : (Finset.univ.filter (fun v : Fin n => h v ≤ a ⟨i.val, by omega⟩))ᶜ =
          Finset.univ.filter (fun v : Fin n => a ⟨i.val + 1, by omega⟩ ≤ h v) := by
        ext v
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        constructor
        · exact ha_step i (h v) (hhv_P v)
        · intro hle'
          linarith [hlen_pos i]
      rw [hcompl_eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      have hnot_le : ¬ a ⟨i.val + 1, by omega⟩ ≤ tMed := by linarith [hlen_pos i]
      simp [hlt, hnot_le]
  calc
    ∑ i ∈ Win, (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
        min (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩)))
          (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))ᶜ)
        = ∑ i ∈ Win, (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
            ∑ v : Fin n, if (a ⟨i.val + 1, by omega⟩ ≤ tMed ∧ h v ≤ a ⟨i.val, by omega⟩) ∨
              (tMed ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v) then π v else 0 :=
          Finset.sum_congr rfl (fun i hi => by rw [hmu_eq i hi])
    _ = ∑ v : Fin n, π v * ∑ i ∈ Win,
          if (a ⟨i.val + 1, by omega⟩ ≤ tMed ∧ h v ≤ a ⟨i.val, by omega⟩) ∨
            (tMed ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v) then
            (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
    _ = ∑ v : Fin n, π v * min |h v - tMed| W := by
          apply Finset.sum_congr rfl
          intro v _
          congr 1
          rcases lt_trichotomy (h v) tMed with hlt | heq | hgt
          · have habs : |h v - tMed| = tMed - h v := by
              rw [abs_of_neg (by linarith)]
              ring
            rw [habs]
            have hlo_mem : max (tMed - W) (h v) ∈ P := by
              rcases le_total (tMed - W) (h v) with hle | hle
              · rw [max_eq_right hle]; exact hhv_P v
              · rw [max_eq_left hle]; exact hlo_P
            have hfilt : (Win.filter (fun i =>
                (a ⟨i.val + 1, by omega⟩ ≤ tMed ∧ h v ≤ a ⟨i.val, by omega⟩) ∨
                  (tMed ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v))) =
                (Finset.univ : Finset (Fin (M - 1))).filter
                  (fun i => max (tMed - W) (h v) ≤ a ⟨i.val, by omega⟩ ∧
                    a ⟨i.val + 1, by omega⟩ ≤ tMed) := by
              ext i
              simp only [Win, Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff]
              constructor
              · rintro ⟨⟨h1, _⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
                · exact ⟨⟨h1, h4⟩, h3⟩
                · linarith [hlen_pos i]
              · rintro ⟨⟨h1, h2⟩, h3⟩
                exact ⟨⟨h1, by linarith⟩, Or.inl ⟨h3, h2⟩⟩
            rw [← Finset.sum_filter, hfilt,
              sum_diff_filter_le a (hmem_a _ hlo_mem) (hmem_a _ hmid_P)
                (max_le (by linarith) (le_of_lt hlt))]
            rcases le_total (tMed - W) (h v) with hle | hle
            · rw [max_eq_right hle, min_eq_left (by linarith)]
            · rw [max_eq_left hle, min_eq_right (by linarith)]; ring
          · rw [heq]
            have hemp : Win.filter (fun i =>
                (a ⟨i.val + 1, by omega⟩ ≤ tMed ∧ tMed ≤ a ⟨i.val, by omega⟩) ∨
                  (tMed ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed)) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> linarith [hlen_pos i]
            rw [← Finset.sum_filter, hemp, Finset.sum_empty, sub_self, abs_zero,
              min_eq_left hW]
          · have habs : |h v - tMed| = h v - tMed := abs_of_pos (by linarith)
            rw [habs]
            have hhi_mem : min (tMed + W) (h v) ∈ P := by
              rcases le_total (tMed + W) (h v) with hle | hle
              · rw [min_eq_left hle]; exact hhi_P
              · rw [min_eq_right hle]; exact hhv_P v
            have hfilt : (Win.filter (fun i =>
                (a ⟨i.val + 1, by omega⟩ ≤ tMed ∧ h v ≤ a ⟨i.val, by omega⟩) ∨
                  (tMed ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ h v))) =
                (Finset.univ : Finset (Fin (M - 1))).filter
                  (fun i => tMed ≤ a ⟨i.val, by omega⟩ ∧
                    a ⟨i.val + 1, by omega⟩ ≤ min (tMed + W) (h v)) := by
              ext i
              simp only [Win, Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff]
              constructor
              · rintro ⟨⟨_, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
                · linarith [hlen_pos i]
                · exact ⟨h3, ⟨h2, h4⟩⟩
              · rintro ⟨h1, ⟨h2, h3⟩⟩
                exact ⟨⟨by linarith, h2⟩, Or.inr ⟨h1, h3⟩⟩
            rw [← Finset.sum_filter, hfilt,
              sum_diff_filter_le a (hmem_a _ hmid_P) (hmem_a _ hhi_mem)
                (le_min (by linarith) (le_of_lt hgt))]
            rcases le_total (tMed + W) (h v) with hle | hle
            · rw [min_eq_left hle, min_eq_right (by linarith)]; ring
            · rw [min_eq_right hle, min_eq_left (by linarith)]

/-- Step 1 & Step 2 of Lemma 7.4 for a single 1D function `h : Fin n → ℝ`:
for any breakpoint grid `P` containing `{h v}`, `{h v - yV v}`, `t*`, `t* - W`, `t* + W`,
(a) the grid cut integral is at most `dualObj G c yV yE`, and
(b) the grid balance integral over `[t* - W, t* + W]` equals `∑ v, π v * min |h v - t*| W`. -/
private theorem single_sweep_bounds {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (h : Fin n → ℝ) {yV : Fin n → ℝ} {yE : Fin m → ℝ}
    (hyV_nn : ∀ v, 0 ≤ yV v) (hyE_nn : ∀ e, 0 ≤ yE e)
    (hyV_inf : ∀ v, c.cV v = none → yV v = 0)
    (hyE_inf : ∀ e, c.cE e = none → yE e = 0)
    (hcov : ∀ e : Fin m, h (G.head e) - h (G.tail e) ≤ yV (G.head e) + yE e)
    {W : ℝ} (hW : 0 ≤ W) :
    ∃ (tMed : ℝ) (M : ℕ) (a : Fin M ↪o ℝ),
      (∃ p : Fin M, a p = tMed - W) ∧
      (∃ q : Fin M, a q = tMed + W) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => tMed - W ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed + W),
          (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
            cutCost G c (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))) ≤
        dualObj G c yV yE ∧
      (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => tMed - W ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val + 1, by omega⟩ ≤ tMed + W),
          (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) *
            min (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩)))
              (π.measure (Finset.univ.filter (fun v => h v ≤ a ⟨i.val, by omega⟩))ᶜ)) =
        ∑ v : Fin n, π v * min |h v - tMed| W := by
  classical
  -- Construct a `π`-median `tMed` in `Finset.univ.image h`.
  let vals : Finset ℝ := Finset.univ.image h
  have hvals_ne : vals.Nonempty := by
    obtain ⟨v0⟩ := π.nonempty
    exact ⟨h v0, Finset.mem_image_of_mem h (Finset.mem_univ v0)⟩
  let medSet : Finset ℝ := vals.filter
    (fun t => (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => h v ≤ t)))
  have hmed_ne : medSet.Nonempty := by
    let vmax := vals.max' hvals_ne
    refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hvals_ne, ?_⟩⟩
    have huniv : Finset.univ.filter (fun v : Fin n => h v ≤ vmax) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' vals (h v) (Finset.mem_image_of_mem h (Finset.mem_univ v))
    rw [huniv, π.measure_univ]
    norm_num
  let tMed : ℝ := medSet.min' hmed_ne
  have htMed_ge : (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => h v ≤ tMed)) :=
    (Finset.mem_filter.mp (Finset.min'_mem medSet hmed_ne)).2
  have htMed_lt : ∀ t : ℝ, t < tMed →
      π.measure (Finset.univ.filter (fun v => h v ≤ t)) < 1 / 2 := by
    intro t htt
    let S := Finset.univ.filter (fun v : Fin n => h v ≤ t)
    by_cases hSne : S.Nonempty
    · let Svals := S.image h
      have hSvals_ne : Svals.Nonempty := hSne.image h
      let t' := Svals.max' hSvals_ne
      obtain ⟨v', hv'S, hv'eq⟩ := Finset.mem_image.mp (Finset.max'_mem Svals hSvals_ne)
      have ht'_le : t' ≤ t := by
        dsimp only [t']
        rw [← hv'eq]
        exact (Finset.mem_filter.mp hv'S).2
      have ht'_lt : t' < tMed := lt_of_le_of_lt ht'_le htt
      have ht'_not_med : t' ∉ medSet := fun hmem =>
        not_lt_of_ge (Finset.min'_le medSet t' hmem) ht'_lt
      have ht'_lt_half : π.measure (Finset.univ.filter (fun v => h v ≤ t')) < 1 / 2 := by
        by_contra hge
        push Not at hge
        have ht'_vals : t' ∈ vals := by
          dsimp only [t']
          rw [← hv'eq]
          exact Finset.mem_image_of_mem h (Finset.mem_univ v')
        exact ht'_not_med (Finset.mem_filter.mpr ⟨ht'_vals, hge⟩)
      have hsub : S ⊆ Finset.univ.filter (fun v => h v ≤ t') := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.le_max' Svals (h v) (Finset.mem_image_of_mem h hv)
      have hle : π.measure S ≤ π.measure (Finset.univ.filter (fun v => h v ≤ t')) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (π.pos v))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      change π.measure S < 1 / 2
      rw [hSne]
      simp [ProbMeasure.measure]
  -- Build the finite breakpoint grid `P`.
  let P : Finset ℝ :=
    vals ∪ (Finset.univ.image (fun v => h v - yV v)) ∪ {tMed - W, tMed, tMed + W}
  let M : ℕ := P.card
  let a : Fin M ↪o ℝ := P.orderEmbOfFin rfl
  have hmem_a : ∀ x ∈ P, ∃ idx : Fin M, a idx = x := by
    intro x hx
    have hrange : Set.range a = (P : Set ℝ) := Finset.range_orderEmbOfFin P rfl
    have : x ∈ Set.range a := by rw [hrange]; exact hx
    exact this
  have hhv_P : ∀ v : Fin n, h v ∈ P := fun v =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem h (Finset.mem_univ v)))
  have hhy_P : ∀ v : Fin n, h v - yV v ∈ P := fun v =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun u => h u - yV u) (Finset.mem_univ v)))
  have hlo_P : tMed - W ∈ P := Finset.mem_union_right _ (by simp)
  have hmid_P : tMed ∈ P := Finset.mem_union_right _ (by simp)
  have hhi_P : tMed + W ∈ P := Finset.mem_union_right _ (by simp)
  have ha_step : ∀ (i : Fin (M - 1)) (x : ℝ), x ∈ P →
      a ⟨i.val, by omega⟩ < x → a ⟨i.val + 1, by omega⟩ ≤ x := by
    intro i x hx hlt
    obtain ⟨idx, rfl⟩ := hmem_a x hx
    have hidx : (⟨i.val, by omega⟩ : Fin M) < idx := a.lt_iff_lt.mp hlt
    have hle : (⟨i.val + 1, by omega⟩ : Fin M) ≤ idx := by
      change i.val + 1 ≤ idx.val
      exact hidx
    exact a.le_iff_le.mpr hle
  have hlen_pos : ∀ i : Fin (M - 1), 0 < a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩ := by
    intro i
    have hlt : (⟨i.val, by omega⟩ : Fin M) < ⟨i.val + 1, by omega⟩ := by
      change i.val < i.val + 1; omega
    linarith [a.lt_iff_lt.mpr hlt]
  exact ⟨tMed, M, a, hmem_a _ hlo_P, hmem_a _ hhi_P,
    single_sweep_cut_le G c h hyV_nn hyE_nn hyV_inf hyE_inf hcov tMed W P a
      hmem_a hhv_P hhy_P ha_step hlen_pos,
    single_sweep_bal_eq π h tMed hW htMed_ge htMed_lt P a
      hmem_a hhv_P hlo_P hmid_P hhi_P ha_step hlen_pos⟩

/-- **Lemma 7.4** (`threshold_cut_exists`):
for any centred `g : Fin n → ℝ` with `F = ∑ π |g| > 0`, `Q = ∑ π g²`, and any dual
certificate `(yV, yE, φ)` for `|g(tail e) - g(head e)|`, there is a prefix cut
`S = {v | (φ ± g)(v) ≤ t}` satisfying:
- `F² / (64 Q) ≤ min(π(S), π(Sᶜ))`,
- `cutCost G c S ≤ (4 * dualObj G c yV yE / F) * min(π(S), π(Sᶜ))`, and
- `expansion G π c S ≤ 4 * dualObj G c yV yE / F`. -/
theorem threshold_cut_exists {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {g : Fin n → ℝ}
    (hcent : ∑ v : Fin n, π v * g v = 0)
    (hF_pos : 0 < ∑ v : Fin n, π v * |g v|)
    {yV : Fin n → ℝ} {yE : Fin m → ℝ} {φ : Fin n → ℝ}
    (hcert : IsDualCert G c (fun e => |g (G.tail e) - g (G.head e)|) yV yE φ) :
    let F := ∑ v : Fin n, π v * |g v|
    let Q := ∑ v : Fin n, π v * (g v) ^ 2
    ∃ (sgn : Bool) (t : ℝ),
      let S := Finset.univ.filter (fun v => (if sgn then φ v + g v else φ v - g v) ≤ t)
      F ^ 2 / (64 * Q) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      cutCost G c S ≤ (4 * dualObj G c yV yE / F) * min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤ 4 * dualObj G c yV yE / F := by
  classical
  intro F Q
  -- Rescale by `1 / F` so `F' = 1`, `Q' = Q / F² > 0`.
  have hQ_pos : 0 < Q := by
    have hcs : F ^ 2 ≤ (∑ v : Fin n, π v) * Q := by
      have h1 : F = ∑ v : Fin n, Real.sqrt (π v) * (Real.sqrt (π v) * |g v|) := by
        dsimp only [F]
        apply Finset.sum_congr rfl
        intro v _
        rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
      rw [h1]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : Fin n => Real.sqrt (π v)) (fun v : Fin n => Real.sqrt (π v) * |g v|)
      have hL : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = ∑ v : Fin n, π v :=
        Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (le_of_lt (π.pos v)))
      have hR : ∑ v : Fin n, (Real.sqrt (π v) * |g v|) ^ 2 = Q := by
        dsimp only [Q]
        apply Finset.sum_congr rfl
        intro v _
        rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs]
      rwa [hL, hR] at h2
    rw [π.sum_eq_one, one_mul] at hcs
    nlinarith
  let g' : Fin n → ℝ := fun v => g v / F
  let yV' : Fin n → ℝ := fun v => yV v / F
  let yE' : Fin m → ℝ := fun e => yE e / F
  let φ' : Fin n → ℝ := fun v => φ v / F
  let Q' : ℝ := Q / F ^ 2
  have hQ'_pos : 0 < Q' := div_pos hQ_pos (sq_pos_of_pos hF_pos)
  have hg'_cent : ∑ v : Fin n, π v * g' v = 0 := by
    have h1 : ∑ v : Fin n, π v * g' v = (∑ v : Fin n, π v * g v) / F := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun v _ => by dsimp only [g']; ring)
    rw [h1, hcent, zero_div]
  have hg'_F : ∑ v : Fin n, π v * |g' v| = 1 := by
    have h1 : ∑ v : Fin n, π v * |g' v| = F / F := by
      dsimp only [F]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [g']
      rw [abs_div, abs_of_pos hF_pos]
      ring
    rw [h1, div_self (ne_of_gt hF_pos)]
  have hg'_Q : ∑ v : Fin n, π v * (g' v) ^ 2 = Q' := by
    dsimp only [Q', Q]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [g']
    rw [div_pow]
    ring
  have hobj' : dualObj G c yV' yE' = dualObj G c yV yE / F := by
    unfold dualObj
    dsimp only [yV', yE']
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl (fun v _ => by ring)
    · exact Finset.sum_congr rfl (fun e _ => by ring)
  let hP : Fin n → ℝ := fun v => φ' v + g' v
  let hM : Fin n → ℝ := fun v => φ' v - g' v
  have hcov_P : ∀ e : Fin m, hP (G.head e) - hP (G.tail e) ≤ yV' (G.head e) + yE' e := by
    intro e
    have hc := hcert.cover e
    have habs : g (G.head e) - g (G.tail e) ≤ |g (G.tail e) - g (G.head e)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h1 : (φ (G.head e) + g (G.head e)) - (φ (G.tail e) + g (G.tail e)) ≤
        yV (G.head e) + yE e := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hF_pos)
    dsimp only [hP, φ', g', yV', yE']
    linarith [show ((φ (G.head e) + g (G.head e)) - (φ (G.tail e) + g (G.tail e))) / F =
      φ (G.head e) / F + g (G.head e) / F - (φ (G.tail e) / F + g (G.tail e) / F) by ring,
      show (yV (G.head e) + yE e) / F = yV (G.head e) / F + yE e / F by ring]
  have hcov_M : ∀ e : Fin m, hM (G.head e) - hM (G.tail e) ≤ yV' (G.head e) + yE' e := by
    intro e
    have hc := hcert.cover e
    have habs : g (G.tail e) - g (G.head e) ≤ |g (G.tail e) - g (G.head e)| := le_abs_self _
    have h1 : (φ (G.head e) - g (G.head e)) - (φ (G.tail e) - g (G.tail e)) ≤
        yV (G.head e) + yE e := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hF_pos)
    dsimp only [hM, φ', g', yV', yE']
    linarith [show ((φ (G.head e) - g (G.head e)) - (φ (G.tail e) - g (G.tail e))) / F =
      φ (G.head e) / F - g (G.head e) / F - (φ (G.tail e) / F - g (G.tail e) / F) by ring,
      show (yV (G.head e) + yE e) / F = yV (G.head e) / F + yE e / F by ring]
  obtain ⟨tP, MP, aP, hloP, hhiP, hcutP, hbalP⟩ :=
    single_sweep_bounds G π c hP
      (fun v => div_nonneg (hcert.yV_nonneg v) (le_of_lt hF_pos))
      (fun e => div_nonneg (hcert.yE_nonneg e) (le_of_lt hF_pos))
      (fun v hv => by simp [hcert.yV_zero_of_inf v hv])
      (fun e he => by simp [hcert.yE_zero_of_inf e he])
      hcov_P (by positivity : 0 ≤ 4 * Q')
  obtain ⟨tM, MM, aM, hloM, hhiM, hcutM, hbalM⟩ :=
    single_sweep_bounds G π c hM
      (fun v => div_nonneg (hcert.yV_nonneg v) (le_of_lt hF_pos))
      (fun e => div_nonneg (hcert.yE_nonneg e) (le_of_lt hF_pos))
      (fun v hv => by simp [hcert.yV_zero_of_inf v hv])
      (fun e he => by simp [hcert.yE_zero_of_inf e he])
      hcov_M (by positivity : 0 ≤ 4 * Q')
  -- Step 2 combination: sum of the two balance integrals ≥ 3 / 4.
  have hbal_sum_ge : (3 / 4 : ℝ) ≤
      (∑ v : Fin n, π v * min |hP v - tP| (4 * Q')) +
        (∑ v : Fin n, π v * min |hM v - tM| (4 * Q')) := by
    let tBar : ℝ := (tP - tM) / 2
    have htri : ∀ v : Fin n,
        2 * min |g' v - tBar| (2 * Q') ≤
          min |hP v - tP| (4 * Q') + min |hM v - tM| (4 * Q') := by
      intro v
      have hdiff : (hP v - tP) - (hM v - tM) = 2 * (g' v - tBar) := by
        dsimp only [hP, hM, tBar]
        ring
      have h1 : 2 * |g' v - tBar| ≤ |hP v - tP| + |hM v - tM| := by
        have h2 : |2 * (g' v - tBar)| = 2 * |g' v - tBar| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [← h2, ← hdiff]
        exact abs_sub _ _
      have h2 : min (|hP v - tP| + |hM v - tM|) (4 * Q') ≤
          min |hP v - tP| (4 * Q') + min |hM v - tM| (4 * Q') := by
        rcases le_total |hP v - tP| (4 * Q') with ha | ha <;>
          rcases le_total |hM v - tM| (4 * Q') with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]; exact min_le_left _ _
        · rw [min_eq_left ha, min_eq_right hb]
          exact (min_le_right _ _).trans (by linarith [abs_nonneg (hP v - tP)])
        · rw [min_eq_right ha, min_eq_left hb]
          exact (min_le_right _ _).trans (by linarith [abs_nonneg (hM v - tM)])
        · rw [min_eq_right ha, min_eq_right hb]
          exact (min_le_right _ _).trans (by linarith)
      have h3 : 2 * min |g' v - tBar| (2 * Q') = min (2 * |g' v - tBar|) (4 * Q') := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        ring_nf
      rw [h3]
      exact (min_le_min_right (4 * Q') h1).trans h2
    -- Choose the half-space `R` opposite the sign of `tBar`.
    let R : Finset (Fin n) :=
      if 0 ≤ tBar then Finset.univ.filter (fun v => g' v ≤ 0)
      else Finset.univ.filter (fun v => 0 ≤ g' v)
    have hR_abs : ∀ v ∈ R, |g' v| ≤ |g' v - tBar| := by
      intro v hv
      dsimp only [R] at hv
      split_ifs at hv with ht
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [abs_of_nonpos hv, abs_of_nonpos (by linarith)]
        linarith
      · push Not at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [abs_of_nonneg hv, abs_of_nonneg (by linarith)]
        linarith
    have hR_half : ∑ v ∈ R, π v * |g' v| = 1 / 2 := by
      have hpos_neg : (∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * g' v) +
          (∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * g' v) = 0 := by
        rw [← Finset.sum_union]
        · have huniv : Finset.univ.filter (fun v : Fin n => 0 ≤ g' v) ∪
              Finset.univ.filter (fun v : Fin n => g' v < 0) = Finset.univ := by
            ext v
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact le_or_gt 0 (g' v)
          rw [huniv]
          exact hg'_cent
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          linarith
      have hpos_abs : (∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * g' v) -
          (∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * g' v) = 1 := by
        have hA : ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * g' v =
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * |g' v| :=
          Finset.sum_congr rfl (fun v hv => by
            rw [abs_of_nonneg (Finset.mem_filter.mp hv).2])
        have hB : -(∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * g' v) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * |g' v| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun v hv => by
            rw [abs_of_neg (Finset.mem_filter.mp hv).2]; ring)
        have hsum : (∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * |g' v|) +
            (∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * |g' v|) = 1 := by
          rw [← Finset.sum_union]
          · have huniv : Finset.univ.filter (fun v : Fin n => 0 ≤ g' v) ∪
                Finset.univ.filter (fun v : Fin n => g' v < 0) = Finset.univ := by
              ext v
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact le_or_gt 0 (g' v)
            rw [huniv]
            exact hg'_F
          · rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
            linarith
        linarith
      dsimp only [R]
      split_ifs with ht
      · have hle_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v ≤ 0), π v * |g' v| =
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * |g' v| := by
          symm
          apply Finset.sum_subset
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact le_of_lt hv
          · intro v hv hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv hnot
            have : g' v = 0 := le_antisymm hv hnot
            simp [this]
        have hB : -(∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * g' v) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => g' v < 0), π v * |g' v| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun v hv => by
            rw [abs_of_neg (Finset.mem_filter.mp hv).2]; ring)
        linarith
      · have hA : ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * g' v =
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ g' v), π v * |g' v| :=
          Finset.sum_congr rfl (fun v hv => by
            rw [abs_of_nonneg (Finset.mem_filter.mp hv).2])
        linarith
    have hmin_quad : ∀ z : ℝ, 0 ≤ z → z - z ^ 2 / (8 * Q') ≤ min z (2 * Q') := by
      intro z hz
      rcases le_or_gt z (2 * Q') with hle | hgt
      · rw [min_eq_left hle]
        have hnn : 0 ≤ z ^ 2 / (8 * Q') := div_nonneg (sq_nonneg z) (by positivity)
        linarith
      · rw [min_eq_right (le_of_lt hgt)]
        have hsq : 0 ≤ (z - 4 * Q') ^ 2 := sq_nonneg _
        have h1 : (z - 2 * Q') * (8 * Q') ≤ z ^ 2 := by nlinarith
        have h2 : z - 2 * Q' ≤ z ^ 2 / (8 * Q') := (le_div_iff₀ (by positivity)).mpr h1
        linarith
    have hR_bound : (3 / 8 : ℝ) ≤ ∑ v : Fin n, π v * min |g' v - tBar| (2 * Q') := by
      have hsub : ∑ v ∈ R, π v * min |g' v - tBar| (2 * Q') ≤
          ∑ v : Fin n, π v * min |g' v - tBar| (2 * Q') :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => mul_nonneg (le_of_lt (π.pos v)) (le_min (abs_nonneg _) (by positivity)))
      have hR_ge : (3 / 8 : ℝ) ≤ ∑ v ∈ R, π v * min |g' v - tBar| (2 * Q') := by
        have hstep : ∑ v ∈ R, π v * (|g' v| - (g' v) ^ 2 / (8 * Q')) ≤
            ∑ v ∈ R, π v * min |g' v - tBar| (2 * Q') := by
          apply Finset.sum_le_sum
          intro v hv
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (π.pos v))
          have h1 := hmin_quad |g' v| (abs_nonneg _)
          rw [sq_abs] at h1
          exact h1.trans (min_le_min_right (2 * Q') (hR_abs v hv))
        have hQ_sub : ∑ v ∈ R, π v * (g' v) ^ 2 ≤ Q' := by
          rw [← hg'_Q]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun v _ _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
        have hsplit : ∑ v ∈ R, π v * (|g' v| - (g' v) ^ 2 / (8 * Q')) =
            (∑ v ∈ R, π v * |g' v|) - (∑ v ∈ R, π v * (g' v) ^ 2) / (8 * Q') := by
          rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        have hdiv : (∑ v ∈ R, π v * (g' v) ^ 2) / (8 * Q') ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      linarith
    have h2sum : 2 * ∑ v : Fin n, π v * min |g' v - tBar| (2 * Q') ≤
        (∑ v : Fin n, π v * min |hP v - tP| (4 * Q')) +
          (∑ v : Fin n, π v * min |hM v - tM| (4 * Q')) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      have h1 := mul_le_mul_of_nonneg_left (htri v) (le_of_lt (π.pos v))
      linarith
    linarith
  -- Step 3: Filter to good intervals (`μ ≥ 1 / (64 Q')`) and average.
  let WinP := (Finset.univ : Finset (Fin (MP - 1))).filter
    (fun i => tP - 4 * Q' ≤ aP ⟨i.val, by omega⟩ ∧ aP ⟨i.val + 1, by omega⟩ ≤ tP + 4 * Q')
  let WinM := (Finset.univ : Finset (Fin (MM - 1))).filter
    (fun i => tM - 4 * Q' ≤ aM ⟨i.val, by omega⟩ ∧ aM ⟨i.val + 1, by omega⟩ ≤ tM + 4 * Q')
  let muP : Fin (MP - 1) → ℝ := fun i =>
    min (π.measure (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)))
      (π.measure (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩))ᶜ)
  let muM : Fin (MM - 1) → ℝ := fun i =>
    min (π.measure (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)))
      (π.measure (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩))ᶜ)
  let GoodP := WinP.filter (fun i => 1 / (64 * Q') ≤ muP i)
  let GoodM := WinM.filter (fun i => 1 / (64 * Q') ≤ muM i)
  have hlenP_sum : ∑ i ∈ WinP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) = 8 * Q' := by
    rw [sum_diff_filter_le aP hloP hhiP (by linarith)]
    ring
  have hlenM_sum : ∑ i ∈ WinM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) = 8 * Q' := by
    rw [sum_diff_filter_le aM hloM hhiM (by linarith)]
    ring
  have hlenP_pos : ∀ i : Fin (MP - 1), 0 < aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩ := by
    intro i
    have : (⟨i.val, by omega⟩ : Fin MP) < ⟨i.val + 1, by omega⟩ := by
      change i.val < i.val + 1; omega
    linarith [aP.lt_iff_lt.mpr this]
  have hlenM_pos : ∀ i : Fin (MM - 1), 0 < aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩ := by
    intro i
    have : (⟨i.val, by omega⟩ : Fin MM) < ⟨i.val + 1, by omega⟩ := by
      change i.val < i.val + 1; omega
    linarith [aM.lt_iff_lt.mpr this]
  have hbadP : ∑ i ∈ WinP.filter (fun i => ¬ 1 / (64 * Q') ≤ muP i),
      (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i ≤ 1 / 8 := by
    have h1 : ∑ i ∈ WinP.filter (fun i => ¬ 1 / (64 * Q') ≤ muP i),
        (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i ≤
        (∑ i ∈ WinP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩)) * (1 / (64 * Q')) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (fun i hi => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (le_of_lt (hlenP_pos i)) (by positivity)))
      have hlt : muP i < 1 / (64 * Q') := not_le.mp (Finset.mem_filter.mp hi).2
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (hlenP_pos i))
    rw [hlenP_sum] at h1
    have h2 : 8 * Q' * (1 / (64 * Q')) = 1 / 8 := by
      field_simp [ne_of_gt hQ'_pos]
      ring
    linarith
  have hbadM : ∑ i ∈ WinM.filter (fun i => ¬ 1 / (64 * Q') ≤ muM i),
      (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i ≤ 1 / 8 := by
    have h1 : ∑ i ∈ WinM.filter (fun i => ¬ 1 / (64 * Q') ≤ muM i),
        (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i ≤
        (∑ i ∈ WinM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩)) * (1 / (64 * Q')) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (fun i hi => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (le_of_lt (hlenM_pos i)) (by positivity)))
      have hlt : muM i < 1 / (64 * Q') := not_le.mp (Finset.mem_filter.mp hi).2
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (hlenM_pos i))
    rw [hlenM_sum] at h1
    have h2 : 8 * Q' * (1 / (64 * Q')) = 1 / 8 := by
      field_simp [ne_of_gt hQ'_pos]
      ring
    linarith
  have hgood_bal : (1 / 2 : ℝ) ≤
      (∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i) +
      (∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i) := by
    have hsplitP := Finset.sum_filter_add_sum_filter_not WinP
      (fun i => 1 / (64 * Q') ≤ muP i)
      (fun i => (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i)
    have hsplitM := Finset.sum_filter_add_sum_filter_not WinM
      (fun i => 1 / (64 * Q') ≤ muM i)
      (fun i => (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i)
    dsimp only [GoodP, GoodM]
    linarith
  have hgood_cut :
      (∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) *
        cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩))) +
      (∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) *
        cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩))) ≤
      2 * dualObj G c yV' yE' := by
    have hP_sub : ∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) *
        cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)) ≤
        dualObj G c yV' yE' :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (le_of_lt (hlenP_pos i)) (cutCost_nonneg G c _))).trans hcutP
    have hM_sub : ∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) *
        cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)) ≤
        dualObj G c yV' yE' :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (le_of_lt (hlenM_pos i)) (cutCost_nonneg G c _))).trans hcutM
    linarith
  -- Some good interval in `GoodP` or `GoodM` satisfies `cutCost ≤ 4 * dualObj' * mu`.
  have hex_good :
      (∃ i ∈ GoodP, cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)) ≤
        4 * dualObj G c yV' yE' * muP i) ∨
      (∃ i ∈ GoodM, cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)) ≤
        4 * dualObj G c yV' yE' * muM i) := by
    by_contra hno
    push Not at hno
    obtain ⟨hnoP, hnoM⟩ := hno
    have hne_or : GoodP.Nonempty ∨ GoodM.Nonempty := by
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2] at hgood_bal
      simp at hgood_bal
      linarith
    have hP_le : 4 * dualObj G c yV' yE' *
        ∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i ≤
        ∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) *
          cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h1 := le_of_lt (hnoP i hi)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hlenP_pos i))
      linarith
    have hM_le : 4 * dualObj G c yV' yE' *
        ∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i ≤
        ∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) *
          cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h1 := le_of_lt (hnoM i hi)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hlenM_pos i))
      linarith
    have hstrict : 4 * dualObj G c yV' yE' *
        ((∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i) +
         (∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i)) <
        (∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) *
          cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩))) +
        (∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) *
          cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩))) := by
      rcases hne_or with hneP | hneM
      · have hP_lt : 4 * dualObj G c yV' yE' *
            ∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) * muP i <
            ∑ i ∈ GoodP, (aP ⟨i.val + 1, by omega⟩ - aP ⟨i.val, by omega⟩) *
              cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_lt_sum_of_nonempty hneP
          intro i hi
          have h1 := mul_lt_mul_of_pos_left (hnoP i hi) (hlenP_pos i)
          linarith
        linarith only [hP_lt, hM_le]
      · have hM_lt : 4 * dualObj G c yV' yE' *
            ∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) * muM i <
            ∑ i ∈ GoodM, (aM ⟨i.val + 1, by omega⟩ - aM ⟨i.val, by omega⟩) *
              cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_lt_sum_of_nonempty hneM
          intro i hi
          have h1 := mul_lt_mul_of_pos_left (hnoM i hi) (hlenM_pos i)
          linarith
        linarith only [hM_lt, hP_le]
    have hobj'_nn : 0 ≤ dualObj G c yV' yE' := by
      rw [hobj']
      exact div_nonneg (dualObj_nonneg G c hcert) (le_of_lt hF_pos)
    have hmul := mul_le_mul_of_nonneg_left hgood_bal
      (by linarith only [hobj'_nn] : 0 ≤ 4 * dualObj G c yV' yE')
    linarith only [hmul, hstrict, hgood_cut]
  -- Unscale threshold `t = F * a_i` back to `φ ± g`.
  have hQ'_inv : 1 / (64 * Q') = F ^ 2 / (64 * Q) := by
    dsimp only [Q']
    field_simp [ne_of_gt hF_pos, ne_of_gt hQ_pos]
  rcases hex_good with ⟨i, hi, hcut_i⟩ | ⟨i, hi, hcut_i⟩
  · refine ⟨true, F * aP ⟨i.val, by omega⟩, ?_⟩
    have hS_eq : Finset.univ.filter
        (fun v : Fin n => (if true = true then φ v + g v else φ v - g v) ≤
          F * aP ⟨i.val, by omega⟩) =
        Finset.univ.filter (fun v : Fin n => hP v ≤ aP ⟨i.val, by omega⟩) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, hP, φ', g']
      rw [← add_div, div_le_iff₀ hF_pos, mul_comm]
    rw [hS_eq]
    have hbal_i : F ^ 2 / (64 * Q) ≤ muP i := by
      rw [← hQ'_inv]
      exact (Finset.mem_filter.mp hi).2
    have hmu_pos : 0 < muP i :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos hF_pos) (by positivity)) hbal_i
    have hcut_eq : 4 * dualObj G c yV' yE' = 4 * dualObj G c yV yE / F := by
      rw [hobj']; ring
    rw [hcut_eq] at hcut_i
    refine ⟨hbal_i, hcut_i, ?_⟩
    unfold expansion
    have hmin_le : min (cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)))
        (cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩))ᶜ) ≤
        cutCost G c (Finset.univ.filter (fun v => hP v ≤ aP ⟨i.val, by omega⟩)) := min_le_left _ _
    exact (div_le_iff₀ hmu_pos).mpr (hmin_le.trans hcut_i)
  · refine ⟨false, F * aM ⟨i.val, by omega⟩, ?_⟩
    have hS_eq : Finset.univ.filter
        (fun v : Fin n => (if false = true then φ v + g v else φ v - g v) ≤
          F * aM ⟨i.val, by omega⟩) =
        Finset.univ.filter (fun v : Fin n => hM v ≤ aM ⟨i.val, by omega⟩) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte,
        hM, φ', g']
      rw [← sub_div, div_le_iff₀ hF_pos, mul_comm]
    rw [hS_eq]
    have hbal_i : F ^ 2 / (64 * Q) ≤ muM i := by
      rw [← hQ'_inv]
      exact (Finset.mem_filter.mp hi).2
    have hmu_pos : 0 < muM i :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos hF_pos) (by positivity)) hbal_i
    have hcut_eq : 4 * dualObj G c yV' yE' = 4 * dualObj G c yV yE / F := by
      rw [hobj']; ring
    rw [hcut_eq] at hcut_i
    refine ⟨hbal_i, hcut_i, ?_⟩
    unfold expansion
    have hmin_le : min (cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)))
        (cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩))ᶜ) ≤
        cutCost G c (Finset.univ.filter (fun v => hM v ≤ aM ⟨i.val, by omega⟩)) := min_le_left _ _
    exact (div_le_iff₀ hmu_pos).mpr (hmin_le.trans hcut_i)

/-! ## Lemma 8.1: Rademacher Inequalities over `Fin k → Bool` -/

/-- Sign map `{false, true} → {-1, +1}`. -/
def roundRadSign (b : Bool) : ℝ := if b then 1 else -1

/-- Rademacher projection `⟨ξ, a⟩ = ∑_j roundRadSign (ξ j) * a j`. -/
def roundRadDot {k : ℕ} (ξ : Fin k → Bool) (a : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, roundRadSign (ξ j) * a j

/-- Uniform expectation over `ξ ∈ (Fin k → Bool)`. -/
noncomputable def roundRadExpect (k : ℕ) (F : (Fin k → Bool) → ℝ) : ℝ :=
  (∑ ξ : Fin k → Bool, F ξ) / (2 : ℝ) ^ k

theorem roundRadExpect_const (k : ℕ) (c : ℝ) : roundRadExpect k (fun _ => c) = c := by
  unfold roundRadExpect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [mul_comm, mul_div_cancel_right₀ c hne]

theorem roundRadExpect_add (k : ℕ) (F G : (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => F ξ + G ξ) = roundRadExpect k F + roundRadExpect k G := by
  unfold roundRadExpect
  rw [Finset.sum_add_distrib, add_div]

theorem radExpect_sub (k : ℕ) (F G : (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => F ξ - G ξ) = roundRadExpect k F - roundRadExpect k G := by
  unfold roundRadExpect
  rw [Finset.sum_sub_distrib, sub_div]

theorem roundRadExpect_mul_const (k : ℕ) (c : ℝ) (F : (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => c * F ξ) = c * roundRadExpect k F := by
  unfold roundRadExpect
  rw [← Finset.mul_sum, mul_div_assoc]

theorem radExpect_mono {k : ℕ} {F G : (Fin k → Bool) → ℝ} (h : ∀ ξ, F ξ ≤ G ξ) :
    roundRadExpect k F ≤ roundRadExpect k G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ξ _ => h ξ)) (by positivity)

theorem roundRadExpect_nonneg {k : ℕ} {F : (Fin k → Bool) → ℝ} (h : ∀ ξ, 0 ≤ F ξ) :
    0 ≤ roundRadExpect k F :=
  div_nonneg (Finset.sum_nonneg (fun ξ _ => h ξ)) (by positivity)

theorem radExpect_sum {k : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => ∑ i ∈ s, F i ξ) = ∑ i ∈ s, roundRadExpect k (F i) := by
  unfold roundRadExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Inductive conditioning on coordinate `0` of `ξ : Fin (k + 1) → Bool`. -/
theorem roundRadExpect_succ (k : ℕ) (F : (Fin (k + 1) → Bool) → ℝ) :
    roundRadExpect (k + 1) F =
      (roundRadExpect k (fun ξ => F (Fin.cons true ξ)) +
        roundRadExpect k (fun ξ => F (Fin.cons false ξ))) / 2 := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun ξ => (ξ 0, fun j => ξ j.succ)
      left_inv := fun ⟨b, ξ⟩ => by
        ext
        · simp
        · simp
      right_inv := fun ξ => by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i; simp }
  unfold roundRadExpect
  rw [← Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool]
  rw [pow_succ, ← add_div, div_div]

theorem radDot_cons {k : ℕ} (b : Bool) (ξ : Fin k → Bool) (a : Fin (k + 1) → ℝ) :
    roundRadDot (Fin.cons b ξ) a = roundRadSign b * a 0 + roundRadDot ξ (fun j => a j.succ) := by
  unfold roundRadDot
  rw [Fin.sum_univ_succ]
  simp

theorem radExpect_neg_symm (k : ℕ) (F : (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => F (fun j => !(ξ j))) = roundRadExpect k F := by
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ξ j => !(ξ j)
      invFun := fun ξ j => !(ξ j)
      left_inv := fun ξ => by funext j; simp
      right_inv := fun ξ => by funext j; simp }
  unfold roundRadExpect
  change (∑ ξ : Fin k → Bool, F (e ξ)) / (2 : ℝ) ^ k = (∑ ξ : Fin k → Bool, F ξ) / (2 : ℝ) ^ k
  rw [Fintype.sum_equiv e (fun ξ => F (e ξ)) F (fun _ => rfl)]

theorem radDot_not {k : ℕ} (ξ : Fin k → Bool) (a : Fin k → ℝ) :
    roundRadDot (fun j => !(ξ j)) a = -roundRadDot ξ a := by
  unfold roundRadDot
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : ξ j <;> simp [roundRadSign, h]

theorem rademacher_mean_zero {k : ℕ} (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => roundRadDot ξ a) = 0 := by
  induction k with
  | zero => simp [roundRadExpect, roundRadDot]
  | succ k ih =>
    rw [roundRadExpect_succ]
    simp only [radDot_cons, roundRadSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    rw [roundRadExpect_add, roundRadExpect_add, roundRadExpect_const, roundRadExpect_const, ih (fun j => a j.succ)]
    ring

/-- **Lemma 8.1(1a)**: `E[⟨ξ, a⟩²] = ‖a‖₂²`. -/
theorem rademacher_sq_expect {k : ℕ} (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => (roundRadDot ξ a) ^ 2) = vecNormSq a := by
  induction k with
  | zero => simp [roundRadExpect, roundRadDot, vecNormSq]
  | succ k ih =>
    rw [roundRadExpect_succ]
    have hcomb : ∀ ξ : Fin k → Bool,
        (roundRadDot (Fin.cons true ξ) a) ^ 2 + (roundRadDot (Fin.cons false ξ) a) ^ 2 =
          2 * (a 0) ^ 2 + 2 * (roundRadDot ξ (fun j => a j.succ)) ^ 2 := by
      intro ξ
      rw [radDot_cons, radDot_cons]
      simp only [roundRadSign, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [← roundRadExpect_add]
    simp_rw [hcomb]
    rw [roundRadExpect_add, roundRadExpect_const, roundRadExpect_mul_const, ih (fun j => a j.succ)]
    unfold vecNormSq
    rw [Fin.sum_univ_succ]
    ring

/-- Fourth-moment bound `E[⟨ξ, a⟩⁴] ≤ 3 ‖a‖₂⁴` (Lemma 8.1). -/
theorem rademacher_fourth_le {k : ℕ} (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => (roundRadDot ξ a) ^ 4) ≤ 3 * (vecNormSq a) ^ 2 := by
  induction k with
  | zero => simp [roundRadExpect, roundRadDot, vecNormSq]
  | succ k ih =>
    rw [roundRadExpect_succ]
    have hcomb : ∀ ξ : Fin k → Bool,
        (roundRadDot (Fin.cons true ξ) a) ^ 4 + (roundRadDot (Fin.cons false ξ) a) ^ 4 =
          2 * (a 0) ^ 4 + 12 * (a 0) ^ 2 * (roundRadDot ξ (fun j => a j.succ)) ^ 2 +
            2 * (roundRadDot ξ (fun j => a j.succ)) ^ 4 := by
      intro ξ
      rw [radDot_cons, radDot_cons]
      simp only [roundRadSign, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [← roundRadExpect_add]
    simp_rw [hcomb]
    rw [roundRadExpect_add, roundRadExpect_add, roundRadExpect_const, roundRadExpect_mul_const,
      roundRadExpect_mul_const, rademacher_sq_expect]
    have h4 := ih (fun j => a j.succ)
    have hnorm : vecNormSq a = (a 0) ^ 2 + vecNormSq (fun j => a j.succ) := by
      unfold vecNormSq
      rw [Fin.sum_univ_succ]
    rw [hnorm]
    nlinarith [sq_nonneg ((a 0) ^ 2)]

/-- **Lemma 8.1(1b)**: `E[|⟨ξ, a⟩|] ≥ ‖a‖₂ / √3`. -/
theorem rademacher_abs_expect_ge {k : ℕ} (a : Fin k → ℝ) :
    Real.sqrt (vecNormSq a) / Real.sqrt 3 ≤ roundRadExpect k (fun ξ => |roundRadDot ξ a|) := by
  set A := roundRadExpect k (fun ξ => |roundRadDot ξ a|)
  set B := vecNormSq a
  have hA_nn : 0 ≤ A := roundRadExpect_nonneg (fun _ => abs_nonneg _)
  have hB_nn : 0 ≤ B := vecNormSq_nonneg a
  rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
  · rw [← hB0, Real.sqrt_zero, zero_div]
    exact hA_nn
  · have hA_pos : 0 < A := by
      by_contra hle
      have hA0 : A = 0 := le_antisymm (not_lt.mp hle) hA_nn
      have hsum0 : ∑ ξ : Fin k → Bool, |roundRadDot ξ a| = 0 := by
        have h := congrArg (· * (2 : ℝ) ^ k) hA0
        dsimp only [A, roundRadExpect] at h
        rw [div_mul_cancel₀ _ (by positivity), zero_mul] at h
        exact h
      have hall0 : ∀ ξ : Fin k → Bool, roundRadDot ξ a = 0 := fun ξ =>
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
          hsum0 ξ (Finset.mem_univ ξ))
      have hsq0 : B = 0 := by
        dsimp only [B]
        rw [← rademacher_sq_expect a]
        simp [roundRadExpect, hall0]
      linarith
    -- Elementary cubic polynomial Hölder: `|Z| * (|Z| - s)² * (|Z| + 2s) ≥ 0`.
    let s : ℝ := B / A
    have hs_pos : 0 < s := div_pos hBpos hA_pos
    have hpoly : ∀ ξ : Fin k → Bool,
        3 * s ^ 2 * (roundRadDot ξ a) ^ 2 ≤ (roundRadDot ξ a) ^ 4 + 2 * s ^ 3 * |roundRadDot ξ a| := by
      intro ξ
      have hnn : 0 ≤ |roundRadDot ξ a| * (|roundRadDot ξ a| - s) ^ 2 * (|roundRadDot ξ a| + 2 * s) :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by linarith [abs_nonneg (roundRadDot ξ a)])
      have h2 : |roundRadDot ξ a| ^ 2 = (roundRadDot ξ a) ^ 2 := sq_abs _
      have h4 : |roundRadDot ξ a| ^ 4 = (roundRadDot ξ a) ^ 4 := by
        calc |roundRadDot ξ a| ^ 4 = (|roundRadDot ξ a| ^ 2) ^ 2 := by ring
        _ = ((roundRadDot ξ a) ^ 2) ^ 2 := by rw [h2]
        _ = (roundRadDot ξ a) ^ 4 := by ring
      nlinarith
    have hexp := radExpect_mono hpoly
    rw [roundRadExpect_mul_const, roundRadExpect_add, roundRadExpect_mul_const, rademacher_sq_expect] at hexp
    have h4 := rademacher_fourth_le a
    have hB3 : B ^ 3 ≤ 3 * B ^ 2 * A ^ 2 := by
      have h1 : 3 * s ^ 2 * B - 2 * s ^ 3 * A ≤ 3 * B ^ 2 := by linarith
      have h2 : 3 * s ^ 2 * B - 2 * s ^ 3 * A = B ^ 3 / A ^ 2 := by
        dsimp only [s]
        field_simp [ne_of_gt hA_pos]
        ring
      rw [h2, div_le_iff₀ (sq_pos_of_pos hA_pos)] at h1
      exact h1
    have hB_le : B ≤ 3 * A ^ 2 := by nlinarith [sq_pos_of_pos hBpos]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have hsq : (Real.sqrt B) ^ 2 ≤ (A * Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt hB_nn, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    nlinarith [Real.sqrt_nonneg B, Real.sqrt_nonneg 3, mul_nonneg hA_nn (Real.sqrt_nonneg 3)]

/-- Sub-Gaussian MGF bound: `E[exp(λ ⟨ξ, a⟩)] ≤ exp(λ² ‖a‖₂² / 2)`. -/
theorem roundRademacher_mgf_le {k : ℕ} (lam : ℝ) (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot ξ a)) ≤
      Real.exp (lam ^ 2 * vecNormSq a / 2) := by
  induction k with
  | zero => simp [roundRadExpect, roundRadDot, vecNormSq]
  | succ k ih =>
    rw [roundRadExpect_succ]
    have hsplit : ∀ ξ : Fin k → Bool,
        (Real.exp (lam * roundRadDot (Fin.cons true ξ) a) +
          Real.exp (lam * roundRadDot (Fin.cons false ξ) a)) / 2 =
          Real.cosh (lam * a 0) * Real.exp (lam * roundRadDot ξ (fun j => a j.succ)) := by
      intro ξ
      rw [radDot_cons, radDot_cons, Real.cosh_eq]
      simp only [roundRadSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      rw [mul_add, Real.exp_add, mul_add, mul_neg, Real.exp_add]
      ring
    have h1 : (roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot (Fin.cons true ξ) a)) +
        roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot (Fin.cons false ξ) a))) / 2 =
        Real.cosh (lam * a 0) *
          roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot ξ (fun j => a j.succ))) := by
      rw [← roundRadExpect_add,
        show roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot (Fin.cons true ξ) a) +
            Real.exp (lam * roundRadDot (Fin.cons false ξ) a)) / 2 =
          (1 / 2 : ℝ) * roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot (Fin.cons true ξ) a) +
            Real.exp (lam * roundRadDot (Fin.cons false ξ) a)) by ring,
        ← roundRadExpect_mul_const]
      have hhalf : (fun ξ : Fin k → Bool =>
          (1 / 2 : ℝ) * (Real.exp (lam * roundRadDot (Fin.cons true ξ) a) +
            Real.exp (lam * roundRadDot (Fin.cons false ξ) a))) =
          fun ξ => Real.cosh (lam * a 0) * Real.exp (lam * roundRadDot ξ (fun j => a j.succ)) := by
        funext ξ
        rw [← hsplit ξ]
        ring
      rw [hhalf, roundRadExpect_mul_const]
    rw [h1]
    have hcosh : Real.cosh (lam * a 0) ≤ Real.exp ((lam * a 0) ^ 2 / 2) :=
      Real.cosh_le_exp_half_sq (lam * a 0)
    have hcosh_nn : 0 ≤ Real.cosh (lam * a 0) := by
      rw [Real.cosh_eq]; positivity
    have hih := ih (fun j => a j.succ)
    have hmul := mul_le_mul hcosh hih (roundRadExpect_nonneg (fun _ => le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    refine hmul.trans_eq ?_
    congr 1
    unfold vecNormSq
    rw [Fin.sum_univ_succ]
    ring

/-- Symmetric MGF bound: `E[exp(λ |⟨ξ, a⟩|)] ≤ 2 exp(λ² ‖a‖₂² / 2)` for `λ ≥ 0`. -/
theorem rademacher_abs_mgf_le {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => Real.exp (lam * |roundRadDot ξ a|)) ≤
      2 * Real.exp (lam ^ 2 * vecNormSq a / 2) := by
  have hpt : ∀ ξ : Fin k → Bool,
      Real.exp (lam * |roundRadDot ξ a|) ≤
        Real.exp (lam * roundRadDot ξ a) + Real.exp ((-lam) * roundRadDot ξ a) := by
    intro ξ
    rcases le_total 0 (roundRadDot ξ a) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith [Real.exp_pos ((-lam) * roundRadDot ξ a)]
    · rw [abs_of_nonpos hneg, show lam * -roundRadDot ξ a = (-lam) * roundRadDot ξ a by ring]
      linarith [Real.exp_pos (lam * roundRadDot ξ a)]
  have h1 := (radExpect_mono hpt).trans_eq (roundRadExpect_add k _ _)
  have h2 := roundRademacher_mgf_le lam a
  have h3 := roundRademacher_mgf_le (-lam) a
  rw [neg_sq] at h3
  have _ := hlam
  linarith

/-- Jensen's inequality for `exp` under `roundRadExpect`: `exp(E[Y]) ≤ E[exp(Y)]`. -/
private theorem exp_radExpect_le {k : ℕ} (Y : (Fin k → Bool) → ℝ) :
    Real.exp (roundRadExpect k Y) ≤ roundRadExpect k (fun ξ => Real.exp (Y ξ)) := by
  set μ := roundRadExpect k Y
  have hpt : ∀ ξ : Fin k → Bool, 1 + (Y ξ - μ) ≤ Real.exp (Y ξ - μ) :=
    fun ξ => by linarith [Real.add_one_le_exp (Y ξ - μ)]
  have hexp := radExpect_mono hpt
  rw [roundRadExpect_add, radExpect_sub, roundRadExpect_const, roundRadExpect_const, sub_self, add_zero] at hexp
  have hdiv : roundRadExpect k (fun ξ => Real.exp (Y ξ - μ)) =
      roundRadExpect k (fun ξ => Real.exp (Y ξ)) / Real.exp μ := by
    have h1 : ∀ ξ, Real.exp (Y ξ - μ) = Real.exp (-μ) * Real.exp (Y ξ) := fun ξ => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [h1]
    rw [roundRadExpect_mul_const, Real.exp_neg, inv_mul_eq_div]
  rw [hdiv, one_le_div (Real.exp_pos μ)] at hexp
  exact hexp

/-- **Lemma 8.1(2)**: `E[max(|⟨ξ, a⟩| - ‖a‖₂², 0)] ≤ (1/2) ln 3`. -/
theorem rademacher_excess_le {k : ℕ} (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => max (|roundRadDot ξ a| - vecNormSq a) 0) ≤ (1 / 2 : ℝ) * Real.log 3 := by
  have h1 : Real.exp (2 * roundRadExpect k (fun ξ => max (|roundRadDot ξ a| - vecNormSq a) 0)) ≤ 3 := by
    rw [← roundRadExpect_mul_const]
    refine (exp_radExpect_le _).trans ?_
    have hpt : ∀ ξ : Fin k → Bool,
        Real.exp (2 * max (|roundRadDot ξ a| - vecNormSq a) 0) ≤
          1 + Real.exp (-2 * vecNormSq a) * Real.exp (2 * |roundRadDot ξ a|) := by
      intro ξ
      rcases le_total (|roundRadDot ξ a| - vecNormSq a) 0 with hle | hge
      · rw [max_eq_right hle, mul_zero, Real.exp_zero]
        linarith [mul_pos (Real.exp_pos (-2 * vecNormSq a)) (Real.exp_pos (2 * |roundRadDot ξ a|))]
      · rw [max_eq_left hge, ← Real.exp_add]
        have heq : -2 * vecNormSq a + 2 * |roundRadDot ξ a| = 2 * (|roundRadDot ξ a| - vecNormSq a) := by ring
        rw [heq]
        linarith
    refine (radExpect_mono hpt).trans ?_
    rw [roundRadExpect_add, roundRadExpect_const, roundRadExpect_mul_const]
    have hmgf := rademacher_abs_mgf_le (by norm_num : (0 : ℝ) ≤ 2) a
    have hprod : Real.exp (-2 * vecNormSq a) * (2 * Real.exp (2 ^ 2 * vecNormSq a / 2)) = 2 := by
      rw [show Real.exp (-2 * vecNormSq a) * (2 * Real.exp (2 ^ 2 * vecNormSq a / 2)) =
        2 * (Real.exp (-2 * vecNormSq a) * Real.exp (2 * vecNormSq a)) by ring_nf]
      rw [← Real.exp_add]
      have : -2 * vecNormSq a + 2 * vecNormSq a = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos (-2 * vecNormSq a)))
    linarith
  have hlog := (Real.log_le_log (Real.exp_pos _) h1)
  rw [Real.log_exp] at hlog
  linarith

/-- **Lemma 8.1(3)**: `Pr[|⟨ξ, a⟩| > t ‖a‖₂] ≤ 2 exp(-t² / 2)` for every `t > 0`. -/
theorem rademacher_tail {k : ℕ} (a : Fin k → ℝ) {t : ℝ} (ht : 0 < t) :
    roundRadExpect k (fun ξ => if t * Real.sqrt (vecNormSq a) < |roundRadDot ξ a| then 1 else 0) ≤
      2 * Real.exp (-(t ^ 2) / 2) := by
  rcases eq_or_lt_of_le (vecNormSq_nonneg a) with h0 | hpos
  · have ha0 : ∀ j : Fin k, a j = 0 := by
      intro j
      have hsq0 : (a j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq0
    have hdot0 : ∀ ξ : Fin k → Bool, roundRadDot ξ a = 0 := fun ξ => by simp [roundRadDot, ha0]
    have hzero : roundRadExpect k (fun ξ =>
        if t * Real.sqrt (vecNormSq a) < |roundRadDot ξ a| then (1 : ℝ) else 0) = 0 := by
      simp [roundRadExpect, hdot0, ← h0]
    rw [hzero]
    positivity
  · set na := Real.sqrt (vecNormSq a)
    have hna_pos : 0 < na := Real.sqrt_pos.mpr hpos
    let lam : ℝ := t / na
    have hlam_pos : 0 < lam := div_pos ht hna_pos
    have hpt : ∀ ξ : Fin k → Bool,
        (if t * na < |roundRadDot ξ a| then (1 : ℝ) else 0) ≤
          Real.exp (-(t ^ 2)) * Real.exp (lam * |roundRadDot ξ a|) := by
      intro ξ
      split_ifs with hgt
      · rw [← Real.exp_add]
        have hge : 0 ≤ -(t ^ 2) + lam * |roundRadDot ξ a| := by
          have h1 : lam * (t * na) < lam * |roundRadDot ξ a| :=
            mul_lt_mul_of_pos_left hgt hlam_pos
          have h2 : lam * (t * na) = t ^ 2 := by
            dsimp only [lam]
            field_simp [ne_of_gt hna_pos]
          linarith
        exact (Real.exp_zero ▸ Real.exp_le_exp.mpr hge)
      · positivity
    refine (radExpect_mono hpt).trans ?_
    rw [roundRadExpect_mul_const]
    have hmgf := rademacher_abs_mgf_le (le_of_lt hlam_pos) a
    have hmul := mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos (-(t ^ 2))))
    refine hmul.trans_eq ?_
    rw [show Real.exp (-(t ^ 2)) * (2 * Real.exp (lam ^ 2 * vecNormSq a / 2)) =
      2 * (Real.exp (-(t ^ 2)) * Real.exp (lam ^ 2 * vecNormSq a / 2)) by ring, ← Real.exp_add]
    congr 2
    have hsq : lam ^ 2 * vecNormSq a = t ^ 2 := by
      dsimp only [lam, na]
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]
      field_simp [ne_of_gt hpos]
    rw [hsq]
    ring

/-! ## Lemma 8.2: Reversible-Walk Ball-Entropy Inequality -/

/-- A `π`-reversible Markov kernel `K : Fin n → Fin n → ℝ` supported on `Γ` and self-loops. -/
structure IsRevKernel {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (K : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ K u v
  row_sum : ∀ u, ∑ v : Fin n, K u v = 1
  rev : ∀ u v, π u * K u v = π v * K v u
  supp : ∀ u v, u ≠ v → ¬ Γ.Adj u v → K u v = 0

/-- Matrix powers `P^i` of a transition kernel `P : Fin n → Fin n → ℝ`. -/
def matPow {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, u, v => if u = v then 1 else 0
  | i + 1, u, v => ∑ w : Fin n, matPow P i u w * P w v

private theorem matPow_nonneg {n : ℕ} {P : Fin n → Fin n → ℝ} (hP : ∀ u v, 0 ≤ P u v) :
    ∀ i u v, 0 ≤ matPow P i u v
  | 0, u, v => by unfold matPow; split_ifs <;> norm_num
  | i + 1, u, v => Finset.sum_nonneg (fun w _ => mul_nonneg (matPow_nonneg hP i u w) (hP w v))

private theorem matPow_row_sum {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hrow : ∀ u, ∑ v : Fin n, P u v = 1) :
    ∀ i u, ∑ v : Fin n, matPow P i u v = 1
  | 0, u => by simp [matPow]
  | i + 1, u => by
    unfold matPow
    rw [Finset.sum_comm]
    have h1 : ∀ w : Fin n, ∑ v : Fin n, matPow P i u w * P w v = matPow P i u w := fun w => by
      rw [← Finset.mul_sum, hrow w, mul_one]
    simp_rw [h1]
    exact matPow_row_sum hrow i u

private theorem matPow_succ_left {n : ℕ} (P : Fin n → Fin n → ℝ) :
    ∀ i u v, matPow P (i + 1) u v = ∑ w : Fin n, P u w * matPow P i w v
  | 0, u, v => by simp [matPow]
  | i + 1, u, v => by
    calc
      matPow P (i + 2) u v = ∑ z : Fin n, matPow P (i + 1) u z * P z v := rfl
      _ = ∑ z : Fin n, (∑ w : Fin n, P u w * matPow P i w z) * P z v :=
            Finset.sum_congr rfl (fun z _ => by rw [matPow_succ_left P i u z])
      _ = ∑ w : Fin n, P u w * ∑ z : Fin n, matPow P i w z * P z v := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro w _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun z _ => by ring)
      _ = ∑ w : Fin n, P u w * matPow P (i + 1) w v := rfl

private theorem matPow_rev {n : ℕ} {π : ProbMeasure n} {P : Fin n → Fin n → ℝ}
    (hrev : ∀ u v, π u * P u v = π v * P v u) :
    ∀ i u v, π u * matPow P i u v = π v * matPow P i v u
  | 0, u, v => by
    unfold matPow
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  | i + 1, u, v => by
    calc
      π u * matPow P (i + 1) u v = ∑ w : Fin n, (π u * matPow P i u w) * P w v := by
        change π u * (∑ w : Fin n, matPow P i u w * P w v) = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      _ = ∑ w : Fin n, matPow P i w u * (π w * P w v) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [matPow_rev hrev i u w]
        ring
      _ = ∑ w : Fin n, matPow P i w u * (π v * P v w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hrev w v]
      _ = π v * ∑ w : Fin n, P v w * matPow P i w u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      _ = π v * matPow P (i + 1) v u := by
        rw [← matPow_succ_left]

private theorem matPow_col_sum {n : ℕ} {π : ProbMeasure n} {P : Fin n → Fin n → ℝ}
    (hrow : ∀ u, ∑ v : Fin n, P u v = 1) (hrev : ∀ u v, π u * P u v = π v * P v u)
    (i : ℕ) (v : Fin n) :
    ∑ u : Fin n, π u * matPow P i u v = π v := by
  have h1 : ∀ u : Fin n, π u * matPow P i u v = π v * matPow P i v u :=
    fun u => matPow_rev hrev i u v
  simp_rw [h1]
  rw [← Finset.mul_sum, matPow_row_sum hrow i v, mul_one]

private theorem matPow_supp_ball {n : ℕ} {Γ : SimpleGraph (Fin n)} {P : Fin n → Fin n → ℝ}
    (hsupp : ∀ u v, u ≠ v → ¬ Γ.Adj u v → P u v = 0) :
    ∀ i u v, v ∉ ball Γ u i → matPow P i u v = 0
  | 0, u, v, hv => by
    unfold matPow
    have hne : u ≠ v := fun h => hv (by simp [h])
    simp [hne]
  | i + 1, u, v, hv => by
    unfold matPow
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w ∈ ball Γ u i
    · have hne : w ≠ v := fun h => hv (h ▸ ball_subset_succ Γ u i hw)
      have hnadj : ¬ Γ.Adj w v := by
        intro hadj
        apply hv
        classical
        unfold ball
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hw, hadj⟩)
      rw [hsupp w v hne hnadj, mul_zero]
    · rw [matPow_supp_ball hsupp i u w hw, zero_mul]

/-- Spectral-free energy growth bound for a `π`-reversible Markov chain:
`∑_{u,v} π(u) P^i(u,v) (g(u) - g(v))² ≤ i · ∑_{u,v} π(u) P(u,v) (g(u) - g(v))²`. -/
private theorem rev_energy_step_le_1D {n : ℕ} {π : ProbMeasure n} {P : Fin n → Fin n → ℝ}
    (hnn : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v : Fin n, P u v = 1)
    (hrev : ∀ u v, π u * P u v = π v * P v u) (g : Fin n → ℝ) (i : ℕ) :
    ∑ u : Fin n, ∑ v : Fin n, π u * matPow P i u v * (g u - g v) ^ 2 ≤
      (i : ℝ) * ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (g u - g v) ^ 2 := by
  let ip : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => ∑ u : Fin n, π u * x u * y u
  let act : (Fin n → ℝ) → (Fin n → ℝ) := fun x u => ∑ v : Fin n, P u v * x v
  let actPow : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun r x u => ∑ v : Fin n, matPow P r u v * x v
  let Q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun x y => (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u - x v) * (y u - y v)
  have hQ_ip : ∀ x y : Fin n → ℝ, Q x y = ip x y - ip x (act y) := by
    intro x y
    have hA : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u * y u + x v * y v) = 2 * ip x y := by
      have hsplit : ∀ u v : Fin n,
          π u * P u v * (x u * y u + x v * y v) =
            π u * P u v * (x u * y u) + π u * P u v * (x v * y v) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u * y u) = ip x y := by
        unfold ip
        apply Finset.sum_congr rfl
        intro u _
        have : ∑ v : Fin n, π u * P u v * (x u * y u) =
            (∑ v : Fin n, P u v) * (π u * x u * y u) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun v _ => by ring)
        rw [this, hrow u, one_mul]
      have h2 : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x v * y v) = ip x y := by
        rw [Finset.sum_comm]
        unfold ip
        apply Finset.sum_congr rfl
        intro v _
        have : ∑ u : Fin n, π u * P u v * (x v * y v) =
            (∑ u : Fin n, π u * P u v) * (x v * y v) := by rw [Finset.sum_mul]
        rw [this]
        have hcol : ∑ u : Fin n, π u * P u v = π v := by
          have := matPow_col_sum hrow hrev 1 v
          simpa [matPow] using this
        rw [hcol]
        ring
      linarith
    have hB : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u * y v + x v * y u) =
        2 * ip x (act y) := by
      have hsplit : ∀ u v : Fin n,
          π u * P u v * (x u * y v + x v * y u) =
            π u * P u v * (x u * y v) + π u * P u v * (x v * y u) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u * y v) = ip x (act y) := by
        unfold ip act
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have h2 : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x v * y u) = ip x (act y) := by
        rw [Finset.sum_comm]
        unfold ip act
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [hrev u v]
        ring
      linarith
    have hdiff : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u - x v) * (y u - y v) =
        (∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u * y u + x v * y v)) -
          (∑ u : Fin n, ∑ v : Fin n, π u * P u v * (x u * y v + x v * y u)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    unfold Q
    linarith
  have hip_symm : ∀ x y : Fin n → ℝ, ip x (act y) = ip (act x) y := by
    intro x y
    unfold ip act
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    calc
      π u * x u * (P u v * y v) = (π u * P u v) * (x u * y v) := by ring
      _ = (π v * P v u) * (x u * y v) := by rw [hrev u v]
      _ = π v * (P v u * x u) * y v := by ring
  have hip_plus_nn : ∀ w : Fin n → ℝ, 0 ≤ ip w w + ip w (act w) := by
    intro w
    have h1 : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u + w v) ^ 2 =
        2 * (ip w w + ip w (act w)) := by
      have hplus : ∀ u v : Fin n,
          π u * P u v * (w u + w v) ^ 2 =
            2 * (π u * P u v * (w u ^ 2 + w v ^ 2)) -
              π u * P u v * (w u - w v) * (w u - w v) := fun _ _ => by ring
      have hexp : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u + w v) ^ 2 =
          (∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u * w u + w v * w v)) +
            (∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u * w v + w v * w u)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hQ := hQ_ip w w
      have hQ_sub : 2 * Q w w =
          (∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u * w u + w v * w v)) -
            (∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u * w v + w v * w u)) := by
        unfold Q
        rw [← Finset.sum_sub_distrib]
        have h2 : 2 * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
            π u * P u v * (w u - w v) * (w u - w v)) =
            ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u - w v) * (w u - w v) := by ring
        rw [h2]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hA : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u * w u + w v * w v) = 2 * ip w w := by
        have hsplit : ∀ u v : Fin n,
            π u * P u v * (w u * w u + w v * w v) =
              π u * P u v * (w u * w u) + π u * P u v * (w v * w v) := fun _ _ => by ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1' : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u * w u) = ip w w := by
          unfold ip
          apply Finset.sum_congr rfl
          intro u _
          have : ∑ v : Fin n, π u * P u v * (w u * w u) =
              (∑ v : Fin n, P u v) * (π u * w u * w u) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun v _ => by ring)
          rw [this, hrow u, one_mul]
        have h2' : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w v * w v) = ip w w := by
          rw [Finset.sum_comm]
          unfold ip
          apply Finset.sum_congr rfl
          intro v _
          have : ∑ u : Fin n, π u * P u v * (w v * w v) =
              (∑ u : Fin n, π u * P u v) * (w v * w v) := by rw [Finset.sum_mul]
          rw [this]
          have hcol : ∑ u : Fin n, π u * P u v = π v := by
            have := matPow_col_sum hrow hrev 1 v
            simpa [matPow] using this
          rw [hcol]; ring
        linarith
      linarith
    have hnn_sum : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (w u + w v) ^ 2 :=
      Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
        mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (hnn u v)) (sq_nonneg _)))
    linarith
  -- Key contraction: `Q (act h) (act h) ≤ Q h h`.
  have hQ_contract : ∀ h : Fin n → ℝ, Q (act h) (act h) ≤ Q h h := by
    intro h
    let w : Fin n → ℝ := fun u => h u - act h u
    have hdiff : Q h h - Q (act h) (act h) = ip w w + ip w (act w) := by
      rw [hQ_ip h h, hQ_ip (act h) (act h)]
      have hact_w : ∀ u : Fin n, act w u = act h u - act (act h) u := by
        intro u
        dsimp only [act, w]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hip_ww : ip w w = ip h h - 2 * ip h (act h) + ip (act h) (act h) := by
        have h1 : ∀ u, π u * w u * w u =
            π u * h u * h u - 2 * (π u * h u * act h u) + π u * act h u * act h u :=
          fun u => by dsimp only [w]; ring
        unfold ip
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hip_waw : ip w (act w) =
          ip h (act h) - ip h (act (act h)) - ip (act h) (act h) +
            ip (act h) (act (act h)) := by
        have h1 : ∀ u, π u * w u * act w u =
            π u * h u * act h u - π u * h u * act (act h) u -
              π u * act h u * act h u + π u * act h u * act (act h) u := by
          intro u; rw [hact_w u]; dsimp only [w]; ring
        unfold ip
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsym := hip_symm h (act h)
      linarith
    linarith [hip_plus_nn w]
  have hactPow_succ : ∀ r : ℕ, ∀ x : Fin n → ℝ, actPow (r + 1) x = act (actPow r x) := by
    intro r x
    funext u
    dsimp only [actPow, act]
    simp_rw [matPow_succ_left P r u, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hactPow_zero : actPow 0 g = g := by
    funext u
    simp [actPow, matPow]
  have hQ_pow_le : ∀ r : ℕ, Q (actPow r g) (actPow r g) ≤ Q g g := by
    intro r
    induction r with
    | zero => rw [hactPow_zero]
    | succ r ih =>
      rw [hactPow_succ]
      exact (hQ_contract _).trans ih
  -- Each step increment `ip g (actPow r g) - ip g (actPow (r+1) g) = Q g (actPow r g) ≤ Q g g`.
  have hstep_le : ∀ r : ℕ, ip g (actPow r g) - ip g (actPow (r + 1) g) ≤ Q g g := by
    intro r
    rw [hactPow_succ, ← hQ_ip g (actPow r g)]
    have hcs : Q g (actPow r g) ≤ (Q g g + Q (actPow r g) (actPow r g)) / 2 := by
      unfold Q
      have hpt : ∀ u v : Fin n,
          π u * P u v * (g u - g v) * (actPow r g u - actPow r g v) ≤
            (π u * P u v * (g u - g v) * (g u - g v) +
              π u * P u v * (actPow r g u - actPow r g v) * (actPow r g u - actPow r g v)) / 2 := by
        intro u v
        have hnn_uv : 0 ≤ π u * P u v := mul_nonneg (le_of_lt (π.pos u)) (hnn u v)
        nlinarith [sq_nonneg ((g u - g v) - (actPow r g u - actPow r g v))]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hpt u v))
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum
      linarith
    linarith [hQ_pow_le r]
  -- Telescope `ip g g - ip g (actPow i g) ≤ i * Q g g`.
  have htel : ip g g - ip g (actPow i g) ≤ (i : ℝ) * Q g g := by
    induction i with
    | zero => rw [hactPow_zero]; simp
    | succ i ih =>
      push_cast
      linarith [hstep_le i]
  -- Relate `2 * (ip g g - ip g (actPow i g))` back to `∑ π u * matPow P i u v * (g u - g v)²`.
  have hlhs : ∑ u : Fin n, ∑ v : Fin n, π u * matPow P i u v * (g u - g v) ^ 2 =
      2 * (ip g g - ip g (actPow i g)) := by
    have hsplit : ∀ u v : Fin n,
        π u * matPow P i u v * (g u - g v) ^ 2 =
          π u * matPow P i u v * (g u ^ 2) + π u * matPow P i u v * (g v ^ 2) -
            2 * (π u * matPow P i u v * (g u * g v)) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ u : Fin n, ∑ v : Fin n, π u * matPow P i u v * g u ^ 2 = ip g g := by
      unfold ip
      apply Finset.sum_congr rfl
      intro u _
      have : ∑ v : Fin n, π u * matPow P i u v * g u ^ 2 =
          (∑ v : Fin n, matPow P i u v) * (π u * g u * g u) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [this, matPow_row_sum hrow i u, one_mul]
    have h2 : ∑ u : Fin n, ∑ v : Fin n, π u * matPow P i u v * g v ^ 2 = ip g g := by
      rw [Finset.sum_comm]
      unfold ip
      apply Finset.sum_congr rfl
      intro v _
      have : ∑ u : Fin n, π u * matPow P i u v * g v ^ 2 =
          (∑ u : Fin n, π u * matPow P i u v) * g v ^ 2 := by rw [Finset.sum_mul]
      rw [this, matPow_col_sum hrow hrev i v]
      ring
    have h3 : ∑ u : Fin n, ∑ v : Fin n, π u * matPow P i u v * (g u * g v) = ip g (actPow i g) := by
      unfold ip actPow
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    linarith
  have hrhs : ∑ u : Fin n, ∑ v : Fin n, π u * P u v * (g u - g v) ^ 2 = 2 * Q g g := by
    unfold Q
    have : ∀ u v : Fin n, π u * P u v * (g u - g v) * (g u - g v) =
        π u * P u v * (g u - g v) ^ 2 := fun _ _ => by ring
    simp_rw [this]
    ring
  rw [hlhs, hrhs]
  linarith

/-- **Lemma 8.2 (`reversible_walk_ballEntropy_bound`)**:
for any family `K_ξ` of `π`-reversible kernels supported on `Γ` (+ self-loops) and
any embedding `f : Fin n → Fin k → ℝ`,
`t² ≤ 4 * e * Ξ_π(Γ)`. -/
theorem reversible_walk_ballEntropy_bound {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) (f : Fin n → Fin k → ℝ)
    (K : (Fin k → Bool) → Fin n → Fin n → ℝ)
    (hK : ∀ ξ : Fin k → Bool, IsRevKernel Γ π (K ξ)) :
    let t := roundRadExpect k (fun ξ =>
      ∑ u : Fin n, ∑ v : Fin n, π u * K ξ u v * |roundRadDot ξ (fun j => f v j - f u j)|)
    let e := roundRadExpect k (fun ξ =>
      ∑ u : Fin n, ∑ v : Fin n, π u * K ξ u v * sqDist f u v)
    t ^ 2 ≤ 4 * e * ballEntropyProfile π Γ := by
  intro t e
  have he_nn : 0 ≤ e := roundRadExpect_nonneg (fun ξ => Finset.sum_nonneg (fun u _ =>
    Finset.sum_nonneg (fun v _ =>
      mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) ((hK ξ).nonneg u v)) (sqDist_nonneg f u v))))
  have ht_nn : 0 ≤ t := roundRadExpect_nonneg (fun ξ => Finset.sum_nonneg (fun u _ =>
    Finset.sum_nonneg (fun v _ =>
      mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) ((hK ξ).nonneg u v)) (abs_nonneg _))))
  rcases eq_or_lt_of_le he_nn with he0 | he_pos
  · -- When `e = 0`, `f(v) = f(u)` whenever `K ξ u v > 0`, so `t = 0`.
    have ht0 : t = 0 := by
      have hsum0 : ∑ ξ : Fin k → Bool, ∑ u : Fin n, ∑ v : Fin n,
          π u * K ξ u v * sqDist f u v = 0 := by
        have h := congrArg (· * (2 : ℝ) ^ k) he0.symm
        dsimp only [e, roundRadExpect] at h
        rw [div_mul_cancel₀ _ (by positivity), zero_mul] at h
        exact h
      have hterm0 : ∀ ξ u v, π u * K ξ u v * |roundRadDot ξ (fun j => f v j - f u j)| = 0 := by
        intro ξ u v
        have h1 : π u * K ξ u v * sqDist f u v = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) ((hK ξ).nonneg u _))
              (sqDist_nonneg f u _))).mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => Finset.sum_nonneg (fun v' _ =>
              mul_nonneg (mul_nonneg (le_of_lt (π.pos u')) ((hK ξ).nonneg u' v'))
                (sqDist_nonneg f u' v')))).mp
              ((Finset.sum_eq_zero_iff_of_nonneg (fun ξ' _ => Finset.sum_nonneg (fun u' _ =>
                Finset.sum_nonneg (fun v' _ =>
                  mul_nonneg (mul_nonneg (le_of_lt (π.pos u')) ((hK ξ').nonneg u' v'))
                    (sqDist_nonneg f u' v'))))).mp hsum0 ξ (Finset.mem_univ ξ))
              u (Finset.mem_univ u))
            v (Finset.mem_univ v)
        rcases mul_eq_zero.mp h1 with hK0 | hdist0
        · rw [hK0, zero_mul]
        · have hf_eq : ∀ j : Fin k, f v j - f u j = 0 := fun j => by
            have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
              hdist0 j (Finset.mem_univ j)
            linarith [sq_eq_zero_iff.mp hsq]
          simp [roundRadDot, hf_eq]
      dsimp only [t, roundRadExpect]
      simp [hterm0]
    rw [ht0, ← he0]
    norm_num
  · -- Main case `e > 0`: average kernel `Pavg` and `r`-step walk telescoping.
    let Pavg : Fin n → Fin n → ℝ := fun u v => roundRadExpect k (fun ξ => K ξ u v)
    have hP_nn : ∀ u v, 0 ≤ Pavg u v := fun u v => roundRadExpect_nonneg (fun ξ => (hK ξ).nonneg u v)
    have hP_row : ∀ u, ∑ v : Fin n, Pavg u v = 1 := fun u => by
      dsimp only [Pavg]
      rw [← radExpect_sum]
      simp_rw [(hK _).row_sum u]
      exact roundRadExpect_const k 1
    have hP_rev : ∀ u v, π u * Pavg u v = π v * Pavg v u := fun u v => by
      dsimp only [Pavg]
      rw [← roundRadExpect_mul_const, ← roundRadExpect_mul_const]
      congr 1; funext ξ
      exact (hK ξ).rev u v
    have hP_supp : ∀ u v, u ≠ v → ¬ Γ.Adj u v → Pavg u v = 0 := fun u v hne hnadj => by
      dsimp only [Pavg, roundRadExpect]
      simp [(hK _).supp u v hne hnadj]
    have he_Pavg : ∑ u : Fin n, ∑ v : Fin n, π u * Pavg u v * sqDist f u v = e := by
      dsimp only [e, Pavg]
      rw [radExpect_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [radExpect_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [show (fun ξ => π u * K ξ u v * sqDist f u v) =
          (fun ξ => (π u * sqDist f u v) * K ξ u v) by funext ξ; ring,
        roundRadExpect_mul_const]
      ring
    -- `E_j := ∑_{u,v} π(u) Pavg^j(u,v) ‖f(u) - f(v)‖₂² ≤ j * e`.
    let E : ℕ → ℝ := fun j =>
      ∑ u : Fin n, ∑ v : Fin n, π u * matPow Pavg j u v * sqDist f u v
    have hE_le : ∀ j : ℕ, E j ≤ (j : ℝ) * e := by
      intro j
      rw [← he_Pavg]
      dsimp only [E, sqDist]
      have h1 : ∀ M : Fin n → Fin n → ℝ,
          ∑ u : Fin n, ∑ v : Fin n, π u * M u v * ∑ l : Fin k, (f u l - f v l) ^ 2 =
            ∑ l : Fin k, ∑ u : Fin n, ∑ v : Fin n, π u * M u v * (f u l - f v l) ^ 2 := by
        intro M
        simp_rw [Finset.mul_sum]
        calc
          ∑ u : Fin n, ∑ v : Fin n, ∑ l : Fin k, π u * M u v * (f u l - f v l) ^ 2
              = ∑ u : Fin n, ∑ l : Fin k, ∑ v : Fin n, π u * M u v * (f u l - f v l) ^ 2 :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ l : Fin k, ∑ u : Fin n, ∑ v : Fin n, π u * M u v * (f u l - f v l) ^ 2 :=
                Finset.sum_comm
      rw [h1 (matPow Pavg j), h1 Pavg, Finset.mul_sum]
      exact Finset.sum_le_sum (fun l _ =>
        rev_energy_step_le_1D hP_nn hP_row hP_rev (fun v => f v l) j)
    -- Mutual information `I j = ∑_{x,y} π(x) Pavg^j(x,y) log (Pavg^j(x,y) / π(y))`.
    let I : ℕ → ℝ := fun j =>
      ∑ x : Fin n, ∑ y : Fin n,
        if matPow Pavg j x y = 0 then 0
        else π x * matPow Pavg j x y * Real.log (matPow Pavg j x y / π y)
    -- `I 0 - I r ≤ ballEntropy π Γ r`.
    have hI_ball : ∀ r : ℕ, I 0 - I r ≤ ballEntropy π Γ r := by
      intro r
      have hI0 : I 0 = -∑ x : Fin n, π x * Real.log (π x) := by
        dsimp only [I]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single x]
        · simp [matPow]
        · intro y _ hy
          simp [matPow, Ne.symm hy]
        · intro hab
          exact absurd (Finset.mem_univ x) hab
      -- For each `x`, `∑_y P^r(x,y) log(π(y) / (P^r(x,y) * π(B(x,r)))) ≤ 0`.
      have hkl : ∀ x : Fin n,
          ∑ y : Fin n, (if matPow Pavg r x y = 0 then 0
            else matPow Pavg r x y *
              Real.log (π y / (matPow Pavg r x y * π.measure (ball Γ x r)))) ≤ 0 := by
        intro x
        have hstep : ∀ y : Fin n,
            (if matPow Pavg r x y = 0 then 0
              else matPow Pavg r x y *
                Real.log (π y / (matPow Pavg r x y * π.measure (ball Γ x r)))) ≤
            (if y ∈ ball Γ x r then π y / π.measure (ball Γ x r) else 0) -
              matPow Pavg r x y := by
          intro y
          by_cases h0 : matPow Pavg r x y = 0
          · rw [if_pos h0, h0, sub_zero]
            split_ifs
            · exact div_nonneg (le_of_lt (π.pos y)) (le_of_lt (ball_measure_pos π Γ x r))
            · exact le_rfl
          · rw [if_neg h0]
            have hpos : 0 < matPow Pavg r x y :=
              lt_of_le_of_ne (matPow_nonneg hP_nn r x y) (Ne.symm h0)
            have hy_ball : y ∈ ball Γ x r := by
              by_contra hnot
              exact h0 (matPow_supp_ball hP_supp r x y hnot)
            rw [if_pos hy_ball]
            have hlog := Real.log_le_sub_one_of_pos
              (div_pos (π.pos y) (mul_pos hpos (ball_measure_pos π Γ x r)))
            have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
            have hcancel : matPow Pavg r x y *
                (π y / (matPow Pavg r x y * π.measure (ball Γ x r)) - 1) =
                π y / π.measure (ball Γ x r) - matPow Pavg r x y := by
              field_simp [ne_of_gt hpos, ne_of_gt (ball_measure_pos π Γ x r)]
            linarith
        calc
          ∑ y : Fin n, _ ≤ ∑ y : Fin n, ((if y ∈ ball Γ x r then
              π y / π.measure (ball Γ x r) else 0) - matPow Pavg r x y) :=
            Finset.sum_le_sum (fun y _ => hstep y)
          _ = (∑ y ∈ ball Γ x r, π y) / π.measure (ball Γ x r) -
                ∑ y : Fin n, matPow Pavg r x y := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_div]
          _ = 0 := by
            change π.measure (ball Γ x r) / π.measure (ball Γ x r) -
              ∑ y : Fin n, matPow Pavg r x y = 0
            rw [div_self (ne_of_gt (ball_measure_pos π Γ x r)), matPow_row_sum hP_row r x,
              sub_self]
      have havg := Finset.sum_nonpos (fun x (_ : x ∈ Finset.univ) =>
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (π.pos x)) (hkl x))
      have hexpand : ∑ x : Fin n, π x * ∑ y : Fin n,
          (if matPow Pavg r x y = 0 then 0
            else matPow Pavg r x y *
              Real.log (π y / (matPow Pavg r x y * π.measure (ball Γ x r)))) =
          -I r - ∑ x : Fin n, π x * Real.log (π.measure (ball Γ x r)) := by
        have h1 : ∀ x : Fin n, π x * ∑ y : Fin n,
            (if matPow Pavg r x y = 0 then 0
              else matPow Pavg r x y *
                Real.log (π y / (matPow Pavg r x y * π.measure (ball Γ x r)))) =
            -(∑ y : Fin n, if matPow Pavg r x y = 0 then 0
              else π x * matPow Pavg r x y * Real.log (matPow Pavg r x y / π y)) -
              π x * Real.log (π.measure (ball Γ x r)) := by
          intro x
          have hrow_term : π x * Real.log (π.measure (ball Γ x r)) =
              ∑ y : Fin n, if matPow Pavg r x y = 0 then 0
                else π x * matPow Pavg r x y * Real.log (π.measure (ball Γ x r)) := by
            have hsum_eq : ∑ y : Fin n, (if matPow Pavg r x y = 0 then 0
                else π x * matPow Pavg r x y * Real.log (π.measure (ball Γ x r))) =
                (∑ y : Fin n, matPow Pavg r x y) * (π x * Real.log (π.measure (ball Γ x r))) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro y _
              split_ifs with h0
              · rw [h0, zero_mul]
              · ring
            rw [hsum_eq, matPow_row_sum hP_row r x, one_mul]
          rw [hrow_term, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro y _
          split_ifs with h0
          · ring
          · have hpos : 0 < matPow Pavg r x y :=
              lt_of_le_of_ne (matPow_nonneg hP_nn r x y) (Ne.symm h0)
            have hlog1 : Real.log (π y / (matPow Pavg r x y * π.measure (ball Γ x r))) =
                Real.log (π y) - Real.log (matPow Pavg r x y) -
                  Real.log (π.measure (ball Γ x r)) := by
              rw [Real.log_div (ne_of_gt (π.pos y))
                  (ne_of_gt (mul_pos hpos (ball_measure_pos π Γ x r))),
                Real.log_mul (ne_of_gt hpos) (ne_of_gt (ball_measure_pos π Γ x r))]
              ring
            have hlog2 : Real.log (matPow Pavg r x y / π y) =
                Real.log (matPow Pavg r x y) - Real.log (π y) :=
              Real.log_div (ne_of_gt hpos) (ne_of_gt (π.pos y))
            rw [hlog1, hlog2]
            ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        rfl
      have hbe_eq : ballEntropy π Γ r =
          (∑ x : Fin n, π x * Real.log (π.measure (ball Γ x r))) -
            ∑ x : Fin n, π x * Real.log (π x) := by
        unfold ballEntropy
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [Real.log_div (ne_of_gt (ball_measure_pos π Γ x r)) (ne_of_gt (π.pos x))]
        ring
      linarith
    -- Single-step combined data-processing + Gibbs inequality for each `i ≥ 1`.
    have hstep_ineq : ∀ (i : ℕ), 1 ≤ i →
        t ^ 2 / (4 * (i : ℝ) * e) ≤ I (i - 1) - I i + (1 / 2 + Real.log 2) := by
      intro i hi
      let im : ℕ := i - 1
      have him_succ : im + 1 = i := by omega
      let lam : ℝ := t / (2 * (i : ℝ) * e)
      have hlam_nn : 0 ≤ lam := by positivity
      -- Joint 4-tuple weight `P4 x w ξ y = π x * Pavg^im x w * 2^(-k) * K ξ w y`.
      let P4 : Fin n → Fin n → (Fin k → Bool) → Fin n → ℝ :=
        fun x w ξ y => π x * matPow Pavg im x w * ((1 / (2 : ℝ) ^ k) * K ξ w y)
      let M_ref : Fin n → (Fin k → Bool) → Fin n → ℝ := fun x ξ y =>
        Real.exp (lam * roundRadDot ξ (fun j => f y j - f x j) - lam ^ 2 / 2 * sqDist f x y) +
        Real.exp (-(lam * roundRadDot ξ (fun j => f y j - f x j)) - lam ^ 2 / 2 * sqDist f x y)
      let R4 : Fin n → Fin n → (Fin k → Bool) → Fin n → ℝ := fun x w ξ y =>
        π x * matPow Pavg i x y * (1 / (2 : ℝ) ^ k) * (π w * K ξ w y / π y) * (M_ref x ξ y / 2)
      -- 1) `∑ P4 = 1`.
      have hP4_sum : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n, P4 x w ξ y = 1 := by
        have h1 : ∀ x w ξ, ∑ y : Fin n, P4 x w ξ y =
            π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k) := fun x w ξ => by
          dsimp only [P4]
          have : ∑ y : Fin n, π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k * K ξ w y) =
              π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k) * ∑ y : Fin n, K ξ w y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
          rw [this, (hK ξ).row_sum w, mul_one]
        simp_rw [h1]
        have h2 : ∀ x w, ∑ _ξ : Fin k → Bool, π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k) =
            π x * matPow Pavg im x w := fun x w => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [show (2 : ℝ) ^ k * (π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k)) =
            π x * matPow Pavg im x w * ((2 : ℝ) ^ k / (2 : ℝ) ^ k) by ring,
            div_self hne, mul_one]
        simp_rw [h2]
        have h3 : ∀ x, ∑ w : Fin n, π x * matPow Pavg im x w = π x := fun x => by
          rw [← Finset.mul_sum, matPow_row_sum hP_row im x, mul_one]
        simp_rw [h3]
        exact π.sum_eq_one
      -- 2) `∑ R4 ≤ 1`.
      have hR4_sum : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n, R4 x w ξ y ≤ 1 := by
        have hswap : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n, R4 x w ξ y =
            ∑ x : Fin n, ∑ y : Fin n, π x * matPow Pavg i x y *
              roundRadExpect k (fun ξ => (M_ref x ξ y / 2) *
                (∑ w : Fin n, π w * K ξ w y / π y)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          calc
            ∑ ξ : Fin k → Bool, ∑ w : Fin n, ∑ y : Fin n, R4 x w ξ y
                = ∑ ξ : Fin k → Bool, ∑ y : Fin n, ∑ w : Fin n, R4 x w ξ y :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ y : Fin n, ∑ ξ : Fin k → Bool, ∑ w : Fin n, R4 x w ξ y := Finset.sum_comm
            _ = ∑ y : Fin n, π x * matPow Pavg i x y *
                  roundRadExpect k (fun ξ =>
                    (M_ref x ξ y / 2) * (∑ w : Fin n, π w * K ξ w y / π y)) := by
                apply Finset.sum_congr rfl
                intro y _
                dsimp only [R4, roundRadExpect]
                rw [show π x * matPow Pavg i x y *
                    ((∑ ξ : Fin k → Bool, (M_ref x ξ y / 2) *
                      ∑ w : Fin n, π w * K ξ w y / π y) / (2 : ℝ) ^ k) =
                    ∑ ξ : Fin k → Bool, ∑ w : Fin n,
                      (π x * matPow Pavg i x y * ((M_ref x ξ y / 2) *
                        (π w * K ξ w y / π y))) / (2 : ℝ) ^ k by
                  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
                  apply Finset.sum_congr rfl
                  intro ξ _
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]]
                apply Finset.sum_congr rfl
                intro ξ _
                apply Finset.sum_congr rfl
                intro w _
                ring
        rw [hswap]
        have hw_one : ∀ ξ y, ∑ w : Fin n, π w * K ξ w y / π y = 1 := fun ξ y => by
          have h1 : ∀ w, π w * K ξ w y / π y = K ξ y w := fun w => by
            rw [(hK ξ).rev w y, mul_div_cancel_left₀ _ (ne_of_gt (π.pos y))]
          simp_rw [h1]
          exact (hK ξ).row_sum y
        simp_rw [hw_one, mul_one]
        have hM_le : ∀ x y, roundRadExpect k (fun ξ => M_ref x ξ y / 2) ≤ 1 := fun x y => by
          have hsq_sym : vecNormSq (fun j => f y j - f x j) = sqDist f x y := by
            unfold vecNormSq sqDist
            exact Finset.sum_congr rfl (fun j _ => by ring)
          have hmgf1 := roundRademacher_mgf_le lam (fun j => f y j - f x j)
          have hmgf2 := roundRademacher_mgf_le (-lam) (fun j => f y j - f x j)
          rw [hsq_sym] at hmgf1
          rw [neg_sq, hsq_sym] at hmgf2
          have hsplit : roundRadExpect k (fun ξ => M_ref x ξ y / 2) =
              Real.exp (-(lam ^ 2 / 2 * sqDist f x y)) *
                (roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot ξ (fun j => f y j - f x j))) +
                 roundRadExpect k (fun ξ =>
                   Real.exp ((-lam) * roundRadDot ξ (fun j => f y j - f x j)))) / 2 := by
            rw [← roundRadExpect_add, ← roundRadExpect_mul_const]
            have : ∀ ξ, M_ref x ξ y / 2 =
                (1 / 2 : ℝ) * (Real.exp (-(lam ^ 2 / 2 * sqDist f x y)) *
                  (Real.exp (lam * roundRadDot ξ (fun j => f y j - f x j)) +
                   Real.exp ((-lam) * roundRadDot ξ (fun j => f y j - f x j)))) := fun ξ => by
              rw [show M_ref x ξ y / 2 = (1 / 2 : ℝ) * M_ref x ξ y by ring]
              congr 1
              dsimp only [M_ref]
              rw [mul_add, ← Real.exp_add, ← Real.exp_add]
              congr 1
              · congr 1; ring
              · congr 1; ring
            simp_rw [this]
            rw [roundRadExpect_mul_const]
            ring
          rw [hsplit]
          have hsum_le : roundRadExpect k (fun ξ => Real.exp (lam * roundRadDot ξ (fun j => f y j - f x j))) +
              roundRadExpect k (fun ξ => Real.exp ((-lam) * roundRadDot ξ (fun j => f y j - f x j))) ≤
              2 * Real.exp (lam ^ 2 * sqDist f x y / 2) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsum_le
            (le_of_lt (Real.exp_pos (-(lam ^ 2 / 2 * sqDist f x y))))
          have hcancel : Real.exp (-(lam ^ 2 / 2 * sqDist f x y)) *
              (2 * Real.exp (lam ^ 2 * sqDist f x y / 2)) = 2 := by
            rw [show Real.exp (-(lam ^ 2 / 2 * sqDist f x y)) *
                (2 * Real.exp (lam ^ 2 * sqDist f x y / 2)) =
              2 * (Real.exp (-(lam ^ 2 / 2 * sqDist f x y)) *
                Real.exp (lam ^ 2 * sqDist f x y / 2)) by ring, ← Real.exp_add]
            have : -(lam ^ 2 / 2 * sqDist f x y) + lam ^ 2 * sqDist f x y / 2 = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
          linarith
        calc
          ∑ x : Fin n, ∑ y : Fin n, π x * matPow Pavg i x y *
              roundRadExpect k (fun ξ => M_ref x ξ y / 2)
              ≤ ∑ x : Fin n, ∑ y : Fin n, π x * matPow Pavg i x y * 1 :=
                Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
                  mul_le_mul_of_nonneg_left (hM_le x y)
                    (mul_nonneg (le_of_lt (π.pos x)) (matPow_nonneg hP_nn i x y))))
          _ = 1 := by
                simp_rw [mul_one, ← Finset.mul_sum, matPow_row_sum hP_row i, mul_one]
                exact π.sum_eq_one
      -- 3) Apply `P4 * log (R4 / P4) ≤ R4 - P4` and sum over `(x, w, ξ, y)`.
      let hTest : Fin n → Fin n → (Fin k → Bool) → Fin n → ℝ := fun x w ξ y =>
        let eps : ℝ := if 0 ≤ roundRadDot ξ (fun j => f y j - f w j) then 1 else -1
        lam * eps * roundRadDot ξ (fun j => f y j - f x j) - lam ^ 2 / 2 * sqDist f x y
      have hlogM_ge : ∀ x w ξ y, hTest x w ξ y ≤ Real.log (M_ref x ξ y) := by
        intro x w ξ y
        have hpos1 : 0 < Real.exp (lam * roundRadDot ξ (fun j => f y j - f x j) -
            lam ^ 2 / 2 * sqDist f x y) := Real.exp_pos _
        have hpos2 : 0 < Real.exp (-(lam * roundRadDot ξ (fun j => f y j - f x j)) -
            lam ^ 2 / 2 * sqDist f x y) := Real.exp_pos _
        rw [← Real.log_exp (hTest x w ξ y)]
        apply Real.log_le_log (Real.exp_pos _)
        dsimp only [hTest, M_ref]
        split_ifs
        · simp only [mul_one]; linarith
        · simp only [mul_neg, mul_one, neg_mul]; linarith
      have hgibbs_pt : ∀ x w ξ y,
          (if P4 x w ξ y = 0 then 0 else P4 x w ξ y *
            (Real.log (matPow Pavg i x y / π y) - Real.log (matPow Pavg im x w / π w) +
              hTest x w ξ y - Real.log 2)) ≤ R4 x w ξ y - P4 x w ξ y := by
        intro x w ξ y
        by_cases h0 : P4 x w ξ y = 0
        · rw [if_pos h0, h0, sub_zero]
          dsimp only [R4, M_ref]
          have h1 : 0 ≤ π x * matPow Pavg i x y * (1 / (2 : ℝ) ^ k) :=
            mul_nonneg (mul_nonneg (le_of_lt (π.pos x)) (matPow_nonneg hP_nn i x y)) (by positivity)
          have h2 : 0 ≤ π w * K ξ w y / π y :=
            div_nonneg (mul_nonneg (le_of_lt (π.pos w)) ((hK ξ).nonneg w y)) (le_of_lt (π.pos y))
          have h3 : 0 ≤ (Real.exp (lam * roundRadDot ξ (fun j => f y j - f x j) -
              lam ^ 2 / 2 * sqDist f x y) +
              Real.exp (-(lam * roundRadDot ξ (fun j => f y j - f x j)) -
                lam ^ 2 / 2 * sqDist f x y)) / 2 := by positivity
          exact mul_nonneg (mul_nonneg h1 h2) h3
        · rw [if_neg h0]
          have hP_pos : 0 < P4 x w ξ y := by
            have hnn : 0 ≤ P4 x w ξ y :=
              mul_nonneg (mul_nonneg (le_of_lt (π.pos x)) (matPow_nonneg hP_nn im x w))
                (mul_nonneg (by positivity) ((hK ξ).nonneg w y))
            exact lt_of_le_of_ne hnn (Ne.symm h0)
          have hPim_pos : 0 < matPow Pavg im x w := by
            by_contra hle
            have hzero : matPow Pavg im x w = 0 :=
              le_antisymm (not_lt.mp hle) (matPow_nonneg hP_nn im x w)
            exact h0 (by simp [P4, hzero])
          have hK_pos : 0 < K ξ w y := by
            by_contra hle
            have hzero : K ξ w y = 0 := le_antisymm (not_lt.mp hle) ((hK ξ).nonneg w y)
            exact h0 (by simp [P4, hzero])
          have hPi_pos : 0 < matPow Pavg i x y := by
            rw [← him_succ]
            unfold matPow
            have hPavg_pos : 0 < Pavg w y := by
              dsimp only [Pavg, roundRadExpect]
              apply div_pos _ (by positivity)
              exact lt_of_lt_of_le hK_pos
                (Finset.single_le_sum (fun ξ' _ => (hK ξ').nonneg w y) (Finset.mem_univ ξ))
            exact lt_of_lt_of_le (mul_pos hPim_pos hPavg_pos)
              (Finset.single_le_sum
                (fun w' _ => mul_nonneg (matPow_nonneg hP_nn im x w') (hP_nn w' y))
                (Finset.mem_univ w))
          have hM_pos : 0 < M_ref x ξ y := by dsimp only [M_ref]; positivity
          have hR_pos : 0 < R4 x w ξ y := by
            dsimp only [R4]
            exact mul_pos (mul_pos (mul_pos (mul_pos (π.pos x) hPi_pos) (by positivity))
              (div_pos (mul_pos (π.pos w) hK_pos) (π.pos y))) (by linarith)
          have hratio : R4 x w ξ y / P4 x w ξ y =
              (matPow Pavg i x y / π y) / (matPow Pavg im x w / π w) * (M_ref x ξ y / 2) := by
            dsimp only [R4, P4]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [ne_of_gt (π.pos x), ne_of_gt (π.pos w), ne_of_gt (π.pos y),
              ne_of_gt hPim_pos, ne_of_gt hK_pos, h2k]
          have hlog_eq : Real.log (R4 x w ξ y / P4 x w ξ y) =
              Real.log (matPow Pavg i x y / π y) - Real.log (matPow Pavg im x w / π w) +
                Real.log (M_ref x ξ y) - Real.log 2 := by
            rw [hratio, Real.log_mul (ne_of_gt (div_pos (div_pos hPi_pos (π.pos y))
                (div_pos hPim_pos (π.pos w)))) (ne_of_gt (by linarith)),
              Real.log_div (ne_of_gt (div_pos hPi_pos (π.pos y)))
                (ne_of_gt (div_pos hPim_pos (π.pos w))),
              Real.log_div (ne_of_gt hM_pos) (by norm_num)]
            ring
          have hstep1 := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hR_pos hP_pos)) (le_of_lt hP_pos)
          have hcancel : P4 x w ξ y * (R4 x w ξ y / P4 x w ξ y - 1) = R4 x w ξ y - P4 x w ξ y := by
            field_simp [ne_of_gt hP_pos]
          have hstep2 := mul_le_mul_of_nonneg_left (hlogM_ge x w ξ y) (le_of_lt hP_pos)
          rw [hlog_eq] at hstep1
          linarith
      -- Sum `hgibbs_pt` over all `(x, w, ξ, y)` to get `E[hTest] ≤ I im - I i + log 2`.
      have hgibbs_sum : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
          P4 x w ξ y * hTest x w ξ y ≤ I im - I i + Real.log 2 := by
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun w _ =>
            Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → Bool))) (fun ξ _ =>
              Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun y _ =>
                hgibbs_pt x w ξ y))))
        have hrhs_le : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
            (R4 x w ξ y - P4 x w ξ y) ≤ 0 := by
          simp_rw [Finset.sum_sub_distrib]
          linarith
        -- Marginal evaluations of the 4 terms on LHS.
        have hm1 : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
            (if P4 x w ξ y = 0 then 0 else P4 x w ξ y * Real.log (matPow Pavg i x y / π y)) =
            I i := by
          dsimp only [I]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          calc
            ∑ ξ : Fin k → Bool, ∑ w : Fin n, ∑ y : Fin n,
                (if P4 x w ξ y = 0 then 0 else P4 x w ξ y * Real.log (matPow Pavg i x y / π y))
                = ∑ y : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool,
                    (if P4 x w ξ y = 0 then 0 else
                      P4 x w ξ y * Real.log (matPow Pavg i x y / π y)) := by
                  calc
                    _ = ∑ ξ : Fin k → Bool, ∑ y : Fin n, ∑ w : Fin n, _ :=
                          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
                    _ = ∑ y : Fin n, ∑ ξ : Fin k → Bool, ∑ w : Fin n, _ := Finset.sum_comm
                    _ = ∑ y : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, _ :=
                          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ y : Fin n, if matPow Pavg i x y = 0 then 0 else
                  π x * matPow Pavg i x y * Real.log (matPow Pavg i x y / π y) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  have hdrop : ∀ w ξ, (if P4 x w ξ y = 0 then 0 else
                      P4 x w ξ y * Real.log (matPow Pavg i x y / π y)) =
                      P4 x w ξ y * Real.log (matPow Pavg i x y / π y) := fun w ξ => by
                    split_ifs with h0
                    · rw [h0, zero_mul]
                    · rfl
                  simp_rw [hdrop, ← Finset.sum_mul]
                  have hmarg : ∑ w : Fin n, ∑ ξ : Fin k → Bool, P4 x w ξ y =
                      π x * matPow Pavg i x y := by
                    rw [← him_succ]
                    unfold matPow
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro w _
                    dsimp only [P4]
                    rw [show Pavg w y = (∑ ξ : Fin k → Bool, K ξ w y) / (2 : ℝ) ^ k from rfl,
                      Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl (fun ξ _ => by ring)
                  rw [hmarg]
                  split_ifs with h0
                  · rw [h0, mul_zero, zero_mul]
                  · rfl
        have hm2 : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
            (if P4 x w ξ y = 0 then 0 else P4 x w ξ y * Real.log (matPow Pavg im x w / π w)) =
            I im := by
          dsimp only [I]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro w _
          have hdrop : ∀ ξ y, (if P4 x w ξ y = 0 then 0 else
              P4 x w ξ y * Real.log (matPow Pavg im x w / π w)) =
              P4 x w ξ y * Real.log (matPow Pavg im x w / π w) := fun ξ y => by
            split_ifs with h0
            · rw [h0, zero_mul]
            · rfl
          simp_rw [hdrop, ← Finset.sum_mul]
          have hmarg : ∑ ξ : Fin k → Bool, ∑ y : Fin n, P4 x w ξ y = π x * matPow Pavg im x w := by
            have h1 : ∀ ξ, ∑ y : Fin n, P4 x w ξ y =
                π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k) := fun ξ => by
              dsimp only [P4]
              rw [show ∑ y : Fin n, π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k * K ξ w y) =
                π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k) * ∑ y : Fin n, K ξ w y by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring),
                (hK ξ).row_sum w, mul_one]
            simp_rw [h1]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [show (2 : ℝ) ^ k * (π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k)) =
              π x * matPow Pavg im x w * ((2 : ℝ) ^ k / (2 : ℝ) ^ k) by ring,
              div_self hne, mul_one]
          rw [hmarg]
          split_ifs with h0
          · rw [h0, mul_zero, zero_mul]
          · rfl
        have hsplit : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
            (if P4 x w ξ y = 0 then 0 else P4 x w ξ y *
              (Real.log (matPow Pavg i x y / π y) - Real.log (matPow Pavg im x w / π w) +
                hTest x w ξ y - Real.log 2)) =
            I i - I im +
              (∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
                P4 x w ξ y * hTest x w ξ y) - Real.log 2 := by
          have hpt_eq : ∀ x w ξ y,
              (if P4 x w ξ y = 0 then 0 else P4 x w ξ y *
                (Real.log (matPow Pavg i x y / π y) - Real.log (matPow Pavg im x w / π w) +
                  hTest x w ξ y - Real.log 2)) =
              (if P4 x w ξ y = 0 then 0 else P4 x w ξ y * Real.log (matPow Pavg i x y / π y)) -
              (if P4 x w ξ y = 0 then 0 else P4 x w ξ y * Real.log (matPow Pavg im x w / π w)) +
              P4 x w ξ y * hTest x w ξ y - P4 x w ξ y * Real.log 2 := fun x w ξ y => by
            split_ifs with h0
            · rw [h0]; ring
            · ring
          simp_rw [hpt_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hm1, hm2]
          simp_rw [← Finset.sum_mul]
          rw [hP4_sum, one_mul]
        linarith
      -- 4) Lower bound `E[hTest] ≥ lam * t - (lam² / 2) * E im - 1/2 - (lam² / 2) * E i`.
      have htest_lb : lam * t - (lam ^ 2 / 2) * (E im + E i) - 1 / 2 ≤
          ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
            P4 x w ξ y * hTest x w ξ y := by
        have hpt_lb : ∀ x w ξ y,
            lam * |roundRadDot ξ (fun j => f y j - f w j)| -
              lam * |roundRadDot ξ (fun j => f w j - f x j)| -
              lam ^ 2 / 2 * sqDist f x y ≤ hTest x w ξ y := by
          intro x w ξ y
          dsimp only [hTest]
          have hlin : roundRadDot ξ (fun j => f y j - f x j) =
              roundRadDot ξ (fun j => f y j - f w j) + roundRadDot ξ (fun j => f w j - f x j) := by
            unfold roundRadDot
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
          rw [hlin]
          split_ifs with hpos
          · rw [mul_one, abs_of_nonneg hpos]
            have h1 : -|roundRadDot ξ (fun j => f w j - f x j)| ≤ roundRadDot ξ (fun j => f w j - f x j) :=
              neg_abs_le _
            nlinarith
          · push Not at hpos
            rw [mul_neg, mul_one, abs_of_neg hpos]
            have h1 : roundRadDot ξ (fun j => f w j - f x j) ≤ |roundRadDot ξ (fun j => f w j - f x j)| :=
              le_abs_self _
            nlinarith
        have hP4_nn : ∀ x w ξ y, 0 ≤ P4 x w ξ y := fun x w ξ y =>
          mul_nonneg (mul_nonneg (le_of_lt (π.pos x)) (matPow_nonneg hP_nn im x w))
            (mul_nonneg (by positivity) ((hK ξ).nonneg w y))
        have hsum_lb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun w _ =>
            Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → Bool))) (fun ξ _ =>
              Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun y _ =>
                mul_le_mul_of_nonneg_left (hpt_lb x w ξ y) (hP4_nn x w ξ y)))))
        have hsplit : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
            P4 x w ξ y * (lam * |roundRadDot ξ (fun j => f y j - f w j)| -
              lam * |roundRadDot ξ (fun j => f w j - f x j)| - lam ^ 2 / 2 * sqDist f x y) =
            lam * t -
              lam * (∑ x : Fin n, ∑ w : Fin n, π x * matPow Pavg im x w *
                roundRadExpect k (fun ξ => |roundRadDot ξ (fun j => f w j - f x j)|)) -
              lam ^ 2 / 2 * E i := by
          have hpt : ∀ x w ξ y,
              P4 x w ξ y * (lam * |roundRadDot ξ (fun j => f y j - f w j)| -
                lam * |roundRadDot ξ (fun j => f w j - f x j)| - lam ^ 2 / 2 * sqDist f x y) =
              lam * (P4 x w ξ y * |roundRadDot ξ (fun j => f y j - f w j)|) -
              lam * (P4 x w ξ y * |roundRadDot ξ (fun j => f w j - f x j)|) -
              lam ^ 2 / 2 * (P4 x w ξ y * sqDist f x y) := fun _ _ _ _ => by ring
          simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hT : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
              P4 x w ξ y * |roundRadDot ξ (fun j => f y j - f w j)| = t := by
            rw [Finset.sum_comm]
            have h1 : ∀ w : Fin n, ∑ x : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
                P4 x w ξ y * |roundRadDot ξ (fun j => f y j - f w j)| =
                ∑ ξ : Fin k → Bool, ∑ y : Fin n,
                  π w * ((1 / (2 : ℝ) ^ k) * K ξ w y) * |roundRadDot ξ (fun j => f y j - f w j)| := by
              intro w
              rw [Finset.sum_comm]
              calc
                ∑ ξ : Fin k → Bool, ∑ x : Fin n, ∑ y : Fin n,
                    P4 x w ξ y * |roundRadDot ξ (fun j => f y j - f w j)|
                    = ∑ ξ : Fin k → Bool, ∑ y : Fin n, ∑ x : Fin n,
                        P4 x w ξ y * |roundRadDot ξ (fun j => f y j - f w j)| :=
                      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
                _ = ∑ ξ : Fin k → Bool, ∑ y : Fin n,
                      π w * ((1 / (2 : ℝ) ^ k) * K ξ w y) *
                        |roundRadDot ξ (fun j => f y j - f w j)| := by
                      apply Finset.sum_congr rfl; intro ξ _
                      apply Finset.sum_congr rfl; intro y _
                      dsimp only [P4]
                      rw [show ∑ x : Fin n, π x * matPow Pavg im x w *
                          (1 / (2 : ℝ) ^ k * K ξ w y) * |roundRadDot ξ (fun j => f y j - f w j)| =
                        (∑ x : Fin n, π x * matPow Pavg im x w) *
                          (1 / (2 : ℝ) ^ k * K ξ w y) * |roundRadDot ξ (fun j => f y j - f w j)| by
                        rw [Finset.sum_mul, Finset.sum_mul],
                        matPow_col_sum hP_row hP_rev im w]
            simp_rw [h1]
            rw [Finset.sum_comm]
            dsimp only [t, roundRadExpect]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro ξ _
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro w _
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun y _ => by ring)
          have hMid : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
              P4 x w ξ y * |roundRadDot ξ (fun j => f w j - f x j)| =
              ∑ x : Fin n, ∑ w : Fin n, π x * matPow Pavg im x w *
                roundRadExpect k (fun ξ => |roundRadDot ξ (fun j => f w j - f x j)|) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro w _
            dsimp only [P4, roundRadExpect]
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl; intro ξ _
            rw [show ∑ y : Fin n, π x * matPow Pavg im x w * (1 / (2 : ℝ) ^ k * K ξ w y) *
                |roundRadDot ξ (fun j => f w j - f x j)| =
              (π x * matPow Pavg im x w * |roundRadDot ξ (fun j => f w j - f x j)| / (2 : ℝ) ^ k) *
                ∑ y : Fin n, K ξ w y by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring),
              (hK ξ).row_sum w, mul_one]
          have hEi : ∑ x : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n,
              P4 x w ξ y * sqDist f x y = E i := by
            dsimp only [E]
            apply Finset.sum_congr rfl; intro x _
            calc
              ∑ w : Fin n, ∑ ξ : Fin k → Bool, ∑ y : Fin n, P4 x w ξ y * sqDist f x y
                  = ∑ w : Fin n, ∑ y : Fin n, ∑ ξ : Fin k → Bool, P4 x w ξ y * sqDist f x y :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ y : Fin n, ∑ w : Fin n, ∑ ξ : Fin k → Bool, P4 x w ξ y * sqDist f x y :=
                    Finset.sum_comm
              _ = ∑ y : Fin n, π x * matPow Pavg i x y * sqDist f x y := by
                    apply Finset.sum_congr rfl; intro y _
                    rw [← him_succ]
                    unfold matPow
                    rw [Finset.mul_sum, Finset.sum_mul]
                    apply Finset.sum_congr rfl; intro w _
                    dsimp only [P4]
                    rw [show Pavg w y = (∑ ξ : Fin k → Bool, K ξ w y) / (2 : ℝ) ^ k from rfl,
                      Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl (fun ξ _ => by ring)
          rw [hT, hMid, hEi]
        -- AM-GM on middle term: `lam * |⟨ξ, f w - f x⟩| ≤ (lam² / 2) * ⟨ξ, f w - f x⟩² + 1 / 2`.
        have hmid_amgm : lam * (∑ x : Fin n, ∑ w : Fin n, π x * matPow Pavg im x w *
            roundRadExpect k (fun ξ => |roundRadDot ξ (fun j => f w j - f x j)|)) ≤
            lam ^ 2 / 2 * E im + 1 / 2 := by
          have hpt : ∀ x w ξ, lam * |roundRadDot ξ (fun j => f w j - f x j)| ≤
              lam ^ 2 / 2 * (roundRadDot ξ (fun j => f w j - f x j)) ^ 2 + 1 / 2 := fun x w ξ => by
            nlinarith [sq_nonneg (lam * |roundRadDot ξ (fun j => f w j - f x j)| - 1),
              sq_abs (roundRadDot ξ (fun j => f w j - f x j))]
          have hexp_pt : ∀ x w, lam * roundRadExpect k (fun ξ => |roundRadDot ξ (fun j => f w j - f x j)|) ≤
              lam ^ 2 / 2 * sqDist f x w + 1 / 2 := fun x w => by
            rw [← roundRadExpect_mul_const]
            refine (radExpect_mono (hpt x w)).trans ?_
            rw [roundRadExpect_add, roundRadExpect_mul_const, roundRadExpect_const, rademacher_sq_expect]
            have hsym : vecNormSq (fun j => f w j - f x j) = sqDist f x w := by
              unfold vecNormSq sqDist
              exact Finset.sum_congr rfl (fun j _ => by ring)
            rw [hsym]
          rw [Finset.mul_sum]
          calc
            ∑ x : Fin n, lam * ∑ w : Fin n, π x * matPow Pavg im x w *
                roundRadExpect k (fun ξ => |roundRadDot ξ (fun j => f w j - f x j)|)
                = ∑ x : Fin n, ∑ w : Fin n, π x * matPow Pavg im x w *
                    (lam * roundRadExpect k (fun ξ => |roundRadDot ξ (fun j => f w j - f x j)|)) := by
                  apply Finset.sum_congr rfl; intro x _
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun w _ => by ring)
            _ ≤ ∑ x : Fin n, ∑ w : Fin n, π x * matPow Pavg im x w *
                  (lam ^ 2 / 2 * sqDist f x w + 1 / 2) :=
                  Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun w _ =>
                    mul_le_mul_of_nonneg_left (hexp_pt x w)
                      (mul_nonneg (le_of_lt (π.pos x)) (matPow_nonneg hP_nn im x w))))
            _ = lam ^ 2 / 2 * E im + 1 / 2 := by
                  have h1 : ∀ x w, π x * matPow Pavg im x w * (lam ^ 2 / 2 * sqDist f x w + 1 / 2) =
                      lam ^ 2 / 2 * (π x * matPow Pavg im x w * sqDist f x w) +
                        (1 / 2) * (π x * matPow Pavg im x w) := fun _ _ => by ring
                  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
                  simp_rw [matPow_row_sum hP_row im, mul_one]
                  rw [π.sum_eq_one, mul_one]
        linarith
      -- 5) Substitute `E im + E i ≤ 2 i e` and `lam = t / (2 i e)`.
      have hE_sum : E im + E i ≤ 2 * (i : ℝ) * e := by
        have h1 := hE_le im
        have h2 := hE_le i
        have him_le : (im : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : im ≤ i)
        nlinarith
      have hquad : lam * t - (lam ^ 2 / 2) * (2 * (i : ℝ) * e) = t ^ 2 / (4 * (i : ℝ) * e) := by
        dsimp only [lam]
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        field_simp [ne_of_gt hi_pos, ne_of_gt he_pos]
        ring
      have hquad_le : lam * t - (lam ^ 2 / 2) * (2 * (i : ℝ) * e) ≤
          lam * t - (lam ^ 2 / 2) * (E im + E i) := by
        nlinarith [sq_nonneg lam]
      linarith
    -- Telescope over `i = 1, ..., r` and take infimum over `r ≥ 1`.
    have hdiv_le : t ^ 2 / (4 * e) ≤ ballEntropyProfile π Γ := by
      unfold ballEntropyProfile
      refine le_csInf (profile_set_nonempty π Γ) ?_
      rintro x ⟨r, hr, rfl⟩
      unfold profileTerm
      rw [le_div_iff₀ (harmonicNum_pos hr)]
      have hsum_steps : ∑ i ∈ Finset.Icc 1 r, (t ^ 2 / (4 * (i : ℝ) * e)) ≤
          ∑ i ∈ Finset.Icc 1 r, (I (i - 1) - I i + (1 / 2 + Real.log 2)) :=
        Finset.sum_le_sum (fun i hi => hstep_ineq i (Finset.mem_Icc.mp hi).1)
      have hlhs_eq : ∑ i ∈ Finset.Icc 1 r, (t ^ 2 / (4 * (i : ℝ) * e)) =
          t ^ 2 / (4 * e) * harmonicNum r := by
        unfold harmonicNum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hrhs_eq : ∑ i ∈ Finset.Icc 1 r, (I (i - 1) - I i + (1 / 2 + Real.log 2)) =
          (I 0 - I r) + (1 / 2 + Real.log 2) * (r : ℝ) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · clear hr hsum_steps hlhs_eq
          induction r with
          | zero => simp
          | succ r ih =>
            have hnot : r + 1 ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
            have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert hnot, ih]
            simp
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc 1 r).card = r := by
            clear hr hsum_steps hlhs_eq
            induction r with
            | zero => simp
            | succ r ih =>
              have hnot : r + 1 ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
              have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.card_insert_of_notMem hnot, ih]
          rw [hcard, mul_comm]
      linarith [hI_ball r]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * e)).mp hdiv_le |> fun h => by linarith

/-! ## Lemma 8.3 & Theorem 8.4: Balanced Directed Cheeger Rounding -/

/-- The random 1D projection `g_ξ(v) = ⟨ξ, f(v)⟩ + ‖f(v)‖₂² - ‖f‖_π²` (§8). -/
def gRad {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ)
    (ξ : Fin k → Bool) (v : Fin n) : ℝ :=
  roundRadDot ξ (f v) + vecNormSq (f v) - normSq π f

theorem gRad_centred {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hcent : IsCentred π f) (ξ : Fin k → Bool) :
    ∑ v : Fin n, π v * gRad π f ξ v = 0 := by
  have h1 : ∀ v : Fin n, π v * gRad π f ξ v =
      (∑ j : Fin k, roundRadSign (ξ j) * (π v * f v j)) +
        π v * vecNormSq (f v) - π v * normSq π f := fun v => by
    dsimp only [gRad, roundRadDot]
    rw [mul_sub, mul_add, Finset.mul_sum]
    have : ∑ j : Fin k, π v * (roundRadSign (ξ j) * f v j) =
        ∑ j : Fin k, roundRadSign (ξ j) * (π v * f v j) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hdot : ∑ j : Fin k, ∑ v : Fin n, roundRadSign (ξ j) * (π v * f v j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum, hcent j, mul_zero]
  have hnorm : ∑ v : Fin n, π v * normSq π f = normSq π f := by
    rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
  rw [hdot, hnorm]
  change 0 + normSq π f - normSq π f = 0
  ring

/-- Helper: `log 3 < 2` (from `3 < 4 = (1 + 1)² ≤ (exp 1)² = exp 2`). -/
private theorem log_three_lt_two : Real.log 3 < 2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2

/-- **Lemma 8.3(1)** (`projected_cost_expect_le`):
for any `f : Fin n → Fin k → ℝ` with `‖f‖_π² ≤ 5/4`, the expected optimal 1D circulation
cost `M_ξ = circCost G c (|g_ξ(u) - g_ξ(v)|)` satisfies
`E[M_ξ] ≤ 7 * √(embedCost G c f * capRatioMax G π c * ballEntropyProfile π (shadowGraph G c))`. -/
theorem projected_cost_expect_le {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {f : Fin n → Fin k → ℝ} (hnorm : normSq π f ≤ 5 / 4) :
    roundRadExpect k (fun ξ =>
        circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|)) ≤
      7 * Real.sqrt (embedCost G c f * capRatioMax G π c *
        ballEntropyProfile π (shadowGraph G c)) := by
  classical
  set M := capRatioMax G π c
  set C := embedCost G c f
  set Xi := ballEntropyProfile π (shadowGraph G c)
  have hM_nn : 0 ≤ M := capRatioMax_nonneg G π c
  have hC_nn : 0 ≤ C := embedCost_nonneg G c f
  have hXi_gt1 : 1 < Xi := one_lt_ballEntropyProfile π (shadowGraph G c)
  -- Helper: every circulation satisfies `inFlow x v ≤ bCap G c v ≤ M * π v`.
  have hflow_le_bCap : ∀ {x : Fin m → ℝ}, IsCirculation G c x → ∀ v : Fin n,
      G.inFlow x v ≤ bCap G c v := by
    intro x hx v
    have hV : Cap.leReal (G.inFlow x v) (c.cV v) := hx.capV v
    have hE : Cap.leReal (G.inFlow x v) (Cap.sum (G.inArcs v) c.cE) :=
      Cap.sum_leReal (fun e _ => hx.capE e)
    exact Cap.le_toReal_of_leReal (bCap_isSome G c v) (Cap.leReal_min hV hE)
  have hflow_le_M : ∀ {x : Fin m → ℝ}, IsCirculation G c x → ∀ v : Fin n,
      G.inFlow x v ≤ M * π v := fun hx v =>
    (hflow_le_bCap hx v).trans ((div_le_iff₀ (π.pos v)).mp (le_capRatioMax G π c v))
  -- Prove bound via `ε`-optimal circulations `x ξ` and `le_of_forall_pos_le_add`.
  apply le_of_forall_pos_le_add
  intro ε hε
  have hex_x : ∀ ξ : Fin k → Bool, ∃ x ∈ Circulations G c,
      circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) - ε <
        ∑ e : Fin m, x e * |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)| := fun ξ => by
    have hlt : circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) - ε <
        circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) := by linarith
    obtain ⟨r, ⟨x, hx, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (circCost_set_nonempty G c _) hlt
    exact ⟨x, hx, hgt⟩
  choose x hx_mem hx_gt using hex_x
  -- Split `|g_ξ(u) - g_ξ(v)| ≤ |⟨ξ, f u - f v⟩| + |‖f u‖² - ‖f v‖²|` into `T1 + T2 + T3`.
  let T1 : (Fin k → Bool) → ℝ := fun ξ =>
    ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∈ bottleneckSet G c),
      x ξ e * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)|
  let T2 : (Fin k → Bool) → ℝ := fun ξ =>
    ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
      x ξ e * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)|
  let T3 : (Fin k → Bool) → ℝ := fun ξ =>
    ∑ e : Fin m, x ξ e * |vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e))|
  have hsplit_T : ∀ ξ : Fin k → Bool,
      ∑ e : Fin m, x ξ e * |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)| ≤
        T1 ξ + T2 ξ + T3 ξ := by
    intro ξ
    have htri : ∀ e : Fin m,
        |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)| ≤
          |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| +
            |vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e))| := by
      intro e
      have hlin : roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j) =
          roundRadDot ξ (f (G.tail e)) - roundRadDot ξ (f (G.head e)) := by
        unfold roundRadDot
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have heq : gRad π f ξ (G.tail e) - gRad π f ξ (G.head e) =
          roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j) +
            (vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e))) := by
        rw [hlin]; unfold gRad; ring
      rw [heq]
      exact abs_add_le _ _
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun e _ =>
      mul_le_mul_of_nonneg_left (htri e) ((hx_mem ξ).nonneg e))
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : Fin m => G.head e ∈ bottleneckSet G c)
      (fun e => x ξ e * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)|)
    dsimp only [T1, T2, T3]
    linarith
  -- Bound 1: `E[T1] ≤ 2 * √(C * M * Xi)` via Lemma 8.2.
  have hT1_le : roundRadExpect k T1 ≤ 2 * Real.sqrt (C * M * Xi) := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hzero : ∀ ξ, T1 ξ = 0 := fun ξ => by
        dsimp only [T1]
        apply Finset.sum_eq_zero
        intro e _
        have hxe0 : x ξ e = 0 := by
          have h1 : x ξ e ≤ G.inFlow (x ξ) (G.head e) :=
            Finset.single_le_sum (fun e' _ => (hx_mem ξ).nonneg e') (by simp [Digraph.inArcs])
          have h2 := hflow_le_M (hx_mem ξ) (G.head e)
          rw [← hM0, zero_mul] at h2
          linarith [(hx_mem ξ).nonneg e]
        rw [hxe0, zero_mul]
      rw [show roundRadExpect k T1 = 0 by simp [roundRadExpect, hzero]]
      positivity
    · let A1 : (Fin k → Bool) → Fin n → Fin n → ℝ := fun ξ u v =>
        ∑ e : Fin m, if G.tail e = u ∧ G.head e = v ∧ v ∈ bottleneckSet G c ∧ u ≠ v then
          x ξ e else 0
      let K : (Fin k → Bool) → Fin n → Fin n → ℝ := fun ξ u v =>
        if u = v then
          1 - ∑ w ∈ Finset.univ.filter (fun w => w ≠ u),
            (A1 ξ u w + A1 ξ w u) / (2 * M * π u)
        else
          (A1 ξ u v + A1 ξ v u) / (2 * M * π u)
      have hA1_nn : ∀ ξ u v, 0 ≤ A1 ξ u v := fun ξ u v =>
        Finset.sum_nonneg (fun e _ => by
          split_ifs
          · exact (hx_mem ξ).nonneg e
          · exact le_rfl)
      have hK_rev : ∀ ξ : Fin k → Bool, IsRevKernel (shadowGraph G c) π (K ξ) := by
        intro ξ
        have hoff_sum : ∀ u : Fin n,
            ∑ w ∈ Finset.univ.filter (fun w => w ≠ u),
              (A1 ξ u w + A1 ξ w u) / (2 * M * π u) ≤ 1 := by
          intro u
          have hden : 0 < 2 * M * π u := mul_pos (mul_pos two_pos hM_pos) (π.pos u)
          rw [← Finset.sum_div, div_le_one hden]
          have hA_out : ∑ w ∈ Finset.univ.filter (fun w => w ≠ u), A1 ξ u w ≤
              G.outFlow (x ξ) u := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => hA1_nn ξ u w)).trans ?_
            rw [← sum_arcFlowMatrix_right]
            apply Finset.sum_le_sum; intro w _
            unfold A1 arcFlowMatrix
            apply Finset.sum_le_sum; intro e _
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.1, h1.2.1⟩ h2
            · exact (hx_mem ξ).nonneg e
            · exact le_rfl
          have hA_in : ∑ w ∈ Finset.univ.filter (fun w => w ≠ u), A1 ξ w u ≤
              G.inFlow (x ξ) u := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => hA1_nn ξ w u)).trans ?_
            rw [← sum_arcFlowMatrix_left]
            apply Finset.sum_le_sum; intro w _
            unfold A1 arcFlowMatrix
            apply Finset.sum_le_sum; intro e _
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.1, h1.2.1⟩ h2
            · exact (hx_mem ξ).nonneg e
            · exact le_rfl
          rw [Finset.sum_add_distrib]
          have hbal := (hx_mem ξ).balanced u
          have hleM := hflow_le_M (hx_mem ξ) u
          linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u v
          dsimp only [K]
          split_ifs with huv
          · linarith [hoff_sum u]
          · exact div_nonneg (add_nonneg (hA1_nn ξ u v) (hA1_nn ξ v u))
              (le_of_lt (mul_pos (mul_pos two_pos hM_pos) (π.pos u)))
        · intro u
          have hsplit : ∑ v : Fin n, K ξ u v =
              K ξ u u + ∑ v ∈ Finset.univ.filter (fun v => v ≠ u), K ξ u v := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v = u)]
            have h1 : Finset.univ.filter (fun v : Fin n => v = u) = {u} := by ext v; simp
            rw [h1, Finset.sum_singleton]
          rw [hsplit]
          have h2 : ∑ v ∈ Finset.univ.filter (fun v => v ≠ u), K ξ u v =
              ∑ w ∈ Finset.univ.filter (fun w => w ≠ u),
                (A1 ξ u w + A1 ξ w u) / (2 * M * π u) :=
            Finset.sum_congr rfl (fun w hw => by
              have hne : u ≠ w := Ne.symm (Finset.mem_filter.mp hw).2
              simp [K, hne])
          rw [h2]
          dsimp only [K]
          simp
        · intro u v
          dsimp only [K]
          by_cases huv : u = v
          · subst huv; rfl
          · have hvu : v ≠ u := Ne.symm huv
            simp only [huv, hvu, ↓reduceIte]
            have hpiu : π u ≠ 0 := ne_of_gt (π.pos u)
            have hpiv : π v ≠ 0 := ne_of_gt (π.pos v)
            have hMne : M ≠ 0 := ne_of_gt hM_pos
            field_simp [hpiu, hpiv, hMne]
            ring
        · intro u v hne hnadj
          dsimp only [K]
          rw [if_neg hne]
          have hA1_0 : A1 ξ u v = 0 := by
            apply Finset.sum_eq_zero; intro e _
            split_ifs with h
            · exfalso
              exact hnadj ⟨hne, Or.inl ⟨e, h.1, h.2.1, h.2.2.1⟩⟩
            · rfl
          have hA2_0 : A1 ξ v u = 0 := by
            apply Finset.sum_eq_zero; intro e _
            split_ifs with h
            · exfalso
              exact hnadj ⟨hne, Or.inr ⟨e, h.1, h.2.1, h.2.2.1⟩⟩
            · rfl
          rw [hA1_0, hA2_0, add_zero, zero_div]
      have hwalk := reversible_walk_ballEntropy_bound (shadowGraph G c) π f K hK_rev
      -- Relate `t` and `e` of `K` to `roundRadExpect k T1 / M` and `C / M`.
      have hA1_sum : ∀ (ξ : Fin k → Bool) (h : Fin n → Fin n → ℝ),
          (∀ u, h u u = 0) → (∀ u v, h u v = h v u) →
          ∑ u : Fin n, ∑ v : Fin n, π u * K ξ u v * h u v =
            (∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∈ bottleneckSet G c),
              x ξ e * h (G.tail e) (G.head e)) / M := by
        intro ξ h hdiag hsym
        have hpt : ∀ u v : Fin n, π u * K ξ u v * h u v =
            (A1 ξ u v + A1 ξ v u) / (2 * M) * h u v := by
          intro u v
          dsimp only [K]
          split_ifs with huv
          · subst huv; rw [hdiag u, mul_zero, mul_zero]
          · have hpiu : π u ≠ 0 := ne_of_gt (π.pos u)
            have hMne : M ≠ 0 := ne_of_gt hM_pos
            field_simp [hpiu, hMne]
        simp_rw [hpt]
        have hlin : ∑ u : Fin n, ∑ v : Fin n, (A1 ξ u v + A1 ξ v u) / (2 * M) * h u v =
            (∑ u : Fin n, ∑ v : Fin n, A1 ξ u v * h u v) / M := by
          have h1 : ∀ u v, (A1 ξ u v + A1 ξ v u) / (2 * M) * h u v =
              (A1 ξ u v * h u v + A1 ξ v u * h u v) / (2 * M) := fun _ _ => by ring
          simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib]
          have hsw : ∑ u : Fin n, ∑ v : Fin n, A1 ξ v u * h u v =
              ∑ u : Fin n, ∑ v : Fin n, A1 ξ u v * h u v := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun v _ =>
              Finset.sum_congr rfl (fun u _ => by rw [hsym u v]))
          rw [hsw]
          ring
        rw [hlin]
        congr 1
        dsimp only [A1]
        simp_rw [Finset.sum_mul]
        calc
          ∑ u : Fin n, ∑ v : Fin n, ∑ e : Fin m,
              (if G.tail e = u ∧ G.head e = v ∧ v ∈ bottleneckSet G c ∧ u ≠ v then
                x ξ e else 0) * h u v
              = ∑ e : Fin m, ∑ u : Fin n, ∑ v : Fin n,
                  (if G.tail e = u ∧ G.head e = v ∧ v ∈ bottleneckSet G c ∧ u ≠ v then
                    x ξ e else 0) * h u v := by
                calc
                  _ = ∑ u : Fin n, ∑ e : Fin m, ∑ v : Fin n, _ :=
                        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
                  _ = ∑ e : Fin m, ∑ u : Fin n, ∑ v : Fin n, _ := Finset.sum_comm
          _ = ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∈ bottleneckSet G c),
                x ξ e * h (G.tail e) (G.head e) := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro e _
                rw [Finset.sum_eq_single (G.tail e)]
                · rw [Finset.sum_eq_single (G.head e)]
                  · by_cases hbot : G.head e ∈ bottleneckSet G c
                    · by_cases hne : G.tail e ≠ G.head e
                      · simp [hbot, hne]
                      · push Not at hne
                        simp [hbot, hne, hdiag]
                    · simp [hbot]
                  · intro v _ hv; simp [Ne.symm hv]
                  · intro hab; exact absurd (Finset.mem_univ _) hab
                · intro u _ hu
                  apply Finset.sum_eq_zero; intro v _; simp [Ne.symm hu]
                · intro hab; exact absurd (Finset.mem_univ _) hab
      have ht_eq : roundRadExpect k (fun ξ => ∑ u : Fin n, ∑ v : Fin n,
          π u * K ξ u v * |roundRadDot ξ (fun j => f v j - f u j)|) = roundRadExpect k T1 / M := by
        rw [show roundRadExpect k T1 / M = roundRadExpect k (fun ξ => T1 ξ / M) by
          rw [show (fun ξ => T1 ξ / M) = (fun ξ => (1 / M) * T1 ξ) by funext ξ; ring,
            roundRadExpect_mul_const]; ring]
        congr 1; funext ξ
        have h := hA1_sum ξ (fun u v => |roundRadDot ξ (fun j => f v j - f u j)|)
          (fun u => by simp [roundRadDot])
          (fun u v => by
            have hneg : roundRadDot ξ (fun j => f u j - f v j) = -roundRadDot ξ (fun j => f v j - f u j) := by
              unfold roundRadDot; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl (fun j _ => by ring)
            rw [hneg, abs_neg])
        rw [h]
        congr 1
        apply Finset.sum_congr rfl
        intro e _
        have hneg : roundRadDot ξ (fun j => f (G.head e) j - f (G.tail e) j) =
            -roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j) := by
          unfold roundRadDot; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [hneg, abs_neg]
      have he_le : roundRadExpect k (fun ξ => ∑ u : Fin n, ∑ v : Fin n,
          π u * K ξ u v * sqDist f u v) ≤ C / M := by
        rw [show C / M = roundRadExpect k (fun _ => C / M) from (roundRadExpect_const k _).symm]
        apply radExpect_mono
        intro ξ
        rw [hA1_sum ξ (sqDist f) (sqDist_self f) (sqDist_symm f)]
        apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ => mul_nonneg ((hx_mem ξ).nonneg e) (sqDist_nonneg f _ _))).trans
          (le_embedCost G c f (hx_mem ξ))
      rw [ht_eq] at hwalk
      have hsq : (roundRadExpect k T1) ^ 2 ≤ 4 * (C * M * Xi) := by
        have h1 : (roundRadExpect k T1 / M) ^ 2 ≤ 4 * (C / M) * Xi :=
          hwalk.trans (by
            have hXi_nn : 0 ≤ Xi := by linarith
            nlinarith)
        rw [div_pow] at h1
        have h2 := (div_le_iff₀ (sq_pos_of_pos hM_pos)).mp h1
        have h3 : 4 * (C / M) * Xi * M ^ 2 = 4 * (C * M * Xi) := by
          field_simp [ne_of_gt hM_pos]
        linarith
      have hT1_nn : 0 ≤ roundRadExpect k T1 := roundRadExpect_nonneg (fun ξ => Finset.sum_nonneg (fun e _ =>
        mul_nonneg ((hx_mem ξ).nonneg e) (abs_nonneg _)))
      have hsq2 : (roundRadExpect k T1) ^ 2 ≤ (2 * Real.sqrt (C * M * Xi)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C * M * Xi)]
        linarith
      nlinarith [Real.sqrt_nonneg (C * M * Xi)]
  -- Bound 2: `E[T2] ≤ 2 * √(C * M)` via Lemma 8.1(2).
  have hT2_le : roundRadExpect k T2 ≤ 2 * Real.sqrt (C * M) := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
    · have hzero : ∀ ξ, T2 ξ = 0 := fun ξ => by
        dsimp only [T2]
        apply Finset.sum_eq_zero
        intro e _
        have hle := le_embedCost G c f (hx_mem ξ)
        have hsum0 : ∑ e' : Fin m, x ξ e' * sqDist f (G.tail e') (G.head e') = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg (fun e' _ =>
            mul_nonneg ((hx_mem ξ).nonneg e') (sqDist_nonneg f _ _)))
        have he0 : x ξ e * sqDist f (G.tail e) (G.head e) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ =>
            mul_nonneg ((hx_mem ξ).nonneg e') (sqDist_nonneg f _ _))).mp hsum0 e (Finset.mem_univ e)
        rcases mul_eq_zero.mp he0 with hx0 | hdist0
        · rw [hx0, zero_mul]
        · have hf_eq : ∀ j : Fin k, f (G.tail e) j - f (G.head e) j = 0 := fun j =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
              hdist0 j (Finset.mem_univ j))
          simp [roundRadDot, hf_eq]
      rw [show roundRadExpect k T2 = 0 by simp [roundRadExpect, hzero]]
      positivity
    · rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
      · have hzero : ∀ ξ, T2 ξ = 0 := fun ξ => by
          dsimp only [T2]
          apply Finset.sum_eq_zero
          intro e _
          have hxe0 : x ξ e = 0 := by
            have h1 : x ξ e ≤ G.inFlow (x ξ) (G.head e) :=
              Finset.single_le_sum (fun e' _ => (hx_mem ξ).nonneg e') (by simp [Digraph.inArcs])
            have h2 := hflow_le_M (hx_mem ξ) (G.head e)
            rw [← hM0, zero_mul] at h2
            linarith [(hx_mem ξ).nonneg e]
          rw [hxe0, zero_mul]
        rw [show roundRadExpect k T2 = 0 by simp [roundRadExpect, hzero]]
        positivity
      · let s : ℝ := Real.sqrt (M / C)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hM_pos hC_pos)
        have hEarc_finite : ∀ e : Fin m, G.head e ∉ bottleneckSet G c → (c.cE e).isSome := by
          intro e he
          simp only [bottleneckSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases c.arc_finite e with hce | hcv
          · exact hce
          · cases hcv' : c.cV (G.head e) with
            | none => simp [hcv'] at hcv
            | some r =>
              cases hce' : c.cE e with
              | some _ => rfl
              | none =>
                have hnone : Cap.sum (G.inArcs (G.head e)) c.cE = none :=
                  Cap.sum_eq_none (by simp [Digraph.inArcs]) hce'
                rw [hcv', hnone] at he
                exact absurd trivial he
        have hEarc_cap : ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
            (c.cE e).toReal ≤ M := by
          have hpart : ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
              (c.cE e).toReal =
              ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ bottleneckSet G c),
                ∑ e ∈ G.inArcs v, (c.cE e).toReal := by
            have hrhs : ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ bottleneckSet G c),
                ∑ e ∈ G.inArcs v, (c.cE e).toReal =
                ∑ v : Fin n, ∑ e : Fin m,
                  if v ∉ bottleneckSet G c ∧ G.head e = v then (c.cE e).toReal else 0 := by
              simp_rw [Digraph.inArcs, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro v _
              by_cases hv : v ∈ bottleneckSet G c <;> simp [hv]
            rw [hrhs, Finset.sum_comm, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.sum_eq_single (G.head e)]
            · simp
            · intro v _ hv; simp [Ne.symm hv]
            · intro hab; exact absurd (Finset.mem_univ _) hab
          rw [hpart]
          calc
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ bottleneckSet G c),
                ∑ e ∈ G.inArcs v, (c.cE e).toReal
                ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ bottleneckSet G c),
                    bCap G c v := by
                  apply Finset.sum_le_sum
                  intro v hv
                  have hv_not : v ∉ bottleneckSet G c := (Finset.mem_filter.mp hv).2
                  have hall : ∀ e ∈ G.inArcs v, (c.cE e).isSome := fun e he => by
                    have hh : G.head e = v := (Finset.mem_filter.mp he).2
                    exact hEarc_finite e (hh ▸ hv_not)
                  unfold bCap
                  rw [Cap.sum_eq_some hall]
                  simp only [bottleneckSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv_not
                  rw [Cap.sum_eq_some hall] at hv_not
                  cases hcv : c.cV v with
                  | none => simp [Cap.min]
                  | some r =>
                    rw [hcv] at hv_not
                    have hle : ∑ e ∈ G.inArcs v, (c.cE e).toReal ≤ r := not_lt.mp hv_not
                    simp [Cap.min, min_eq_right hle]
            _ ≤ ∑ v : Fin n, bCap G c v :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun v _ _ => bCap_nonneg G c v)
            _ ≤ ∑ v : Fin n, M * π v :=
                  Finset.sum_le_sum (fun v _ =>
                    (div_le_iff₀ (π.pos v)).mp (le_capRatioMax G π c v))
            _ = M := by rw [← Finset.mul_sum, π.sum_eq_one, mul_one]
        have hT2_pt : ∀ ξ : Fin k → Bool,
            T2 ξ ≤ s * C +
              (1 / s) * ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
                (c.cE e).toReal *
                  max (|roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| -
                    vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j))) 0 := by
          intro ξ
          have h1 : ∀ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
              x ξ e * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| ≤
                s * (x ξ e * sqDist f (G.tail e) (G.head e)) +
                  (1 / s) * (c.cE e).toReal *
                    max (|roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| -
                      vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j))) 0 := by
            intro e he
            have he_not : G.head e ∉ bottleneckSet G c := (Finset.mem_filter.mp he).2
            have hxe_le : x ξ e ≤ (c.cE e).toReal :=
              Cap.le_toReal_of_leReal (hEarc_finite e he_not) ((hx_mem ξ).capE e)
            have hdot_s : |roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| =
                s * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| := by
              have hlin : roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j)) =
                  s * roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j) := by
                unfold roundRadDot; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun j _ => by ring)
              rw [hlin, abs_mul, abs_of_pos hs_pos]
            have hnorm_s : vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j)) =
                s ^ 2 * sqDist f (G.tail e) (G.head e) := by
              unfold vecNormSq sqDist; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by ring)
            rw [hdot_s, hnorm_s]
            have hmax : s * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| -
                s ^ 2 * sqDist f (G.tail e) (G.head e) ≤
                max (s * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| -
                  s ^ 2 * sqDist f (G.tail e) (G.head e)) 0 := le_max_left _ _
            have hdiv_s : |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| ≤
                s * sqDist f (G.tail e) (G.head e) +
                  (1 / s) * max (s * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| -
                    s ^ 2 * sqDist f (G.tail e) (G.head e)) 0 := by
              have h2 := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 1 / s)
              have hsne : s ≠ 0 := ne_of_gt hs_pos
              have h3 : (1 / s) * (s * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| -
                  s ^ 2 * sqDist f (G.tail e) (G.head e)) =
                  |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| -
                    s * sqDist f (G.tail e) (G.head e) := by
                field_simp [hsne]
              linarith
            have hmul_x := mul_le_mul_of_nonneg_left hdiv_s ((hx_mem ξ).nonneg e)
            let mval : ℝ :=
              max (s * |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| -
                s ^ 2 * sqDist f (G.tail e) (G.head e)) 0
            have hmul_c : x ξ e * ((1 / s) * mval) ≤ (c.cE e).toReal * ((1 / s) * mval) :=
              mul_le_mul_of_nonneg_right hxe_le (mul_nonneg (by positivity) (le_max_right _ _))
            dsimp only [mval] at hmul_c
            linarith
          have hsum := Finset.sum_le_sum h1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
          have hC_sub : ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
              x ξ e * sqDist f (G.tail e) (G.head e) ≤ C :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun e _ _ => mul_nonneg ((hx_mem ξ).nonneg e) (sqDist_nonneg f _ _))).trans
              (le_embedCost G c f (hx_mem ξ))
          have h2 : ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
              1 / s * (c.cE e).toReal *
                max (|roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| -
                  vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j))) 0 =
              1 / s * ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
                (c.cE e).toReal *
                  max (|roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| -
                    vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j))) 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun e _ => by ring)
          nlinarith
        refine (radExpect_mono hT2_pt).trans ?_
        rw [roundRadExpect_add, roundRadExpect_const, roundRadExpect_mul_const, radExpect_sum]
        have hexcess : ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
            roundRadExpect k (fun ξ => (c.cE e).toReal *
              max (|roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| -
                vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j))) 0) ≤
            M := by
          calc
            ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c), _
                = ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
                    (c.cE e).toReal * roundRadExpect k (fun ξ =>
                      max (|roundRadDot ξ (fun j => s * (f (G.tail e) j - f (G.head e) j))| -
                        vecNormSq (fun j => s * (f (G.tail e) j - f (G.head e) j))) 0) :=
                  Finset.sum_congr rfl (fun e _ => roundRadExpect_mul_const k _ _)
            _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.head e ∉ bottleneckSet G c),
                  (c.cE e).toReal * 1 := by
                  apply Finset.sum_le_sum
                  intro e _
                  apply mul_le_mul_of_nonneg_left _
                    (Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e)))
                  have hle := rademacher_excess_le (fun j => s * (f (G.tail e) j - f (G.head e) j))
                  linarith [log_three_lt_two]
            _ ≤ M := by simpa using hEarc_cap
        have hsum_s : s * C + (1 / s) * M = 2 * Real.sqrt (C * M) := by
          dsimp only [s]
          rw [Real.sqrt_div (le_of_lt hM_pos), Real.sqrt_mul (le_of_lt hC_pos)]
          have hC_sq : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt (le_of_lt hC_pos)
          have hM_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
          have hCs : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC_pos)
          have hMs : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
          have h1 : Real.sqrt M / Real.sqrt C * C = Real.sqrt C * Real.sqrt M := by
            calc
              Real.sqrt M / Real.sqrt C * C
                  = Real.sqrt M / Real.sqrt C * (Real.sqrt C * Real.sqrt C) := by rw [hC_sq]
              _ = Real.sqrt C * Real.sqrt M * (Real.sqrt C / Real.sqrt C) := by ring
              _ = Real.sqrt C * Real.sqrt M := by rw [div_self hCs, mul_one]
          have h2 : 1 / (Real.sqrt M / Real.sqrt C) * M = Real.sqrt C * Real.sqrt M := by
            calc
              1 / (Real.sqrt M / Real.sqrt C) * M
                  = (Real.sqrt C / Real.sqrt M) * (Real.sqrt M * Real.sqrt M) := by
                    rw [one_div_div, hM_sq]
              _ = Real.sqrt C * Real.sqrt M * (Real.sqrt M / Real.sqrt M) := by ring
              _ = Real.sqrt C * Real.sqrt M := by rw [div_self hMs, mul_one]
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hexcess (by positivity : 0 ≤ 1 / s)]
  -- Bound 3: `T3 ξ ≤ 3 * √(C * M)` deterministically for every `ξ`.
  have hT3_le : ∀ ξ : Fin k → Bool, T3 ξ ≤ 3 * Real.sqrt (C * M) := by
    intro ξ
    have hpt : ∀ e : Fin m,
        (vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e))) ^ 2 ≤
          sqDist f (G.tail e) (G.head e) *
            (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e))) := by
      intro e
      have hdot : vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e)) =
          ∑ j : Fin k, (f (G.tail e) j - f (G.head e) j) * (f (G.tail e) j + f (G.head e) j) := by
        unfold vecNormSq
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hdot]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin k => f (G.tail e) j - f (G.head e) j)
        (fun j : Fin k => f (G.tail e) j + f (G.head e) j)
      have hplus : ∑ j : Fin k, (f (G.tail e) j + f (G.head e) j) ^ 2 ≤
          2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)) := by
        unfold vecNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun j _ => by
          nlinarith [sq_nonneg (f (G.tail e) j - f (G.head e) j)])
      exact hcs.trans (mul_le_mul_of_nonneg_left hplus (sqDist_nonneg f _ _))
    have hT3_sq : (T3 ξ) ^ 2 ≤ 5 * (C * M) := by
      have h1 : T3 ξ ≤ ∑ e : Fin m,
          Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)) *
            Real.sqrt (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) := by
        dsimp only [T3]
        apply Finset.sum_le_sum
        intro e _
        have hnn1 : 0 ≤ x ξ e * sqDist f (G.tail e) (G.head e) :=
          mul_nonneg ((hx_mem ξ).nonneg e) (sqDist_nonneg f _ _)
        have hnn2 : 0 ≤ x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e))) :=
          mul_nonneg ((hx_mem ξ).nonneg e)
            (add_nonneg (by linarith [vecNormSq_nonneg (f (G.tail e))])
              (by linarith [vecNormSq_nonneg (f (G.head e))]))
        rw [← Real.sqrt_mul hnn1]
        have hsq_le : (x ξ e * |vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e))|) ^ 2 ≤
            x ξ e * sqDist f (G.tail e) (G.head e) *
              (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) := by
          rw [mul_pow, sq_abs]
          have hm := mul_le_mul_of_nonneg_left (hpt e) (sq_nonneg (x ξ e))
          linarith
        have hlhs_nn : 0 ≤ x ξ e * |vecNormSq (f (G.tail e)) - vecNormSq (f (G.head e))| :=
          mul_nonneg ((hx_mem ξ).nonneg e) (abs_nonneg _)
        rw [← Real.sqrt_sq hlhs_nn]
        exact Real.sqrt_le_sqrt hsq_le
      have hT3_nn : 0 ≤ T3 ξ := Finset.sum_nonneg (fun e _ =>
        mul_nonneg ((hx_mem ξ).nonneg e) (abs_nonneg _))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun e : Fin m => Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)))
        (fun e : Fin m =>
          Real.sqrt (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))))
      have hsqA : ∑ e : Fin m,
          Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)) ^ 2 ≤ C := by
        have heq : ∑ e : Fin m, Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)) ^ 2 =
            ∑ e : Fin m, x ξ e * sqDist f (G.tail e) (G.head e) :=
          Finset.sum_congr rfl (fun e _ =>
            Real.sq_sqrt (mul_nonneg ((hx_mem ξ).nonneg e) (sqDist_nonneg f _ _)))
        rw [heq]
        exact le_embedCost G c f (hx_mem ξ)
      have hsqB : ∑ e : Fin m,
          Real.sqrt (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) ^ 2 ≤
          5 * M := by
        have heq : ∑ e : Fin m,
            Real.sqrt (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) ^ 2 =
            2 * (∑ v : Fin n, G.outFlow (x ξ) v * vecNormSq (f v)) +
              2 * (∑ v : Fin n, G.inFlow (x ξ) v * vecNormSq (f v)) := by
          have hstep : ∀ e : Fin m,
              Real.sqrt (x ξ e *
                (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) ^ 2 =
              2 * (x ξ e * vecNormSq (f (G.tail e))) + 2 * (x ξ e * vecNormSq (f (G.head e))) := by
            intro e
            rw [Real.sq_sqrt (mul_nonneg ((hx_mem ξ).nonneg e)
              (add_nonneg (by linarith [vecNormSq_nonneg (f (G.tail e))])
                (by linarith [vecNormSq_nonneg (f (G.head e))])))]
            ring
          simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [← G.sum_outFlow_mul (x ξ) (fun v => vecNormSq (f v)),
            ← G.sum_inFlow_mul (x ξ) (fun v => vecNormSq (f v))]
          have hcomm1 : ∑ v : Fin n, vecNormSq (f v) * G.outFlow (x ξ) v =
              ∑ v : Fin n, G.outFlow (x ξ) v * vecNormSq (f v) :=
            Finset.sum_congr rfl (fun v _ => mul_comm _ _)
          have hcomm2 : ∑ v : Fin n, vecNormSq (f v) * G.inFlow (x ξ) v =
              ∑ v : Fin n, G.inFlow (x ξ) v * vecNormSq (f v) :=
            Finset.sum_congr rfl (fun v _ => mul_comm _ _)
          rw [hcomm1, hcomm2]
        rw [heq]
        have hbal : ∀ v : Fin n, G.outFlow (x ξ) v = G.inFlow (x ξ) v :=
          fun v => ((hx_mem ξ).balanced v).symm
        simp_rw [hbal]
        have hle_norm : ∑ v : Fin n, G.inFlow (x ξ) v * vecNormSq (f v) ≤ M * normSq π f := by
          unfold normSq
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro v _
          have hleM := hflow_le_M (hx_mem ξ) v
          have hmul := mul_le_mul_of_nonneg_right hleM (vecNormSq_nonneg (f v))
          linarith
        nlinarith
      have hsq_sum_nn1 : 0 ≤ ∑ e : Fin m,
          Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hsq_sum_nn2 : 0 ≤ ∑ e : Fin m,
          Real.sqrt (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hT3_sq1 : (T3 ξ) ^ 2 ≤ (∑ e : Fin m,
          Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)) *
            Real.sqrt (x ξ e *
              (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e))))) ^ 2 :=
        pow_le_pow_left₀ hT3_nn h1 2
      have hprod_le : (∑ e : Fin m, Real.sqrt (x ξ e * sqDist f (G.tail e) (G.head e)) ^ 2) *
          (∑ e : Fin m,
            Real.sqrt (x ξ e * (2 * vecNormSq (f (G.tail e)) + 2 * vecNormSq (f (G.head e)))) ^ 2) ≤
          C * (5 * M) :=
        mul_le_mul hsqA hsqB hsq_sum_nn2 hC_nn
      linarith [hT3_sq1.trans (hcs.trans hprod_le)]
    have hT3_nn : 0 ≤ T3 ξ := Finset.sum_nonneg (fun e _ =>
      mul_nonneg ((hx_mem ξ).nonneg e) (abs_nonneg _))
    have hsq_bound : (T3 ξ) ^ 2 ≤ (3 * Real.sqrt (C * M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_nn hM_nn)]
      nlinarith [mul_nonneg hC_nn hM_nn]
    nlinarith [Real.sqrt_nonneg (C * M)]
  -- Combine `T1`, `T2`, `T3` using `1 < Xi`.
  have hsqrt_le : Real.sqrt (C * M) ≤ Real.sqrt (C * M * Xi) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hC_nn hM_nn])
  have hT3_exp : roundRadExpect k T3 ≤ 3 * Real.sqrt (C * M) := by
    rw [show 3 * Real.sqrt (C * M) = roundRadExpect k (fun _ => 3 * Real.sqrt (C * M)) from
      (roundRadExpect_const k _).symm]
    exact radExpect_mono hT3_le
  have hstep : roundRadExpect k (fun ξ =>
      circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) - ε) ≤
      roundRadExpect k (fun ξ => T1 ξ + T2 ξ + T3 ξ) :=
    radExpect_mono (fun ξ => (le_of_lt (hx_gt ξ)).trans (hsplit_T ξ))
  rw [radExpect_sub, roundRadExpect_const, roundRadExpect_add, roundRadExpect_add] at hstep
  linarith

/-- **Lemma 8.3(2)** (`projected_moments`):
for `f : Fin n → Fin k → ℝ` with `3/4 ≤ ‖f‖_π² ≤ 5/4` and `max_v ‖f(v)‖₂² ≤ κ` (`1 ≤ κ`),
the random sums `F(ξ) = ∑_v π(v) |g_ξ(v)|` and `Q(ξ) = ∑_v π(v) g_ξ(v)²` satisfy
`1/4 ≤ E[F]`, `E[F²] ≤ 16`, and `E[Q] ≤ 2κ`. -/
theorem projected_moments {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hnorm_lo : 3 / 4 ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ) :
    let F : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * |gRad π f ξ v|
    let Q : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (gRad π f ξ v) ^ 2
    (1 / 4 : ℝ) ≤ roundRadExpect k F ∧ roundRadExpect k (fun ξ => (F ξ) ^ 2) ≤ 16 ∧
      roundRadExpect k Q ≤ 2 * κ := by
  intro F Q
  refine ⟨?_, ?_, ?_⟩
  · -- `E[F] ≥ 1/4`.
    dsimp only [F]
    rw [radExpect_sum]
    have hv_ge : ∀ v : Fin n, (1 / 4 : ℝ) ≤ roundRadExpect k (fun ξ => |gRad π f ξ v|) := by
      intro v
      set b : ℝ := vecNormSq (f v) - normSq π f
      have hsym : roundRadExpect k (fun ξ => |gRad π f ξ v|) =
          roundRadExpect k (fun ξ => max |roundRadDot ξ (f v)| |b|) := by
        have h1 : roundRadExpect k (fun ξ => |gRad π f ξ v|) =
            (roundRadExpect k (fun ξ => |roundRadDot ξ (f v) + b|) +
              roundRadExpect k (fun ξ => |roundRadDot (fun j => !(ξ j)) (f v) + b|)) / 2 := by
          have heq := radExpect_neg_symm k (fun ξ => |roundRadDot ξ (f v) + b|)
          dsimp only [gRad, b]
          have hsub : ∀ ξ, roundRadDot ξ (f v) + vecNormSq (f v) - normSq π f =
              roundRadDot ξ (f v) + (vecNormSq (f v) - normSq π f) := fun _ => by ring
          simp_rw [hsub]
          linarith
        rw [h1, ← roundRadExpect_add]
        have hpt : ∀ ξ : Fin k → Bool,
            (|roundRadDot ξ (f v) + b| + |roundRadDot (fun j => !(ξ j)) (f v) + b|) / 2 =
              max |roundRadDot ξ (f v)| |b| := by
          intro ξ
          rw [radDot_not]
          set x := roundRadDot ξ (f v)
          have hge1 : |x| ≤ (|x + b| + |-x + b|) / 2 := by
            have h := abs_add_le (x + b) (-(-x + b))
            rw [abs_neg] at h
            have h2 : (x + b) + -(-x + b) = 2 * x := by ring
            rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
            linarith
          have hge2 : |b| ≤ (|x + b| + |-x + b|) / 2 := by
            have h := abs_add_le (x + b) (-x + b)
            have h2 : (x + b) + (-x + b) = 2 * b := by ring
            rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
            linarith
          have hle : (|x + b| + |-x + b|) / 2 ≤ max |x| |b| := by
            rcases le_total 0 (x + b) with h1 | h1 <;> rcases le_total 0 (-x + b) with h2 | h2
            · rw [abs_of_nonneg h1, abs_of_nonneg h2]
              linarith [le_abs_self b, le_max_right |x| |b|]
            · rw [abs_of_nonneg h1, abs_of_nonpos h2]
              linarith [le_abs_self x, le_max_left |x| |b|]
            · rw [abs_of_nonpos h1, abs_of_nonneg h2]
              linarith [neg_le_abs x, le_max_left |x| |b|]
            · rw [abs_of_nonpos h1, abs_of_nonpos h2]
              linarith [neg_le_abs b, le_max_right |x| |b|]
          exact le_antisymm hle (max_le hge1 hge2)
        rw [show (roundRadExpect k (fun ξ => |roundRadDot ξ (f v) + b| +
            |roundRadDot (fun j => !(ξ j)) (f v) + b|)) / 2 =
          roundRadExpect k (fun ξ => (|roundRadDot ξ (f v) + b| +
            |roundRadDot (fun j => !(ξ j)) (f v) + b|) / 2) by
          rw [show (fun ξ => (|roundRadDot ξ (f v) + b| +
              |roundRadDot (fun j => !(ξ j)) (f v) + b|) / 2) =
            (fun ξ => (1 / 2 : ℝ) * (|roundRadDot ξ (f v) + b| +
              |roundRadDot (fun j => !(ξ j)) (f v) + b|)) by funext ξ; ring,
            roundRadExpect_mul_const]; ring]
        simp_rw [hpt]
      rw [hsym]
      by_cases hbig : (1 / 2 : ℝ) ≤ vecNormSq (f v)
      · have h1 := rademacher_abs_expect_ge (f v)
        have h2 : roundRadExpect k (fun ξ => |roundRadDot ξ (f v)|) ≤
            roundRadExpect k (fun ξ => max |roundRadDot ξ (f v)| |b|) :=
          radExpect_mono (fun ξ => le_max_left _ _)
        have h3 : (1 / 4 : ℝ) ≤ Real.sqrt (vecNormSq (f v)) / Real.sqrt 3 := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
          have hsq : (1 / 4 * Real.sqrt 3) ^ 2 ≤ (Real.sqrt (vecNormSq (f v))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
              Real.sq_sqrt (vecNormSq_nonneg _)]
            linarith
          nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg (vecNormSq (f v))]
        linarith
      · push Not at hbig
        have h1 : (1 / 4 : ℝ) ≤ |b| := by
          dsimp only [b]
          rw [abs_of_neg (by linarith)]
          linarith
        have h2 : roundRadExpect k (fun _ => |b|) ≤
            roundRadExpect k (fun ξ => max |roundRadDot ξ (f v)| |b|) :=
          radExpect_mono (fun ξ => le_max_right _ _)
        rw [roundRadExpect_const] at h2
        linarith
    calc
      (1 / 4 : ℝ) = ∑ v : Fin n, π v * (1 / 4) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ v : Fin n, roundRadExpect k (fun ξ => π v * |gRad π f ξ v|) := by
            apply Finset.sum_le_sum
            intro v _
            rw [roundRadExpect_mul_const]
            exact mul_le_mul_of_nonneg_left (hv_ge v) (le_of_lt (π.pos v))
  · -- `E[F²] ≤ 16`.
    have hF_le : ∀ ξ : Fin k → Bool,
        F ξ ≤ (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) + 2 * normSq π f := by
      intro ξ
      dsimp only [F]
      have h1 : ∀ v : Fin n, |gRad π f ξ v| ≤ |roundRadDot ξ (f v)| + vecNormSq (f v) + normSq π f := by
        intro v
        unfold gRad
        have h1 := abs_add_le (roundRadDot ξ (f v) + vecNormSq (f v)) (-normSq π f)
        have h2 := abs_add_le (roundRadDot ξ (f v)) (vecNormSq (f v))
        rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ normSq π f)] at h1
        rw [abs_of_nonneg (vecNormSq_nonneg (f v))] at h2
        rw [sub_eq_add_neg]
        linarith
      have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (h1 v) (le_of_lt (π.pos v)))
      have hrhs : ∑ v : Fin n, π v * (|roundRadDot ξ (f v)| + vecNormSq (f v) + normSq π f) =
          (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) + 2 * normSq π f := by
        have hsp : ∀ v : Fin n, π v * (|roundRadDot ξ (f v)| + vecNormSq (f v) + normSq π f) =
            π v * |roundRadDot ξ (f v)| + π v * vecNormSq (f v) + π v * normSq π f := fun _ => by ring
        simp_rw [hsp, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
        change (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) + normSq π f + normSq π f = _
        ring
      linarith
    have hA_sq : roundRadExpect k (fun ξ => (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) ^ 2) ≤ normSq π f := by
      have hcs : ∀ ξ : Fin k → Bool,
          (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) ^ 2 ≤ ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 2 := by
        intro ξ
        have h1 : ∑ v : Fin n, π v * |roundRadDot ξ (f v)| =
            ∑ v : Fin n, Real.sqrt (π v) * (Real.sqrt (π v) * |roundRadDot ξ (f v)|) :=
          Finset.sum_congr rfl (fun v _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))])
        rw [h1]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun v : Fin n => Real.sqrt (π v))
          (fun v : Fin n => Real.sqrt (π v) * |roundRadDot ξ (f v)|)
        have hL : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = 1 := by
          rw [Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (le_of_lt (π.pos v)))]
          exact π.sum_eq_one
        have hR : ∑ v : Fin n, (Real.sqrt (π v) * |roundRadDot ξ (f v)|) ^ 2 =
            ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 2 :=
          Finset.sum_congr rfl (fun v _ => by
            rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs])
        rw [hL, one_mul, hR] at h2
        exact h2
      refine (radExpect_mono hcs).trans_eq ?_
      rw [radExpect_sum]
      unfold normSq
      apply Finset.sum_congr rfl
      intro v _
      rw [roundRadExpect_mul_const, rademacher_sq_expect]
    have hF_nn : ∀ ξ, 0 ≤ F ξ := fun ξ =>
      Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _))
    -- Elementary AM-GM without sqrt: `2 A c ≤ (4/3) A² + (3/4) c²` gives
    -- `(7/3) * (5/4) + (7/4) * (25/4) = 665/48 < 14 < 16`.
    have hsq_pt : ∀ ξ : Fin k → Bool,
        (F ξ) ^ 2 ≤ (7 / 3 : ℝ) * (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) ^ 2 +
          (7 / 4 : ℝ) * (2 * normSq π f) ^ 2 := by
      intro ξ
      have h1 : (F ξ) ^ 2 ≤ ((∑ v : Fin n, π v * |roundRadDot ξ (f v)|) + 2 * normSq π f) ^ 2 :=
        pow_le_pow_left₀ (hF_nn ξ) (hF_le ξ) 2
      have h2 : 0 ≤ (2 * (∑ v : Fin n, π v * |roundRadDot ξ (f v)|) -
          (3 / 2 : ℝ) * (2 * normSq π f)) ^ 2 :=
        sq_nonneg _
      nlinarith
    refine (radExpect_mono hsq_pt).trans ?_
    rw [roundRadExpect_add, roundRadExpect_mul_const, roundRadExpect_const]
    nlinarith
  · -- `E[Q] ≤ 2κ`.
    dsimp only [Q]
    rw [radExpect_sum]
    have hv_sq : ∀ v : Fin n, roundRadExpect k (fun ξ => (gRad π f ξ v) ^ 2) =
        vecNormSq (f v) + (vecNormSq (f v) - normSq π f) ^ 2 := by
      intro v
      have hexp : ∀ ξ : Fin k → Bool,
          (gRad π f ξ v) ^ 2 = (roundRadDot ξ (f v)) ^ 2 +
            2 * (vecNormSq (f v) - normSq π f) * roundRadDot ξ (f v) +
            (vecNormSq (f v) - normSq π f) ^ 2 := fun ξ => by unfold gRad; ring
      simp_rw [hexp]
      rw [roundRadExpect_add, roundRadExpect_add, roundRadExpect_mul_const, roundRadExpect_const,
        rademacher_sq_expect, rademacher_mean_zero]
      ring
    have hsum_eq : ∑ v : Fin n, roundRadExpect k (fun ξ => π v * (gRad π f ξ v) ^ 2) =
        normSq π f + (∑ v : Fin n, π v * (vecNormSq (f v)) ^ 2) - (normSq π f) ^ 2 := by
      simp_rw [roundRadExpect_mul_const, hv_sq]
      have h1 : ∀ v : Fin n, π v * (vecNormSq (f v) + (vecNormSq (f v) - normSq π f) ^ 2) =
          π v * vecNormSq (f v) + π v * (vecNormSq (f v)) ^ 2 -
            2 * normSq π f * (π v * vecNormSq (f v)) + (normSq π f) ^ 2 * π v := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [π.sum_eq_one, mul_one]
      change normSq π f + (∑ v : Fin n, π v * (vecNormSq (f v)) ^ 2) -
        2 * normSq π f * normSq π f + (normSq π f) ^ 2 = _
      ring
    rw [hsum_eq]
    have h4 : ∑ v : Fin n, π v * (vecNormSq (f v)) ^ 2 ≤ κ * normSq π f := by
      unfold normSq
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have h1 : (vecNormSq (f v)) ^ 2 ≤ κ * vecNormSq (f v) := by
        nlinarith [hlen v, vecNormSq_nonneg (f v)]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (π.pos v))
      linarith
    nlinarith

/-- Paley-Zygmund event probability helper for `round_trial_success_prob`. -/
private theorem paley_zygmund_event_prob {k : ℕ}
    (F Z : (Fin k → Bool) → ℝ)
    (hZF : ∀ ξ, Z ξ ≤ F ξ)
    (hEZ : (1 / 8 : ℝ) ≤ roundRadExpect k Z)
    (hEF2 : roundRadExpect k (fun ξ => (F ξ) ^ 2) ≤ 16) :
    (1 / 4096 : ℝ) ≤
      ((Finset.univ.filter (fun ξ : Fin k → Bool => (1 / 16 : ℝ) < Z ξ)).card : ℝ) /
        (2 : ℝ) ^ k := by
  let E_ev := Finset.univ.filter (fun ξ : Fin k → Bool => (1 / 16 : ℝ) < Z ξ)
  have hZ_le_ind : ∀ ξ : Fin k → Bool,
      Z ξ ≤ (1 / 16 : ℝ) + if ξ ∈ E_ev then F ξ else 0 := by
    intro ξ
    split_ifs with hmem
    · linarith [hZF ξ]
    · simp only [E_ev, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
      linarith
  have h116 : (1 / 16 : ℝ) ≤ roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0) := by
    have h1 := hEZ.trans (radExpect_mono hZ_le_ind)
    rw [roundRadExpect_add, roundRadExpect_const] at h1
    linarith
  have hcs_ev : (roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0)) ^ 2 ≤
      roundRadExpect k (fun ξ => (F ξ) ^ 2) * ((E_ev.card : ℝ) / (2 : ℝ) ^ k) := by
    unfold roundRadExpect
    rw [div_pow, div_mul_div_comm, ← pow_two]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : ∑ ξ : Fin k → Bool, (if ξ ∈ E_ev then F ξ else 0) =
        ∑ ξ : Fin k → Bool, F ξ * (if ξ ∈ E_ev then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun ξ _ => by split_ifs <;> ring)
    rw [h1]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F
      (fun ξ : Fin k → Bool => if ξ ∈ E_ev then (1 : ℝ) else 0)
    have hcard : ∑ ξ : Fin k → Bool, (if ξ ∈ E_ev then (1 : ℝ) else 0) ^ 2 = (E_ev.card : ℝ) := by
      have hsq : ∀ ξ : Fin k → Bool, (if ξ ∈ E_ev then (1 : ℝ) else 0) ^ 2 =
          if ξ ∈ E_ev then 1 else 0 := fun ξ => by split_ifs <;> ring
      simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rwa [hcard] at h2
  have hsq : (1 / 16 : ℝ) ^ 2 ≤ (roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h116 2
  have hnn : 0 ≤ (E_ev.card : ℝ) / (2 : ℝ) ^ k :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hEF2 hnn
  linarith

open Classical in
/-- **Theorem 8.4 (`round_trial_success_prob`)**:
given a centred embedding `f : Fin n → Fin k → ℝ` with `3/4 ≤ ‖f‖_π² ≤ 5/4` and
`max_v ‖f(v)‖₂² ≤ κ` (`1 ≤ κ`), `δ ≥ 0`, and for each `ξ : Fin k → Bool` any dual
certificate `(yV ξ, yE ξ, φ ξ)` for `|g_ξ(u) - g_ξ(v)|` of cost `≤ 2 M_ξ + δ`, the set
of signs `ξ` yielding a prefix cut `S` of `φ ξ ± g_ξ` with
`min(π(S), π(Sᶜ)) ≥ 1 / (65536 κ)` and
`expansion G π c S ≤ 896 √(embedCost G c f · M_{c/π} · Ξ_π(Γ_c)) + 64 δ`
has fraction at least `1 / 4096` over `Fin k → Bool`. -/
theorem round_trial_success_prob {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {f : Fin n → Fin k → ℝ} {κ δ : ℝ}
    (hκ : 1 ≤ κ) (hδ : 0 ≤ δ) (hcent : IsCentred π f)
    (hnorm_lo : 3 / 4 ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    (yV : (Fin k → Bool) → Fin n → ℝ) (yE : (Fin k → Bool) → Fin m → ℝ)
    (φ : (Fin k → Bool) → Fin n → ℝ)
    (hcert : ∀ ξ : Fin k → Bool,
      IsDualCert G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|)
        (yV ξ) (yE ξ) (φ ξ))
    (hcert_cost : ∀ ξ : Fin k → Bool,
      dualObj G c (yV ξ) (yE ξ) ≤
        2 * circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ) :
    let B_exp := 896 * Real.sqrt (embedCost G c f * capRatioMax G π c *
      ballEntropyProfile π (shadowGraph G c)) + 64 * δ
    let Good := Finset.univ.filter (fun ξ : Fin k → Bool =>
      ∃ (sgn : Bool) (t : ℝ),
        let S := Finset.univ.filter
          (fun v => (if sgn then φ ξ v + gRad π f ξ v else φ ξ v - gRad π f ξ v) ≤ t)
        1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
        expansion G π c S ≤ B_exp)
    (1 / 4096 : ℝ) ≤ (Good.card : ℝ) / (2 : ℝ) ^ k := by
  intro B_exp Good
  let F : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * |gRad π f ξ v|
  let Q : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (gRad π f ξ v) ^ 2
  let D : (Fin k → Bool) → ℝ := fun ξ => dualObj G c (yV ξ) (yE ξ)
  let μC : ℝ := 14 * Real.sqrt (embedCost G c f * capRatioMax G π c *
    ballEntropyProfile π (shadowGraph G c)) + δ
  have hμC_nn : 0 ≤ μC := by positivity
  have hD_nn : ∀ ξ, 0 ≤ D ξ := fun ξ => dualObj_nonneg G c (hcert ξ)
  have hED_le : roundRadExpect k D ≤ μC := by
    refine (radExpect_mono hcert_cost).trans ?_
    rw [roundRadExpect_add, roundRadExpect_mul_const, roundRadExpect_const]
    linarith [projected_cost_expect_le G π c hnorm_hi]
  obtain ⟨hEF, hEF2, hEQ⟩ := projected_moments π hκ hnorm_lo hnorm_hi hlen
  let Z : (Fin k → Bool) → ℝ := fun ξ =>
    F ξ - Q ξ / (64 * κ) - (if μC = 0 then 0 else D ξ / (16 * μC))
  have hEZ : (1 / 8 : ℝ) ≤ roundRadExpect k Z := by
    dsimp only [Z]
    rw [radExpect_sub, radExpect_sub]
    have hQ_term : roundRadExpect k (fun ξ => Q ξ / (64 * κ)) ≤ 1 / 32 := by
      rw [show (fun ξ => Q ξ / (64 * κ)) = (fun ξ => (1 / (64 * κ)) * Q ξ) by funext ξ; ring,
        roundRadExpect_mul_const]
      have h1 : (1 / (64 * κ)) * roundRadExpect k Q ≤ (1 / (64 * κ)) * (2 * κ) :=
        mul_le_mul_of_nonneg_left hEQ (by positivity)
      have h2 : (1 / (64 * κ)) * (2 * κ) = 1 / 32 := by
        have hne : κ ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    have hD_term : roundRadExpect k (fun ξ => if μC = 0 then 0 else D ξ / (16 * μC)) ≤ 1 / 16 := by
      by_cases h0 : μC = 0
      · simp [h0, roundRadExpect]
      · have hpos : 0 < μC := lt_of_le_of_ne hμC_nn (Ne.symm h0)
        simp only [h0, ↓reduceIte]
        rw [show (fun ξ => D ξ / (16 * μC)) = (fun ξ => (1 / (16 * μC)) * D ξ) by funext ξ; ring,
          roundRadExpect_mul_const]
        have h1 : (1 / (16 * μC)) * roundRadExpect k D ≤ (1 / (16 * μC)) * μC :=
          mul_le_mul_of_nonneg_left hED_le (by positivity)
        have h2 : (1 / (16 * μC)) * μC = 1 / 16 := by
          field_simp [ne_of_gt hpos]
        linarith
    linarith
  -- Event `E_ev = {ξ | 1 / 16 < Z ξ}` is a subset of `Good`.
  let E_ev := Finset.univ.filter (fun ξ : Fin k → Bool => (1 / 16 : ℝ) < Z ξ)
  have hE_sub_Good : E_ev ⊆ Good := by
    intro ξ hξ
    have hZ_gt : (1 / 16 : ℝ) < Z ξ := (Finset.mem_filter.mp hξ).2
    have hQ_nn : 0 ≤ Q ξ := Finset.sum_nonneg (fun v _ =>
      mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
    have hD_term_nn : 0 ≤ (if μC = 0 then 0 else D ξ / (16 * μC)) := by
      split_ifs with h0
      · exact le_rfl
      · exact div_nonneg (hD_nn ξ) (by positivity)
    have hF_gt : (1 / 16 : ℝ) < F ξ := by
      have h1 : 0 ≤ Q ξ / (64 * κ) := div_nonneg hQ_nn (by positivity)
      dsimp only [Z] at hZ_gt
      linarith
    have hQ_lt : Q ξ < 64 * κ * F ξ := by
      have h1 : Q ξ / (64 * κ) < F ξ := by dsimp only [Z] at hZ_gt; linarith
      exact (div_lt_iff₀ (by positivity : 0 < 64 * κ)).mp h1 |> fun h => by linarith
    have hD_le : D ξ ≤ 16 * μC * F ξ := by
      by_cases h0 : μC = 0
      · have hED0 : roundRadExpect k D = 0 := le_antisymm (h0 ▸ hED_le) (roundRadExpect_nonneg hD_nn)
        have hsum0 : ∑ ξ' : Fin k → Bool, D ξ' = 0 := by
          have h := congrArg (· * (2 : ℝ) ^ k) hED0
          dsimp only [roundRadExpect] at h
          rw [div_mul_cancel₀ _ (by positivity), zero_mul] at h
          exact h
        have hD0 : D ξ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun ξ' _ => hD_nn ξ')).mp hsum0 ξ (Finset.mem_univ ξ)
        rw [hD0, h0]
        norm_num
      · have hpos : 0 < μC := lt_of_le_of_ne hμC_nn (Ne.symm h0)
        have h1 : D ξ / (16 * μC) < F ξ := by
          dsimp only [Z] at hZ_gt
          rw [if_neg h0] at hZ_gt
          have h2 : 0 ≤ Q ξ / (64 * κ) := div_nonneg hQ_nn (by positivity)
          linarith
        have h2 := (div_lt_iff₀ (by positivity : 0 < 16 * μC)).mp h1
        linarith
    obtain ⟨sgn, t, hbal, _, hexp⟩ :=
      threshold_cut_exists G π c (gRad_centred π hcent ξ)
        (by linarith : 0 < ∑ v : Fin n, π v * |gRad π f ξ v|) (hcert ξ)
    dsimp only [Good]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, sgn, t, ?_, ?_⟩
    · have hQ_pos : 0 < Q ξ := by
        have hF_pos : 0 < F ξ := by linarith
        have hcs : (F ξ) ^ 2 ≤ Q ξ := by
          have h1 : F ξ = ∑ v : Fin n, Real.sqrt (π v) * (Real.sqrt (π v) * |gRad π f ξ v|) :=
            Finset.sum_congr rfl (fun v _ => by
              rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))])
          rw [h1]
          have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun v : Fin n => Real.sqrt (π v))
            (fun v : Fin n => Real.sqrt (π v) * |gRad π f ξ v|)
          have hL : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = 1 := by
            rw [Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (le_of_lt (π.pos v)))]
            exact π.sum_eq_one
          have hR : ∑ v : Fin n, (Real.sqrt (π v) * |gRad π f ξ v|) ^ 2 = Q ξ :=
            Finset.sum_congr rfl (fun v _ => by
              rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs])
          rw [hL, one_mul, hR] at h2
          exact h2
        nlinarith
      have h1 : 1 / (65536 * κ) ≤ (F ξ) ^ 2 / (64 * Q ξ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep1 : 64 * Q ξ < 64 * (64 * κ * F ξ) := by linarith
        have hstep2 : 64 * (64 * κ * F ξ) ≤ (F ξ) ^ 2 * (65536 * κ) := by nlinarith
        linarith
      exact h1.trans hbal
    · have h1 : 4 * D ξ / F ξ ≤ 64 * μC := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h2 : 64 * μC = B_exp := by dsimp only [μC, B_exp]; ring
      linarith [hexp]
  have hZ_le_F : ∀ ξ : Fin k → Bool, Z ξ ≤ F ξ := fun ξ => by
    dsimp only [Z]
    have h1 : 0 ≤ Q ξ / (64 * κ) :=
      div_nonneg (Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)))
        (by positivity)
    have h2 : 0 ≤ (if μC = 0 then 0 else D ξ / (16 * μC)) := by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hD_nn ξ) (by positivity)
    linarith
  have hE_prob : (1 / 4096 : ℝ) ≤ (E_ev.card : ℝ) / (2 : ℝ) ^ k :=
    paley_zygmund_event_prob F Z hZ_le_F hEZ hEF2
  have hcard_le : (E_ev.card : ℝ) ≤ (Good.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hE_sub_Good
  exact hE_prob.trans (div_le_div_of_nonneg_right hcard_le (by positivity))

open Classical in
/-- Existential form of Theorem 8.4: there exists a sign vector `ξ` and prefix cut `S`
of `φ ξ ± g_ξ` meeting the balance and expansion guarantees. -/
theorem round_trial_exists_good {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {f : Fin n → Fin k → ℝ} {κ δ : ℝ}
    (hκ : 1 ≤ κ) (hδ : 0 ≤ δ) (hcent : IsCentred π f)
    (hnorm_lo : 3 / 4 ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    (yV : (Fin k → Bool) → Fin n → ℝ) (yE : (Fin k → Bool) → Fin m → ℝ)
    (φ : (Fin k → Bool) → Fin n → ℝ)
    (hcert : ∀ ξ : Fin k → Bool,
      IsDualCert G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|)
        (yV ξ) (yE ξ) (φ ξ))
    (hcert_cost : ∀ ξ : Fin k → Bool,
      dualObj G c (yV ξ) (yE ξ) ≤
        2 * circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ) :
    ∃ (ξ : Fin k → Bool) (sgn : Bool) (t : ℝ),
      let S := Finset.univ.filter
        (fun v => (if sgn then φ ξ v + gRad π f ξ v else φ ξ v - gRad π f ξ v) ≤ t)
      1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤
        896 * Real.sqrt (embedCost G c f * capRatioMax G π c *
          ballEntropyProfile π (shadowGraph G c)) + 64 * δ := by
  have hprob := round_trial_success_prob G π c hκ hδ hcent hnorm_lo hnorm_hi hlen
    yV yE φ hcert hcert_cost
  dsimp only at hprob
  by_contra hno
  have hemp : Finset.univ.filter (fun ξ : Fin k → Bool =>
      ∃ (sgn : Bool) (t : ℝ),
        let S := Finset.univ.filter
          (fun v => (if sgn then φ ξ v + gRad π f ξ v else φ ξ v - gRad π f ξ v) ≤ t)
        1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
        expansion G π c S ≤
          896 * Real.sqrt (embedCost G c f * capRatioMax G π c *
            ballEntropyProfile π (shadowGraph G c)) + 64 * δ) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ξ hξ
    exact hno ⟨ξ, (Finset.mem_filter.mp hξ).2⟩
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hprob
  linarith

/-! ## Corollary 5: Directed Cheeger Inequalities -/

/-- **Corollary 5 (general mixed-capacity directed Cheeger inequality)**:
for `2 ≤ n`,
`minExpansion G π c ≤ 896 * √(γ_∞(G, π, c) · M_{c/π} · Ξ_π(Γ_c))`. -/
theorem directed_cheeger_general {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (hn : 2 ≤ n) :
    minExpansion G π c ≤
      896 * Real.sqrt (gammaInfty G π c * capRatioMax G π c *
        ballEntropyProfile π (shadowGraph G c)) := by
  set M := capRatioMax G π c
  set Xi := ballEntropyProfile π (shadowGraph G c)
  have hM_nn : 0 ≤ M := capRatioMax_nonneg G π c
  have hXi_pos : 0 < Xi := lt_trans zero_lt_one (one_lt_ballEntropyProfile π (shadowGraph G c))
  -- Nonemptiness of unit centred embeddings (since `n ≥ 2`).
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := fun h => by
    have := congrArg Fin.val h; simp [v0, v1] at this
  have hp0 : 0 < π.measure ({v0} : Finset (Fin n)) :=
    π.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
  have hq0 : 0 < π.measure (({v0} : Finset (Fin n))ᶜ) :=
    π.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
  have hf0_unit : IsUnitEmbedding π (cutIndicator π {v0}) := by
    refine ⟨isCentred_embed1D π _ (cutIndicator1D_centred π {v0} hp0 hq0), ?_⟩
    rw [cutIndicator, normSq_embed1D]
    exact cutIndicator1D_normSq π {v0} hp0 hq0
  have hne_unit : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsUnitEmbedding π f ∧ r = embedCost G c f }.Nonempty :=
    ⟨embedCost G c (cutIndicator π {v0}), cutIndicator π {v0}, hf0_unit, rfl⟩
  have hbdd_min : BddBelow { r : ℝ | ∃ S : Finset (Fin n),
      S.Nonempty ∧ Sᶜ.Nonempty ∧ r = expansion G π c S } := by
    refine ⟨0, ?_⟩
    rintro r ⟨S, _, _, rfl⟩
    exact expansion_nonneg G π c S
  -- Show `minExpansion G π c ≤ 896 √(embedCost G c f * M * Xi)` for every unit centred `f`.
  have hfor_f : ∀ f : Fin n → Fin n → ℝ, IsUnitEmbedding π f →
      minExpansion G π c ≤ 896 * Real.sqrt (embedCost G c f * M * Xi) := by
    intro f hf
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := ε / 64
    have hδ_pos : 0 < δ := by positivity
    -- Pick a finite `κ ≥ 1` bounding `max_v ‖f(v)‖₂²`.
    let κ : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr π.nonempty)
      (fun v => vecNormSq (f v)))
    have hκ_ge1 : 1 ≤ κ := le_max_left _ _
    have hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ := fun v =>
      (Finset.le_sup' (fun u => vecNormSq (f u)) (Finset.mem_univ v)).trans (le_max_right _ _)
    -- By strong LP duality (`exists_dualCert_near_opt`), pick a `δ`-near-optimal cert per `ξ`.
    have hex_cert : ∀ ξ : Fin n → Bool, ∃ yV yE φ,
        IsDualCert G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) yV yE φ ∧
        dualObj G c yV yE ≤
          2 * circCost G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ := by
      intro ξ
      obtain ⟨yV, yE, φ, hcert, hobj⟩ :=
        exists_dualCert_near_opt G c (fun e => abs_nonneg _) hδ_pos
      have hcc_nn := circCost_nonneg G c (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|)
      exact ⟨yV, yE, φ, hcert, by linarith⟩
    choose yV yE φ hcert hcert_cost using hex_cert
    obtain ⟨ξ, sgn, t, hbal, hexp⟩ := round_trial_exists_good G π c hκ_ge1 (le_of_lt hδ_pos) hf.1
      (by linarith [hf.2]) (by linarith [hf.2]) hlen yV yE φ hcert hcert_cost
    let S := Finset.univ.filter
      (fun v => (if sgn then φ ξ v + gRad π f ξ v else φ ξ v - gRad π f ξ v) ≤ t)
    change 1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) at hbal
    change expansion G π c S ≤ 896 * Real.sqrt (embedCost G c f * M * Xi) + 64 * δ at hexp
    have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
      lt_of_lt_of_le (by positivity) hbal
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure S = 0 := by simp [ProbMeasure.measure, hemp]
      linarith [min_le_left (π.measure S) (π.measure Sᶜ)]
    have hSc_ne : Sᶜ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure Sᶜ = 0 := by simp [ProbMeasure.measure, hemp]
      linarith [min_le_right (π.measure S) (π.measure Sᶜ)]
    have hmin_le : minExpansion G π c ≤ expansion G π c S :=
      csInf_le hbdd_min ⟨S, hS_ne, hSc_ne, rfl⟩
    have h64 : 64 * δ = ε := by dsimp only [δ]; ring
    linarith
  -- Take `inf` over `f` via `le_of_forall_pos_le_add` on squared inequality.
  have hgam_nn : 0 ≤ gammaInfty G π c := by
    unfold gammaInfty
    refine le_csInf hne_unit ?_
    rintro r ⟨f, _, rfl⟩
    exact embedCost_nonneg G c f
  have hmin_nn : 0 ≤ minExpansion G π c := by
    unfold minExpansion
    refine le_csInf ?_ ?_
    · exact ⟨expansion G π c {v0}, {v0}, Finset.singleton_nonempty v0,
        ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩, rfl⟩
    · rintro r ⟨S, _, _, rfl⟩
      exact expansion_nonneg G π c S
  have hsq_le : (minExpansion G π c) ^ 2 ≤ 896 ^ 2 * (gammaInfty G π c * M * Xi) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := ε / (896 ^ 2 * (M * Xi + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨r, ⟨f, hf, rfl⟩, hr_lt⟩ :=
      exists_lt_of_csInf_lt hne_unit (by linarith : gammaInfty G π c < gammaInfty G π c + δ)
    have h1 := pow_le_pow_left₀ hmin_nn (hfor_f f hf) 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (embedCost_nonneg G c f) hM_nn)
      (le_of_lt hXi_pos))] at h1
    have h2 : 896 ^ 2 * (embedCost G c f * M * Xi) ≤
        896 ^ 2 * ((gammaInfty G π c + δ) * M * Xi) := by
      have hMX_nn : 0 ≤ M * Xi := mul_nonneg hM_nn (le_of_lt hXi_pos)
      nlinarith
    have h3 : 896 ^ 2 * (δ * M * Xi) ≤ ε := by
      have hle1 : M * Xi ≤ M * Xi + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ 896 ^ 2 * δ by positivity)
      have heq : 896 ^ 2 * δ * (M * Xi + 1) = ε := by
        dsimp only [δ]
        have hne : 896 ^ 2 * (M * Xi + 1) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    linarith
  have hsq2 : (minExpansion G π c) ^ 2 ≤
      (896 * Real.sqrt (gammaInfty G π c * M * Xi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hgam_nn hM_nn) (le_of_lt hXi_pos))]
    exact hsq_le
  nlinarith [Real.sqrt_nonneg (gammaInfty G π c * M * Xi)]

/-- **Corollary 5(1) (Directed Vertex Expansion Cheeger Inequality)**:
for `2 ≤ n`,
`minExpansion G π (vertexCapacities G π) ≤ 896 * √(γ_∞(G, π) · Ξ_π(Γ))`. -/
theorem directed_cheeger_vertex {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n) (hn : 2 ≤ n) :
    minExpansion G π (vertexCapacities G π) ≤
      896 * Real.sqrt (gammaInfty G π (vertexCapacities G π) *
        ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
  have hgen := directed_cheeger_general G π (vertexCapacities G π) hn
  have hM := capRatioMax_vertexCapacities_le_one G π
  have hgam_nn : 0 ≤ gammaInfty G π (vertexCapacities G π) := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
    have hp0 : 0 < π.measure ({v0} : Finset (Fin n)) :=
      π.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
    have hq0 : 0 < π.measure (({v0} : Finset (Fin n))ᶜ) :=
      π.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
    have hf0 : IsUnitEmbedding π (cutIndicator π {v0}) := by
      refine ⟨isCentred_embed1D π _ (cutIndicator1D_centred π {v0} hp0 hq0), ?_⟩
      rw [cutIndicator, normSq_embed1D]
      exact cutIndicator1D_normSq π {v0} hp0 hq0
    unfold gammaInfty
    refine le_csInf ?_ ?_
    · exact ⟨_, cutIndicator π {v0}, hf0, rfl⟩
    · rintro r ⟨f, _, rfl⟩
      exact embedCost_nonneg G _ f
  have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) :=
    le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π _))
  have hsqrt : Real.sqrt (gammaInfty G π (vertexCapacities G π) *
      capRatioMax G π (vertexCapacities G π) *
      ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
      Real.sqrt (gammaInfty G π (vertexCapacities G π) *
        ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hgam_nn hM) hXi_nn)
  linarith

/-- **Corollary 5(2) (Directed Edge Conductance Cheeger Inequality — `O(1)` factor,
no `log(1/φ⃗)`)**: for `2 ≤ n` and positive arc weights `ω` with positive weighted degrees,
`minExpansion G π_ω c_ω ≤ 896 * √((1/2 + ln 2) · γ_∞(G, π_ω, c_ω))`. -/
theorem directed_cheeger_edge {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 2 ≤ n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    let hn0 : 0 < n := by omega
    let πω := edgeMeasure G ω hn0 hdeg
    let cω := edgeCapacities G ω hn0 hω hdeg
    minExpansion G πω cω ≤
      896 * Real.sqrt (gammaInfty G πω cω * (1 / 2 + Real.log 2)) := by
  intro hn0 πω cω
  have hgen := directed_cheeger_general G πω cω hn
  have hM : capRatioMax G πω cω ≤ 1 := capRatioMax_edgeCapacities_le_one G ω hn0 hω hdeg
  have hXi : ballEntropyProfile πω (shadowGraph G cω) = 1 / 2 + Real.log 2 :=
    ballEntropyProfile_shadowGraph_edgeCapacities G ω hn0 hω hdeg
  have hgam_nn : 0 ≤ gammaInfty G πω cω := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
    have hp0 : 0 < πω.measure ({v0} : Finset (Fin n)) :=
      πω.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
    have hq0 : 0 < πω.measure (({v0} : Finset (Fin n))ᶜ) :=
      πω.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
    have hf0 : IsUnitEmbedding πω (cutIndicator πω {v0}) := by
      refine ⟨isCentred_embed1D πω _ (cutIndicator1D_centred πω {v0} hp0 hq0), ?_⟩
      rw [cutIndicator, normSq_embed1D]
      exact cutIndicator1D_normSq πω {v0} hp0 hq0
    unfold gammaInfty
    refine le_csInf ?_ ?_
    · exact ⟨_, cutIndicator πω {v0}, hf0, rfl⟩
    · rintro r ⟨f, _, rfl⟩
      exact embedCost_nonneg G _ f
  have hXi_nn : 0 ≤ (1 / 2 + Real.log 2 : ℝ) := by
    rw [← hXi]
    exact le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile πω _))
  rw [hXi] at hgen
  have hsqrt : Real.sqrt (gammaInfty G πω cω * capRatioMax G πω cω * (1 / 2 + Real.log 2)) ≤
      Real.sqrt (gammaInfty G πω cω * (1 / 2 + Real.log 2)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hgam_nn hM) hXi_nn)
  linarith

end Formalgo.Algorithms.DirectedSpectralCuts.Math
