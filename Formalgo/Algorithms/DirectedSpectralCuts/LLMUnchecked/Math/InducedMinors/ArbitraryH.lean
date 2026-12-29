import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

set_option linter.all false

/-!
# Unconditional Arbitrary-`H` Induced-Minor-Free Part IV (`γ_{5/3}` & Dual Vertex-Length Bounds)

Self-contained, zero-axiom formalization upgrading `InducedMinors.lean` from `K_h^{(1)}` with
external `HasHereditaryLineAvgDistortion` to **arbitrary finite simple graphs
`H : SimpleGraph (Fin h)`** with **ZERO assumed intermediate hypotheses**:

1. **Path, Bridge, and 1-Subdivision Contraction Helpers**:
   Shortest paths on reachable pairs, support-sum identity, minimal bridge subpath extraction,
   and contracting an induced minor model of `H^{(1)}` to `IsInducedMinorOf H Γ`.
2. **Arbitrary-`H` Subcubic 2-Subdivision Host Graph & KL24 LLL Concurrent-Flow Obstruction**:
   - `inducedMinorFree_concurrentFlow_congestion_lower_bound`:
     every concurrent flow satisfies
     `1 / (1000 * (h + |E(H)| + 1)) < ∑ v, deg_Γ(v) * ν_F(v)²`.
   - `inducedMinorFree_exists_dualLengths_spread`:
     via compact convex quadratic minimization (no Sion minimax theorem), there exist `ℓ ≥ 0`
     with `∑ v, c(v) ℓ(v)² ≤ 1` and
     `1 / (100 * √((h + |E(H)| + 1) * C)) ≤ avgVertexDist Γ μ ℓ`.
3. **Deterministic `FatModel`, `Dichotomy`, `FarSets`, and Unconditional Line Embeddings**:
   - `fatModel_isInducedMinorOf`, `dichotomy_exists`, `farSets_exists`,
   - `inducedMinorFree_hasHereditaryLineAvgDistortion`:
     for EVERY finite simple graph `H` and `IsInducedMinorFree H Γ`,
     `HasHereditaryLineAvgDistortion Γ (1536 * Real.log (4 * max h (max H.edgeFinset.card 2)))`
     holds **unconditionally** for arbitrary probability measures `μ`.
4. **Unconditional Arbitrary-`H` `γ_{5/3}` Bound & `tSpectralSolve` Corollaries**:
   - `inducedMinorFree_gamma_balanced_le`:
     `gammaKappa G π (vertexCostCapacities G c hc) (5 / 3) ≤
       80000 * (1536 * Real.log (4 * max h (max H.edgeFinset.card 2)))² * (h + |E(H)| + 1) * C`.
   - `accepts_inducedMinorFree_dualLengths` & `tSpectralSolve_inducedMinorFree_dualLengths`:
     unconditional `Õ(n + m)` Word-RAM `(5/3)`-balanced embedding with edge-Lipschitz dual
     vertex lengths summing to `O(√(h + |E(H)| + 1) * log(max h (max |E(H)| 2)) * √(2m + n))`
     plus unconditional `O(κ * √(h + |E(H)| + 1) * log²(max h (max |E(H)| 2)) * √(2m + n))`
     component separator via `FarSets`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Shortest-Path, Bridge, and Subdivision-Contraction Helpers -/

section SharedHelpers

/-- Bypassing cycles in a walk never increases `vertexPathLen` when `ℓ ≥ 0`. -/
private theorem arb_vertexPathLen_bypass_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), vertexPathLen ℓ p.bypass ≤ vertexPathLen ℓ p
  | _, _, .nil => le_rfl
  | _, _, .cons (u := a) (v := b) hab p => by
    have ih := arb_vertexPathLen_bypass_le hℓ p
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hspec := p.bypass.take_spec hs
      have hlen : vertexPathLen ℓ (p.bypass.takeUntil a hs) +
          vertexPathLen ℓ (p.bypass.dropUntil a hs) = vertexPathLen ℓ p.bypass := by
        rw [← vertexPathLen_append, hspec]
      have hnn := vertexPathLen_nonneg hℓ (p.bypass.takeUntil a hs)
      change vertexPathLen ℓ (p.bypass.dropUntil a hs) ≤ (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p
      linarith [hℓ a, hℓ b]
    · change (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p.bypass ≤ (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p
      linarith

/-- Whenever `s` and `t` are reachable in `Γ`, there exists a simple path attaining
`vertexDist Γ ℓ s t`. -/
theorem exists_shortest_path_of_reachable {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {s t : Fin n} (hreach : Γ.Reachable s t) :
    ∃ p : Γ.Path s t, vertexPathLen ℓ p.1 = vertexDist Γ ℓ s t := by
  classical
  obtain ⟨q₀⟩ := hreach
  have hne : (Finset.univ : Finset (Γ.Path s t)).Nonempty :=
    ⟨q₀.toPath, Finset.mem_univ _⟩
  obtain ⟨p, _, hp_min⟩ :=
    Finset.univ.exists_min_image (fun r : Γ.Path s t => vertexPathLen ℓ r.1) hne
  refine ⟨p, le_antisymm ?_ (vertexDist_le_walkLen Γ hℓ p.1)⟩
  unfold vertexDist
  have hS_ne : { r : ℝ | ∃ q : Γ.Walk s t, r = vertexPathLen ℓ q }.Nonempty :=
    ⟨vertexPathLen ℓ p.1, p.1, rfl⟩
  apply le_csInf hS_ne
  rintro r ⟨q, rfl⟩
  exact (hp_min q.toPath (Finset.mem_univ _)).trans (arb_vertexPathLen_bypass_le hℓ q)

/-- Exact support-sum identity on any simple walk (no repeated vertices):
`∑ z ∈ p.support.toFinset, ℓ z = vertexPathLen ℓ p + (ℓ s + ℓ t) / 2`. -/
private theorem arb_sum_support_toFinset_eq_vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (ℓ : Fin n → ℝ) :
    ∀ {s t : Fin n} (p : Γ.Walk s t), p.IsPath →
      ∑ z ∈ p.support.toFinset, ℓ z = vertexPathLen ℓ p + (ℓ s + ℓ t) / 2
  | s, _, .nil, _ => by
    simp [vertexPathLen]
  | a, t, .cons (v := b) hab p, hp => by
    have hnodup : (a :: p.support).Nodup := by simpa using hp.support_nodup
    have ha_not : a ∉ p.support := (List.nodup_cons.mp hnodup).1
    have hp_path : p.IsPath := (SimpleGraph.Walk.cons_isPath_iff hab p).mp hp |>.1
    have ih := arb_sum_support_toFinset_eq_vertexPathLen ℓ p hp_path
    have ha_not_fin : a ∉ p.support.toFinset := by simpa using ha_not
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.sum_insert ha_not_fin, ih]
    rw [show vertexPathLen ℓ (SimpleGraph.Walk.cons hab p) =
      (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p from rfl]
    ring

/-- Every walk between distinct vertices `s ≠ t` has length at least `(ℓ s + ℓ t) / 2`. -/
private theorem arb_half_endpts_le_vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {s t : Fin n} (p : Γ.Walk s t), s ≠ t → (ℓ s + ℓ t) / 2 ≤ vertexPathLen ℓ p
  | _, _, .nil, hne => absurd rfl hne
  | a, t, .cons (v := b) hab p, _ => by
    cases p with
    | nil =>
      simp only [vertexPathLen, add_zero]
      exact le_rfl
    | @cons _ c _ hbc p' =>
      have ih := arb_half_endpts_le_vertexPathLen hℓ (SimpleGraph.Walk.cons hbc p')
      rw [show vertexPathLen ℓ (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc p')) =
        (ℓ a + ℓ b) / 2 + vertexPathLen ℓ (SimpleGraph.Walk.cons hbc p') from rfl]
      by_cases hbt : b = t
      · subst hbt
        have hnn := vertexPathLen_nonneg hℓ (SimpleGraph.Walk.cons hbc p')
        linarith [hℓ a, hℓ b]
      · have h1 := ih hbt
        linarith [hℓ a, hℓ b]

private theorem arb_half_endpts_le_vertexDist {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {s t : Fin n} (hst : s ≠ t) :
    (ℓ s + ℓ t) / 2 ≤ vertexDist Γ ℓ s t := by
  obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ (hconn s t)
  rw [← hp]
  exact arb_half_endpts_le_vertexPathLen hℓ p.1 hst

private theorem arb_sum_mu_ell_le_two_avgVertexDist {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (μ : ProbMeasure n) (hμ : ∀ v : Fin n, μ v ≤ 1 / 2)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∑ v : Fin n, μ v * ℓ v ≤ 2 * avgVertexDist Γ μ ℓ := by
  classical
  have hlow : ∑ s : Fin n, ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2) ≤
      avgVertexDist Γ μ ℓ := by
    unfold avgVertexDist
    apply Finset.sum_le_sum; intro s _
    calc
      ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2)
          ≤ ∑ t ∈ Finset.univ.erase s, μ s * μ t * vertexDist Γ ℓ s t :=
            Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left
                (arb_half_endpts_le_vertexDist hconn hℓ (Ne.symm (Finset.ne_of_mem_erase ht)))
                (mul_nonneg (le_of_lt (μ.pos s)) (le_of_lt (μ.pos t)))
      _ ≤ ∑ t : Fin n, μ s * μ t * vertexDist Γ ℓ s t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
              mul_nonneg (mul_nonneg (le_of_lt (μ.pos s)) (le_of_lt (μ.pos t)))
                (vertexDist_nonneg Γ hℓ s t)
  have heval : ∑ s : Fin n, ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2) =
      ∑ s : Fin n, μ s * (1 - μ s) * ℓ s := by
    have hsplit : ∀ s : Fin n,
        ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2) =
          (1 / 2 : ℝ) * (∑ t : Fin n, if t ≠ s then μ s * μ t * ℓ s else 0) +
          (1 / 2 : ℝ) * (∑ t : Fin n, if t ≠ s then μ s * μ t * ℓ t else 0) := by
      intro s
      have hfilt : Finset.univ.filter (fun t : Fin n => t ≠ s) = Finset.univ.erase s := by
        ext t; simp [Finset.mem_erase]
      rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : ∑ s : Fin n, ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ t else 0) =
        ∑ s : Fin n, ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      by_cases hts : t = s
      · simp [hts]
      · rw [if_pos hts, if_pos (Ne.symm hts)]; ring
    rw [hsym]
    have hdiag : ∑ s : Fin n, ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) =
        ∑ s : Fin n, μ s * (1 - μ s) * ℓ s := by
      apply Finset.sum_congr rfl; intro s _
      have hsub : ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) =
          (∑ t : Fin n, μ s * μ t * ℓ s) - μ s * μ s * ℓ s := by
        have h1 := Finset.add_sum_erase Finset.univ (fun t : Fin n => μ s * μ t * ℓ s)
          (Finset.mem_univ s)
        have h2 : ∑ t ∈ Finset.univ.erase s, μ s * μ t * ℓ s =
            ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) := by
          rw [← Finset.sum_filter]
          congr 1; ext t; simp [Finset.mem_erase]
        linarith
      have htot : ∑ t : Fin n, μ s * μ t * ℓ s = μ s * ℓ s := by
        have : ∑ t : Fin n, μ s * μ t * ℓ s = (μ s * ℓ s) * ∑ t : Fin n, μ t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        rw [this, μ.sum_eq_one, mul_one]
      rw [hsub, htot]; ring
    rw [hdiag]; ring
  have hge : (1 / 2 : ℝ) * ∑ s : Fin n, μ s * ℓ s ≤ ∑ s : Fin n, μ s * (1 - μ s) * ℓ s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    have h1 : 1 / 2 ≤ 1 - μ s := by linarith [hμ s]
    have hnn : 0 ≤ μ s * ℓ s := mul_nonneg (le_of_lt (μ.pos s)) (hℓ s)
    nlinarith only [h1, hnn]
  linarith

private theorem arb_walk_support_connected {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s t : Fin n} (p : Γ.Walk s t) :
    (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Connected := by
  have hs : s ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hlift : ∀ {u w : Fin n} (q : Γ.Walk u w),
      (∀ z ∈ q.support, z ∈ p.support.toFinset) →
      ∀ (hu : u ∈ p.support.toFinset) (hw : w ∈ p.support.toFinset),
        (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w q
    induction q with
    | nil => intro _ hu hw; exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab q' ih =>
      intro hsub ha hw
      have hb : b ∈ p.support.toFinset :=
        hsub b (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem a q'.start_mem_support)
      have hstep : (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hstep.reachable.trans (ih (fun z hz =>
        hsub z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)) hb hw)
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨s, hs⟩⟩
  have ha_reach : (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Reachable ⟨s, hs⟩ a := by
    have ha_supp : a.1 ∈ p.support := List.mem_toFinset.mp a.2
    exact hlift (p.takeUntil a.1 ha_supp)
      (fun z hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support ha_supp hz)) hs a.2
  have hb_reach : (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Reachable ⟨s, hs⟩ b := by
    have hb_supp : b.1 ∈ p.support := List.mem_toFinset.mp b.2
    exact hlift (p.takeUntil b.1 hb_supp)
      (fun z hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support hb_supp hz)) hs b.2
  exact ha_reach.symm.trans hb_reach

private theorem arb_extract_minimal_bridge_subpath {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hnadj : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) :
    ∀ {x y : Fin n} (p : Γ.Walk x y), x ∈ A → y ∈ B →
      ∃ S : Finset (Fin n),
        S.Nonempty ∧
        S ⊆ p.support.toFinset ∧
        Disjoint S A ∧
        Disjoint S B ∧
        (Γ.induce {v : Fin n | v ∈ S}).Connected ∧
        (∃ u ∈ A, ∃ v ∈ S, Γ.Adj u v) ∧
        (∃ u ∈ B, ∃ v ∈ S, Γ.Adj u v) := by
  classical
  have hlastA : ∀ k : ℕ, ∀ {x y : Fin n} (p : Γ.Walk x y), p.length ≤ k → x ∈ A → y ∈ B →
      ∃ (a a' : Fin n) (q : Γ.Walk a' y),
        a ∈ A ∧ a' ∉ A ∧ Γ.Adj a a' ∧
        (∀ z ∈ q.support, z ∈ p.support) ∧
        (∀ z ∈ q.support, z ∉ A) := by
    intro k
    induction k with
    | zero =>
      intro x y p hlen hxA hyB
      cases p with
      | nil => exact absurd hyB (Finset.disjoint_left.mp hdisj hxA)
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro x y p hlen hxA hyB
      cases p with
      | nil => exact absurd hyB (Finset.disjoint_left.mp hdisj hxA)
      | @cons _ v _ huv p' =>
        by_cases hex : ∃ z ∈ p'.support, z ∈ A
        · obtain ⟨z, hz_supp, hzA⟩ := hex
          let q0 : Γ.Walk z y := p'.dropUntil z hz_supp
          have hq0_len : q0.length ≤ k := by
            have h1 : q0.length ≤ p'.length := by
              have hspec := p'.take_spec hz_supp
              have hlen_eq : (p'.takeUntil z hz_supp).length + q0.length = p'.length := by
                rw [← SimpleGraph.Walk.length_append, hspec]
              omega
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          obtain ⟨a, a', q, haA, ha'A, haa', hq_sub, hq_out⟩ := ih q0 hq0_len hzA hyB
          refine ⟨a, a', q, haA, ha'A, haa', fun w hw => ?_, hq_out⟩
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem x
            (p'.support_dropUntil_subset_support hz_supp (hq_sub w hw))
        · push Not at hex
          exact ⟨x, v, p', hxA, hex v p'.start_mem_support, huv,
            fun w hw => by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hw, hex⟩
  have hfirstB : ∀ {u y : Fin n} (q : Γ.Walk u y), u ∉ B → y ∈ B →
      ∃ (b' b : Fin n) (r : Γ.Walk u b'),
        b ∈ B ∧ Γ.Adj b' b ∧
        (∀ z ∈ r.support, z ∈ q.support) ∧
        (∀ z ∈ r.support, z ∉ B) := by
    intro u y q
    induction q with
    | nil => intro huB hyB; exact absurd hyB huB
    | @cons x v _ hxv q' ih =>
      intro hxB hyB
      by_cases hvB : v ∈ B
      · refine ⟨x, v, SimpleGraph.Walk.nil, hvB, hxv, ?_, ?_⟩
        · intro z hz
          have : z = x := by simpa using hz
          subst this
          exact SimpleGraph.Walk.start_mem_support _
        · intro z hz
          have : z = x := by simpa using hz
          subst this; exact hxB
      · obtain ⟨b', b, r', hbB, hbb', hr'_sub, hr'_out⟩ := ih hvB hyB
        refine ⟨b', b, SimpleGraph.Walk.cons hxv r', hbB, hbb', ?_, ?_⟩
        · intro z hz
          rw [SimpleGraph.Walk.support_cons] at hz ⊢
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hr'_sub z hz')
        · intro z hz
          rw [SimpleGraph.Walk.support_cons] at hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxB
          · exact hr'_out z hz'
  intro x y p hxA hyB
  obtain ⟨a, a', q, haA, _, haa', hq_sub, hq_outA⟩ := hlastA p.length p le_rfl hxA hyB
  have ha'_notB : a' ∉ B := fun ha'B => hnadj a haA a' ha'B haa'
  obtain ⟨b', b, r, hbB, hbb', hr_sub, hr_outB⟩ := hfirstB q ha'_notB hyB
  let S : Finset (Fin n) := r.support.toFinset
  refine ⟨S, ⟨a', List.mem_toFinset.mpr r.start_mem_support⟩, ?_, ?_, ?_,
    arb_walk_support_connected r, ?_, ?_⟩
  · intro z hz
    exact List.mem_toFinset.mpr (hq_sub z (hr_sub z (List.mem_toFinset.mp hz)))
  · rw [Finset.disjoint_left]
    intro z hzS hzA
    exact hq_outA z (hr_sub z (List.mem_toFinset.mp hzS)) hzA
  · rw [Finset.disjoint_left]
    intro z hzS hzB
    exact hr_outB z (List.mem_toFinset.mp hzS) hzB
  · exact ⟨a, haA, a', List.mem_toFinset.mpr r.start_mem_support, haa'⟩
  · exact ⟨b, hbB, b', List.mem_toFinset.mpr r.end_mem_support, hbb'.symm⟩

/-- Contracting pairwise disjoint, mutually non-adjacent edge-subdivision branch sets `E e`
(each adjacent to `B e.1.1` and `B e.1.2` and no other `B k`) into `B e.1.1` yields an
induced minor model of `H` in `Γ`. -/
theorem isInducedMinorOf_of_subdiv1_parts {h n : ℕ} {H : SimpleGraph (Fin h)}
    {Γ : SimpleGraph (Fin n)}
    (B : Fin h → Finset (Fin n))
    (E : {p : Fin h × Fin h // p.1 < p.2 ∧ H.Adj p.1 p.2} → Finset (Fin n))
    (hB_ne : ∀ x, (B x).Nonempty)
    (hB_conn : ∀ x, (Γ.induce {v : Fin n | v ∈ B x}).Connected)
    (hE_conn : ∀ e, (Γ.induce {v : Fin n | v ∈ E e}).Connected)
    (hBB_disj : ∀ x y, x ≠ y → Disjoint (B x) (B y))
    (hEE_disj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (E e₁) (E e₂))
    (hBE_disj : ∀ x e, Disjoint (B x) (E e))
    (hBB_nadj : ∀ x y, x ≠ y → ∀ u ∈ B x, ∀ v ∈ B y, ¬ Γ.Adj u v)
    (hEE_nadj : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ u ∈ E e₁, ∀ v ∈ E e₂, ¬ Γ.Adj u v)
    (hBE_adj : ∀ x e, (∃ u ∈ B x, ∃ v ∈ E e, Γ.Adj u v) ↔ x = e.1.1 ∨ x = e.1.2) :
    IsInducedMinorOf H Γ := by
  classical
  let EdgeP := {p : Fin h × Fin h // p.1 < p.2 ∧ H.Adj p.1 p.2}
  let ownEdges : Fin h → Finset EdgeP := fun x =>
    Finset.univ.filter (fun e : EdgeP => e.1.1 = x)
  let B' : Fin h → Finset (Fin n) := fun x =>
    B x ∪ (ownEdges x).biUnion E
  have hlift : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T),
      ∀ {a b : Fin n} (haS : a ∈ S) (hbS : b ∈ S),
        (Γ.induce {v : Fin n | v ∈ S}).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ →
        (Γ.induce {v : Fin n | v ∈ T}).Reachable ⟨a, hST haS⟩ ⟨b, hST hbS⟩ := by
    intro S T hST a b haS hbS ⟨q⟩
    have hq : ∀ {u w : {v : Fin n // v ∈ S}} (r : (Γ.induce {v : Fin n | v ∈ S}).Walk u w),
        (Γ.induce {v : Fin n | v ∈ T}).Reachable ⟨u.1, hST u.2⟩ ⟨w.1, hST w.2⟩ := by
      intro u w r
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u₁ u₂ _ hadj _ ih =>
        have hadj' : (Γ.induce {v : Fin n | v ∈ T}).Adj ⟨u₁.1, hST u₁.2⟩ ⟨u₂.1, hST u₂.2⟩ := hadj
        exact hadj'.reachable.trans ih
    exact hq q
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := hB_ne x
    exact ⟨v, Finset.mem_union_left _ hv⟩
  · intro x y hxy
    rw [Finset.disjoint_left]
    intro v hvx hvy
    rcases Finset.mem_union.mp hvx with hvBx | hvEx
    · rcases Finset.mem_union.mp hvy with hvBy | hvEy
      · exact Finset.disjoint_left.mp (hBB_disj x y hxy) hvBx hvBy
      · obtain ⟨e, _, hve⟩ := Finset.mem_biUnion.mp hvEy
        exact Finset.disjoint_left.mp (hBE_disj x e) hvBx hve
    · obtain ⟨e₁, he₁, hve₁⟩ := Finset.mem_biUnion.mp hvEx
      rcases Finset.mem_union.mp hvy with hvBy | hvEy
      · exact Finset.disjoint_left.mp (hBE_disj y e₁) hvBy hve₁
      · obtain ⟨e₂, he₂, hve₂⟩ := Finset.mem_biUnion.mp hvEy
        have hne : e₁ ≠ e₂ := by
          intro hEq; subst hEq
          exact hxy ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
        exact Finset.disjoint_left.mp (hEE_disj e₁ e₂ hne) hve₁ hve₂
  · intro x
    obtain ⟨v₀, hv₀⟩ := hB_ne x
    let base : {v : Fin n // v ∈ B' x} := ⟨v₀, Finset.mem_union_left _ hv₀⟩
    have hreach : ∀ a : {v : Fin n // v ∈ B' x},
        (Γ.induce {v : Fin n | v ∈ B' x}).Reachable base a := by
      intro a
      rcases Finset.mem_union.mp a.2 with haBx | haEx
      · exact hlift Finset.subset_union_left hv₀ haBx ((hB_conn x) ⟨v₀, hv₀⟩ ⟨a.1, haBx⟩)
      · obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp haEx
        have hex : x = e.1.1 := (Finset.mem_filter.mp he).2.symm
        obtain ⟨u, huBx, w, hwEe, huw⟩ := (hBE_adj x e).mpr (Or.inl hex)
        have h1 : (Γ.induce {v : Fin n | v ∈ B' x}).Reachable base
            ⟨u, Finset.mem_union_left _ huBx⟩ :=
          hlift Finset.subset_union_left hv₀ huBx ((hB_conn x) ⟨v₀, hv₀⟩ ⟨u, huBx⟩)
        have hwB' : w ∈ B' x :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hwEe⟩)
        have h2 : (Γ.induce {v : Fin n | v ∈ B' x}).Adj
            ⟨u, Finset.mem_union_left _ huBx⟩ ⟨w, hwB'⟩ := huw
        have hEe_sub : E e ⊆ B' x := fun z hz =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hz⟩)
        have h3 : (Γ.induce {v : Fin n | v ∈ B' x}).Reachable ⟨w, hwB'⟩ a :=
          hlift hEe_sub hwEe hae ((hE_conn e) ⟨w, hwEe⟩ ⟨a.1, hae⟩)
        exact (h1.trans h2.reachable).trans h3
    exact @SimpleGraph.Connected.mk _ _ (fun a b => (hreach a).symm.trans (hreach b)) ⟨base⟩
  · intro x y hxy
    constructor
    · intro hadj
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · let e : EdgeP := ⟨(x, y), hlt, hadj⟩
        have he : e ∈ ownEdges x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        obtain ⟨v, hvBy, u, huEe, hvu⟩ := (hBE_adj y e).mpr (Or.inr rfl)
        exact ⟨u, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, huEe⟩),
          v, Finset.mem_union_left _ hvBy, hvu.symm⟩
      · let e : EdgeP := ⟨(y, x), hgt, hadj.symm⟩
        have he : e ∈ ownEdges y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        obtain ⟨u, huBx, v, hvEe, huv⟩ := (hBE_adj x e).mpr (Or.inr rfl)
        exact ⟨u, Finset.mem_union_left _ huBx,
          v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hvEe⟩), huv⟩
    · rintro ⟨u, huB', v, hvB', huv⟩
      rcases Finset.mem_union.mp huB' with huBx | huEx
      · rcases Finset.mem_union.mp hvB' with hvBy | hvEy
        · exact absurd huv (hBB_nadj x y hxy u huBx v hvBy)
        · obtain ⟨e, he, hvEe⟩ := Finset.mem_biUnion.mp hvEy
          have hy1 : e.1.1 = y := (Finset.mem_filter.mp he).2
          have hmem := (hBE_adj x e).mp ⟨u, huBx, v, hvEe, huv⟩
          rcases hmem with hx1 | hx2
          · exact absurd (hx1.trans hy1) hxy
          · have : H.Adj y x := by rw [← hy1, hx2]; exact e.2.2
            exact this.symm
      · obtain ⟨e₁, he₁, huE₁⟩ := Finset.mem_biUnion.mp huEx
        have hx1 : e₁.1.1 = x := (Finset.mem_filter.mp he₁).2
        rcases Finset.mem_union.mp hvB' with hvBy | hvEy
        · have hmem := (hBE_adj y e₁).mp ⟨v, hvBy, u, huE₁, huv.symm⟩
          rcases hmem with hy1 | hy2
          · exact absurd (hx1.symm.trans hy1.symm) hxy
          · rw [← hx1, hy2]; exact e₁.2.2
        · obtain ⟨e₂, he₂, hvE₂⟩ := Finset.mem_biUnion.mp hvEy
          have hne : e₁ ≠ e₂ := by
            intro hEq; subst hEq
            exact hxy (hx1.symm.trans (Finset.mem_filter.mp he₂).2)
          exact absurd huv (hEE_nadj e₁ e₂ hne u huE₁ v hvE₂)

end SharedHelpers

/-! ## Section 2: Subcubic 2-Subdivision Host Graph for Arbitrary `H` -/

section SubcubicHost

/-- Ordered edge pairs of `H : SimpleGraph (Fin h)`: `(x, y)` with `x < y` and `H.Adj x y`. -/
abbrev EdgePair {h : ℕ} (H : SimpleGraph (Fin h)) :=
  { p : Fin h × Fin h // p.1 < p.2 ∧ H.Adj p.1 p.2 }

/-- Exact cardinality identity: `Fintype.card (EdgePair H) = H.edgeFinset.card`. -/
theorem card_edgePair_eq {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    Fintype.card (EdgePair H) = H.edgeFinset.card := by
  classical
  have h1 : Fintype.card (EdgePair H) =
      (Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2 ∧ H.Adj p.1 p.2)).card :=
    Fintype.card_subtype _
  rw [h1]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have h2 := (Finset.mem_filter.mp hp).2.2
    exact H.mem_edgeFinset.mpr h2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2.1
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
    · exact Prod.ext h11 h22
    · exfalso
      rw [h12, h21] at hlt₁
      exact lt_asymm hlt₁ hlt₂
  · intro e he
    have he_mem : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : H.Adj a b := he_mem
      have hne : a ≠ b := H.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩

/-- Cluster path length for vertex `x` of `H`: `max 2 (H.degree x)`. -/
private def clustSz {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (x : Fin h) : ℕ :=
  max 2 (H.degree x)

private theorem two_le_clustSz {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (x : Fin h) : 2 ≤ clustSz H x := le_max_left _ _

/-- Unique port index in `Fin (clustSz H x)` assigned to neighbor `y` of `x` in `H`. -/
private noncomputable def neighborPort {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (x y : Fin h) (hxy : H.Adj x y) : Fin (clustSz H x) :=
  let e : H.neighborFinset x ≃ Fin (H.degree x) :=
    Fintype.equivFinOfCardEq
      ((Fintype.card_coe (H.neighborFinset x)).trans (H.card_neighborFinset_eq_degree x))
  Fin.castLE (le_max_right 2 (H.degree x)) (e ⟨y, (H.mem_neighborFinset x y).mpr hxy⟩)

private theorem neighborPort_injective {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (x : Fin h) {y₁ y₂ : Fin h} (h₁ : H.Adj x y₁) (h₂ : H.Adj x y₂)
    (heq : neighborPort H x y₁ h₁ = neighborPort H x y₂ h₂) : y₁ = y₂ := by
  unfold neighborPort at heq
  have h1 := Fin.castLE_injective (le_max_right 2 (H.degree x)) heq
  have h2 := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe (H.neighborFinset x)).trans
      (H.card_neighborFinset_eq_degree x))).injective h1
  exact congrArg Subtype.val h2

private theorem neighborPort_of_heq {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    {x₁ x₂ : Fin h} (hx : x₁ = x₂) {k : Fin (clustSz H x₁)} {y : Fin h}
    (hxy : H.Adj x₂ y) (hk : HEq k (neighborPort H x₂ y hxy)) :
    k = neighborPort H x₁ y (hx ▸ hxy) := by
  subst hx; exact eq_of_heq hk

/-- Vertices of the degree-≤-3 host graph for arbitrary `H : SimpleGraph (Fin h)`. -/
private inductive ArbHostV {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] : Type
  | clustV (x : Fin h) (k : Fin (clustSz H x))
  | midL (e : EdgePair H)
  | midR (e : EdgePair H)
  deriving DecidableEq

private noncomputable instance {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    Fintype (ArbHostV H) :=
  Fintype.ofEquiv ((Σ x : Fin h, Fin (clustSz H x)) ⊕ (EdgePair H ⊕ EdgePair H))
    { toFun := fun
        | Sum.inl ⟨x, k⟩ => ArbHostV.clustV x k
        | Sum.inr (Sum.inl e) => ArbHostV.midL e
        | Sum.inr (Sum.inr e) => ArbHostV.midR e
      invFun := fun
        | ArbHostV.clustV x k => Sum.inl ⟨x, k⟩
        | ArbHostV.midL e => Sum.inr (Sum.inl e)
        | ArbHostV.midR e => Sum.inr (Sum.inr e)
      left_inv := fun x => by rcases x with ⟨i, k⟩ | (e | e) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Edges of the degree-≤-3 host graph for arbitrary `H : SimpleGraph (Fin h)`. -/
private inductive ArbHostE {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] : Type
  | clustE (x : Fin h) (k : Fin (clustSz H x - 1))
  | legL (e : EdgePair H)
  | bridgeE (e : EdgePair H)
  | legR (e : EdgePair H)
  deriving DecidableEq

private noncomputable instance {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    Fintype (ArbHostE H) :=
  Fintype.ofEquiv
    ((Σ x : Fin h, Fin (clustSz H x - 1)) ⊕ (EdgePair H ⊕ (EdgePair H ⊕ EdgePair H)))
    { toFun := fun
        | Sum.inl ⟨x, k⟩ => ArbHostE.clustE x k
        | Sum.inr (Sum.inl e) => ArbHostE.legL e
        | Sum.inr (Sum.inr (Sum.inl e)) => ArbHostE.bridgeE e
        | Sum.inr (Sum.inr (Sum.inr e)) => ArbHostE.legR e
      invFun := fun
        | ArbHostE.clustE x k => Sum.inl ⟨x, k⟩
        | ArbHostE.legL e => Sum.inr (Sum.inl e)
        | ArbHostE.bridgeE e => Sum.inr (Sum.inr (Sum.inl e))
        | ArbHostE.legR e => Sum.inr (Sum.inr (Sum.inr e))
      left_inv := fun x => by rcases x with ⟨i, k⟩ | (e | e | e) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private noncomputable def arbHostSrc {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] :
    ArbHostE H → ArbHostV H
  | ArbHostE.clustE x k => ArbHostV.clustV x ⟨k.val, by have := two_le_clustSz H x; omega⟩
  | ArbHostE.legL e => ArbHostV.clustV e.1.1 (neighborPort H e.1.1 e.1.2 e.2.2)
  | ArbHostE.bridgeE e => ArbHostV.midL e
  | ArbHostE.legR e => ArbHostV.midR e

private noncomputable def arbHostDst {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] :
    ArbHostE H → ArbHostV H
  | ArbHostE.clustE x k => ArbHostV.clustV x ⟨k.val + 1, by have := two_le_clustSz H x; omega⟩
  | ArbHostE.legL e => ArbHostV.midL e
  | ArbHostE.bridgeE e => ArbHostV.midR e
  | ArbHostE.legR e => ArbHostV.clustV e.1.2 (neighborPort H e.1.2 e.1.1 e.2.2.symm)

private noncomputable def arbHostEndpts {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (e : ArbHostE H) : Finset (ArbHostV H) :=
  {arbHostSrc e, arbHostDst e}

private theorem arbHostSrc_ne_arbHostDst {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (e : ArbHostE H) : arbHostSrc e ≠ arbHostDst e := by
  cases e with
  | clustE x k =>
    intro heq
    have hsz := two_le_clustSz H x
    have hval : (⟨k.val, by omega⟩ : Fin (clustSz H x)) = ⟨k.val + 1, by omega⟩ := by
      simp [arbHostSrc, arbHostDst] at heq
    have hv := congrArg Fin.val hval
    simp at hv
  | legL e => intro heq; cases heq
  | bridgeE e => intro heq; cases heq
  | legR e => intro heq; cases heq

/-- Edge count bound: `|ArbHostE H| ≤ h + 5 * |E(H)|`. -/
private theorem card_arbHostE_le {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    Fintype.card (ArbHostE H) ≤ h + 5 * H.edgeFinset.card := by
  have hE : Fintype.card (ArbHostE H) =
      (∑ x : Fin h, (clustSz H x - 1)) + 3 * Fintype.card (EdgePair H) := by
    have heq := Fintype.card_congr
      ({ toFun := fun
            | ArbHostE.clustE x k => Sum.inl ⟨x, k⟩
            | ArbHostE.legL e => Sum.inr (Sum.inl e)
            | ArbHostE.bridgeE e => Sum.inr (Sum.inr (Sum.inl e))
            | ArbHostE.legR e => Sum.inr (Sum.inr (Sum.inr e))
         invFun := fun
            | Sum.inl ⟨x, k⟩ => ArbHostE.clustE x k
            | Sum.inr (Sum.inl e) => ArbHostE.legL e
            | Sum.inr (Sum.inr (Sum.inl e)) => ArbHostE.bridgeE e
            | Sum.inr (Sum.inr (Sum.inr e)) => ArbHostE.legR e
         left_inv := fun x => by cases x <;> rfl
         right_inv := fun x => by rcases x with ⟨i, k⟩ | (e | e | e) <;> rfl } :
        ArbHostE H ≃
          (Σ x : Fin h, Fin (clustSz H x - 1)) ⊕ (EdgePair H ⊕ (EdgePair H ⊕ EdgePair H)))
    rw [heq]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    ring
  have hsum : ∑ x : Fin h, (clustSz H x - 1) ≤ h + 2 * H.edgeFinset.card := by
    have hpt : ∀ x : Fin h, clustSz H x - 1 ≤ 1 + H.degree x := by
      intro x; unfold clustSz; omega
    calc
      ∑ x : Fin h, (clustSz H x - 1)
          ≤ ∑ x : Fin h, (1 + H.degree x) := Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ _x : Fin h, 1) + ∑ x : Fin h, H.degree x := Finset.sum_add_distrib
      _ = h + 2 * H.edgeFinset.card := by
            simp [SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [hE, card_edgePair_eq H]
  omega

/-- Every vertex of `ArbHostV H` is incident to at most `3` edges of `ArbHostE H`. -/
private theorem arbHostDeg_le_three {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (v : ArbHostV H) :
    (Finset.univ.filter (fun e : ArbHostE H => v ∈ arbHostEndpts e)).card ≤ 3 := by
  classical
  cases v with
  | midL p =>
    have hsub : Finset.univ.filter (fun e : ArbHostE H => ArbHostV.midL p ∈ arbHostEndpts e) ⊆
        {ArbHostE.legL p, ArbHostE.bridgeE p} := by
      intro e he
      have hm := (Finset.mem_filter.mp he).2
      simp only [arbHostEndpts, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      cases e with
      | clustE x k => simp [arbHostSrc, arbHostDst] at hm
      | legL q =>
        simp [arbHostSrc, arbHostDst] at hm
        exact Or.inl (congrArg ArbHostE.legL hm.symm)
      | bridgeE q =>
        simp [arbHostSrc, arbHostDst] at hm
        exact Or.inr (congrArg ArbHostE.bridgeE hm.symm)
      | legR q => simp [arbHostSrc, arbHostDst] at hm
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  | midR p =>
    have hsub : Finset.univ.filter (fun e : ArbHostE H => ArbHostV.midR p ∈ arbHostEndpts e) ⊆
        {ArbHostE.bridgeE p, ArbHostE.legR p} := by
      intro e he
      have hm := (Finset.mem_filter.mp he).2
      simp only [arbHostEndpts, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      cases e with
      | clustE x k => simp [arbHostSrc, arbHostDst] at hm
      | legL q => simp [arbHostSrc, arbHostDst] at hm
      | bridgeE q =>
        simp [arbHostSrc, arbHostDst] at hm
        exact Or.inl (congrArg ArbHostE.bridgeE hm.symm)
      | legR q =>
        simp [arbHostSrc, arbHostDst] at hm
        exact Or.inr (congrArg ArbHostE.legR hm.symm)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  | clustV x k =>
    let S1 : Finset (ArbHostE H) :=
      if hk : k.val < clustSz H x - 1 then {ArbHostE.clustE x ⟨k.val, hk⟩} else ∅
    let S2 : Finset (ArbHostE H) :=
      if hk : 0 < k.val then {ArbHostE.clustE x ⟨k.val - 1, by omega⟩} else ∅
    let S3 : Finset (ArbHostE H) :=
      Finset.univ.filter (fun e : ArbHostE H =>
        ArbHostV.clustV x k ∈ arbHostEndpts e ∧
          match e with
          | ArbHostE.legL _ => True
          | ArbHostE.legR _ => True
          | _ => False)
    have hsub : Finset.univ.filter (fun e : ArbHostE H => ArbHostV.clustV x k ∈ arbHostEndpts e) ⊆
        S1 ∪ S2 ∪ S3 := by
      intro e he
      have hm := (Finset.mem_filter.mp he).2
      cases e with
      | clustE y l =>
        simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
          Finset.mem_singleton, ArbHostV.clustV.injEq] at hm
        rcases hm with ⟨rfl, hkl⟩ | ⟨rfl, hkl⟩
        · have hklt : k.val < clustSz H x - 1 := by
            have := congrArg Fin.val (eq_of_heq hkl); simp at this; omega
          have heq : l = ⟨k.val, hklt⟩ :=
            Fin.ext (by have := congrArg Fin.val (eq_of_heq hkl); simpa using this.symm)
          subst heq
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [S1, hklt]))
        · have hkpos : 0 < k.val := by
            have := congrArg Fin.val (eq_of_heq hkl); simp at this; omega
          have hlval : k.val = l.val + 1 := by
            have := congrArg Fin.val (eq_of_heq hkl); simpa using this
          have heq : l = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S2, hkpos]))
      | legL p =>
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, trivial⟩)
      | bridgeE p =>
        simp [arbHostEndpts, arbHostSrc, arbHostDst] at hm
      | legR p =>
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, trivial⟩)
    have hc1 : S1.card ≤ 1 := by dsimp [S1]; split_ifs <;> simp
    have hc2 : S2.card ≤ 1 := by dsimp [S2]; split_ifs <;> simp
    have hc3 : S3.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      have hm₁ := (Finset.mem_filter.mp he₁).2
      have hm₂ := (Finset.mem_filter.mp he₂).2
      cases e₁ with
      | clustE _ _ => exact False.elim hm₁.2
      | bridgeE _ => exact False.elim hm₁.2
      | legL p₁ =>
        simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
          Finset.mem_singleton, ArbHostV.clustV.injEq, reduceCtorEq, or_false] at hm₁
        rcases hm₁.1 with ⟨hx₁, hk₁⟩
        have hk₁' := neighborPort_of_heq H hx₁ p₁.2.2 hk₁
        cases e₂ with
        | clustE _ _ => exact False.elim hm₂.2
        | bridgeE _ => exact False.elim hm₂.2
        | legL p₂ =>
          simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
            Finset.mem_singleton, ArbHostV.clustV.injEq, reduceCtorEq, or_false] at hm₂
          rcases hm₂.1 with ⟨hx₂, hk₂⟩
          have hk₂' := neighborPort_of_heq H hx₂ p₂.2.2 hk₂
          have hy : p₁.1.2 = p₂.1.2 :=
            neighborPort_injective H x (hx₁ ▸ p₁.2.2) (hx₂ ▸ p₂.2.2) (hk₁'.symm.trans hk₂')
          exact congrArg ArbHostE.legL (Subtype.ext (Prod.ext (hx₁.symm.trans hx₂) hy))
        | legR p₂ =>
          simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
            Finset.mem_singleton, ArbHostV.clustV.injEq, reduceCtorEq, false_or] at hm₂
          rcases hm₂.1 with ⟨hx₂, hk₂⟩
          have hk₂' := neighborPort_of_heq H hx₂ p₂.2.2.symm hk₂
          have hy : p₁.1.2 = p₂.1.1 :=
            neighborPort_injective H x (hx₁ ▸ p₁.2.2) (hx₂ ▸ p₂.2.2.symm) (hk₁'.symm.trans hk₂')
          exfalso
          have hlt1 : p₁.1.1 < p₁.1.2 := p₁.2.1
          have hlt2 : p₂.1.1 < p₂.1.2 := p₂.2.1
          rw [hx₁.symm.trans hx₂, hy] at hlt1
          exact lt_asymm hlt1 hlt2
      | legR p₁ =>
        simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
          Finset.mem_singleton, ArbHostV.clustV.injEq, reduceCtorEq, false_or] at hm₁
        rcases hm₁.1 with ⟨hx₁, hk₁⟩
        have hk₁' := neighborPort_of_heq H hx₁ p₁.2.2.symm hk₁
        cases e₂ with
        | clustE _ _ => exact False.elim hm₂.2
        | bridgeE _ => exact False.elim hm₂.2
        | legL p₂ =>
          simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
            Finset.mem_singleton, ArbHostV.clustV.injEq, reduceCtorEq, or_false] at hm₂
          rcases hm₂.1 with ⟨hx₂, hk₂⟩
          have hk₂' := neighborPort_of_heq H hx₂ p₂.2.2 hk₂
          have hy : p₁.1.1 = p₂.1.2 :=
            neighborPort_injective H x (hx₁ ▸ p₁.2.2.symm) (hx₂ ▸ p₂.2.2) (hk₁'.symm.trans hk₂')
          exfalso
          have hlt1 : p₁.1.1 < p₁.1.2 := p₁.2.1
          have hlt2 : p₂.1.1 < p₂.1.2 := p₂.2.1
          rw [hx₁.symm.trans hx₂, hy] at hlt1
          exact lt_asymm hlt1 hlt2
        | legR p₂ =>
          simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert,
            Finset.mem_singleton, ArbHostV.clustV.injEq, reduceCtorEq, false_or] at hm₂
          rcases hm₂.1 with ⟨hx₂, hk₂⟩
          have hk₂' := neighborPort_of_heq H hx₂ p₂.2.2.symm hk₂
          have hy : p₁.1.1 = p₂.1.1 :=
            neighborPort_injective H x (hx₁ ▸ p₁.2.2.symm) (hx₂ ▸ p₂.2.2.symm)
              (hk₁'.symm.trans hk₂')
          exact congrArg ArbHostE.legR (Subtype.ext (Prod.ext hy (hx₁.symm.trans hx₂)))
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    omega

/-- Ordered pairs of vertex-disjoint host edges `(e₁, e₂)` indexing LLL bad events. -/
private abbrev ArbHostBadPair {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :=
  { pair : ArbHostE H × ArbHostE H // Disjoint (arbHostEndpts pair.1) (arbHostEndpts pair.2) }

private noncomputable def arbHostDep {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (idx : ArbHostBadPair H) : Finset (ArbHostBadPair H) :=
  Finset.univ.filter (fun idx' : ArbHostBadPair H =>
    ¬ Disjoint (arbHostEndpts idx.1.1 ∪ arbHostEndpts idx.1.2)
      (arbHostEndpts idx'.1.1 ∪ arbHostEndpts idx'.1.2))

private theorem card_arbHostDep_le {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (idx : ArbHostBadPair H) :
    (arbHostDep H idx).card ≤ 120 * (h + H.edgeFinset.card) := by
  classical
  let A : Finset (ArbHostV H) := arbHostEndpts idx.1.1 ∪ arbHostEndpts idx.1.2
  have hA_card : A.card ≤ 4 := by
    have h1 : (arbHostEndpts idx.1.1).card ≤ 2 := by
      unfold arbHostEndpts; exact (Finset.card_insert_le _ _).trans (by simp)
    have h2 : (arbHostEndpts idx.1.2).card ≤ 2 := by
      unfold arbHostEndpts; exact (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_union_le _ _).trans (by omega)
  let touchE : Finset (ArbHostE H) :=
    A.biUnion (fun v => Finset.univ.filter (fun e : ArbHostE H => v ∈ arbHostEndpts e))
  have htouch_card : touchE.card ≤ 12 := by
    calc
      touchE.card ≤ ∑ v ∈ A,
          (Finset.univ.filter (fun e : ArbHostE H => v ∈ arbHostEndpts e)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A, 3 := Finset.sum_le_sum fun v _ => arbHostDeg_le_three H v
      _ = A.card * 3 := by simp
      _ ≤ 12 := by omega
  let rawPairs : Finset (ArbHostE H × ArbHostE H) :=
    (touchE ×ˢ (Finset.univ : Finset (ArbHostE H))) ∪
      ((Finset.univ : Finset (ArbHostE H)) ×ˢ touchE)
  have hmap : (arbHostDep H idx).card ≤ rawPairs.card := by
    refine Finset.card_le_card_of_injOn (fun x : ArbHostBadPair H => x.1) ?_
      (fun a _ b _ hab => Subtype.ext hab)
    intro idx' hidx'
    have hnd := (Finset.mem_filter.mp hidx').2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvA, hvB⟩ := hnd
    simp only [rawPairs, Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
      and_true, true_and]
    rcases Finset.mem_union.mp hvB with hv1 | hv2
    · left
      exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
    · right
      exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
  have hraw : rawPairs.card ≤ 24 * Fintype.card (ArbHostE H) := by
    have h1 : rawPairs.card ≤
        (touchE ×ˢ (Finset.univ : Finset (ArbHostE H))).card +
          ((Finset.univ : Finset (ArbHostE H)) ×ˢ touchE).card :=
      Finset.card_union_le _ _
    simp only [Finset.card_product, Finset.card_univ] at h1
    have h2 : touchE.card * Fintype.card (ArbHostE H) ≤ 12 * Fintype.card (ArbHostE H) :=
      Nat.mul_le_mul_right _ htouch_card
    have h3 : Fintype.card (ArbHostE H) * touchE.card ≤ Fintype.card (ArbHostE H) * 12 :=
      Nat.mul_le_mul_left _ htouch_card
    omega
  have hE := card_arbHostE_le H
  omega

open Classical in
private noncomputable def arbClusterEdges {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (x : Fin h) : Finset (ArbHostE H) :=
  Finset.univ.filter fun e =>
    match e with
    | ArbHostE.clustE y _ => y = x
    | ArbHostE.legL p => p.1.1 = x
    | ArbHostE.bridgeE _ => False
    | ArbHostE.legR p => p.1.2 = x

private def arbHostVertOwner {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] :
    ArbHostV H → Fin h
  | ArbHostV.clustV x _ => x
  | ArbHostV.midL p => p.1.1
  | ArbHostV.midR p => p.1.2

private theorem arbHostVertOwner_of_clusterEdges {h : ℕ} {H : SimpleGraph (Fin h)}
    [DecidableRel H.Adj] {x : Fin h} {e : ArbHostE H}
    (he : e ∈ arbClusterEdges H x) {v : ArbHostV H} (hv : v ∈ arbHostEndpts e) :
    arbHostVertOwner v = x := by
  classical
  have hm := (Finset.mem_filter.mp he).2
  simp only [arbHostEndpts, Finset.mem_insert, Finset.mem_singleton] at hv
  cases e with
  | clustE y k =>
    rcases hv with rfl | rfl <;> simpa [arbHostSrc, arbHostDst, arbHostVertOwner] using hm
  | legL p =>
    rcases hv with rfl | rfl <;> simpa [arbHostSrc, arbHostDst, arbHostVertOwner] using hm
  | bridgeE p => exact False.elim hm
  | legR p =>
    rcases hv with rfl | rfl <;> simpa [arbHostSrc, arbHostDst, arbHostVertOwner] using hm

private theorem arbClusterEdges_disjoint_endpts {h : ℕ} {H : SimpleGraph (Fin h)}
    [DecidableRel H.Adj] {x y : Fin h} (hxy : x ≠ y)
    {e₁ e₂ : ArbHostE H} (h1 : e₁ ∈ arbClusterEdges H x) (h2 : e₂ ∈ arbClusterEdges H y) :
    Disjoint (arbHostEndpts e₁) (arbHostEndpts e₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have o1 := arbHostVertOwner_of_clusterEdges h1 hv1
  have o2 := arbHostVertOwner_of_clusterEdges h2 hv2
  exact hxy (o1.symm.trans o2)

private theorem arbBridge_disjoint_clusterEdges {h : ℕ} {H : SimpleGraph (Fin h)}
    [DecidableRel H.Adj] {p : EdgePair H} {k : Fin h}
    (hk1 : k ≠ p.1.1) (hk2 : k ≠ p.1.2) {e : ArbHostE H} (he : e ∈ arbClusterEdges H k) :
    Disjoint (arbHostEndpts (ArbHostE.bridgeE p)) (arbHostEndpts e) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have ok := arbHostVertOwner_of_clusterEdges he hv2
  simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert, Finset.mem_singleton] at hv1
  rcases hv1 with rfl | rfl
  · exact hk1 ok.symm
  · exact hk2 ok.symm

private theorem arbBridge_disjoint_bridge {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {p q : EdgePair H} (hpq : p ≠ q) :
    Disjoint (arbHostEndpts (ArbHostE.bridgeE p)) (arbHostEndpts (ArbHostE.bridgeE q)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert, Finset.mem_singleton] at hv1
  simp only [arbHostEndpts, arbHostSrc, arbHostDst, Finset.mem_insert, Finset.mem_singleton] at hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h' | h'
  · exact hpq (ArbHostV.midL.inj h')
  · cases h'
  · cases h'
  · exact hpq (ArbHostV.midR.inj h')

/-- **Arbitrary-`H` Model Extraction from a Good Host Routing**:
if `V : ArbHostV H → Fin n` and paths `P e : Γ.Path (V (arbHostSrc e)) (V (arbHostDst e))`
are pairwise disjoint and non-adjacent for all vertex-disjoint host edges `(e₁, e₂)`, then
`H` is an induced minor of `Γ`. -/
private theorem arb_model_from_good_routing {h n : ℕ} {H : SimpleGraph (Fin h)}
    [DecidableRel H.Adj] {Γ : SimpleGraph (Fin n)}
    (V : ArbHostV H → Fin n)
    (P : ∀ e : ArbHostE H, Γ.Path (V (arbHostSrc e)) (V (arbHostDst e)))
    (hgood : ∀ e₁ e₂ : ArbHostE H, Disjoint (arbHostEndpts e₁) (arbHostEndpts e₂) →
      ∀ u ∈ (P e₁).1.support, ∀ v ∈ (P e₂).1.support, u ≠ v ∧ ¬ Γ.Adj u v) :
    IsInducedMinorOf H Γ := by
  classical
  let B : Fin h → Finset (Fin n) := fun x =>
    (arbClusterEdges H x).biUnion (fun e => (P e).1.support.toFinset)
  have hwalk_sub_reach : ∀ {S : Finset (Fin n)} {s t : Fin n} (q : Γ.Walk s t),
      (∀ z ∈ q.support, z ∈ S) →
      ∀ (hs : s ∈ S) (ht : t ∈ S),
        (Γ.induce {v : Fin n | v ∈ S}).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
    intro S s t q
    induction q with
    | nil => intro _ hs ht; exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab q' ih =>
      intro hsub ha ht
      have hb : b ∈ S :=
        hsub b (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem a q'.start_mem_support)
      have hstep : (Γ.induce {v : Fin n | v ∈ S}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hstep.reachable.trans (ih (fun z hz =>
        hsub z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)) hb ht)
  have hclustV_mem : ∀ (x : Fin h) (k : Fin (clustSz H x)), V (ArbHostV.clustV x k) ∈ B x := by
    intro x k
    have hsz : 2 ≤ clustSz H x := two_le_clustSz H x
    by_cases hk : k.val < clustSz H x - 1
    · let e := ArbHostE.clustE x ⟨k.val, hk⟩
      have he : e ∈ arbClusterEdges H x := by simp [arbClusterEdges, e]
      refine Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr ?_⟩
      have hsrc : arbHostSrc e = ArbHostV.clustV x k := by simp [arbHostSrc, e]
      rw [← hsrc]; exact (P e).1.start_mem_support
    · have hkpos : 0 < k.val := by omega
      let e : ArbHostE H := ArbHostE.clustE x ⟨k.val - 1, by omega⟩
      have he : e ∈ arbClusterEdges H x := by simp [arbClusterEdges, e]
      refine Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr ?_⟩
      have hdst : arbHostDst e = ArbHostV.clustV x k := by
        simp only [arbHostDst, e]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [← hdst]; exact (P e).1.end_mem_support
  have hB_ne : ∀ x : Fin h, (B x).Nonempty := fun x =>
    ⟨V (ArbHostV.clustV x ⟨0, by have := two_le_clustSz H x; omega⟩),
      hclustV_mem x ⟨0, by have := two_le_clustSz H x; omega⟩⟩
  have hB_conn : ∀ x : Fin h, (Γ.induce {v : Fin n | v ∈ B x}).Connected := by
    intro x
    have hsz : 2 ≤ clustSz H x := two_le_clustSz H x
    let base : {v : Fin n // v ∈ B x} := ⟨V (ArbHostV.clustV x ⟨0, by omega⟩), hclustV_mem x _⟩
    have hreach_k : ∀ m : ℕ, ∀ (hm : m < clustSz H x),
        (Γ.induce {v : Fin n | v ∈ B x}).Reachable base
          ⟨V (ArbHostV.clustV x ⟨m, hm⟩), hclustV_mem x ⟨m, hm⟩⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hm' : m < clustSz H x := by omega
        let e : ArbHostE H := ArbHostE.clustE x ⟨m, by omega⟩
        have he : e ∈ arbClusterEdges H x := by simp [arbClusterEdges, e]
        have hsub : ∀ z ∈ (P e).1.support, z ∈ B x := fun z hz =>
          Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr hz⟩
        have hstep :=
          hwalk_sub_reach (P e).1 hsub (hclustV_mem x ⟨m, hm'⟩) (hclustV_mem x ⟨m + 1, hm⟩)
        exact (ih hm').trans hstep
    have hreach_all : ∀ a : {v : Fin n // v ∈ B x},
        (Γ.induce {v : Fin n | v ∈ B x}).Reachable base a := by
      intro a
      obtain ⟨e, he, ha_supp⟩ := Finset.mem_biUnion.mp a.2
      have ha_list : a.1 ∈ (P e).1.support := List.mem_toFinset.mp ha_supp
      have hsub : ∀ z ∈ (P e).1.support, z ∈ B x := fun z hz =>
        Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr hz⟩
      have hhm := (Finset.mem_filter.mp he).2
      cases e with
      | clustE y k =>
        dsimp only at hhm; subst hhm
        have hq := hwalk_sub_reach ((P (ArbHostE.clustE y k)).1.takeUntil a.1 ha_list)
          (fun z hz => hsub z ((P _).1.support_takeUntil_subset_support ha_list hz))
          (hclustV_mem y ⟨k.val, by omega⟩) a.2
        exact (hreach_k k.val (by omega)).trans hq
      | legL p =>
        dsimp only at hhm; subst hhm
        let pk := neighborPort H p.1.1 p.1.2 p.2.2
        have hq := hwalk_sub_reach ((P (ArbHostE.legL p)).1.takeUntil a.1 ha_list)
          (fun z hz => hsub z ((P _).1.support_takeUntil_subset_support ha_list hz))
          (hclustV_mem p.1.1 pk) a.2
        exact (hreach_k pk.val pk.isLt).trans hq
      | bridgeE p => exact False.elim hhm
      | legR p =>
        dsimp only at hhm; subst hhm
        let pk := neighborPort H p.1.2 p.1.1 p.2.2.symm
        have hq := hwalk_sub_reach ((P (ArbHostE.legR p)).1.dropUntil a.1 ha_list)
          (fun z hz => hsub z ((P _).1.support_dropUntil_subset_support ha_list hz))
          a.2 (hclustV_mem p.1.2 pk)
        exact (hreach_k pk.val pk.isLt).trans hq.symm
    exact @SimpleGraph.Connected.mk _ _ (fun a b => (hreach_all a).symm.trans (hreach_all b)) ⟨base⟩
  have hBB_sep : ∀ x y : Fin h, x ≠ y →
      Disjoint (B x) (B y) ∧ ∀ u ∈ B x, ∀ v ∈ B y, ¬ Γ.Adj u v := by
    intro x y hxy
    have hboth : ∀ u ∈ B x, ∀ v ∈ B y, u ≠ v ∧ ¬ Γ.Adj u v := by
      intro u hu v hv
      obtain ⟨e₁, he₁, hu₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨e₂, he₂, hv₂⟩ := Finset.mem_biUnion.mp hv
      exact hgood e₁ e₂ (arbClusterEdges_disjoint_endpts hxy he₁ he₂) u
        (List.mem_toFinset.mp hu₁) v (List.mem_toFinset.mp hv₂)
    refine ⟨Finset.disjoint_left.mpr fun u hux huy => (hboth u hux u huy).1 rfl,
      fun u hu v hv => (hboth u hu v hv).2⟩
  have hexE : ∀ p : EdgePair H,
      ∃ S : Finset (Fin n),
        S.Nonempty ∧
        S ⊆ (P (ArbHostE.bridgeE p)).1.support.toFinset ∧
        Disjoint S (B p.1.1) ∧
        Disjoint S (B p.1.2) ∧
        (Γ.induce {v : Fin n | v ∈ S}).Connected ∧
        (∃ u ∈ B p.1.1, ∃ v ∈ S, Γ.Adj u v) ∧
        (∃ u ∈ B p.1.2, ∃ v ∈ S, Γ.Adj u v) := by
    intro p
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2.1
    have hsep := hBB_sep p.1.1 p.1.2 hne
    have hstart : V (ArbHostV.midL p) ∈ B p.1.1 := by
      have he : ArbHostE.legL p ∈ arbClusterEdges H p.1.1 := by simp [arbClusterEdges]
      exact Finset.mem_biUnion.mpr ⟨ArbHostE.legL p, he,
        List.mem_toFinset.mpr (P (ArbHostE.legL p)).1.end_mem_support⟩
    have hend : V (ArbHostV.midR p) ∈ B p.1.2 := by
      have he : ArbHostE.legR p ∈ arbClusterEdges H p.1.2 := by simp [arbClusterEdges]
      exact Finset.mem_biUnion.mpr ⟨ArbHostE.legR p, he,
        List.mem_toFinset.mpr (P (ArbHostE.legR p)).1.start_mem_support⟩
    exact arb_extract_minimal_bridge_subpath hsep.1 hsep.2 (P (ArbHostE.bridgeE p)).1 hstart hend
  let E : EdgePair H → Finset (Fin n) := fun p => Classical.choose (hexE p)
  have hE_spec : ∀ p : EdgePair H,
      (E p).Nonempty ∧
      E p ⊆ (P (ArbHostE.bridgeE p)).1.support.toFinset ∧
      Disjoint (E p) (B p.1.1) ∧
      Disjoint (E p) (B p.1.2) ∧
      (Γ.induce {v : Fin n | v ∈ E p}).Connected ∧
      (∃ u ∈ B p.1.1, ∃ v ∈ E p, Γ.Adj u v) ∧
      (∃ u ∈ B p.1.2, ∃ v ∈ E p, Γ.Adj u v) := fun p => Classical.choose_spec (hexE p)
  refine isInducedMinorOf_of_subdiv1_parts B E hB_ne hB_conn
    (fun p => (hE_spec p).2.2.2.2.1) (fun x y hxy => (hBB_sep x y hxy).1) ?_ ?_
    (fun x y hxy => (hBB_sep x y hxy).2) ?_ ?_
  · intro p q hpq
    rw [Finset.disjoint_left]; intro u hup huq
    have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hup)
    have h2 := List.mem_toFinset.mp ((hE_spec q).2.1 huq)
    exact (hgood (ArbHostE.bridgeE p) (ArbHostE.bridgeE q)
      (arbBridge_disjoint_bridge hpq) u h1 u h2).1 rfl
  · intro x p
    by_cases hx1 : x = p.1.1
    · subst hx1; exact (hE_spec p).2.2.1.symm
    · by_cases hx2 : x = p.1.2
      · subst hx2; exact (hE_spec p).2.2.2.1.symm
      · rw [Finset.disjoint_left]; intro u hux hup
        obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hux
        have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hup)
        have h2 := List.mem_toFinset.mp hue
        exact (hgood (ArbHostE.bridgeE p) e
          (arbBridge_disjoint_clusterEdges hx1 hx2 he) u h1 u h2).1 rfl
  · intro p q hpq u hup v hvq
    have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hup)
    have h2 := List.mem_toFinset.mp ((hE_spec q).2.1 hvq)
    exact (hgood (ArbHostE.bridgeE p) (ArbHostE.bridgeE q)
      (arbBridge_disjoint_bridge hpq) u h1 v h2).2
  · intro x p
    constructor
    · rintro ⟨u, hux, v, hvp, huv⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hux
      have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hvp)
      have h2 := List.mem_toFinset.mp hue
      exact (hgood (ArbHostE.bridgeE p) e (arbBridge_disjoint_clusterEdges hnot.1 hnot.2 he)
        v h1 u h2).2 huv.symm
    · rintro (rfl | rfl)
      · exact (hE_spec p).2.2.2.2.2.1
      · exact (hE_spec p).2.2.2.2.2.2

end SubcubicHost

/-! ## Section 3: Arbitrary-`H` KL24 LLL Concurrent-Flow Obstruction & Spread Lengths -/

/-- Type of concurrent flows on `Γ`: assigns a real weight to every simple `(s, t)`-path. -/
abbrev ConcurrentFlowType {n : ℕ} (Γ : SimpleGraph (Fin n)) :=
  ∀ s t : Fin n, Γ.Path s t → ℝ

open Classical in
/-- The compact convex simplex of valid concurrent flows on `Γ`. -/
def ConcurrentFlowSimplex {n : ℕ} (Γ : SimpleGraph (Fin n)) : Set (ConcurrentFlowType Γ) :=
  { F | (∀ s t p, 0 ≤ F s t p) ∧ (∀ s t, ∑ p : Γ.Path s t, F s t p = 1) }

open Classical in
/-- Vertex congestion `ν_F(v)` of a concurrent flow `F` under demand measure `μ`. -/
noncomputable def concurrentFlowCong {n : ℕ} {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    (F : ConcurrentFlowType Γ) (v : Fin n) : ℝ :=
  ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
    ∑ p : Γ.Path s t, F s t p * (if v ∈ p.1.support then (1 : ℝ) else 0)

open Classical in
theorem concurrentFlowCong_nonneg {n : ℕ} {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ) (v : Fin n) :
    0 ≤ concurrentFlowCong μ F v :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (le_of_lt (μ.pos s)) (le_of_lt (μ.pos t)))
      (Finset.sum_nonneg fun p _ => mul_nonneg (hF.1 s t p) (by split_ifs <;> norm_num))

section ArbConcurrentFlow

private abbrev ArbHostSample {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    {n : ℕ} (Γ : SimpleGraph (Fin n)) :=
  Σ V : ArbHostV H → Fin n, ∀ e : ArbHostE H, Γ.Path (V (arbHostSrc e)) (V (arbHostDst e))

private noncomputable def arbHostProb {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n) (F : ConcurrentFlowType Γ)
    (ω : ArbHostSample H Γ) : ℝ :=
  (∏ a : ArbHostV H, μ (ω.1 a)) *
    (∏ e : ArbHostE H, F (ω.1 (arbHostSrc e)) (ω.1 (arbHostDst e)) (ω.2 e))

private theorem arbHostProb_nonneg {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ)
    (ω : ArbHostSample H Γ) : 0 ≤ arbHostProb μ F ω :=
  mul_nonneg (Finset.prod_nonneg fun a _ => le_of_lt (μ.pos (ω.1 a)))
    (Finset.prod_nonneg fun e _ => hF.1 _ _ (ω.2 e))

private theorem arb_sum_pi_split_subset {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (E : Finset α) (g : (∀ a : α, β a) → ℝ) :
    ∑ f : (∀ a : α, β a), g f =
      ∑ f₁ : (∀ a : E, β a.1), ∑ f₂ : (∀ a : {a : α // a ∉ E}, β a.1),
        g (fun a => if ha : a ∈ E then f₁ ⟨a, ha⟩ else f₂ ⟨a, ha⟩) := by
  let e : (∀ a : α, β a) ≃ (∀ a : E, β a.1) × (∀ a : {a : α // a ∉ E}, β a.1) :=
    { toFun := fun f => (fun a => f a.1, fun a => f a.1)
      invFun := fun p a => if ha : a ∈ E then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
      left_inv := fun f => by funext a; by_cases ha : a ∈ E <;> simp [ha]
      right_inv := fun ⟨f₁, f₂⟩ => by
        ext ⟨a, ha⟩
        · simp [ha]
        · simp [ha] }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e g _ (fun f => by
    congr 1; funext a; by_cases ha : a ∈ E <;> simp [e, ha])

open Classical in
private theorem arb_sum_paths_restrict {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ)
    (V : ArbHostV H → Fin n) (E : Finset (ArbHostE H))
    (φ : (∀ e : E, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) → ℝ) :
    ∑ P : (∀ e : ArbHostE H, Γ.Path (V (arbHostSrc e)) (V (arbHostDst e))),
      (∏ e : ArbHostE H, F (V (arbHostSrc e)) (V (arbHostDst e)) (P e)) * φ (fun e => P e.1) =
    ∑ P₁ : (∀ e : E, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
      (∏ e : E, F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₁ e)) * φ P₁ := by
  classical
  rw [arb_sum_pi_split_subset E]
  apply Finset.sum_congr rfl; intro P₁ _
  have hprod : ∀ P₂ :
      (∀ e : {e : ArbHostE H // e ∉ E}, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
      (∏ e : ArbHostE H, F (V (arbHostSrc e)) (V (arbHostDst e))
        (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩)) *
      φ (fun e => if he : e.1 ∈ E then P₁ ⟨e.1, he⟩ else P₂ ⟨e.1, he⟩) =
      ((∏ e : E, F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₁ e)) * φ P₁) *
        (∏ e : {e : ArbHostE H // e ∉ E},
          F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₂ e)) := by
    intro P₂
    have hφ : (fun e : E => if he : e.1 ∈ E then P₁ ⟨e.1, he⟩ else P₂ ⟨e.1, he⟩) = P₁ := by
      funext e; simp [e.2]
    rw [hφ]
    have hsplit : ∏ e : ArbHostE H, F (V (arbHostSrc e)) (V (arbHostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩) =
        (∏ e ∈ E, F (V (arbHostSrc e)) (V (arbHostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩)) *
        (∏ e ∈ Finset.univ \ E, F (V (arbHostSrc e)) (V (arbHostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ E)]
    have h1 : ∏ e ∈ E, F (V (arbHostSrc e)) (V (arbHostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩) =
        ∏ e : E, F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₁ e) := by
      rw [← Finset.prod_attach E, Finset.univ_eq_attach]
      exact Finset.prod_congr rfl fun e _ => by simp [e.2]
    have h2 : ∏ e ∈ Finset.univ \ E, F (V (arbHostSrc e)) (V (arbHostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩) =
        ∏ e : {e : ArbHostE H // e ∉ E},
          F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₂ e) := by
      rw [← Finset.prod_coe_sort (Finset.univ \ E)]
      refine Fintype.prod_equiv
        ({ toFun := fun e => ⟨e.1, (Finset.mem_sdiff.mp e.2).2⟩
           invFun := fun e => ⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } :
          {e : ArbHostE H // e ∈ Finset.univ \ E} ≃ {e : ArbHostE H // e ∉ E}) _ _ ?_
      intro e; simp [(Finset.mem_sdiff.mp e.2).2]
    rw [hsplit, h1, h2]; ring
  rw [Finset.sum_congr rfl (fun P₂ _ => hprod P₂), ← Finset.mul_sum]
  have hsum1 : ∑ P₂ :
      (∀ e : {e : ArbHostE H // e ∉ E}, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
      ∏ e : {e : ArbHostE H // e ∉ E},
        F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₂ e) = 1 := by
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_one; intro e _
    exact hF.2 (V (arbHostSrc e.1)) (V (arbHostDst e.1))
  rw [hsum1, mul_one]

open Classical in
private theorem arbHostProb_sum_eq_one {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ) :
    ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω = 1 := by
  classical
  rw [Fintype.sum_sigma]
  have hinner : ∀ V : ArbHostV H → Fin n,
      ∑ P : (∀ e : ArbHostE H, Γ.Path (V (arbHostSrc e)) (V (arbHostDst e))),
        arbHostProb μ F ⟨V, P⟩ = ∏ a : ArbHostV H, μ (V a) := by
    intro V
    unfold arbHostProb
    dsimp only
    rw [← Finset.mul_sum, ← Fintype.prod_sum, Finset.prod_eq_one (fun e _ => hF.2 _ _), mul_one]
  rw [Finset.sum_congr rfl (fun V _ => hinner V), ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one

open Classical in
private theorem arbHostProb_expect_mul_of_disjoint {h n : ℕ} {H : SimpleGraph (Fin h)}
    [DecidableRel H.Adj] {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ)
    (A : Finset (ArbHostV H)) (E₁ E₂ : Finset (ArbHostE H))
    (hE₁ : ∀ e ∈ E₁, arbHostSrc e ∈ A ∧ arbHostDst e ∈ A)
    (hE₂ : ∀ e ∈ E₂, arbHostSrc e ∉ A ∧ arbHostDst e ∉ A)
    (φ₁ φ₂ : ArbHostSample H Γ → ℝ)
    (hφ₁ : ∀ ω ω' : ArbHostSample H Γ,
      (∀ e ∈ E₁, (ω.2 e).1.support = (ω'.2 e).1.support) → φ₁ ω = φ₁ ω')
    (hφ₂ : ∀ ω ω' : ArbHostSample H Γ,
      (∀ e ∈ E₂, (ω.2 e).1.support = (ω'.2 e).1.support) → φ₂ ω = φ₂ ω') :
    (∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * (φ₁ ω * φ₂ ω)) =
      (∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * φ₁ ω) *
        (∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * φ₂ ω) := by
  classical
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (hE₂ e h2).1 (hE₁ e h1).1
  let ψ₁ : (E₁ → List (Fin n)) → ℝ := fun L =>
    if h : ∃ ω : ArbHostSample H Γ, ∀ e : E₁, (ω.2 e.1).1.support = L e then
      φ₁ (Classical.choose h)
    else 0
  let ψ₂ : (E₂ → List (Fin n)) → ℝ := fun L =>
    if h : ∃ ω : ArbHostSample H Γ, ∀ e : E₂, (ω.2 e.1).1.support = L e then
      φ₂ (Classical.choose h)
    else 0
  have hψ₁ : ∀ ω : ArbHostSample H Γ, φ₁ ω = ψ₁ (fun e => (ω.2 e.1).1.support) := by
    intro ω
    have hex : ∃ ω' : ArbHostSample H Γ, ∀ e : E₁, (ω'.2 e.1).1.support = (ω.2 e.1).1.support :=
      ⟨ω, fun _ => rfl⟩
    dsimp only [ψ₁]; rw [dif_pos hex]
    exact hφ₁ ω (Classical.choose hex) (fun e he => (Classical.choose_spec hex ⟨e, he⟩).symm)
  have hψ₂ : ∀ ω : ArbHostSample H Γ, φ₂ ω = ψ₂ (fun e => (ω.2 e.1).1.support) := by
    intro ω
    have hex : ∃ ω' : ArbHostSample H Γ, ∀ e : E₂, (ω'.2 e.1).1.support = (ω.2 e.1).1.support :=
      ⟨ω, fun _ => rfl⟩
    dsimp only [ψ₂]; rw [dif_pos hex]
    exact hφ₂ ω (Classical.choose hex) (fun e he => (Classical.choose_spec hex ⟨e, he⟩).symm)
  have hfactor : ∀ (g₁ : (E₁ → List (Fin n)) → ℝ) (g₂ : (E₂ → List (Fin n)) → ℝ),
      (∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
          (g₁ (fun e => (ω.2 e.1).1.support) * g₂ (fun e => (ω.2 e.1).1.support))) =
        (∑ VA : A → Fin n, (∏ a : A, μ (VA a)) *
          ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩)
              (VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩)),
            (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support)) *
        (∑ VB : {a : ArbHostV H // a ∉ A} → Fin n,
          (∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a)) *
          ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩)
              (VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩)),
            (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support)) := by
    intro g₁ g₂
    rw [Fintype.sum_sigma]
    have hinner : ∀ V : ArbHostV H → Fin n,
        (∑ P : (∀ e : ArbHostE H, Γ.Path (V (arbHostSrc e)) (V (arbHostDst e))),
          arbHostProb μ F ⟨V, P⟩ *
            (g₁ (fun e => (P e.1).1.support) * g₂ (fun e => (P e.1).1.support))) =
        (∏ a : ArbHostV H, μ (V a)) *
          ((∑ P₁ : (∀ e : E₁, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
              (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support)) *
           (∑ P₂ : (∀ e : E₂, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
              (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support))) := by
      intro V
      unfold arbHostProb
      have hpull : ∀ P : (∀ e : ArbHostE H, Γ.Path (V (arbHostSrc e)) (V (arbHostDst e))),
          (∏ a : ArbHostV H, μ (V a)) *
              (∏ e : ArbHostE H, F (V (arbHostSrc e)) (V (arbHostDst e)) (P e)) *
            (g₁ (fun e => (P e.1).1.support) * g₂ (fun e => (P e.1).1.support)) =
          (∏ a : ArbHostV H, μ (V a)) *
            ((∏ e : ArbHostE H, F (V (arbHostSrc e)) (V (arbHostDst e)) (P e)) *
              (g₁ (fun e => (P e.1).1.support) * g₂ (fun e => (P e.1).1.support))) :=
        fun _ => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      let φ12 : (∀ e : (E₁ ∪ E₂ : Finset (ArbHostE H)),
          Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) → ℝ := fun P12 =>
        g₁ (fun e => (P12 ⟨e.1, Finset.mem_union_left E₂ e.2⟩).1.support) *
        g₂ (fun e => (P12 ⟨e.1, Finset.mem_union_right E₁ e.2⟩).1.support)
      rw [arb_sum_paths_restrict hF V (E₁ ∪ E₂) φ12]
      let eSplit : (∀ e : (E₁ ∪ E₂ : Finset (ArbHostE H)),
            Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) ≃
          (∀ e : E₁, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) ×
          (∀ e : E₂, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) :=
        { toFun := fun P =>
            (fun e => P ⟨e.1, Finset.mem_union_left E₂ e.2⟩,
             fun e => P ⟨e.1, Finset.mem_union_right E₁ e.2⟩)
          invFun := fun ⟨P₁, P₂⟩ e =>
            if h1 : e.1 ∈ E₁ then P₁ ⟨e.1, h1⟩
            else P₂ ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h1⟩
          left_inv := fun P => by
            funext ⟨e, he⟩
            by_cases h1 : e ∈ E₁ <;> simp [h1]
          right_inv := fun ⟨P₁, P₂⟩ => by
            ext ⟨e, he⟩
            · simp [he]
            · have hnot : e ∉ E₁ := Finset.disjoint_right.mp hE_disj he
              simp [hnot] }
      rw [Fintype.sum_equiv eSplit _ (fun q =>
        ((∏ e : E₁, F _ _ (q.1 e)) * g₁ (fun e => (q.1 e).1.support)) *
        ((∏ e : E₂, F _ _ (q.2 e)) * g₂ (fun e => (q.2 e).1.support)))]
      · rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum]
      · intro P12
        have hprod_u : (∏ e : (E₁ ∪ E₂ : Finset (ArbHostE H)), F _ _ (P12 e)) =
            (∏ e : E₁, F _ _ (P12 ⟨e.1, Finset.mem_union_left E₂ e.2⟩)) *
            (∏ e : E₂, F _ _ (P12 ⟨e.1, Finset.mem_union_right E₁ e.2⟩)) := by
          let Fext : ArbHostE H → ℝ := fun e =>
            if he : e ∈ E₁ ∪ E₂ then F _ _ (P12 ⟨e, he⟩) else 1
          have hlhs : ∏ e : (E₁ ∪ E₂ : Finset (ArbHostE H)), F _ _ (P12 e) =
              ∏ e ∈ E₁ ∪ E₂, Fext e := by
            rw [← Finset.prod_attach (E₁ ∪ E₂), Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun e _ => by dsimp only [Fext]; rw [dif_pos e.2]
          have hr1 : ∏ e : E₁, F _ _ (P12 ⟨e.1, Finset.mem_union_left E₂ e.2⟩) =
              ∏ e ∈ E₁, Fext e := by
            rw [← Finset.prod_attach E₁, Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun e _ => by
              dsimp only [Fext]; rw [dif_pos (Finset.mem_union_left E₂ e.2)]
          have hr2 : ∏ e : E₂, F _ _ (P12 ⟨e.1, Finset.mem_union_right E₁ e.2⟩) =
              ∏ e ∈ E₂, Fext e := by
            rw [← Finset.prod_attach E₂, Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun e _ => by
              dsimp only [Fext]; rw [dif_pos (Finset.mem_union_right E₁ e.2)]
          rw [hlhs, hr1, hr2, Finset.prod_union hE_disj]
        simp only [φ12, eSplit, Equiv.coe_fn_mk]
        rw [hprod_u]; ring
    rw [Finset.sum_congr rfl (fun V _ => hinner V)]
    rw [arb_sum_pi_split_subset A, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro VA _
    apply Finset.sum_congr rfl; intro VB _
    let V : ArbHostV H → Fin n := fun a => if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩
    have hμ_split : (∏ a : ArbHostV H, μ (V a)) =
        (∏ a : A, μ (VA a)) * (∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a)) := by
      have h1 : ∏ a : ArbHostV H, μ (V a) =
          (∏ a ∈ A, μ (V a)) * (∏ a ∈ Finset.univ \ A, μ (V a)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ A)]
      have hA : ∏ a ∈ A, μ (V a) = ∏ a : A, μ (VA a) := by
        rw [← Finset.prod_attach A, Finset.univ_eq_attach]
        exact Finset.prod_congr rfl fun a _ => by simp [V, a.2]
      have hB : ∏ a ∈ Finset.univ \ A, μ (V a) = ∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a) := by
        rw [← Finset.prod_coe_sort (Finset.univ \ A)]
        refine Fintype.prod_equiv
          ({ toFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
             invFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl } :
            {a : ArbHostV H // a ∈ Finset.univ \ A} ≃ {a : ArbHostV H // a ∉ A}) _ _ ?_
        intro a; simp [V, (Finset.mem_sdiff.mp a.2).2]
      rw [h1, hA, hB]
    have hP1 : (∑ P₁ : (∀ e : E₁, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
          (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support)) =
        ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩)
            (VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩)),
          (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support) := by
      have hsrc : ∀ e : E₁, V (arbHostSrc e.1) = VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩ :=
        fun e => dif_pos (hE₁ e.1 e.2).1
      have hdst : ∀ e : E₁, V (arbHostDst e.1) = VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩ :=
        fun e => dif_pos (hE₁ e.1 e.2).2
      let castP : (∀ e : E₁, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) ≃
          (∀ e : E₁, Γ.Path (VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩)
            (VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩)) :=
        Equiv.piCongrRight fun e =>
          { toFun := fun p => ⟨p.1.copy (hsrc e) (hdst e), by simp [p.2]⟩
            invFun := fun p => ⟨p.1.copy (hsrc e).symm (hdst e).symm, by simp [p.2]⟩
            left_inv := fun p => Subtype.ext (by simp)
            right_inv := fun p => Subtype.ext (by simp) }
      refine Fintype.sum_equiv castP _ _ fun P₁ => ?_
      have hF_copy : ∀ {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Γ.Path u₁ v₁),
          F u₁ v₁ p = F u₂ v₂ ⟨p.1.copy hu hv, by simp [p.2]⟩ := by
        intro u₁ u₂ v₁ v₂ hu hv p; subst hu; subst hv; rfl
      have hF_eq : ∀ e : E₁,
          F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₁ e) =
            F (VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩) (VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩)
              (castP P₁ e) := fun e => hF_copy (hsrc e) (hdst e) (P₁ e)
      have hsupp : (fun e : E₁ => (P₁ e).1.support) = (fun e : E₁ => (castP P₁ e).1.support) := by
        funext e; simp [castP]
      rw [Finset.prod_congr rfl (fun e _ => hF_eq e), hsupp]
    have hP2 : (∑ P₂ : (∀ e : E₂, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))),
          (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support)) =
        ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩)
            (VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩)),
          (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support) := by
      have hsrc : ∀ e : E₂, V (arbHostSrc e.1) = VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩ :=
        fun e => dif_neg (hE₂ e.1 e.2).1
      have hdst : ∀ e : E₂, V (arbHostDst e.1) = VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩ :=
        fun e => dif_neg (hE₂ e.1 e.2).2
      let castP : (∀ e : E₂, Γ.Path (V (arbHostSrc e.1)) (V (arbHostDst e.1))) ≃
          (∀ e : E₂, Γ.Path (VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩)
            (VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩)) :=
        Equiv.piCongrRight fun e =>
          { toFun := fun p => ⟨p.1.copy (hsrc e) (hdst e), by simp [p.2]⟩
            invFun := fun p => ⟨p.1.copy (hsrc e).symm (hdst e).symm, by simp [p.2]⟩
            left_inv := fun p => Subtype.ext (by simp)
            right_inv := fun p => Subtype.ext (by simp) }
      refine Fintype.sum_equiv castP _ _ fun P₂ => ?_
      have hF_copy : ∀ {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Γ.Path u₁ v₁),
          F u₁ v₁ p = F u₂ v₂ ⟨p.1.copy hu hv, by simp [p.2]⟩ := by
        intro u₁ u₂ v₁ v₂ hu hv p; subst hu; subst hv; rfl
      have hF_eq : ∀ e : E₂,
          F (V (arbHostSrc e.1)) (V (arbHostDst e.1)) (P₂ e) =
            F (VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩) (VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩)
              (castP P₂ e) := fun e => hF_copy (hsrc e) (hdst e) (P₂ e)
      have hsupp : (fun e : E₂ => (P₂ e).1.support) = (fun e : E₂ => (castP P₂ e).1.support) := by
        funext e; simp [castP]
      rw [Finset.prod_congr rfl (fun e _ => hF_eq e), hsupp]
    change (∏ a : ArbHostV H, μ (V a)) * _ = _
    rw [hμ_split, hP1, hP2]; ring
  have hB1 : (∑ VB : {a : ArbHostV H // a ∉ A} → Fin n,
      (∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a)) *
      ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩)
          (VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩)),
        (∏ e : E₂, F _ _ (P₂ e)) * (1 : ℝ)) = 1 := by
    have hinner : ∀ VB : {a : ArbHostV H // a ∉ A} → Fin n,
        (∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨arbHostSrc e.1, (hE₂ e.1 e.2).1⟩)
            (VB ⟨arbHostDst e.1, (hE₂ e.1 e.2).2⟩)),
          (∏ e : E₂, F _ _ (P₂ e)) * (1 : ℝ)) = 1 := by
      intro VB
      simp only [mul_one]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun e _ => hF.2 _ _
    simp_rw [hinner, mul_one]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one
  have hA1 : (∑ VA : A → Fin n, (∏ a : A, μ (VA a)) *
      ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩)
          (VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩)),
        (∏ e : E₁, F _ _ (P₁ e)) * (1 : ℝ)) = 1 := by
    have hinner : ∀ VA : A → Fin n,
        (∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨arbHostSrc e.1, (hE₁ e.1 e.2).1⟩)
            (VA ⟨arbHostDst e.1, (hE₁ e.1 e.2).2⟩)),
          (∏ e : E₁, F _ _ (P₁ e)) * (1 : ℝ)) = 1 := by
      intro VA
      simp only [mul_one]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun e _ => hF.2 _ _
    simp_rw [hinner, mul_one]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one
  have h12 := hfactor ψ₁ ψ₂
  have h10 := hfactor ψ₁ (fun _ => 1)
  have h02 := hfactor (fun _ => 1) ψ₂
  rw [hB1, mul_one] at h10
  rw [hA1, one_mul] at h02
  simp only [mul_one] at h10
  simp only [one_mul] at h02
  have heq12 : ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * (φ₁ ω * φ₂ ω) =
      ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
        (ψ₁ (fun e => (ω.2 e.1).1.support) * ψ₂ (fun e => (ω.2 e.1).1.support)) :=
    Finset.sum_congr rfl fun ω _ => by rw [hψ₁ ω, hψ₂ ω]
  have heq1 : ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * φ₁ ω =
      ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * ψ₁ (fun e => (ω.2 e.1).1.support) :=
    Finset.sum_congr rfl fun ω _ => by rw [hψ₁ ω]
  have heq2 : ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * φ₂ ω =
      ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * ψ₂ (fun e => (ω.2 e.1).1.support) :=
    Finset.sum_congr rfl fun ω _ => by rw [hψ₂ ω]
  rw [heq12, heq1, heq2, h12, h10, h02]

open Classical in
private theorem arbHostProb_hit_single_edge {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ)
    (e : ArbHostE H) (v : Fin n) :
    ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
        (if v ∈ (ω.2 e).1.support then (1 : ℝ) else 0) =
      concurrentFlowCong μ F v := by
  classical
  let A : Finset (ArbHostV H) := arbHostEndpts e
  have hne : arbHostSrc e ≠ arbHostDst e := arbHostSrc_ne_arbHostDst e
  rw [Fintype.sum_sigma]
  have hinner : ∀ V : ArbHostV H → Fin n,
      ∑ P : (∀ e' : ArbHostE H, Γ.Path (V (arbHostSrc e')) (V (arbHostDst e'))),
        arbHostProb μ F ⟨V, P⟩ * (if v ∈ (P e).1.support then (1 : ℝ) else 0) =
      (∏ a : ArbHostV H, μ (V a)) *
        ∑ p : Γ.Path (V (arbHostSrc e)) (V (arbHostDst e)),
          F (V (arbHostSrc e)) (V (arbHostDst e)) p * (if v ∈ p.1.support then (1 : ℝ) else 0) := by
    intro V
    unfold arbHostProb
    have hpull : ∀ P : (∀ e' : ArbHostE H, Γ.Path (V (arbHostSrc e')) (V (arbHostDst e'))),
        (∏ a : ArbHostV H, μ (V a)) * (∏ e' : ArbHostE H, F _ _ (P e')) *
          (if v ∈ (P e).1.support then (1 : ℝ) else 0) =
        (∏ a : ArbHostV H, μ (V a)) *
          ((∏ e' : ArbHostE H, F _ _ (P e')) *
            (if v ∈ (P e).1.support then (1 : ℝ) else 0)) :=
      fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    let φ : (∀ e' : ({e} : Finset (ArbHostE H)),
        Γ.Path (V (arbHostSrc e'.1)) (V (arbHostDst e'.1))) → ℝ :=
      fun P₁ => if v ∈ (P₁ ⟨e, Finset.mem_singleton_self e⟩).1.support then (1 : ℝ) else 0
    rw [arb_sum_paths_restrict hF V {e} φ]
    let eSing : (∀ e' : ({e} : Finset (ArbHostE H)),
          Γ.Path (V (arbHostSrc e'.1)) (V (arbHostDst e'.1))) ≃
        Γ.Path (V (arbHostSrc e)) (V (arbHostDst e)) :=
      { toFun := fun P₁ => P₁ ⟨e, Finset.mem_singleton_self e⟩
        invFun := fun p e' =>
          have he' : e'.1 = e := Finset.mem_singleton.mp e'.2
          ⟨p.1.copy (by rw [he']) (by rw [he']), by simp [p.2]⟩
        left_inv := fun P₁ => by
          funext ⟨e', he'⟩
          have hEq : e' = e := Finset.mem_singleton.mp he'
          subst hEq; rfl
        right_inv := fun p => Subtype.ext (by simp) }
    refine Fintype.sum_equiv eSing _ _ fun P₁ => ?_
    have hprod : ∏ e' : ({e} : Finset (ArbHostE H)), F _ _ (P₁ e') =
        F (V (arbHostSrc e)) (V (arbHostDst e)) (P₁ ⟨e, Finset.mem_singleton_self e⟩) := by
      rw [Finset.prod_eq_single ⟨e, Finset.mem_singleton_self e⟩]
      · intro e' _ hne'; exact absurd (Subtype.ext (Finset.mem_singleton.mp e'.2)) hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod]; rfl
  rw [Finset.sum_congr rfl (fun V _ => hinner V), arb_sum_pi_split_subset A]
  have hsumB : ∀ VA : A → Fin n,
      ∑ VB : {a : ArbHostV H // a ∉ A} → Fin n,
        (∏ a : ArbHostV H, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) *
          ∑ p : Γ.Path (if ha : arbHostSrc e ∈ A then VA ⟨arbHostSrc e, ha⟩
                else VB ⟨arbHostSrc e, ha⟩)
              (if ha : arbHostDst e ∈ A then VA ⟨arbHostDst e, ha⟩
                else VB ⟨arbHostDst e, ha⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0) =
      (∏ a : A, μ (VA a)) *
        ∑ p : Γ.Path (VA ⟨arbHostSrc e, Finset.mem_insert_self _ _⟩)
            (VA ⟨arbHostDst e, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
          F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0) := by
    intro VA
    have hsrcA : arbHostSrc e ∈ A := Finset.mem_insert_self _ _
    have hdstA : arbHostDst e ∈ A := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hterm : ∀ VB : {a : ArbHostV H // a ∉ A} → Fin n,
        (∏ a : ArbHostV H, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) *
          (∑ p : Γ.Path (if ha : arbHostSrc e ∈ A then VA ⟨arbHostSrc e, ha⟩
                else VB ⟨arbHostSrc e, ha⟩)
              (if ha : arbHostDst e ∈ A then VA ⟨arbHostDst e, ha⟩
                else VB ⟨arbHostDst e, ha⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0)) =
        (∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a)) *
          ((∏ a : A, μ (VA a)) *
            ∑ p : Γ.Path (VA ⟨arbHostSrc e, hsrcA⟩) (VA ⟨arbHostDst e, hdstA⟩),
              F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0)) := by
      intro VB
      have hμ_split : (∏ a : ArbHostV H, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) =
          (∏ a : A, μ (VA a)) * (∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a)) := by
        have h1 : ∏ a : ArbHostV H, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩) =
            (∏ a ∈ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) *
            (∏ a ∈ Finset.univ \ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ A)]
        have hA : ∏ a ∈ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩) =
            ∏ a : A, μ (VA a) := by
          rw [← Finset.prod_attach A, Finset.univ_eq_attach]
          exact Finset.prod_congr rfl fun a _ => by simp [a.2]
        have hB : ∏ a ∈ Finset.univ \ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩) =
            ∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a) := by
          rw [← Finset.prod_coe_sort (Finset.univ \ A)]
          refine Fintype.prod_equiv
            ({ toFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
               invFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
               left_inv := fun _ => rfl
               right_inv := fun _ => rfl } :
              {a : ArbHostV H // a ∈ Finset.univ \ A} ≃ {a : ArbHostV H // a ∉ A}) _ _ ?_
          intro a; simp [(Finset.mem_sdiff.mp a.2).2]
        rw [h1, hA, hB]
      have hsrc_eq : (if ha : arbHostSrc e ∈ A then VA ⟨arbHostSrc e, ha⟩
            else VB ⟨arbHostSrc e, ha⟩) =
          VA ⟨arbHostSrc e, hsrcA⟩ := dif_pos hsrcA
      have hdst_eq : (if ha : arbHostDst e ∈ A then VA ⟨arbHostDst e, ha⟩
            else VB ⟨arbHostDst e, ha⟩) =
          VA ⟨arbHostDst e, hdstA⟩ := dif_pos hdstA
      have hpath_eq :
          (∑ p : Γ.Path (if ha : arbHostSrc e ∈ A then VA ⟨arbHostSrc e, ha⟩
                else VB ⟨arbHostSrc e, ha⟩)
              (if ha : arbHostDst e ∈ A then VA ⟨arbHostDst e, ha⟩
                else VB ⟨arbHostDst e, ha⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0)) =
          ∑ p : Γ.Path (VA ⟨arbHostSrc e, hsrcA⟩) (VA ⟨arbHostDst e, hdstA⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0) := by
        let castP : Γ.Path (if ha : arbHostSrc e ∈ A then VA ⟨arbHostSrc e, ha⟩
                else VB ⟨arbHostSrc e, ha⟩)
              (if ha : arbHostDst e ∈ A then VA ⟨arbHostDst e, ha⟩
                else VB ⟨arbHostDst e, ha⟩) ≃
            Γ.Path (VA ⟨arbHostSrc e, hsrcA⟩) (VA ⟨arbHostDst e, hdstA⟩) :=
          { toFun := fun p => ⟨p.1.copy hsrc_eq hdst_eq, by simp [p.2]⟩
            invFun := fun p => ⟨p.1.copy hsrc_eq.symm hdst_eq.symm, by simp [p.2]⟩
            left_inv := fun p => Subtype.ext (by simp)
            right_inv := fun p => Subtype.ext (by simp) }
        have hF_copy : ∀ {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Γ.Path u₁ v₁),
            F u₁ v₁ p = F u₂ v₂ ⟨p.1.copy hu hv, by simp [p.2]⟩ := by
          intro u₁ u₂ v₁ v₂ hu hv p; subst hu; subst hv; rfl
        refine Fintype.sum_equiv castP _ _ fun p => ?_
        have h1 := hF_copy hsrc_eq hdst_eq p
        have h2 : (castP p).1.support = p.1.support := by simp [castP]
        rw [h1, h2]; rfl
      rw [hμ_split, hpath_eq]; ring
    rw [Finset.sum_congr rfl (fun VB _ => hterm VB), ← Finset.sum_mul]
    have hsum1 : ∑ VB : {a : ArbHostV H // a ∉ A} → Fin n,
        ∏ a : {a : ArbHostV H // a ∉ A}, μ (VB a) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one
    rw [hsum1, one_mul]
  rw [Finset.sum_congr rfl (fun VA _ => hsumB VA)]
  let sA : A := ⟨arbHostSrc e, Finset.mem_insert_self _ _⟩
  let dA : A := ⟨arbHostDst e, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hsd_ne : sA ≠ dA := fun h => hne (congrArg Subtype.val h)
  let ePair : (A → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun VA => (VA sA, VA dA)
      invFun := fun p a => if a = sA then p.1 else p.2
      left_inv := fun VA => by
        funext ⟨a, ha⟩
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp [sA]
        · have hEq : a = arbHostDst e := Finset.mem_singleton.mp ha'
          subst hEq
          have hne' : (⟨arbHostDst e, ha⟩ : A) ≠ sA := hsd_ne.symm
          simp [hne', dA]
      right_inv := fun ⟨s, t⟩ => by dsimp only; rw [if_pos rfl, if_neg hsd_ne.symm] }
  unfold concurrentFlowCong
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ePair _ _ fun VA => ?_
  have hprodA : ∏ a : A, μ (VA a) = μ (VA sA) * μ (VA dA) := by
    have hunivA : (Finset.univ : Finset A) = {sA, dA} := by
      ext ⟨a, ha⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Or.inl rfl
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp ha'))
    rw [hunivA, Finset.prod_pair hsd_ne]
  rw [hprodA]; rfl

open Classical in
/-- **Arbitrary-`H` Concurrent-Flow Congestion Lower Bound (Korhonen–Lokshtanov via LLL)**:
for EVERY finite simple graph `H : SimpleGraph (Fin h)`, `2 ≤ n`, connected
`Γ : SimpleGraph (Fin n)` excluding `H` as an induced minor, and probability measure `μ`, every
concurrent flow `F ∈ ConcurrentFlowSimplex Γ` satisfies
`1 / (1000 * (h + H.edgeFinset.card + 1)) < ∑ v, (deg Γ v : ℝ) * (concurrentFlowCong μ F v)²`. -/
theorem inducedMinorFree_concurrentFlow_congestion_lower_bound {h n : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] (hn : 2 ≤ n)
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    (hfree : IsInducedMinorFree H Γ) (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ) :
    1 / (1000 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1)) <
      ∑ v : Fin n, (deg Γ v : ℝ) * (concurrentFlowCong μ F v) ^ 2 := by
  classical
  by_contra hle
  push Not at hle
  set ν : Fin n → ℝ := concurrentFlowCong μ F
  set S : ℝ := ∑ v : Fin n, (deg Γ v : ℝ) * (ν v) ^ 2
  set p : ℝ := 2 * S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hp_nn : 0 ≤ p := by positivity
  have hdeg_ge1 : ∀ v : Fin n, (1 : ℝ) ≤ (deg Γ v : ℝ) := by
    intro v
    have hex : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [hv] at this⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    obtain ⟨w, hwv⟩ := hex
    obtain ⟨q⟩ := hconn v w
    cases q with
    | nil => exact absurd rfl hwv
    | @cons _ u _ hvu _ =>
      have hpos : 0 < deg Γ v := Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩⟩
      exact_mod_cast hpos
  let Bad : ArbHostBadPair H → Set (ArbHostSample H Γ) := fun idx =>
    { ω | ∃ u ∈ (ω.2 idx.1.1).1.support, ∃ w ∈ (ω.2 idx.1.2).1.support, u = w ∨ Γ.Adj u w }
  have hprob : ∀ idx : ArbHostBadPair H,
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), arbHostProb μ F ω) ≤ p := by
    intro idx
    let e₁ := idx.1.1
    let e₂ := idx.1.2
    have hdisj : Disjoint (arbHostEndpts e₁) (arbHostEndpts e₂) := idx.2
    have hpt : ∀ ω : ArbHostSample H Γ,
        (if ω ∈ Bad idx then (1 : ℝ) else 0) ≤
          ∑ u : Fin n, ∑ w : Fin n,
            (if u = w ∨ Γ.Adj u w then
              (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
            else 0) := by
      intro ω
      by_cases hB : ω ∈ Bad idx
      · rw [if_pos hB]
        obtain ⟨u₀, hu₀, w₀, hw₀, hadj⟩ := hB
        have h1 : (1 : ℝ) ≤ ∑ w : Fin n,
            (if u₀ = w ∨ Γ.Adj u₀ w then
              (if u₀ ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
            else 0) := by
          have hsingle := Finset.single_le_sum
            (f := fun w => if u₀ = w ∨ Γ.Adj u₀ w then
              (if u₀ ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0) else 0)
            (fun w _ => by split_ifs <;> positivity) (Finset.mem_univ w₀)
          have hlhs : (1 : ℝ) = if u₀ = w₀ ∨ Γ.Adj u₀ w₀ then
              (if u₀ ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w₀ ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0) else 0 := by
            rw [if_pos hadj, if_pos hu₀, if_pos hw₀, mul_one]
          exact hlhs.le.trans hsingle
        exact h1.trans (Finset.single_le_sum
          (f := fun u => ∑ w : Fin n, if u = w ∨ Γ.Adj u w then
            (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
              (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0) else 0)
          (fun u _ => Finset.sum_nonneg fun w _ => by split_ifs <;> positivity)
          (Finset.mem_univ u₀))
      · rw [if_neg hB]
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by
          split_ifs <;> positivity
    have hsum_le : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), arbHostProb μ F ω) ≤
        ∑ u : Fin n, ∑ w : Fin n, if u = w ∨ Γ.Adj u w then ν u * ν w else 0 := by
      have hL : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), arbHostProb μ F ω) =
          ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * (if ω ∈ Bad idx then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [hL]
      calc
        ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * (if ω ∈ Bad idx then (1 : ℝ) else 0)
            ≤ ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
                ∑ u : Fin n, ∑ w : Fin n,
                  (if u = w ∨ Γ.Adj u w then
                    (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                      (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
                  else 0) :=
              Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hpt ω) (arbHostProb_nonneg μ hF ω)
        _ = ∑ u : Fin n, ∑ w : Fin n,
              ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
                (if u = w ∨ Γ.Adj u w then
                  (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                    (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
                else 0) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : Fin n, ∑ w : Fin n, if u = w ∨ Γ.Adj u w then ν u * ν w else 0 := by
              apply Finset.sum_congr rfl; intro u _
              apply Finset.sum_congr rfl; intro w _
              by_cases hadj : u = w ∨ Γ.Adj u w
              · rw [if_pos hadj]
                simp only [if_pos hadj]
                have hfac := arbHostProb_expect_mul_of_disjoint μ hF (arbHostEndpts e₁) {e₁} {e₂}
                  (fun e he => by
                    have : e = e₁ := Finset.mem_singleton.mp he; subst this
                    exact ⟨Finset.mem_insert_self _ _,
                      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
                  (fun e he => by
                    have : e = e₂ := Finset.mem_singleton.mp he; subst this
                    exact ⟨Finset.disjoint_right.mp hdisj (Finset.mem_insert_self _ _),
                      Finset.disjoint_right.mp hdisj
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
                  (fun ω => if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0)
                  (fun ω => if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
                  (fun ω ω' h => by rw [h e₁ (Finset.mem_singleton_self e₁)])
                  (fun ω ω' h => by rw [h e₂ (Finset.mem_singleton_self e₂)])
                rw [hfac, arbHostProb_hit_single_edge μ hF e₁ u,
                  arbHostProb_hit_single_edge μ hF e₂ w]
              · simp [hadj]
    have ham : ∑ u : Fin n, ∑ w : Fin n, (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤ 2 * S := by
      have hsplit : ∀ u w : Fin n,
          (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤
            (if u = w then (ν u) ^ 2 else 0) +
              (if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) := by
        intro u w
        by_cases heq : u = w
        · subst heq; simp [pow_two]
        · by_cases hadj : Γ.Adj u w
          · simp only [heq, hadj, or_true, ↓reduceIte, zero_add]
            nlinarith [sq_nonneg (ν u - ν w)]
          · simp [heq, hadj]
      have h1 : ∑ u : Fin n, ∑ w : Fin n, (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤
          (∑ u : Fin n, (ν u) ^ 2) +
            ∑ u : Fin n, ∑ w : Fin n, if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0 := by
        have hle1 : ∑ u : Fin n, ∑ w : Fin n, (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤
            ∑ u : Fin n, ∑ w : Fin n,
              ((if u = w then (ν u) ^ 2 else 0) +
                if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => hsplit u w
        simp_rw [Finset.sum_add_distrib] at hle1
        have hdiag : ∑ u : Fin n, ∑ w : Fin n, (if u = w then (ν u) ^ 2 else 0) =
            ∑ u : Fin n, (ν u) ^ 2 := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_eq_single u]
          · simp
          · intro w _ hwu; simp [Ne.symm hwu]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      have h2 : ∑ u : Fin n, ∑ w : Fin n,
          (if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) = S := by
        have hterm : ∀ u w : Fin n,
            (if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) =
              (1 / 2 : ℝ) * (if Γ.Adj u w then (ν u) ^ 2 else 0) +
              (1 / 2 : ℝ) * (if Γ.Adj u w then (ν w) ^ 2 else 0) := by
          intro u w; split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym : ∑ u : Fin n, ∑ w : Fin n, (if Γ.Adj u w then (ν w) ^ 2 else 0) =
            ∑ u : Fin n, ∑ w : Fin n, (if Γ.Adj u w then (ν u) ^ 2 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
            by_cases h : Γ.Adj w u
            · simp [h, h.symm]
            · have h' : ¬ Γ.Adj u w := fun h1 => h h1.symm
              simp [h, h']
        rw [hsym]
        have hdeg_eq : ∑ u : Fin n, ∑ w : Fin n, (if Γ.Adj u w then (ν u) ^ 2 else 0) = S := by
          dsimp only [S]
          apply Finset.sum_congr rfl; intro u _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl
        rw [hdeg_eq]; ring
      have h3 : ∑ u : Fin n, (ν u) ^ 2 ≤ S := by
        dsimp only [S]
        exact Finset.sum_le_sum fun u _ => by nlinarith [hdeg_ge1 u, sq_nonneg (ν u)]
      linarith
    exact hsum_le.trans ham
  have hind : ∀ (idx : ArbHostBadPair H) (Sset : Finset (ArbHostBadPair H)),
      idx ∉ Sset → Disjoint (arbHostDep H idx) Sset →
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx ∧ ∀ j ∈ Sset, ω ∉ Bad j),
          arbHostProb μ F ω) =
        (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), arbHostProb μ F ω) *
          (∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ Sset, ω ∉ Bad j), arbHostProb μ F ω) := by
    intro idx Sset _ hdisj_dep
    let A : Finset (ArbHostV H) := arbHostEndpts idx.1.1 ∪ arbHostEndpts idx.1.2
    let E₁ : Finset (ArbHostE H) := {idx.1.1, idx.1.2}
    let E₂ : Finset (ArbHostE H) := Sset.biUnion (fun j => {j.1.1, j.1.2})
    have hE₁ : ∀ e ∈ E₁, arbHostSrc e ∈ A ∧ arbHostDst e ∈ A := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
          Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      · have : e = idx.1.2 := Finset.mem_singleton.mp he'; subst this
        exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hE₂ : ∀ e ∈ E₂, arbHostSrc e ∉ A ∧ arbHostDst e ∉ A := by
      intro e he
      obtain ⟨j, hjS, hej⟩ := Finset.mem_biUnion.mp he
      have hj_not : j ∉ arbHostDep H idx := Finset.disjoint_right.mp hdisj_dep hjS
      have hdisj_A : Disjoint A (arbHostEndpts j.1.1 ∪ arbHostEndpts j.1.2) := by
        by_contra hnd
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩)
      rcases Finset.mem_insert.mp hej with rfl | hej'
      · exact ⟨Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
          Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
      · have : e = j.1.2 := Finset.mem_singleton.mp hej'; subst this
        exact ⟨Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
          Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    have hfac := arbHostProb_expect_mul_of_disjoint μ hF A E₁ E₂ hE₁ hE₂
      (fun ω => if ω ∈ Bad idx then (1 : ℝ) else 0)
      (fun ω => if ∀ j ∈ Sset, ω ∉ Bad j then (1 : ℝ) else 0)
      (fun ω ω' h => by
        have h1 := h idx.1.1 (Finset.mem_insert_self _ _)
        have h2 := h idx.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Bad, Set.mem_setOf_eq, h1, h2])
      (fun ω ω' h => by
        have hiff : (∀ j ∈ Sset, ω ∉ Bad j) ↔ (∀ j ∈ Sset, ω' ∉ Bad j) := by
          apply forall_congr'; intro j
          apply imp_congr_right; intro hj
          have h1 := h j.1.1 (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩)
          have h2 := h j.1.2 (Finset.mem_biUnion.mpr
            ⟨j, hj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          simp only [Bad, Set.mem_setOf_eq, h1, h2]
        simp only [hiff])
    have hL : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx ∧ ∀ j ∈ Sset, ω ∉ Bad j),
          arbHostProb μ F ω) =
        ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
          ((if ω ∈ Bad idx then (1 : ℝ) else 0) *
            (if ∀ j ∈ Sset, ω ∉ Bad j then (1 : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by
        by_cases h1 : ω ∈ Bad idx
        · by_cases h2 : ∀ j ∈ Sset, ω ∉ Bad j
          · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
          · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; ring
        · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    have hR1 : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), arbHostProb μ F ω) =
        ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω * (if ω ∈ Bad idx then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    have hR2 : (∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ Sset, ω ∉ Bad j), arbHostProb μ F ω) =
        ∑ ω : ArbHostSample H Γ, arbHostProb μ F ω *
          (if ∀ j ∈ Sset, ω ∉ Bad j then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hL, hR1, hR2, hfac]
  have hlll : 4 * p * (((120 * (h + H.edgeFinset.card) : ℕ) : ℝ) + 1) ≤ 1 := by
    set M : ℝ := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hcast : ((120 * (h + H.edgeFinset.card) : ℕ) : ℝ) + 1 ≤ 120 * M := by
      dsimp only [M]; push_cast; linarith
    have h1 : 4 * p * (((120 * (h + H.edgeFinset.card) : ℕ) : ℝ) + 1) ≤
        4 * (2 * S) * (120 * M) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    have h2 : 4 * (2 * S) * (120 * M) = 960 * M * S := by ring
    have h3 : 960 * M * S ≤ 960 * M * (1 / (1000 * M)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h4 : 960 * M * (1 / (1000 * M)) = 960 / 1000 := by
      field_simp [ne_of_gt hM_pos]
    linarith
  obtain ⟨ω, _, hgood_all⟩ := symmetric_lovasz_local_lemma_exists (arbHostProb μ F)
    (arbHostProb_nonneg μ hF) (arbHostProb_sum_eq_one μ hF) Bad (arbHostDep H) hp_nn
    (fun idx => by convert hprob idx) (card_arbHostDep_le H)
    (fun idx Sset h1 h2 => by convert hind idx Sset h1 h2) hlll
  apply hfree
  refine arb_model_from_good_routing ω.1 ω.2 fun e₁ e₂ hdisj u hu v hv => ?_
  have hnot := hgood_all ⟨(e₁, e₂), hdisj⟩
  simp only [Bad, Set.mem_setOf_eq, not_exists, not_and, not_or] at hnot
  exact hnot u hu v hv

open Classical in
/-- Companion form with `(deg Γ v + 1)` weights:
`1 / (1000 * (h + |E(H)| + 1)) < ∑ v, (deg_Γ(v) + 1) * ν_F(v)²`. -/
theorem inducedMinorFree_concurrentFlow_congestion_deg_add_one_lower_bound {h n : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] (hn : 2 ≤ n)
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    (hfree : IsInducedMinorFree H Γ) (μ : ProbMeasure n)
    {F : ConcurrentFlowType Γ} (hF : F ∈ ConcurrentFlowSimplex Γ) :
    1 / (1000 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1)) <
      ∑ v : Fin n, ((deg Γ v : ℝ) + 1) * (concurrentFlowCong μ F v) ^ 2 := by
  have h1 := inducedMinorFree_concurrentFlow_congestion_lower_bound hn hconn hfree μ hF
  have h2 : ∑ v : Fin n, (deg Γ v : ℝ) * (concurrentFlowCong μ F v) ^ 2 ≤
      ∑ v : Fin n, ((deg Γ v : ℝ) + 1) * (concurrentFlowCong μ F v) ^ 2 :=
    Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg (concurrentFlowCong μ F v)]
  exact lt_of_lt_of_le h1 h2

/-- **Arbitrary-`H` Dual Vertex-Length Spread Lower Bound (Compact Convex Minimization)**:
for EVERY finite simple graph `H : SimpleGraph (Fin h)`, `2 ≤ n`, connected
`Γ : SimpleGraph (Fin n)` excluding `H` as an induced minor, `μ : ProbMeasure n` with
`∀ v, μ v ≤ 1 / 2`, and positive vertex costs `c : Fin n → ℝ` with `(deg Γ v : ℝ) * c v ≤ C`
(`0 < C`), there exist nonnegative vertex lengths `ℓ` with `∑ v, c v * (ℓ v)² ≤ 1` and
`1 / (100 * Real.sqrt (((h : ℝ) + H.edgeFinset.card + 1) * C)) ≤ avgVertexDist Γ μ ℓ`. -/
theorem inducedMinorFree_exists_dualLengths_spread {h n : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] (hn : 2 ≤ n)
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    (hfree : IsInducedMinorFree H Γ)
    (μ : ProbMeasure n) (hμ : ∀ v : Fin n, μ v ≤ 1 / 2)
    {c : Fin n → ℝ} (hc : ∀ v : Fin n, 0 < c v)
    {C : ℝ} (hC : 0 < C) (hdegC : ∀ v : Fin n, (deg Γ v : ℝ) * c v ≤ C) :
    ∃ ℓ : Fin n → ℝ,
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∑ v : Fin n, c v * (ℓ v) ^ 2 ≤ 1) ∧
      1 / (100 * Real.sqrt (((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) * C)) ≤
        avgVertexDist Γ μ ℓ := by
  classical
  have hS_ne : (ConcurrentFlowSimplex Γ).Nonempty := by
    let pick : ∀ s t : Fin n, Γ.Path s t := fun s t => (Classical.choice (hconn s t)).toPath
    refine ⟨fun s t p => if p = pick s t then 1 else 0,
      fun s t p => by dsimp only; split_ifs <;> norm_num, fun s t => ?_⟩
    rw [Finset.sum_eq_single (pick s t)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_comp : IsCompact (ConcurrentFlowSimplex Γ) := by
    let box : Set (ConcurrentFlowType Γ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : ConcurrentFlowSimplex Γ ⊆ box := by
      intro F hF s _ t _ p _
      refine ⟨hF.1 s t p, ?_⟩
      have hle := Finset.single_le_sum (f := fun q : Γ.Path s t => F s t q)
        (fun q _ => hF.1 s t q) (Finset.mem_univ p)
      linarith [hF.2 s t]
    have hcl : IsClosed (ConcurrentFlowSimplex Γ) := by
      have heq : ConcurrentFlowSimplex Γ =
          (⋂ s : Fin n, ⋂ t : Fin n, ⋂ p : Γ.Path s t,
            { F : ConcurrentFlowType Γ | 0 ≤ F s t p }) ∩
          (⋂ s : Fin n, ⋂ t : Fin n,
            { F : ConcurrentFlowType Γ | ∑ p : Γ.Path s t, F s t p = 1 }) := by
        ext F; simp [ConcurrentFlowSimplex]
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun p =>
          isClosed_le continuous_const
            ((continuous_apply p).comp ((continuous_apply t).comp (continuous_apply s)))
      · exact isClosed_iInter fun s => isClosed_iInter fun t =>
          isClosed_eq (continuous_finsetSum Finset.univ fun p _ =>
            (continuous_apply p).comp ((continuous_apply t).comp (continuous_apply s)))
            continuous_const
    exact hbox.of_isClosed_subset hcl hsub
  let Φ : ConcurrentFlowType Γ → ℝ := fun F => ∑ v : Fin n, (concurrentFlowCong μ F v) ^ 2 / c v
  have hcoord_cont : ∀ (s t : Fin n) (p : Γ.Path s t),
      Continuous (fun F : ConcurrentFlowType Γ => F s t p) :=
    fun s t p => (continuous_apply p).comp ((continuous_apply t).comp (continuous_apply s))
  have hcong_cont : ∀ v : Fin n, Continuous (fun F : ConcurrentFlowType Γ =>
      concurrentFlowCong μ F v) := fun v => by
    unfold concurrentFlowCong
    exact continuous_finsetSum Finset.univ fun s _ =>
      continuous_finsetSum Finset.univ fun t _ =>
        continuous_const.mul (continuous_finsetSum Finset.univ fun p _ =>
          (hcoord_cont s t p).mul continuous_const)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun v _ => ((hcong_cont v).pow 2).div_const (c v)
  obtain ⟨Fstar, hFstar_mem, hFstar_min⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  set νstar : Fin n → ℝ := concurrentFlowCong μ Fstar
  set Φstar : ℝ := Φ Fstar
  set M : ℝ := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hΦstar_gt : 1 / (1000 * M * C) < Φstar := by
    have hkl := inducedMinorFree_concurrentFlow_congestion_lower_bound hn hconn hfree μ hFstar_mem
    have hCΦ : ∑ v : Fin n, (deg Γ v : ℝ) * (νstar v) ^ 2 ≤ C * Φstar := by
      dsimp only [Φstar, Φ]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro v _
      have h1 : (deg Γ v : ℝ) ≤ C / c v := (le_div_iff₀ (hc v)).mpr (hdegC v)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (νstar v))
      linarith [show C / c v * (νstar v) ^ 2 = C * ((νstar v) ^ 2 / c v) by ring]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1000 * M * C)]
    have hkl' : 1 < (1000 * M) * ∑ v : Fin n, (deg Γ v : ℝ) * (νstar v) ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 1000 * M)).mp hkl
      linarith
    have hmul := mul_le_mul_of_nonneg_left hCΦ (by positivity : (0 : ℝ) ≤ 1000 * M)
    linarith [show 1000 * M * (C * Φstar) = Φstar * (1000 * M * C) by ring]
  have hΦstar_pos : 0 < Φstar := lt_trans (by positivity) hΦstar_gt
  have hsΦ_pos : 0 < Real.sqrt Φstar := Real.sqrt_pos.mpr hΦstar_pos
  let ℓ : Fin n → ℝ := fun v => (νstar v / c v) / Real.sqrt Φstar
  have hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v := fun v =>
    div_nonneg (div_nonneg (concurrentFlowCong_nonneg μ hFstar_mem v) (le_of_lt (hc v)))
      (le_of_lt hsΦ_pos)
  have hℓ_budget : ∑ v : Fin n, c v * (ℓ v) ^ 2 ≤ 1 := by
    have heq : ∑ v : Fin n, c v * (ℓ v) ^ 2 = (∑ v : Fin n, (νstar v) ^ 2 / c v) / Φstar := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      dsimp only [ℓ]
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hΦstar_pos)]
      field_simp [ne_of_gt (hc v), ne_of_gt hΦstar_pos]
    have hnum : (∑ v : Fin n, (νstar v) ^ 2 / c v) = Φstar := rfl
    rw [heq, hnum, div_self (ne_of_gt hΦstar_pos)]
  have hopt : ∀ F ∈ ConcurrentFlowSimplex Γ,
      Real.sqrt Φstar ≤ ∑ v : Fin n, ℓ v * concurrentFlowCong μ F v := by
    intro F hF
    set ν : Fin n → ℝ := concurrentFlowCong μ F
    have hlin : ∑ v : Fin n, (νstar v / c v) * (ν v - νstar v) ≥ 0 := by
      by_contra hneg
      push Not at hneg
      set B := ∑ v : Fin n, (νstar v / c v) * (ν v - νstar v)
      set Q := ∑ v : Fin n, (ν v - νstar v) ^ 2 / c v
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun v _ =>
        div_nonneg (sq_nonneg _) (le_of_lt (hc v))
      let θ : ℝ := min 1 (-B / (Q + 1))
      have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have hθ_le1 : θ ≤ 1 := min_le_left _ _
      have hθ_leB : θ ≤ -B / (Q + 1) := min_le_right _ _
      let Fθ : ConcurrentFlowType Γ := fun s t p => (1 - θ) * Fstar s t p + θ * F s t p
      have hFθ_mem : Fθ ∈ ConcurrentFlowSimplex Γ := by
        refine ⟨fun s t p => add_nonneg (mul_nonneg (by linarith) (hFstar_mem.1 s t p))
          (mul_nonneg (le_of_lt hθ_pos) (hF.1 s t p)), fun s t => ?_⟩
        dsimp only [Fθ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hFstar_mem.2 s t, hF.2 s t]
        ring
      have hcong_θ : ∀ v : Fin n, concurrentFlowCong μ Fθ v = νstar v + θ * (ν v - νstar v) := by
        intro v
        have h1 : concurrentFlowCong μ Fθ v = (1 - θ) * νstar v + θ * ν v := by
          dsimp only [νstar, ν]
          unfold concurrentFlowCong
          dsimp only [Fθ]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro t _
          have hinner : ∑ p : Γ.Path s t,
                ((1 - θ) * Fstar s t p + θ * F s t p) *
                  (if v ∈ p.1.support then (1 : ℝ) else 0) =
              (1 - θ) * (∑ p : Γ.Path s t,
                Fstar s t p * (if v ∈ p.1.support then (1 : ℝ) else 0)) +
              θ * (∑ p : Γ.Path s t,
                F s t p * (if v ∈ p.1.support then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [hinner]; ring
        linarith
      have hmin_le : Φstar ≤ Φ Fθ := hFstar_min hFθ_mem
      have hΦ_exp : Φ Fθ = Φstar + 2 * θ * B + θ ^ 2 * Q := by
        dsimp only [Φ, Φstar, B, Q]
        have hterm : ∀ v : Fin n,
            (concurrentFlowCong μ Fθ v) ^ 2 / c v =
              (νstar v) ^ 2 / c v + 2 * θ * ((νstar v / c v) * (ν v - νstar v)) +
                θ ^ 2 * ((ν v - νstar v) ^ 2 / c v) := by
          intro v; rw [hcong_θ v]; field_simp [ne_of_gt (hc v)]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      rw [hΦ_exp] at hmin_le
      have hθQ : θ * Q ≤ -B := by
        have h1 : θ * (Q + 1) ≤ -B := (le_div_iff₀ (by linarith)).mp hθ_leB
        nlinarith only [h1, hθ_pos]
      have hneg_quad : 2 * θ * B + θ ^ 2 * Q < 0 := by
        have h1 : θ * (2 * B + θ * Q) ≤ θ * B :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hθ_pos)
        have h2 : θ * B < 0 := mul_neg_of_pos_of_neg hθ_pos hneg
        nlinarith only [h1, h2]
      linarith
    have hge_Φ : Φstar ≤ ∑ v : Fin n, (νstar v / c v) * ν v := by
      have hsub : ∑ v : Fin n, (νstar v / c v) * (ν v - νstar v) =
          (∑ v : Fin n, (νstar v / c v) * ν v) - Φstar := by
        dsimp only [Φstar, Φ]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by field_simp [ne_of_gt (hc v)]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hge_Φ (le_of_lt hsΦ_pos)
    have hL : Φstar / Real.sqrt Φstar = Real.sqrt Φstar := by
      rw [div_eq_iff (ne_of_gt hsΦ_pos), Real.mul_self_sqrt (le_of_lt hΦstar_pos)]
    have hR : (∑ v : Fin n, (νstar v / c v) * ν v) / Real.sqrt Φstar = ∑ v : Fin n, ℓ v * ν v := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by dsimp only [ℓ]; ring
    linarith
  let pShort : ∀ s t : Fin n, Γ.Path s t :=
    fun s t => Classical.choose (exists_shortest_path_of_reachable hℓ_nn (hconn s t))
  have hpShort : ∀ s t : Fin n, vertexPathLen ℓ (pShort s t).1 = vertexDist Γ ℓ s t :=
    fun s t => Classical.choose_spec (exists_shortest_path_of_reachable hℓ_nn (hconn s t))
  let Fshort : ConcurrentFlowType Γ := fun s t p => if p = pShort s t then 1 else 0
  have hFshort_mem : Fshort ∈ ConcurrentFlowSimplex Γ := by
    refine ⟨fun s t p => by dsimp only [Fshort]; split_ifs <;> norm_num, fun s t => ?_⟩
    dsimp only [Fshort]
    rw [Finset.sum_eq_single (pShort s t)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hshort_eval : ∑ v : Fin n, ℓ v * concurrentFlowCong μ Fshort v =
      avgVertexDist Γ μ ℓ + ∑ v : Fin n, μ v * ℓ v := by
    have h1 : ∀ v : Fin n, concurrentFlowCong μ Fshort v =
        ∑ s : Fin n, ∑ t : Fin n,
          μ s * μ t * (if v ∈ (pShort s t).1.support then (1 : ℝ) else 0) := by
      intro v
      unfold concurrentFlowCong
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      congr 1
      dsimp only [Fshort]
      rw [Finset.sum_eq_single (pShort s t)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc
      ∑ v : Fin n, ℓ v * concurrentFlowCong μ Fshort v
          = ∑ v : Fin n, ∑ s : Fin n, ∑ t : Fin n,
              μ s * μ t * (if v ∈ (pShort s t).1.support then ℓ v else 0) := by
            apply Finset.sum_congr rfl; intro v _
            rw [h1 v, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t _
            split_ifs <;> ring
      _ = ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
            ∑ v : Fin n, (if v ∈ (pShort s t).1.support then ℓ v else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            rw [Finset.mul_sum]
      _ = ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
            (vertexDist Γ ℓ s t + (ℓ s + ℓ t) / 2) := by
            apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro t _
            congr 1
            have hfilt : ∑ v : Fin n, (if v ∈ (pShort s t).1.support then ℓ v else 0) =
                ∑ v ∈ (pShort s t).1.support.toFinset, ℓ v := by
              rw [← Finset.sum_filter]
              congr 1; ext v; simp
            rw [hfilt, arb_sum_support_toFinset_eq_vertexPathLen ℓ (pShort s t).1 (pShort s t).2,
              hpShort s t]
      _ = avgVertexDist Γ μ ℓ + ∑ v : Fin n, μ v * ℓ v := by
            unfold avgVertexDist
            have hsplit : ∀ s t : Fin n,
                μ s * μ t * (vertexDist Γ ℓ s t + (ℓ s + ℓ t) / 2) =
                  μ s * μ t * vertexDist Γ ℓ s t +
                    ((1 / 2 : ℝ) * ((μ s * ℓ s) * μ t) + (1 / 2 : ℝ) * (μ s * (μ t * ℓ t))) :=
              fun _ _ => by ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              μ.sum_eq_one]
            ring
  have h3avg : Real.sqrt Φstar ≤ 3 * avgVertexDist Γ μ ℓ := by
    have h1 := hopt Fshort hFshort_mem
    have h2 := arb_sum_mu_ell_le_two_avgVertexDist hconn μ hμ hℓ_nn
    linarith
  have hsΦ_ge : 1 / (32 * Real.sqrt (M * C)) ≤ Real.sqrt Φstar := by
    have hMC_pos : 0 < M * C := mul_pos hM_pos hC
    rw [Real.le_sqrt (by positivity) (le_of_lt hΦstar_pos), div_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hMC_pos)]
    have h1024 : 1000 * M * C ≤ (32 : ℝ) ^ 2 * (M * C) := by nlinarith only [hMC_pos]
    have hinv : 1 / ((32 : ℝ) ^ 2 * (M * C)) ≤ 1 / (1000 * M * C) :=
      one_div_le_one_div_of_le (by positivity) h1024
    have hone : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rw [hone]
    exact hinv.trans (le_of_lt hΦstar_gt)
  refine ⟨ℓ, hℓ_nn, hℓ_budget, ?_⟩
  have hMC_pos : 0 < M * C := mul_pos hM_pos hC
  have h100 : 1 / (100 * Real.sqrt (M * C)) ≤ 1 / (96 * Real.sqrt (M * C)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sqrt_pos.mpr hMC_pos])
  have h96_eq : (1 / (32 * Real.sqrt (M * C))) / 3 = 1 / (96 * Real.sqrt (M * C)) := by ring
  linarith

end ArbConcurrentFlow

/-! ## Section 4: `FatModel`, `Dichotomy`, `FarSets`, and Unconditional Line Embedding -/

section FarSetsAndLineEmbedding

/-- Truncated graph `Γ'` obtained from `Γ` by keeping only edges `{u, v}` with
`ℓ u ≤ ρ` and `ℓ v ≤ ρ`. Every edge of `truncGraph Γ ℓ ρ` has weight `(ℓ u + ℓ v) / 2 ≤ ρ`. -/
def truncGraph {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (ρ : ℝ) :
    SimpleGraph (Fin n) where
  Adj u v := Γ.Adj u v ∧ ℓ u ≤ ρ ∧ ℓ v ≤ ρ
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => Γ.loopless.irrefl _ h⟩

private theorem measure_mono {n : ℕ} (μ : ProbMeasure n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    μ.measure S ≤ μ.measure T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => le_of_lt (μ.pos v))

private theorem measure_union_le {n : ℕ} (μ : ProbMeasure n) (S T : Finset (Fin n)) :
    μ.measure (S ∪ T) ≤ μ.measure S + μ.measure T := by
  classical
  unfold ProbMeasure.measure
  have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun v => μ v)
  have h2 : 0 ≤ ∑ v ∈ S ∩ T, μ v := Finset.sum_nonneg fun v _ => le_of_lt (μ.pos v)
  linarith

private theorem measure_biUnion_le {n : ℕ} {ι : Type*} (μ : ProbMeasure n)
    (I : Finset ι) (f : ι → Finset (Fin n)) :
    μ.measure (I.biUnion f) ≤ ∑ i ∈ I, μ.measure (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [ProbMeasure.measure]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [measure_union_le μ (f a) (s.biUnion f)]

open Classical in
/-- Closed ball of radius `r` around a vertex set `S` in `truncGraph Γ ℓ ρ`
(requiring explicit reachability in `truncGraph Γ ℓ ρ`). -/
noncomputable def truncBall {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (ρ : ℝ)
    (S : Finset (Fin n)) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun v =>
    ∃ s ∈ S, (truncGraph Γ ℓ ρ).Reachable s v ∧ vertexDist (truncGraph Γ ℓ ρ) ℓ s v ≤ r)

/-- Sets `A` and `B` are at distance strictly greater than `s` in `truncGraph Γ ℓ ρ`
(including pairs in distinct connected components). -/
def FarInTrunc {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (ρ s : ℝ)
    (A B : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, (truncGraph Γ ℓ ρ).Reachable u v → s < vertexDist (truncGraph Γ ℓ ρ) ℓ u v

private theorem truncGraph_adj_dist_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {ρ : ℝ} {u v : Fin n} (hadj : (truncGraph Γ ℓ ρ).Adj u v) :
    vertexDist (truncGraph Γ ℓ ρ) ℓ u v ≤ ρ := by
  have h1 := vertexDist_le_adj (truncGraph Γ ℓ ρ) hℓ hadj
  linarith [hadj.2.1, hadj.2.2]

private theorem truncGraph_walk_lift {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} {ρ : ℝ}
    {u v : Fin n} (p : (truncGraph Γ ℓ ρ).Walk u v) :
    ∃ q : Γ.Walk u v, vertexPathLen ℓ q = vertexPathLen ℓ p := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b _ hab _ ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨SimpleGraph.Walk.cons hab.1 q, ?_⟩
    simp only [vertexPathLen, hq]

private theorem vertexDist_le_truncDist {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {ρ : ℝ} {u v : Fin n} (hreach : (truncGraph Γ ℓ ρ).Reachable u v) :
    vertexDist Γ ℓ u v ≤ vertexDist (truncGraph Γ ℓ ρ) ℓ u v := by
  obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ hreach
  obtain ⟨q, hq⟩ := truncGraph_walk_lift p.1
  rw [← hp, ← hq]
  exact vertexDist_le_walkLen Γ hℓ q

private theorem truncGraph_reachable_ne_imp_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {ρ : ℝ} {u v : Fin n} (hreach : (truncGraph Γ ℓ ρ).Reachable u v) (hne : u ≠ v) :
    ℓ u ≤ ρ ∧ ℓ v ≤ ρ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hab p' ih =>
    cases p' with
    | nil => exact ⟨hab.2.1, hab.2.2⟩
    | @cons _ d _ hbd p'' =>
      by_cases hbc : b = c
      · subst hbc; exact ⟨hab.2.1, hab.2.2⟩
      · exact ⟨hab.2.1, (ih hbc).2⟩

private theorem truncGraph_walk_support_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {ρ : ℝ} : ∀ {u v : Fin n} (p : (truncGraph Γ ℓ ρ).Walk u v), ℓ u ≤ ρ →
    ∀ z ∈ p.support, ℓ z ≤ ρ
  | u, _, .nil, hu => by
    intro z hz
    have : z = u := by simpa using hz
    subst this; exact hu
  | a, _, .cons (v := b) hab p', _ => by
    intro z hz
    rw [SimpleGraph.Walk.support_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hab.2.1
    · exact truncGraph_walk_support_le p' hab.2.2 z hz'

private theorem truncGraph_induce_connected_imp {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {ρ : ℝ} {S : Finset (Fin n)}
    (hconn : ((truncGraph Γ ℓ ρ).induce {v : Fin n | v ∈ S}).Connected) :
    (Γ.induce {v : Fin n | v ∈ S}).Connected := by
  obtain ⟨a₀⟩ := hconn.nonempty
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨a₀⟩
  obtain ⟨p⟩ := hconn a b
  have hlift : ∀ {u w : {v : Fin n // v ∈ S}}
      (q : ((truncGraph Γ ℓ ρ).induce {v : Fin n | v ∈ S}).Walk u w),
      (Γ.induce {v : Fin n | v ∈ S}).Reachable u w := by
    intro u w q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy _ ih =>
      have hadj : (Γ.induce {v : Fin n | v ∈ S}).Adj x y := hxy.1
      exact hadj.reachable.trans ih
  exact hlift p

open Classical in
private theorem mem_truncBall {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} {ρ : ℝ}
    {S : Finset (Fin n)} {r : ℝ} {v : Fin n} :
    v ∈ truncBall Γ ℓ ρ S r ↔
      ∃ s ∈ S, (truncGraph Γ ℓ ρ).Reachable s v ∧ vertexDist (truncGraph Γ ℓ ρ) ℓ s v ≤ r := by
  simp [truncBall]

open Classical in
private theorem subset_truncBall {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {ρ : ℝ} {S : Finset (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    S ⊆ truncBall Γ ℓ ρ S r := by
  intro s hs
  rw [mem_truncBall]
  exact ⟨s, hs, SimpleGraph.Reachable.refl s, by rw [vertexDist_self _ hℓ s]; exact hr⟩

open Classical in
private theorem truncBall_mono_set {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} {ρ : ℝ}
    {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) (r : ℝ) :
    truncBall Γ ℓ ρ S₁ r ⊆ truncBall Γ ℓ ρ S₂ r := by
  intro v hv
  rw [mem_truncBall] at hv ⊢
  obtain ⟨s, hs, hr, hd⟩ := hv
  exact ⟨s, hsub hs, hr, hd⟩

open Classical in
private theorem truncBall_mono_rad {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} {ρ : ℝ}
    (S : Finset (Fin n)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    truncBall Γ ℓ ρ S r₁ ⊆ truncBall Γ ℓ ρ S r₂ := by
  intro v hv
  rw [mem_truncBall] at hv ⊢
  obtain ⟨s, hs, hr, hd⟩ := hv
  exact ⟨s, hs, hr, hd.trans h⟩

open Classical in
private theorem truncBall_trans {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {ρ : ℝ} (S : Finset (Fin n)) (r₁ r₂ : ℝ) :
    truncBall Γ ℓ ρ (truncBall Γ ℓ ρ S r₁) r₂ ⊆ truncBall Γ ℓ ρ S (r₁ + r₂) := by
  intro v hv
  rw [mem_truncBall] at hv ⊢
  obtain ⟨u, hu, huv, hduv⟩ := hv
  rw [mem_truncBall] at hu
  obtain ⟨s, hs, hsu, hdsu⟩ := hu
  refine ⟨s, hs, hsu.trans huv, ?_⟩
  have htri := vertexDist_triangle (truncGraph Γ ℓ ρ) hℓ hsu huv
  linarith

private theorem farInTrunc_symm {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} {ρ s : ℝ}
    {A B : Finset (Fin n)} (h : FarInTrunc Γ ℓ ρ s A B) : FarInTrunc Γ ℓ ρ s B A := by
  intro v hv u hu hvu
  rw [vertexDist_symm]
  exact h u hu v hv hvu.symm

private theorem farInTrunc_mono_rad {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} {ρ s₁ s₂ : ℝ}
    {A B : Finset (Fin n)} (hs : s₁ ≤ s₂) (h : FarInTrunc Γ ℓ ρ s₂ A B) :
    FarInTrunc Γ ℓ ρ s₁ A B :=
  fun u hu v hv hr => lt_of_le_of_lt hs (h u hu v hv hr)

open Classical in
private theorem farInTrunc_disjoint_truncBall {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {ρ r₁ r₂ : ℝ} {A B : Finset (Fin n)}
    (h : FarInTrunc Γ ℓ ρ (r₁ + r₂) A B) :
    Disjoint (truncBall Γ ℓ ρ A r₁) (truncBall Γ ℓ ρ B r₂) := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  rw [mem_truncBall] at hzA hzB
  obtain ⟨u, hu, huz, hduz⟩ := hzA
  obtain ⟨v, hv, hvz, hdvz⟩ := hzB
  have htri := vertexDist_triangle (truncGraph Γ ℓ ρ) hℓ huz hvz.symm
  rw [vertexDist_symm (truncGraph Γ ℓ ρ) ℓ z v] at htri
  have hgt := h u hu v hv (huz.trans hvz.symm)
  linarith

private theorem farInTrunc_imp_disjoint_nadj {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {ρ : ℝ} (hρ : 0 < ρ) {A B : Finset (Fin n)}
    (hA : ∀ u ∈ A, ℓ u ≤ ρ) (hB : ∀ v ∈ B, ℓ v ≤ ρ)
    (hfar : FarInTrunc Γ ℓ ρ ρ A B) :
    Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v := by
  refine ⟨Finset.disjoint_left.mpr fun u huA huB => ?_, fun u huA v hvB hadj => ?_⟩
  · have hgt := hfar u huA u huB (SimpleGraph.Reachable.refl u)
    rw [vertexDist_self _ hℓ u] at hgt
    linarith
  · have hadj' : (truncGraph Γ ℓ ρ).Adj u v := ⟨hadj, hA u huA, hB v hvB⟩
    have hgt := hfar u huA v hvB hadj'.reachable
    have hle := truncGraph_adj_dist_le hℓ hadj'
    linarith

/-- Key metric equivalence: on a connected graph `Γ` with `ℓ ≥ 0` and `0 < ρ`, any pair
`(u, v)` with `vertexDist Γ ℓ u v ≤ ρ / 2` is reachable in `truncGraph Γ ℓ ρ` at the same
distance (`vertexDist (truncGraph Γ ℓ ρ) ℓ u v ≤ vertexDist Γ ℓ u v`). -/
private theorem vertexDist_le_half_rho_imp_trunc {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {ρ : ℝ}
    {u v : Fin n} (hd : vertexDist Γ ℓ u v ≤ ρ / 2) :
    (truncGraph Γ ℓ ρ).Reachable u v ∧
      vertexDist (truncGraph Γ ℓ ρ) ℓ u v ≤ vertexDist Γ ℓ u v := by
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Reachable.refl u,
      by rw [vertexDist_self _ hℓ u, vertexDist_self _ hℓ u]⟩
  · obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ (hconn u v)
    have hsum := arb_sum_support_toFinset_eq_vertexPathLen ℓ p.1 p.2
    have hhalf := arb_half_endpts_le_vertexPathLen hℓ p.1 huv
    have hall : ∀ w ∈ p.1.support, ℓ w ≤ ρ := by
      intro w hw
      have h1 : ℓ w ≤ ∑ z ∈ p.1.support.toFinset, ℓ z :=
        Finset.single_le_sum (fun z _ => hℓ z) (List.mem_toFinset.mpr hw)
      linarith
    have hlift : ∀ {a b : Fin n} (q : Γ.Walk a b),
        (∀ w ∈ q.support, ℓ w ≤ ρ) →
        ∃ q' : (truncGraph Γ ℓ ρ).Walk a b, vertexPathLen ℓ q' = vertexPathLen ℓ q := by
      intro a b q
      induction q with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y _ hxy q' ih =>
        intro hq
        have hx : ℓ x ≤ ρ := hq x (SimpleGraph.Walk.start_mem_support _)
        have hy : ℓ y ≤ ρ := hq y (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem x q'.start_mem_support)
        obtain ⟨r, hr⟩ := ih (fun w hw => hq w (by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hw))
        refine ⟨SimpleGraph.Walk.cons ⟨hxy, hx, hy⟩ r, ?_⟩
        simp only [vertexPathLen, hr]
    obtain ⟨q', hq'⟩ := hlift p.1 hall
    refine ⟨⟨q'⟩, ?_⟩
    rw [← hp, ← hq']
    exact vertexDist_le_walkLen (truncGraph Γ ℓ ρ) hℓ q'

/-- Consequently, for `s ≤ ρ / 2`, `FarInTrunc Γ ℓ ρ s A B` implies strict `vertexDist Γ ℓ`
separation `> s` in the original connected graph `Γ`. -/
private theorem farInTrunc_imp_vertexDist_gt {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {ρ s : ℝ}
    (hs : s ≤ ρ / 2) {A B : Finset (Fin n)} (hfar : FarInTrunc Γ ℓ ρ s A B) :
    ∀ u ∈ A, ∀ v ∈ B, s < vertexDist Γ ℓ u v := by
  intro u hu v hv
  by_contra hle
  push Not at hle
  obtain ⟨hreach, hd'⟩ := vertexDist_le_half_rho_imp_trunc hconn hℓ (hle.trans hs)
  have hgt := hfar u hu v hv hreach
  linarith

/-! ### 4a. Lemma 2.1: Fat Induced-Minor Model for Arbitrary `H` -/

/-- **Lemma 2.1 (`FatModel` for Arbitrary `H`)**:
if `truncGraph Γ ℓ ρ` (`0 < ρ`, `ℓ ≥ 0`) contains `M'` connected branch sets `X i ⊆ V'`
at pairwise distance `> 3 ρ` and `M'` connector vertices `v j ∈ V'` at pairwise distance
`> 11 ρ` with `4 ρ < d'(v j, X i) ≤ 5 ρ` for all `i, j`, then `Γ` contains **every**
simple graph `H` with `h ≤ M'` and `H.edgeFinset.card ≤ M'` as an induced minor. -/
theorem fatModel_isInducedMinorOf {h n M' : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hhM : h ≤ M') (heM : H.edgeFinset.card ≤ M')
    {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ} (hℓ : ∀ w, 0 ≤ ℓ w) {ρ : ℝ} (hρ : 0 < ρ)
    (X : Fin M' → Finset (Fin n)) (v : Fin M' → Fin n)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_le : ∀ i, ∀ u ∈ X i, ℓ u ≤ ρ)
    (hX_conn : ∀ i, ((truncGraph Γ ℓ ρ).induce {w : Fin n | w ∈ X i}).Connected)
    (hX_far : ∀ i₁ i₂, i₁ ≠ i₂ → FarInTrunc Γ ℓ ρ (3 * ρ) (X i₁) (X i₂))
    (hv_le : ∀ j, ℓ (v j) ≤ ρ)
    (hv_far : ∀ j₁ j₂, j₁ ≠ j₂ → FarInTrunc Γ ℓ ρ (11 * ρ) {v j₁} {v j₂})
    (hvX_gt : ∀ i j, FarInTrunc Γ ℓ ρ (4 * ρ) {v j} (X i))
    (hvX_le : ∀ i j, ∃ x ∈ X i, (truncGraph Γ ℓ ρ).Reachable (v j) x ∧
      vertexDist (truncGraph Γ ℓ ρ) ℓ (v j) x ≤ 5 * ρ) :
    IsInducedMinorOf H Γ := by
  classical
  let Γ' := truncGraph Γ ℓ ρ
  let φV : Fin h ↪ Fin M' := Fin.castLEEmb hhM
  have hcardE : Fintype.card (EdgePair H) ≤ M' := by rw [card_edgePair_eq H]; exact heM
  let φE : EdgePair H ↪ Fin M' :=
    (Fintype.equivFin (EdgePair H)).toEmbedding.trans (Fin.castLEEmb hcardE)
  let B : Fin h → Finset (Fin n) := fun x => X (φV x)
  have hB_le : ∀ x, ∀ u ∈ B x, ℓ u ≤ ρ := fun x => hX_le (φV x)
  have hB_far : ∀ x y, x ≠ y → FarInTrunc Γ ℓ ρ (3 * ρ) (B x) (B y) :=
    fun x y hxy => hX_far (φV x) (φV y) (fun h => hxy (φV.injective h))
  -- For each edge `e = (u, w)` of `H`, pick shortest paths from `v (φE e)` to `B u` and `B w`.
  have hexPath : ∀ (e : EdgePair H) (x : Fin h),
      ∃ (y : Fin n) (p : Γ'.Path (v (φE e)) y),
        y ∈ B x ∧ vertexPathLen ℓ p.1 ≤ 5 * ρ := by
    intro e x
    obtain ⟨y, hy, hreach, hdist⟩ := hvX_le (φV x) (φE e)
    obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ hreach
    exact ⟨y, p, hy, hp.le.trans hdist⟩
  let yL : EdgePair H → Fin n := fun e => Classical.choose (hexPath e e.1.1)
  let pL : ∀ e : EdgePair H, Γ'.Path (v (φE e)) (yL e) :=
    fun e => Classical.choose (Classical.choose_spec (hexPath e e.1.1))
  have hpL : ∀ e : EdgePair H, yL e ∈ B e.1.1 ∧ vertexPathLen ℓ (pL e).1 ≤ 5 * ρ :=
    fun e => Classical.choose_spec (Classical.choose_spec (hexPath e e.1.1))
  let yR : EdgePair H → Fin n := fun e => Classical.choose (hexPath e e.1.2)
  let pR : ∀ e : EdgePair H, Γ'.Path (v (φE e)) (yR e) :=
    fun e => Classical.choose (Classical.choose_spec (hexPath e e.1.2))
  have hpR : ∀ e : EdgePair H, yR e ∈ B e.1.2 ∧ vertexPathLen ℓ (pR e).1 ≤ 5 * ρ :=
    fun e => Classical.choose_spec (Classical.choose_spec (hexPath e e.1.2))
  -- Extract minimal interior bridge `E e ⊆ pL.support ∪ pR.support` in `Γ'`.
  have hexE : ∀ e : EdgePair H,
      ∃ S : Finset (Fin n),
        S.Nonempty ∧
        S ⊆ ((pL e).1.reverse.append (pR e).1).support.toFinset ∧
        Disjoint S (B e.1.1) ∧
        Disjoint S (B e.1.2) ∧
        (Γ'.induce {w : Fin n | w ∈ S}).Connected ∧
        (∃ a ∈ B e.1.1, ∃ b ∈ S, Γ'.Adj a b) ∧
        (∃ a ∈ B e.1.2, ∃ b ∈ S, Γ'.Adj a b) := by
    intro e
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
    have hsep := farInTrunc_imp_disjoint_nadj hℓ hρ (hB_le e.1.1) (hB_le e.1.2)
      (farInTrunc_mono_rad (by linarith) (hB_far e.1.1 e.1.2 hne))
    exact arb_extract_minimal_bridge_subpath hsep.1
      (fun a ha b hb (hadj' : Γ'.Adj a b) => hsep.2 a ha b hb hadj'.1)
      ((pL e).1.reverse.append (pR e).1) (hpL e).1 (hpR e).1
  let E : EdgePair H → Finset (Fin n) := fun e => Classical.choose (hexE e)
  have hE_spec : ∀ e : EdgePair H,
      (E e).Nonempty ∧
      E e ⊆ ((pL e).1.reverse.append (pR e).1).support.toFinset ∧
      Disjoint (E e) (B e.1.1) ∧
      Disjoint (E e) (B e.1.2) ∧
      (Γ'.induce {w : Fin n | w ∈ E e}).Connected ∧
      (∃ a ∈ B e.1.1, ∃ b ∈ E e, Γ'.Adj a b) ∧
      (∃ a ∈ B e.1.2, ∃ b ∈ E e, Γ'.Adj a b) := fun e => Classical.choose_spec (hexE e)
  have hE_supp : ∀ e : EdgePair H, ∀ z ∈ E e,
      z ∈ (pL e).1.support ∨ z ∈ (pR e).1.support := by
    intro e z hz
    have h1 := List.mem_toFinset.mp ((hE_spec e).2.1 hz)
    rw [SimpleGraph.Walk.support_append] at h1
    rcases List.mem_append.mp h1 with hL | hR
    · left
      rw [SimpleGraph.Walk.support_reverse] at hL
      exact List.mem_reverse.mp hL
    · right
      exact List.mem_of_mem_tail hR
  have hE_le : ∀ e : EdgePair H, ∀ z ∈ E e, ℓ z ≤ ρ := by
    intro e z hz
    rcases hE_supp e z hz with hL | hR
    · exact truncGraph_walk_support_le (pL e).1 (hv_le (φE e)) z hL
    · exact truncGraph_walk_support_le (pR e).1 (hv_le (φE e)) z hR
  -- Every vertex `z ∈ E e` is within `5 * ρ` of `v (φE e)` in `Γ'`.
  have hE_near_v : ∀ e : EdgePair H, ∀ z ∈ E e,
      Γ'.Reachable (v (φE e)) z ∧ vertexDist Γ' ℓ (v (φE e)) z ≤ 5 * ρ := by
    intro e z hz
    rcases hE_supp e z hz with hL | hR
    · let htake := (pL e).1.takeUntil z hL
      have hspec := (pL e).1.take_spec hL
      have hlen : vertexPathLen ℓ htake + vertexPathLen ℓ ((pL e).1.dropUntil z hL) =
          vertexPathLen ℓ (pL e).1 := by
        dsimp only [htake]; rw [← vertexPathLen_append, hspec]
      have hnn := vertexPathLen_nonneg hℓ ((pL e).1.dropUntil z hL)
      exact ⟨⟨htake⟩, (vertexDist_le_walkLen Γ' hℓ htake).trans (by linarith [(hpL e).2])⟩
    · let htake := (pR e).1.takeUntil z hR
      have hspec := (pR e).1.take_spec hR
      have hlen : vertexPathLen ℓ htake + vertexPathLen ℓ ((pR e).1.dropUntil z hR) =
          vertexPathLen ℓ (pR e).1 := by
        dsimp only [htake]; rw [← vertexPathLen_append, hspec]
      have hnn := vertexPathLen_nonneg hℓ ((pR e).1.dropUntil z hR)
      exact ⟨⟨htake⟩, (vertexDist_le_walkLen Γ' hℓ htake).trans (by linarith [(hpR e).2])⟩
  -- Pairwise `FarInTrunc Γ ℓ ρ ρ (E e₁) (E e₂)` for `e₁ ≠ e₂`.
  have hEE_far : ∀ e₁ e₂ : EdgePair H, e₁ ≠ e₂ → FarInTrunc Γ ℓ ρ ρ (E e₁) (E e₂) := by
    intro e₁ e₂ hne z₁ hz₁ z₂ hz₂ hr12
    obtain ⟨hr1, hd1⟩ := hE_near_v e₁ z₁ hz₁
    obtain ⟨hr2, hd2⟩ := hE_near_v e₂ z₂ hz₂
    have hgt := hv_far (φE e₁) (φE e₂) (fun h => hne (φE.injective h))
      (v (φE e₁)) (Finset.mem_singleton_self _) (v (φE e₂)) (Finset.mem_singleton_self _)
      ((hr1.trans hr12).trans hr2.symm)
    have htri1 := vertexDist_triangle Γ' hℓ hr1 (hr12.trans hr2.symm)
    have htri2 := vertexDist_triangle Γ' hℓ hr12 hr2.symm
    rw [vertexDist_symm Γ' ℓ z₂ (v (φE e₂))] at htri2
    linarith
  -- `FarInTrunc Γ ℓ ρ ρ (E e) (B t)` for `t ∉ {e.1.1, e.1.2}`.
  have hEB_far : ∀ (e : EdgePair H) (t : Fin h), t ≠ e.1.1 → t ≠ e.1.2 →
      FarInTrunc Γ ℓ ρ ρ (E e) (B t) := by
    intro e t ht1 ht2 z hz y hy hzy
    by_contra hle
    push Not at hle
    have hpath_contra : ∀ {x : Fin h} (htx : t ≠ x) {endp : Fin n} (hend : endp ∈ B x)
        (p : Γ'.Path (v (φE e)) endp), vertexPathLen ℓ p.1 ≤ 5 * ρ → z ∈ p.1.support → False := by
      intro x htx endp hend p hplen hz_supp
      let htake := p.1.takeUntil z hz_supp
      let hdrop := p.1.dropUntil z hz_supp
      have hspec := p.1.take_spec hz_supp
      have hlen : vertexPathLen ℓ htake + vertexPathLen ℓ hdrop = vertexPathLen ℓ p.1 := by
        dsimp only [htake, hdrop]; rw [← vertexPathLen_append, hspec]
      have hrvz : Γ'.Reachable (v (φE e)) z := ⟨htake⟩
      have hrzend : Γ'.Reachable z endp := ⟨hdrop⟩
      have hdvz : vertexDist Γ' ℓ (v (φE e)) z ≤ vertexPathLen ℓ htake :=
        vertexDist_le_walkLen Γ' hℓ htake
      have hdzend : vertexDist Γ' ℓ z endp ≤ vertexPathLen ℓ hdrop :=
        vertexDist_le_walkLen Γ' hℓ hdrop
      have hgt1 := hvX_gt (φV t) (φE e) (v (φE e)) (Finset.mem_singleton_self _) y hy
        (hrvz.trans hzy)
      have htri1 := vertexDist_triangle Γ' hℓ hrvz hzy
      have hgt2 := hB_far t x htx y hy endp hend (hzy.symm.trans hrzend)
      have htri2 := vertexDist_triangle Γ' hℓ hzy.symm hrzend
      rw [vertexDist_symm Γ' ℓ y z] at htri2
      linarith
    rcases hE_supp e z hz with hL | hR
    · exact hpath_contra ht1 (hpL e).1 (pL e) (hpL e).2 hL
    · exact hpath_contra ht2 (hpR e).1 (pR e) (hpR e).2 hR
  -- Assemble the induced minor model of `H` via `isInducedMinorOf_of_subdiv1_parts`.
  refine isInducedMinorOf_of_subdiv1_parts B E (fun x => hX_ne (φV x))
    (fun x => truncGraph_induce_connected_imp (hX_conn (φV x)))
    (fun e => truncGraph_induce_connected_imp (hE_spec e).2.2.2.2.1)
    (fun x y hxy => (farInTrunc_imp_disjoint_nadj hℓ hρ (hB_le x) (hB_le y)
      (farInTrunc_mono_rad (by linarith) (hB_far x y hxy))).1)
    (fun e₁ e₂ hne => (farInTrunc_imp_disjoint_nadj hℓ hρ (hE_le e₁) (hE_le e₂)
      (hEE_far e₁ e₂ hne)).1)
    ?_
    (fun x y hxy => (farInTrunc_imp_disjoint_nadj hℓ hρ (hB_le x) (hB_le y)
      (farInTrunc_mono_rad (by linarith) (hB_far x y hxy))).2)
    (fun e₁ e₂ hne => (farInTrunc_imp_disjoint_nadj hℓ hρ (hE_le e₁) (hE_le e₂)
      (hEE_far e₁ e₂ hne)).2)
    ?_
  · intro x e
    by_cases hx1 : x = e.1.1
    · subst hx1; exact (hE_spec e).2.2.1.symm
    · by_cases hx2 : x = e.1.2
      · subst hx2; exact (hE_spec e).2.2.2.1.symm
      · exact (farInTrunc_imp_disjoint_nadj hℓ hρ (hE_le e) (hB_le x)
          (hEB_far e x hx1 hx2)).1.symm
  · intro x e
    constructor
    · rintro ⟨a, haB, b, hbE, hab⟩
      by_contra hnot
      push Not at hnot
      exact (farInTrunc_imp_disjoint_nadj hℓ hρ (hE_le e) (hB_le x)
        (hEB_far e x hnot.1 hnot.2)).2 b hbE a haB hab.symm
    · rintro (rfl | rfl)
      · obtain ⟨a, ha, b, hb, hab⟩ := (hE_spec e).2.2.2.2.2.1
        exact ⟨a, ha, b, hb, hab.1⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := (hE_spec e).2.2.2.2.2.2
        exact ⟨a, ha, b, hb, hab.1⟩

/-! ### 4b. Helpers for `Dichotomy`: Minimal Heavy Connected Prefix & Greedy Partition -/

/-- Given a nonempty connected induced subgraph `L` of `Γ'` and a predicate `P` with
`P L` and `¬ P ∅`, there exist `X = insert q X' ⊆ L` (`q ∉ X'`) with `X` connected in `Γ'`,
`P X`, and `¬ P X'`. -/
private theorem exists_minimal_heavy_connected_prefix {n : ℕ} (Γ' : SimpleGraph (Fin n))
    (L : Finset (Fin n)) (hL_conn : (Γ'.induce {v : Fin n | v ∈ L}).Connected)
    (P : Finset (Fin n) → Prop) (hPL : P L) (hP0 : ¬ P ∅) :
    ∃ (X X' : Finset (Fin n)) (q : Fin n),
      X ⊆ L ∧ X = insert q X' ∧ q ∉ X' ∧
      (Γ'.induce {v : Fin n | v ∈ X}).Connected ∧ P X ∧ ¬ P X' := by
  classical
  have hstep : ∀ k : ℕ, ∀ S : Finset (Fin n),
      (L \ S).card ≤ k → S.Nonempty → S ⊆ L →
      (Γ'.induce {v : Fin n | v ∈ S}).Connected → ¬ P S →
      ∃ (X X' : Finset (Fin n)) (q : Fin n),
        X ⊆ L ∧ X = insert q X' ∧ q ∉ X' ∧
        (Γ'.induce {v : Fin n | v ∈ X}).Connected ∧ P X ∧ ¬ P X' := by
    intro k
    induction k with
    | zero =>
      intro S hcard _ hSL _ hnotP
      have hdiff0 : L \ S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hEq : S = L := Finset.Subset.antisymm hSL (Finset.sdiff_eq_empty_iff_subset.mp hdiff0)
      exact absurd (hEq ▸ hPL) hnotP
    | succ k ih =>
      intro S hcard hSne hSL hSconn hnotP
      have hdiff_ne : (L \ S).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hEq : S = L := Finset.Subset.antisymm hSL (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        exact hnotP (hEq ▸ hPL)
      obtain ⟨s₀, hs₀⟩ := hSne
      obtain ⟨t₀, ht₀⟩ := hdiff_ne
      obtain ⟨ht₀L, ht₀S⟩ := Finset.mem_sdiff.mp ht₀
      -- Walk in `Γ'.induce L` from `s₀ ∈ S` to `t₀ ∈ L \ S` must cross an edge from `S` to `L \ S`.
      obtain ⟨p⟩ := hL_conn ⟨s₀, hSL hs₀⟩ ⟨t₀, ht₀L⟩
      have hcross : ∀ {a b : {v : Fin n // v ∈ L}}
          (w : (Γ'.induce {v : Fin n | v ∈ L}).Walk a b),
          a.1 ∈ S → b.1 ∉ S → ∃ s ∈ S, ∃ q ∈ L \ S, Γ'.Adj s q := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact absurd ha hb
        | @cons x y _ hxy w' ihw =>
          intro hx hy
          by_cases hyS : y.1 ∈ S
          · exact ihw hyS hy
          · exact ⟨x.1, hx, y.1, Finset.mem_sdiff.mpr ⟨y.2, hyS⟩, hxy⟩
      obtain ⟨s, hsS, q, hqdiff, hsq⟩ := hcross p hs₀ ht₀S
      obtain ⟨hqL, hqS⟩ := Finset.mem_sdiff.mp hqdiff
      let S₁ : Finset (Fin n) := insert q S
      have hS₁L : S₁ ⊆ L := Finset.insert_subset hqL hSL
      have hS₁conn : (Γ'.induce {v : Fin n | v ∈ S₁}).Connected := by
        have hlift : ∀ {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S),
            (Γ'.induce {v : Fin n | v ∈ S}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
            (Γ'.induce {v : Fin n | v ∈ S₁}).Reachable
              ⟨a, Finset.mem_insert_of_mem ha⟩ ⟨b, Finset.mem_insert_of_mem hb⟩ := by
          intro a b ha hb ⟨w⟩
          have hw : ∀ {u₁ u₂ : {v : Fin n // v ∈ S}}
              (r : (Γ'.induce {v : Fin n | v ∈ S}).Walk u₁ u₂),
              (Γ'.induce {v : Fin n | v ∈ S₁}).Reachable
                ⟨u₁.1, Finset.mem_insert_of_mem u₁.2⟩
                ⟨u₂.1, Finset.mem_insert_of_mem u₂.2⟩ := by
            intro u₁ u₂ r
            induction r with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y _ hxy _ ihr =>
              have hadj : (Γ'.induce {v : Fin n | v ∈ S₁}).Adj
                  ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ⟨y.1, Finset.mem_insert_of_mem y.2⟩ := hxy
              exact hadj.reachable.trans ihr
          exact hw w
        let base : {v : Fin n // v ∈ S₁} := ⟨s, Finset.mem_insert_of_mem hsS⟩
        have hreach : ∀ a : {v : Fin n // v ∈ S₁},
            (Γ'.induce {v : Fin n | v ∈ S₁}).Reachable base a := by
          intro a
          rcases Finset.mem_insert.mp a.2 with haq | haS
          · have hadj : (Γ'.induce {v : Fin n | v ∈ S₁}).Adj base a := by
              change Γ'.Adj s a.1; rw [haq]; exact hsq
            exact hadj.reachable
          · exact hlift hsS haS (hSconn ⟨s, hsS⟩ ⟨a.1, haS⟩)
        exact @SimpleGraph.Connected.mk _ _ (fun a b => (hreach a).symm.trans (hreach b)) ⟨base⟩
      by_cases hPS₁ : P S₁
      · exact ⟨S₁, S, q, hS₁L, rfl, hqS, hS₁conn, hPS₁, hnotP⟩
      · have hcard' : (L \ S₁).card ≤ k := by
          have hssub : L \ S₁ ⊂ L \ S := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              obtain ⟨hxL, hxS₁⟩ := Finset.mem_sdiff.mp hx
              exact Finset.mem_sdiff.mpr ⟨hxL, fun hxS => hxS₁ (Finset.mem_insert_of_mem hxS)⟩
            · intro hEq
              have hq1 : q ∈ L \ S₁ := hEq ▸ hqdiff
              exact (Finset.mem_sdiff.mp hq1).2 (Finset.mem_insert_self q S)
          have := Finset.card_lt_card hssub
          omega
        exact ih S₁ hcard' ⟨q, Finset.mem_insert_self q S⟩ hS₁L hS₁conn hPS₁
  obtain ⟨⟨v₀, hv₀L⟩⟩ := hL_conn.nonempty
  by_cases hPv₀ : P {v₀}
  · refine ⟨{v₀}, ∅, v₀, Finset.singleton_subset_iff.mpr hv₀L, rfl, by simp, ?_, hPv₀, hP0⟩
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
    have ha : a = ⟨v₀, Finset.mem_singleton_self v₀⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
    have hb : b = ⟨v₀, Finset.mem_singleton_self v₀⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
    rw [ha, hb]
  · have hconn1 : (Γ'.induce {v : Fin n | v ∈ ({v₀} : Finset (Fin n))}).Connected := by
      refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
      have ha : a = ⟨v₀, Finset.mem_singleton_self v₀⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
      have hb : b = ⟨v₀, Finset.mem_singleton_self v₀⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
      rw [ha, hb]
    exact hstep (L \ {v₀}).card {v₀} le_rfl (Finset.singleton_nonempty v₀)
      (Finset.singleton_subset_iff.mpr hv₀L) hconn1 hPv₀

/-- Greedy balanced partition of a finite disjoint family whose pieces each have
`W`-measure `≤ a` and whose union has `W`-measure `> 3 * a`. -/
private theorem exists_greedy_partition_heavy {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ProbMeasure n) (W Y : Finset (Fin n)) (f : ι → Finset (Fin n))
    (hdisj : ∀ c₁ c₂ : ι, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂))
    (hunion : Finset.univ.biUnion f = Y)
    {a : ℝ} (ha : 0 < a) (hY : 3 * a < μ.measure (Y ∩ W))
    (hsmall : ∀ c : ι, μ.measure (f c ∩ W) ≤ a) :
    ∃ C₁ : Finset ι,
      a < μ.measure ((C₁.biUnion f) ∩ W) ∧
      a < μ.measure (((Finset.univ \ C₁).biUnion f) ∩ W) := by
  classical
  let good : Finset (Finset ι) :=
    Finset.univ.filter (fun C : Finset ι => a < μ.measure ((C.biUnion f) ∩ W))
  have hgood_ne : good.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hunion]; linarith
  obtain ⟨C₁, hC₁_mem, hC₁_min⟩ := good.exists_min_image Finset.card hgood_ne
  have hC₁_gt : a < μ.measure ((C₁.biUnion f) ∩ W) := (Finset.mem_filter.mp hC₁_mem).2
  have hC₁_ne : C₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hC₁_gt
    simp [ProbMeasure.measure] at hC₁_gt
    linarith
  obtain ⟨c₀, hc₀⟩ := hC₁_ne
  have herase_le : μ.measure (((C₁.erase c₀).biUnion f) ∩ W) ≤ a := by
    by_contra hgt
    push Not at hgt
    have hmem : C₁.erase c₀ ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    have hle := hC₁_min (C₁.erase c₀) hmem
    have hlt := Finset.card_erase_lt_of_mem hc₀
    omega
  have hC₁_le2a : μ.measure ((C₁.biUnion f) ∩ W) ≤ 2 * a := by
    have hunion_sub : (C₁.biUnion f) ∩ W ⊆ (((C₁.erase c₀).biUnion f) ∩ W) ∪ (f c₀ ∩ W) := by
      intro v hv
      obtain ⟨hvB, hvW⟩ := Finset.mem_inter.mp hv
      obtain ⟨c, hcC₁, hvc⟩ := Finset.mem_biUnion.mp hvB
      by_cases hcc : c = c₀
      · subst hcc; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvc, hvW⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hcc, hcC₁⟩, hvc⟩, hvW⟩)
    have h1 := measure_mono μ hunion_sub
    have h2 := measure_union_le μ (((C₁.erase c₀).biUnion f) ∩ W) (f c₀ ∩ W)
    linarith [hsmall c₀]
  have hpart_disj : Disjoint ((C₁.biUnion f) ∩ W) (((Finset.univ \ C₁).biUnion f) ∩ W) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨c₁, hc₁, hvc₁⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv1).1
    obtain ⟨c₂, hc₂, hvc₂⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv2).1
    have hne : c₁ ≠ c₂ := fun hEq => (Finset.mem_sdiff.mp hc₂).2 (hEq ▸ hc₁)
    exact Finset.disjoint_left.mp (hdisj c₁ c₂ hne) hvc₁ hvc₂
  have hpart_union : ((C₁.biUnion f) ∩ W) ∪ (((Finset.univ \ C₁).biUnion f) ∩ W) = Y ∩ W := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_sdiff,
      Finset.mem_univ, true_and, ← hunion]
    constructor
    · rintro (⟨⟨c, _, hvc⟩, hvW⟩ | ⟨⟨c, _, hvc⟩, hvW⟩)
      · exact ⟨⟨c, hvc⟩, hvW⟩
      · exact ⟨⟨c, hvc⟩, hvW⟩
    · rintro ⟨⟨c, hvc⟩, hvW⟩
      by_cases hc : c ∈ C₁
      · exact Or.inl ⟨⟨c, hc, hvc⟩, hvW⟩
      · exact Or.inr ⟨⟨c, hc, hvc⟩, hvW⟩
  have hsum_eq : μ.measure ((C₁.biUnion f) ∩ W) + μ.measure (((Finset.univ \ C₁).biUnion f) ∩ W) =
      μ.measure (Y ∩ W) := by
    unfold ProbMeasure.measure
    rw [← Finset.sum_union hpart_disj, hpart_union]
  exact ⟨C₁, hC₁_gt, by linarith⟩

/-! ### 4c. Deterministic `Dichotomy` and `FarSets` (Lemma 2.2) -/

open Classical in
/-- **Deterministic `Dichotomy` Theorem**:
if `Γ` excludes `H` as an induced minor (`h ≤ M'`, `H.edgeFinset.card ≤ M'`, `2 ≤ M'`),
`ℓ ≥ 0`, `ρ > 0`, `μ : ProbMeasure n`, and `1 / 2 < μ.measure W`, then setting
`a := 1 / (8 * M')`, either:
1. there exists `q : Fin n` with `a < μ.measure (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W)`, OR
2. there exist `S₁, S₂ : Finset (Fin n)` with `a < μ.measure (S₁ ∩ W)`,
   `a < μ.measure (S₂ ∩ W)`, and `FarInTrunc Γ ℓ ρ ρ S₁ S₂`. -/
theorem dichotomy_exists {h n M' : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hM' : 2 ≤ M') (hhM : h ≤ M') (heM : H.edgeFinset.card ≤ M')
    {Γ : SimpleGraph (Fin n)} (hfree : IsInducedMinorFree H Γ)
    (μ : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ w, 0 ≤ ℓ w) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Finset (Fin n)) (hW : (1 / 2 : ℝ) < μ.measure W) :
    let a : ℝ := 1 / (8 * (M' : ℝ))
    (∃ q : Fin n, a < μ.measure (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W)) ∨
    (∃ S₁ S₂ : Finset (Fin n),
      a < μ.measure (S₁ ∩ W) ∧ a < μ.measure (S₂ ∩ W) ∧ FarInTrunc Γ ℓ ρ ρ S₁ S₂) := by
  classical
  intro a
  set Γ' := truncGraph Γ ℓ ρ
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (by omega : 0 < M')
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have h4Ma : 4 * (M' : ℝ) * a = 1 / 2 := by
    dsimp only [a]; field_simp [ne_of_gt hM'_pos]; ring
  let Out : Prop :=
    (∃ q : Fin n, a < μ.measure (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W)) ∨
    (∃ S₁ S₂ : Finset (Fin n),
      a < μ.measure (S₁ ∩ W) ∧ a < μ.measure (S₂ ∩ W) ∧ FarInTrunc Γ ℓ ρ ρ S₁ S₂)
  -- Loop 1: build `X : Fin i → Finset (Fin n)` and shrinking `Y` by induction on `i ≤ M'`.
  have hloop1 : ∀ i : ℕ, i ≤ M' →
      Out ∨ ∃ (Y : Finset (Fin n)) (X : Fin i → Finset (Fin n)),
        (1 / 2 : ℝ) - 3 * (i : ℝ) * a < μ.measure (Y ∩ W) ∧
        (∀ k : Fin i, (X k).Nonempty ∧ (∀ u ∈ X k, ℓ u ≤ ρ) ∧
          (Γ'.induce {w : Fin n | w ∈ X k}).Connected) ∧
        (∀ k₁ k₂ : Fin i, k₁ ≠ k₂ → FarInTrunc Γ ℓ ρ (3 * ρ) (X k₁) (X k₂)) ∧
        (∀ k : Fin i, FarInTrunc Γ ℓ ρ (4 * ρ) Y (X k) ∧ Y ⊆ truncBall Γ ℓ ρ (X k) (5 * ρ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      right
      refine ⟨Finset.univ, Fin.elim0, ?_, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
        fun k => Fin.elim0 k⟩
      simpa using hW
    | succ i ih =>
      intro hiM
      rcases ih (by omega) with hOut | ⟨Y, X, hY_mass, hX_prop, hX_far, hY_inv⟩
      · exact Or.inl hOut
      · -- Check `3 * a < μ.measure (Y ∩ W)`.
        have hY_gt3a : 3 * a < μ.measure (Y ∩ W) := by
          have hiR : (i : ℝ) + 1 ≤ (M' : ℝ) := by exact_mod_cast hiM
          have h1 : 3 * a ≤ (1 / 2 : ℝ) - 3 * (i : ℝ) * a := by
            have hM2 : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'
            nlinarith only [h4Ma, hiR, ha_pos, hM2]
          linarith
        -- Connected components of `Γ'.induce (truncBall Γ ℓ ρ Y (ρ / 2))`.
        let U : Finset (Fin n) := truncBall Γ ℓ ρ Y (ρ / 2)
        have hYU : Y ⊆ U := subset_truncBall hℓ (by linarith)
        let G_U := Γ'.induce {w : Fin n | w ∈ U}
        let compSet : G_U.ConnectedComponent → Finset (Fin n) := fun c =>
          Finset.univ.filter (fun w => ∃ hw : w ∈ U, G_U.connectedComponentMk ⟨w, hw⟩ = c)
        let piece : G_U.ConnectedComponent → Finset (Fin n) := fun c => Y ∩ compSet c
        by_cases hheavy : ∃ c : G_U.ConnectedComponent, a < μ.measure (piece c ∩ W)
        · -- Case B: some component `c` has `Y ∩ compSet c` heavy.
          obtain ⟨c, hc_heavy⟩ := hheavy
          let L : Finset (Fin n) := compSet c
          have hL_sub : L ⊆ U := by
            intro w hw
            exact (Finset.mem_filter.mp hw).2.choose
          have hL_ne : L.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : piece c ∩ W = ∅ := by simp [piece, L, hemp]
            rw [this] at hc_heavy; simp [ProbMeasure.measure] at hc_heavy; linarith
          have hL_conn : (Γ'.induce {w : Fin n | w ∈ L}).Connected := by
            obtain ⟨w₀, hw₀⟩ := hL_ne
            refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨w₀, hw₀⟩⟩
            obtain ⟨haU, haC⟩ := (Finset.mem_filter.mp (show a.1 ∈ L from a.2)).2
            obtain ⟨hbU, hbC⟩ := (Finset.mem_filter.mp (show b.1 ∈ L from b.2)).2
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (haC.trans hbC.symm)
            have hlift : ∀ {u₁ u₂ : {w : Fin n // w ∈ U}} (q : G_U.Walk u₁ u₂),
                G_U.connectedComponentMk u₁ = c →
                ∀ (hu₁ : u₁.1 ∈ L) (hu₂ : u₂.1 ∈ L),
                  (Γ'.induce {w : Fin n | w ∈ L}).Reachable ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ := by
              intro u₁ u₂ q
              induction q with
              | nil => intro _ hu₁ hu₂; exact SimpleGraph.Reachable.refl _
              | @cons x y _ hxy q' ihq =>
                intro hxc hxL hu₂L
                have hyc : G_U.connectedComponentMk y = c :=
                  (SimpleGraph.ConnectedComponent.sound hxy.reachable.symm).trans hxc
                have hyL : y.1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hyc⟩
                have hadj : (Γ'.induce {w : Fin n | w ∈ L}).Adj ⟨x.1, hxL⟩ ⟨y.1, hyL⟩ := hxy
                exact hadj.reachable.trans (ihq hyc hyL hu₂L)
            exact hlift p haC a.2 b.2
          let P : Finset (Fin n) → Prop := fun S =>
            a < μ.measure (truncBall Γ ℓ ρ S (4 * ρ) ∩ W)
          have hPL : P L := by
            have hsub : piece c ∩ W ⊆ truncBall Γ ℓ ρ L (4 * ρ) ∩ W :=
              Finset.inter_subset_inter_right
                (Finset.inter_subset_right.trans (subset_truncBall hℓ (by linarith)))
            exact lt_of_lt_of_le hc_heavy (measure_mono μ hsub)
          have hP0 : ¬ P ∅ := by
            dsimp only [P]
            have hemp : truncBall Γ ℓ ρ ∅ (4 * ρ) = ∅ := by ext w; simp [mem_truncBall]
            rw [hemp, Finset.empty_inter]; simp [ProbMeasure.measure]; linarith
          obtain ⟨Xnew, Xprev, q, hXnewL, hXnew_eq, hqnot, hXnew_conn, hPXnew, hnotPXprev⟩ :=
            exists_minimal_heavy_connected_prefix Γ' L hL_conn P hPL hP0
          by_cases hq_heavy : a < μ.measure (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W)
          · exact Or.inl (Or.inl ⟨q, hq_heavy⟩)
          · push Not at hq_heavy
            -- Since `q` is not heavy, `Xprev` must be nonempty, so every vertex of `Xnew`
            -- has a neighbor in `Γ'` and hence `ℓ u ≤ ρ`!
            have hXprev_ne : Xprev.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hXq : Xnew = {q} := by rw [hXnew_eq, hemp]; simp
              have hsub : truncBall Γ ℓ ρ Xnew (4 * ρ) ∩ W ⊆
                  truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W := by
                rw [hXq]
                exact Finset.inter_subset_inter_right (truncBall_mono_rad {q} (by linarith))
              have hle := measure_mono μ hsub
              linarith
            have hXnew_le : ∀ u ∈ Xnew, ℓ u ≤ ρ := by
              intro u hu
              obtain ⟨w₀, hw₀⟩ := hXprev_ne
              have hdiff_ne : ∃ v ∈ Xnew, v ≠ u := by
                by_cases huq : u = q
                · subst huq
                  exact ⟨w₀, by rw [hXnew_eq]; exact Finset.mem_insert_of_mem hw₀,
                    fun h => hqnot (h ▸ hw₀)⟩
                · exact ⟨q, by rw [hXnew_eq]; exact Finset.mem_insert_self q Xprev,
                    Ne.symm huq⟩
              obtain ⟨v, hv, hvu⟩ := hdiff_ne
              obtain ⟨p⟩ := hXnew_conn ⟨u, hu⟩ ⟨v, hv⟩
              cases p with
              | nil => exact absurd rfl hvu
              | @cons _ b _ hub _ => exact hub.2.1
            have hball4_le2a : μ.measure (truncBall Γ ℓ ρ Xnew (4 * ρ) ∩ W) ≤ 2 * a := by
              have hsub : truncBall Γ ℓ ρ Xnew (4 * ρ) ∩ W ⊆
                  (truncBall Γ ℓ ρ Xprev (4 * ρ) ∩ W) ∪ (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W) := by
                intro w hw
                obtain ⟨hwb, hwW⟩ := Finset.mem_inter.mp hw
                rw [mem_truncBall] at hwb
                obtain ⟨s, hs, hrs, hds⟩ := hwb
                rw [hXnew_eq] at hs
                rcases Finset.mem_insert.mp hs with rfl | hsP
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                    ⟨mem_truncBall.mpr ⟨s, Finset.mem_singleton_self s, hrs, by linarith⟩, hwW⟩)
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                    ⟨mem_truncBall.mpr ⟨s, hsP, hrs, hds⟩, hwW⟩)
              have h1 := measure_mono μ hsub
              have h2 := measure_union_le μ (truncBall Γ ℓ ρ Xprev (4 * ρ) ∩ W)
                (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W)
              have hnotP : μ.measure (truncBall Γ ℓ ρ Xprev (4 * ρ) ∩ W) ≤ a := not_lt.mp hnotPXprev
              linarith
            let R : Finset (Fin n) := Y \ truncBall Γ ℓ ρ Xnew (5 * ρ)
            by_cases hR_heavy : a < μ.measure (R ∩ W)
            · -- Return `(truncBall Xnew (4ρ), R)`!
              left; right
              refine ⟨truncBall Γ ℓ ρ Xnew (4 * ρ), R, hPXnew, hR_heavy, ?_⟩
              intro u hu w hw huw
              by_contra hle
              push Not at hle
              have hw5 : w ∈ truncBall Γ ℓ ρ Xnew (5 * ρ) := by
                have h1 : w ∈ truncBall Γ ℓ ρ (truncBall Γ ℓ ρ Xnew (4 * ρ)) ρ :=
                  mem_truncBall.mpr ⟨u, hu, huw, hle⟩
                have h2 := truncBall_trans hℓ Xnew (4 * ρ) ρ h1
                rwa [show 4 * ρ + ρ = 5 * ρ by ring] at h2
              exact (Finset.mem_sdiff.mp hw).2 hw5
            · push Not at hR_heavy
              let Y' : Finset (Fin n) := Y \ (R ∪ truncBall Γ ℓ ρ Xnew (4 * ρ))
              let X' : Fin (i + 1) → Finset (Fin n) := Fin.snoc X Xnew
              right
              refine ⟨Y', X', ?_, ?_, ?_, ?_⟩
              · -- Measure bound: `1/2 - 3*(i+1)*a < μ.measure (Y' ∩ W)`.
                have hsub : Y ∩ W ⊆ (Y' ∩ W) ∪ ((R ∩ W) ∪ (truncBall Γ ℓ ρ Xnew (4 * ρ) ∩ W)) := by
                  intro w hw
                  obtain ⟨hwY, hwW⟩ := Finset.mem_inter.mp hw
                  by_cases h1 : w ∈ R ∪ truncBall Γ ℓ ρ Xnew (4 * ρ)
                  · rcases Finset.mem_union.mp h1 with hR | hB4
                    · exact Finset.mem_union_right _
                        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hR, hwW⟩))
                    · exact Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hB4, hwW⟩))
                  · exact Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwY, h1⟩, hwW⟩)
                have h1 := measure_mono μ hsub
                have h2a := measure_union_le μ (Y' ∩ W)
                  ((R ∩ W) ∪ (truncBall Γ ℓ ρ Xnew (4 * ρ) ∩ W))
                have h2b := measure_union_le μ (R ∩ W) (truncBall Γ ℓ ρ Xnew (4 * ρ) ∩ W)
                push_cast
                linarith
              · -- Properties of each `X' k`.
                intro k
                refine Fin.lastCases ?_ ?_ k
                · have hEq : X' (Fin.last i) = Xnew := by simp [X']
                  rw [hEq]
                  exact ⟨⟨q, by rw [hXnew_eq]; exact Finset.mem_insert_self q Xprev⟩,
                    hXnew_le, hXnew_conn⟩
                · intro k₀
                  have hEq : X' k₀.castSucc = X k₀ := by simp [X']
                  rw [hEq]
                  exact hX_prop k₀
              · -- Pairwise `FarInTrunc (3 * ρ)` among `X'`.
                have hnew_far : ∀ k₀ : Fin i, FarInTrunc Γ ℓ ρ (3 * ρ) Xnew (X k₀) := by
                  intro k₀ u hu w hw huw
                  have huU : u ∈ U := hL_sub (hXnewL hu)
                  obtain ⟨y, hyY, hyu, hdyu⟩ := mem_truncBall.mp huU
                  have hgt := (hY_inv k₀).1 y hyY w hw (hyu.trans huw)
                  have htri := vertexDist_triangle Γ' hℓ hyu huw
                  linarith
                intro k₁ k₂
                refine Fin.lastCases ?_ ?_ k₁
                · refine Fin.lastCases ?_ ?_ k₂
                  · intro hne; exact absurd rfl hne
                  · intro k₂₀ _
                    simp only [X', Fin.snoc_last, Fin.snoc_castSucc]
                    exact hnew_far k₂₀
                · intro k₁₀
                  refine Fin.lastCases ?_ ?_ k₂
                  · intro _
                    simp only [X', Fin.snoc_last, Fin.snoc_castSucc]
                    exact farInTrunc_symm (hnew_far k₁₀)
                  · intro k₂₀ hne
                    simp only [X', Fin.snoc_castSucc]
                    exact hX_far k₁₀ k₂₀ (fun h => hne (congrArg Fin.castSucc h))
              · -- `Y'` invariants for all `X' k`.
                have hY'Y : Y' ⊆ Y := Finset.sdiff_subset
                intro k
                refine Fin.lastCases ?_ ?_ k
                · simp only [X', Fin.snoc_last]
                  refine ⟨?_, ?_⟩
                  · intro y hy x hx hyx
                    by_contra hle; push Not at hle
                    have hyB4 : y ∈ truncBall Γ ℓ ρ Xnew (4 * ρ) :=
                      mem_truncBall.mpr ⟨x, hx, hyx.symm, by rw [vertexDist_symm]; exact hle⟩
                    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hyB4)
                  · intro y hy
                    obtain ⟨hyY, hynot⟩ := Finset.mem_sdiff.mp hy
                    by_contra hnot5
                    exact hynot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyY, hnot5⟩))
                · intro k₀
                  simp only [X', Fin.snoc_castSucc]
                  exact ⟨fun y hy x hx hr => (hY_inv k₀).1 y (hY'Y hy) x hx hr,
                    hY'Y.trans (hY_inv k₀).2⟩
        · -- Case A: no component `c` has `Y ∩ compSet c` heavy -> greedy partition!
          push Not at hheavy
          have hdisj_p : ∀ c₁ c₂ : G_U.ConnectedComponent, c₁ ≠ c₂ →
              Disjoint (piece c₁) (piece c₂) := by
            intro c₁ c₂ hne
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2
            obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
            exact hne (hc1.symm.trans hc2)
          have hunion_p : Finset.univ.biUnion piece = Y := by
            ext w
            simp only [piece, compSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_inter, Finset.mem_filter]
            constructor
            · rintro ⟨_, hwY, _⟩; exact hwY
            · intro hwY
              exact ⟨G_U.connectedComponentMk ⟨w, hYU hwY⟩, hwY, hYU hwY, rfl⟩
          obtain ⟨C₁, hC₁_gt, hC₂_gt⟩ :=
            exists_greedy_partition_heavy μ W Y piece hdisj_p hunion_p ha_pos hY_gt3a hheavy
          left; right
          refine ⟨C₁.biUnion piece, (Finset.univ \ C₁).biUnion piece, hC₁_gt, hC₂_gt, ?_⟩
          intro u hu w hw huw
          by_contra hle; push Not at hle
          obtain ⟨c₁, hc₁, huc₁⟩ := Finset.mem_biUnion.mp hu
          obtain ⟨c₂, hc₂, hwc₂⟩ := Finset.mem_biUnion.mp hw
          have hc_ne : c₁ ≠ c₂ := fun hEq => (Finset.mem_sdiff.mp hc₂).2 (hEq ▸ hc₁)
          have huY : u ∈ Y := (Finset.mem_inter.mp huc₁).1
          have hwY : w ∈ Y := (Finset.mem_inter.mp hwc₂).1
          obtain ⟨huU, huC⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp huc₁).2).2
          obtain ⟨hwU, hwC⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hwc₂).2).2
          obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ huw
          -- Every vertex on the shortest `u -- w` path of length `≤ ρ` lies in `U`.
          have hp_in_U : ∀ z ∈ p.1.support, z ∈ U := by
            intro z hz
            let htake := p.1.takeUntil z hz
            let hdrop := p.1.dropUntil z hz
            have hspec := p.1.take_spec hz
            have hlen : vertexPathLen ℓ htake + vertexPathLen ℓ hdrop = vertexPathLen ℓ p.1 := by
              dsimp only [htake, hdrop]; rw [← vertexPathLen_append, hspec]
            rcases le_total (vertexPathLen ℓ htake) (vertexPathLen ℓ hdrop) with h1 | h2
            · exact mem_truncBall.mpr ⟨u, huY, ⟨htake⟩,
                (vertexDist_le_walkLen Γ' hℓ htake).trans (by linarith)⟩
            · exact mem_truncBall.mpr ⟨w, hwY, ⟨hdrop.reverse⟩,
                (vertexDist_le_walkLen Γ' hℓ hdrop.reverse).trans
                  (by rw [vertexPathLen_reverse]; linarith)⟩
          have hreachU : ∀ {a b : Fin n} (q : Γ'.Walk a b),
              (∀ z ∈ q.support, z ∈ U) → ∀ (ha : a ∈ U) (hb : b ∈ U),
                G_U.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro a b q
            induction q with
            | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
            | @cons x y _ hxy q' ihq =>
              intro hsub hx hb
              have hy : y ∈ U := hsub y (by
                rw [SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem x q'.start_mem_support)
              have hadj : G_U.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
              exact hadj.reachable.trans (ihq (fun z hz => hsub z (by
                rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hz)) hy hb)
          have hEqC : c₁ = c₂ :=
            huC.symm.trans ((SimpleGraph.ConnectedComponent.sound
              (hreachU p.1 hp_in_U huU hwU)).trans hwC)
          exact hc_ne hEqC
  -- Apply Loop 1 at `i = M'`.
  rcases hloop1 M' le_rfl with hOut | ⟨Y, X, hY_mass, hX_prop, hX_far, hY_inv⟩
  · exact hOut
  · -- Loop 2: build `M'` mutually `(11 * ρ)`-far vertices `v : Fin j → Fin n` in `Y ∩ W`.
    have hY_gtMa : (M' : ℝ) * a < μ.measure (Y ∩ W) := by linarith
    have hloop2 : ∀ j : ℕ, j ≤ M' →
        (∃ q : Fin n, a < μ.measure (truncBall Γ ℓ ρ {q} (11 * ρ) ∩ W)) ∨
        ∃ v : Fin j → Fin n,
          (∀ t : Fin j, v t ∈ Y ∩ W) ∧
          (∀ t : Fin j, μ.measure (truncBall Γ ℓ ρ {v t} (11 * ρ) ∩ W) ≤ a) ∧
          (∀ t₁ t₂ : Fin j, t₁ ≠ t₂ → FarInTrunc Γ ℓ ρ (11 * ρ) {v t₁} {v t₂}) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact Or.inr ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
      | succ j ih =>
        intro hjM
        rcases ih (by omega) with hq | ⟨v, hv_mem, hv_small, hv_far⟩
        · exact Or.inl hq
        · let covered : Finset (Fin n) :=
            Finset.univ.biUnion (fun t : Fin j => truncBall Γ ℓ ρ {v t} (11 * ρ) ∩ W)
          have hcov_le : μ.measure covered ≤ (j : ℝ) * a := by
            have h1 : μ.measure covered ≤
                ∑ t : Fin j, μ.measure (truncBall Γ ℓ ρ {v t} (11 * ρ) ∩ W) :=
              measure_biUnion_le μ Finset.univ _
            have h2 : ∑ t : Fin j, μ.measure (truncBall Γ ℓ ρ {v t} (11 * ρ) ∩ W) ≤
                ∑ _t : Fin j, a := Finset.sum_le_sum fun t _ => hv_small t
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
            linarith
          have hrem_ne : ((Y ∩ W) \ covered).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hsub : Y ∩ W ⊆ covered := Finset.sdiff_eq_empty_iff_subset.mp hemp
            have hle := measure_mono μ hsub
            have hjR : (j : ℝ) + 1 ≤ (M' : ℝ) := by exact_mod_cast hjM
            nlinarith only [hle, hcov_le, hY_gtMa, hjR, ha_pos]
          obtain ⟨vnew, hvnew⟩ := hrem_ne
          obtain ⟨hvnew_YW, hvnew_ncov⟩ := Finset.mem_sdiff.mp hvnew
          by_cases hheavy_v : a < μ.measure (truncBall Γ ℓ ρ {vnew} (11 * ρ) ∩ W)
          · exact Or.inl ⟨vnew, hheavy_v⟩
          · push Not at hheavy_v
            right
            refine ⟨Fin.snoc v vnew, ?_, ?_, ?_⟩
            · intro t
              refine Fin.lastCases ?_ ?_ t
              · simp [hvnew_YW]
              · intro t₀; simp [hv_mem t₀]
            · intro t
              refine Fin.lastCases ?_ ?_ t
              · simp [hheavy_v]
              · intro t₀; simp [hv_small t₀]
            · have hnew_far : ∀ t₀ : Fin j, FarInTrunc Γ ℓ ρ (11 * ρ) {v t₀} {vnew} := by
                intro t₀ a₁ ha₁ a₂ ha₂ hr
                rw [Finset.mem_singleton.mp ha₁, Finset.mem_singleton.mp ha₂] at hr ⊢
                by_contra hle; push Not at hle
                have hmem : vnew ∈ covered := Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ t₀,
                  Finset.mem_inter.mpr ⟨mem_truncBall.mpr
                    ⟨v t₀, Finset.mem_singleton_self _, hr, hle⟩,
                    (Finset.mem_inter.mp hvnew_YW).2⟩⟩
                exact hvnew_ncov hmem
              intro t₁ t₂
              refine Fin.lastCases ?_ ?_ t₁
              · refine Fin.lastCases ?_ ?_ t₂
                · intro hne; exact absurd rfl hne
                · intro t₂₀ _
                  simp only [Fin.snoc_last, Fin.snoc_castSucc]
                  exact farInTrunc_symm (hnew_far t₂₀)
              · intro t₁₀
                refine Fin.lastCases ?_ ?_ t₂
                · intro _
                  simp only [Fin.snoc_last, Fin.snoc_castSucc]
                  exact hnew_far t₁₀
                · intro t₂₀ hne
                  simp only [Fin.snoc_castSucc]
                  exact hv_far t₁₀ t₂₀ (fun h => hne (congrArg Fin.castSucc h))
    rcases hloop2 M' le_rfl with hq | ⟨v, hv_mem, _, hv_far⟩
    · exact Or.inl hq
    · -- Contradiction: `(X, v)` is a `FatModel`, yielding `IsInducedMinorOf H Γ`!
      exfalso
      apply hfree
      have hv_inY : ∀ j : Fin M', v j ∈ Y := fun j => (Finset.mem_inter.mp (hv_mem j)).1
      have hv_le : ∀ j : Fin M', ℓ (v j) ≤ ρ := by
        intro j
        let i0 : Fin M' := ⟨0, by omega⟩
        obtain ⟨x, hx, hrxv, hdxv⟩ := mem_truncBall.mp ((hY_inv i0).2 (hv_inY j))
        have hgt := (hY_inv i0).1 (v j) (hv_inY j) x hx hrxv.symm
        have hne : x ≠ v j := by
          intro hEq; subst hEq; rw [vertexDist_self _ hℓ (v j)] at hgt; linarith
        exact (truncGraph_reachable_ne_imp_le hrxv hne).2
      refine fatModel_isInducedMinorOf hhM heM hℓ hρ X v
        (fun i => (hX_prop i).1) (fun i => (hX_prop i).2.1) (fun i => (hX_prop i).2.2)
        hX_far hv_le hv_far ?_ ?_
      · intro i j u hu x hx hux
        rw [Finset.mem_singleton.mp hu] at hux ⊢
        exact (hY_inv i).1 (v j) (hv_inY j) x hx hux
      · intro i j
        obtain ⟨x, hx, hrxv, hdxv⟩ := mem_truncBall.mp ((hY_inv i).2 (hv_inY j))
        exact ⟨x, hx, hrxv.symm, by rw [vertexDist_symm]; exact hdxv⟩

open Classical in
/-- **Lemma 2.2 (Deterministic `FarSets` Theorem)**:
for any connected `Γ : SimpleGraph (Fin n)` excluding `H : SimpleGraph (Fin h)` as an
induced minor (`h ≤ M'`, `H.edgeFinset.card ≤ M'`, `2 ≤ M'`), any probability measure `μ`,
nonnegative lengths `ℓ`, and `ρ > 0`, letting `J := Nat.clog 2 (4 * M')` and
`r := ρ / (2 * (J : ℝ))`, either:
1. there exists `q : Fin n` with
   `1 / 4 ≤ μ.measure (Finset.univ.filter (fun v => vertexDist Γ ℓ q v ≤ 12 * ρ))`, OR
2. there exist `A, W : Finset (Fin n)` with `1 / 4 ≤ μ.measure A`, `1 / 4 ≤ μ.measure W`,
   and `∀ u ∈ A, ∀ w ∈ W, r < vertexDist Γ ℓ u w`. -/
theorem farSets_exists {h n M' : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hM' : 2 ≤ M') (hhM : h ≤ M') (heM : H.edgeFinset.card ≤ M')
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected) (hfree : IsInducedMinorFree H Γ)
    (μ : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ w, 0 ≤ ℓ w) {ρ : ℝ} (hρ : 0 < ρ) :
    let J : ℕ := Nat.clog 2 (4 * M')
    let r : ℝ := ρ / (2 * (J : ℝ))
    (∃ q : Fin n,
      (1 / 4 : ℝ) ≤ μ.measure (Finset.univ.filter (fun v => vertexDist Γ ℓ q v ≤ 12 * ρ))) ∨
    (∃ A W : Finset (Fin n),
      (1 / 4 : ℝ) ≤ μ.measure A ∧
      (1 / 4 : ℝ) ≤ μ.measure W ∧
      ∀ u ∈ A, ∀ w ∈ W, r < vertexDist Γ ℓ u w) := by
  classical
  intro J r
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (by omega : 0 < M')
  have hJ_ge1 : 1 ≤ J := by
    have h4M : 2 ≤ 4 * M' := by omega
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
    by_contra h0
    have hJ0 : J = 0 := by omega
    rw [show Nat.clog 2 (4 * M') = 0 from hJ0, pow_zero] at hpow
    omega
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ ρ / 2 := by
    dsimp only [r]
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge1
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hJr : (J : ℝ) * r = ρ / 2 := by
    dsimp only [r]; field_simp [ne_of_gt hJ_pos]
  let a : ℝ := 1 / (8 * (M' : ℝ))
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hpowJ : (4 * (M' : ℝ)) ≤ (2 : ℝ) ^ J := by
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
    exact_mod_cast h
  have h2Ja : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ J * a := by
    dsimp only [a]
    have h1 := mul_le_mul_of_nonneg_right hpowJ (by positivity : (0 : ℝ) ≤ 1 / (8 * (M' : ℝ)))
    have h2 : 4 * (M' : ℝ) * (1 / (8 * (M' : ℝ))) = 1 / 2 := by
      field_simp [ne_of_gt hM'_pos]; ring
    linarith
  let BallOut : Prop := ∃ q : Fin n,
    (1 / 4 : ℝ) ≤ μ.measure (Finset.univ.filter (fun v => vertexDist Γ ℓ q v ≤ 12 * ρ))
  let PairOut : Prop := ∃ A W : Finset (Fin n),
    (1 / 4 : ℝ) ≤ μ.measure A ∧ (1 / 4 : ℝ) ≤ μ.measure W ∧
      ∀ u ∈ A, ∀ w ∈ W, r < vertexDist Γ ℓ u w
  -- Strong induction on `m` with `W.card ≤ m`.
  have hind : ∀ m : ℕ, ∀ A W : Finset (Fin n), W.card ≤ m →
      Disjoint A W →
      FarInTrunc Γ ℓ ρ r A W →
      1 - μ.measure W ≤ 2 * μ.measure A →
      (1 / 4 : ℝ) ≤ μ.measure W →
      BallOut ∨ PairOut := by
    intro m
    induction m with
    | zero =>
      intro A W hcard _ _ _ hW4
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      rw [hW0] at hW4; simp [ProbMeasure.measure] at hW4; linarith
    | succ m ih =>
      intro A W hcard hdisj hfar hinv hW4
      by_cases hW_le : μ.measure W ≤ 1 / 2
      · right
        exact ⟨A, W, by linarith, hW4, farInTrunc_imp_vertexDist_gt hconn hℓ hr_le hfar⟩
      · push Not at hW_le
        -- Run `dichotomy_exists` on `W`.
        have hdich := dichotomy_exists hM' hhM heM hfree μ hℓ hρ W hW_le
        -- Extract a seed `S ⊆ W` with `a < μ.measure S` and small `(ρ / 2)`-ball, or `BallOut`.
        have hseed : BallOut ∨ ∃ S : Finset (Fin n), S ⊆ W ∧
            a < μ.measure S ∧
            μ.measure (W ∩ truncBall Γ ℓ ρ S (ρ / 2)) ≤ (1 / 2 : ℝ) * μ.measure W := by
          rcases hdich with ⟨q, hq⟩ | ⟨S₁, S₂, hS₁, hS₂, hSfar⟩
          · by_cases hbig : (1 / 4 : ℝ) ≤ μ.measure (truncBall Γ ℓ ρ {q} (12 * ρ))
            · left
              refine ⟨q, hbig.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun v _ _ => le_of_lt (μ.pos v)))⟩
              intro v hv
              obtain ⟨s, hs, hreach, hdist⟩ := mem_truncBall.mp hv
              rw [Finset.mem_singleton.mp hs] at hreach hdist
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ v, (vertexDist_le_truncDist hℓ hreach).trans hdist⟩
            · push Not at hbig
              right
              let S : Finset (Fin n) := W ∩ truncBall Γ ℓ ρ {q} (11 * ρ)
              refine ⟨S, Finset.inter_subset_left, ?_, ?_⟩
              · dsimp only [S]; rwa [Finset.inter_comm]
              · have hsub : W ∩ truncBall Γ ℓ ρ S (ρ / 2) ⊆ truncBall Γ ℓ ρ {q} (12 * ρ) := by
                  intro v hv
                  have h1 : v ∈ truncBall Γ ℓ ρ (truncBall Γ ℓ ρ {q} (11 * ρ)) (ρ / 2) :=
                    truncBall_mono_set Finset.inter_subset_right (ρ / 2)
                      (Finset.mem_inter.mp hv).2
                  have h2 := truncBall_trans hℓ {q} (11 * ρ) (ρ / 2) h1
                  exact truncBall_mono_rad {q} (by linarith) h2
                have hle := measure_mono μ hsub
                linarith
          · right
            have hdisjB : Disjoint (W ∩ truncBall Γ ℓ ρ S₁ (ρ / 2))
                (W ∩ truncBall Γ ℓ ρ S₂ (ρ / 2)) :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
                (farInTrunc_disjoint_truncBall hℓ (by rwa [show ρ / 2 + ρ / 2 = ρ by ring]))
            have hsum_le : μ.measure (W ∩ truncBall Γ ℓ ρ S₁ (ρ / 2)) +
                μ.measure (W ∩ truncBall Γ ℓ ρ S₂ (ρ / 2)) ≤ μ.measure W := by
              unfold ProbMeasure.measure
              rw [← Finset.sum_union hdisjB]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
                (fun v _ _ => le_of_lt (μ.pos v))
            rcases le_total (μ.measure (W ∩ truncBall Γ ℓ ρ S₁ (ρ / 2)))
                (μ.measure (W ∩ truncBall Γ ℓ ρ S₂ (ρ / 2))) with h1 | h2
            · refine ⟨W ∩ S₁, Finset.inter_subset_left, by rwa [Finset.inter_comm], ?_⟩
              have hsub : W ∩ truncBall Γ ℓ ρ (W ∩ S₁) (ρ / 2) ⊆
                  W ∩ truncBall Γ ℓ ρ S₁ (ρ / 2) :=
                Finset.inter_subset_inter_left (truncBall_mono_set Finset.inter_subset_right _)
              have hle := measure_mono μ hsub
              linarith
            · refine ⟨W ∩ S₂, Finset.inter_subset_left, by rwa [Finset.inter_comm], ?_⟩
              have hsub : W ∩ truncBall Γ ℓ ρ (W ∩ S₂) (ρ / 2) ⊆
                  W ∩ truncBall Γ ℓ ρ S₂ (ρ / 2) :=
                Finset.inter_subset_inter_left (truncBall_mono_set Finset.inter_subset_right _)
              have hle := measure_mono μ hsub
              linarith
        rcases hseed with hBall | ⟨S, hSW, hS_gt, hS_ball⟩
        · exact Or.inl hBall
        · -- Annulus-doubling step on `T j := W ∩ truncBall Γ ℓ ρ S (j * r)`.
          let T : ℕ → Finset (Fin n) := fun j => W ∩ truncBall Γ ℓ ρ S ((j : ℝ) * r)
          have hT0 : a < μ.measure (T 0) := by
            have hsub : S ⊆ T 0 := by
              intro s hs
              exact Finset.mem_inter.mpr ⟨hSW hs, by
                simpa using subset_truncBall hℓ (le_refl (0 : ℝ)) hs⟩
            exact lt_of_lt_of_le hS_gt
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v)))
          have hTJ : μ.measure (T J) ≤ (1 / 2 : ℝ) * μ.measure W := by
            dsimp only [T]; rw [hJr]; exact hS_ball
          have hex_j : ∃ j < J, μ.measure (T (j + 1)) ≤ 2 * μ.measure (T j) := by
            by_contra hnone
            push Not at hnone
            have hgrow : ∀ k ≤ J, (2 : ℝ) ^ k * μ.measure (T 0) ≤ μ.measure (T k) := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k ihk =>
                intro hkJ
                have h1 := hnone k (by omega)
                have h2 := ihk (by omega)
                rw [pow_succ']
                linarith
            have hJgrow := hgrow J le_rfl
            have hW_le1 : μ.measure W ≤ 1 := μ.measure_le_one W
            have hgt : (1 / 2 : ℝ) < (2 : ℝ) ^ J * μ.measure (T 0) := by
              have h1 : (2 : ℝ) ^ J * a < (2 : ℝ) ^ J * μ.measure (T 0) :=
                mul_lt_mul_of_pos_left hT0 (by positivity)
              linarith
            linarith
          obtain ⟨j, hjJ, hj_dbl⟩ := hex_j
          let A' : Finset (Fin n) := A ∪ T j
          let W' : Finset (Fin n) := W \ T (j + 1)
          have hTj_sub_Tj1 : T j ⊆ T (j + 1) :=
            Finset.inter_subset_inter_left (truncBall_mono_rad S (by push_cast; linarith))
          have hTj1_sub_TJ : T (j + 1) ⊆ T J := by
            have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ J)
            exact Finset.inter_subset_inter_left (truncBall_mono_rad S (by nlinarith))
          have hTj1_ne : (T (j + 1)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hSsub : S ⊆ T (j + 1) := by
              intro s hs
              exact Finset.mem_inter.mpr ⟨hSW hs,
                subset_truncBall hℓ (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * r) hs⟩
            have hS0 : S = ∅ := Finset.subset_empty.mp (hemp ▸ hSsub)
            rw [hS0] at hS_gt; simp [ProbMeasure.measure] at hS_gt; linarith
          have hW'_card : W'.card ≤ m := by
            have hssub : W' ⊂ W := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩
              obtain ⟨s, hs⟩ := hTj1_ne
              have hsW : s ∈ W := (Finset.mem_inter.mp hs).1
              rw [← hEq] at hsW
              exact (Finset.mem_sdiff.mp hsW).2 hs
            have := Finset.card_lt_card hssub
            omega
          have hdisj' : Disjoint A' W' := by
            rw [Finset.disjoint_union_left]
            exact ⟨Disjoint.mono_right Finset.sdiff_subset hdisj,
              Finset.disjoint_left.mpr fun v hv1 hv2 =>
                (Finset.mem_sdiff.mp hv2).2 (hTj_sub_Tj1 hv1)⟩
          have hfar' : FarInTrunc Γ ℓ ρ r A' W' := by
            intro u hu w hw huw
            rcases Finset.mem_union.mp hu with huA | huT
            · exact hfar u huA w (Finset.mem_sdiff.mp hw).1 huw
            · by_contra hle; push Not at hle
              have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
              have h1 : w ∈ truncBall Γ ℓ ρ (truncBall Γ ℓ ρ S ((j : ℝ) * r)) r :=
                mem_truncBall.mpr ⟨u, (Finset.mem_inter.mp huT).2, huw, hle⟩
              have h2 := truncBall_trans hℓ S ((j : ℝ) * r) r h1
              have h3 : w ∈ T (j + 1) := Finset.mem_inter.mpr ⟨hwW, by
                have heq : (j : ℝ) * r + r = ((j + 1 : ℕ) : ℝ) * r := by push_cast; ring
                rwa [← heq]⟩
              exact (Finset.mem_sdiff.mp hw).2 h3
          have hA'_meas : μ.measure A' = μ.measure A + μ.measure (T j) := by
            have hAT : Disjoint A (T j) := Disjoint.mono_right Finset.inter_subset_left hdisj
            unfold ProbMeasure.measure
            exact Finset.sum_union hAT
          have hW'_meas : μ.measure W' + μ.measure (T (j + 1)) = μ.measure W := by
            unfold ProbMeasure.measure
            exact Finset.sum_sdiff Finset.inter_subset_left
          have hTj1_le : μ.measure (T (j + 1)) ≤ (1 / 2 : ℝ) * μ.measure W :=
            (Finset.sum_le_sum_of_subset_of_nonneg hTj1_sub_TJ
              (fun v _ _ => le_of_lt (μ.pos v))).trans hTJ
          exact ih A' W' hW'_card hdisj' hfar' (by linarith) (by linarith)
  exact hind n ∅ Finset.univ (by simp) (Finset.disjoint_empty_left _)
    (fun u hu => absurd hu (Finset.notMem_empty u))
    (by rw [μ.measure_univ]; simp [ProbMeasure.measure])
    (by rw [μ.measure_univ]; norm_num)

/-! ### 4d. Unconditional Arbitrary-`H` Average-Distortion Line Embedding -/

/-- Logarithmic bound for `J = Nat.clog 2 (4 * M')`: for `2 ≤ M'`,
`(Nat.clog 2 (4 * M') : ℝ) ≤ 2 * Real.log (4 * (M' : ℝ))`. -/
private theorem clog_four_mul_le_two_log {M' : ℕ} (hM' : 2 ≤ M') :
    (Nat.clog 2 (4 * M') : ℝ) ≤ 2 * Real.log (4 * (M' : ℝ)) := by
  set J : ℕ := Nat.clog 2 (4 * M')
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h4M_gt1 : 1 < 4 * M' := by omega
  have hpred_lt : 2 ^ (J - 1) < 4 * M' := Nat.pow_pred_clog_lt_self (by norm_num) h4M_gt1
  have hJ_ge3 : 3 ≤ J := by
    have hpow : 4 * M' ≤ 2 ^ J := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
    by_contra hlt
    have h1 : J ≤ 2 := by omega
    have h2 : 2 ^ J ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hpowR : (2 : ℝ) ^ (J - 1) < 4 * (M' : ℝ) := by exact_mod_cast hpred_lt
  have hlog_pow : Real.log ((2 : ℝ) ^ (J - 1)) < Real.log (4 * (M' : ℝ)) :=
    Real.log_lt_log (by positivity) hpowR
  rw [Real.log_pow] at hlog_pow
  have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
  rw [hJsub] at hlog_pow
  have hlog4M_ge : 3 * Real.log 2 ≤ Real.log (4 * (M' : ℝ)) := by
    have h8 : (8 : ℝ) ≤ 4 * (M' : ℝ) := by exact_mod_cast (by omega : 8 ≤ 4 * M')
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h8
    linarith
  nlinarith only [hlog2, hlog_pow, hlog4M_ge]

/-- **Unconditional Single-Graph Average-Distortion Line Embedding for Arbitrary `H`**:
for EVERY finite simple graph `H : SimpleGraph (Fin h)`, connected `Γ : SimpleGraph (Fin n)`
excluding `H` as an induced minor, arbitrary probability measure `μ : ProbMeasure n`, and
nonnegative vertex lengths `ℓ`, there exists an edge-Lipschitz 1D map `g : Fin n → ℝ` with
`avgVertexDist Γ μ ℓ / (1536 * Real.log (4 * max h (max H.edgeFinset.card 2))) ≤ lineSpread μ g`. -/
theorem inducedMinorFree_lineAvgDistortion {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected) (hfree : IsInducedMinorFree H Γ)
    (μ : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v : Fin n, 0 ≤ ℓ v) :
    let M' : ℕ := max h (max H.edgeFinset.card 2)
    let D : ℝ := 1536 * Real.log (4 * (M' : ℝ))
    ∃ g : Fin n → ℝ,
      IsEdgeVertexLip Γ ℓ g ∧
      avgVertexDist Γ μ ℓ / D ≤ lineSpread μ g := by
  classical
  intro M' D
  have hM'_ge2 : 2 ≤ M' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hhM : h ≤ M' := le_max_left _ _
  have heM : H.edgeFinset.card ≤ M' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (4 * (M' : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'_ge2
    linarith
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set Δ : ℝ := avgVertexDist Γ μ ℓ
  have hΔ_nn : 0 ≤ Δ := avgVertexDist_nonneg Γ μ hℓ
  by_cases hΔ0 : Δ = 0
  · refine ⟨fun _ => 0, fun u v _ => by simp; linarith [hℓ u, hℓ v], ?_⟩
    rw [hΔ0, zero_div]
    exact lineSpread_nonneg μ _
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    let ρ : ℝ := Δ / 48
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    let J : ℕ := Nat.clog 2 (4 * M')
    let r : ℝ := ρ / (2 * (J : ℝ))
    have hJ_ge3 : 3 ≤ J := by
      have hpow : 4 * M' ≤ 2 ^ J := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
      by_contra hlt
      have h1 : J ≤ 2 := by omega
      have h2 : 2 ^ J ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h1
      omega
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have h768J_le_D : 768 * (J : ℝ) ≤ D := by
      have hc := clog_four_mul_le_two_log hM'_ge2
      dsimp only [D, J]; linarith
    rcases farSets_exists hM'_ge2 hhM heM hconn hfree μ hℓ hρ_pos with
        ⟨q, hq_ball⟩ | ⟨A, W, hA_meas, hW_meas, hAW_far⟩
    · -- Outcome 1: heavy ball `S := B_ℓ(q, 12 ρ)` -> `g(v) := d_ℓ(v, S)`.
      let S : Finset (Fin n) := Finset.univ.filter (fun v => vertexDist Γ ℓ q v ≤ 12 * ρ)
      let g : Fin n → ℝ := fun v => vertexDistSet Γ ℓ v S
      refine ⟨g, vertexDistSet_isEdgeVertexLip hconn hℓ S, ?_⟩
      have hS_ne : S.Nonempty := by
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩⟩
        rw [vertexDist_self Γ hℓ q]; positivity
      -- Triangle inequality: `d_ℓ(u, q) ≤ g u + 12 * ρ`.
      have hduq_le : ∀ u : Fin n, vertexDist Γ ℓ u q ≤ g u + 12 * ρ := by
        intro u
        obtain ⟨z, hzS, hzu⟩ := Finset.exists_mem_eq_inf' hS_ne (fun w => vertexDist Γ ℓ u w)
        have hgu : g u = vertexDist Γ ℓ u z := by
          dsimp only [g, vertexDistSet]; rw [dif_pos hS_ne]; exact hzu
        have hzq : vertexDist Γ ℓ z q ≤ 12 * ρ := by
          rw [vertexDist_symm]; exact (Finset.mem_filter.mp hzS).2
        have htri := vertexDist_triangle Γ hℓ (hconn u z) (hconn z q)
        linarith
      -- `Δ ≤ 2 * ∑ u, μ u * g u + 24 * ρ`, so `∑ u, μ u * g u ≥ Δ / 4`.
      have hmean_ge : Δ / 4 ≤ ∑ u : Fin n, μ u * g u := by
        have hΔ_le : Δ ≤ ∑ u : Fin n, ∑ v : Fin n,
            μ u * μ v * (vertexDist Γ ℓ u q + vertexDist Γ ℓ v q) := by
          dsimp only [Δ, avgVertexDist]
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
          have htri := vertexDist_triangle Γ hℓ (hconn u q) (hconn q v)
          rw [vertexDist_symm Γ ℓ q v] at htri
          exact htri
        have hsum_eval : ∑ u : Fin n, ∑ v : Fin n,
              μ u * μ v * (vertexDist Γ ℓ u q + vertexDist Γ ℓ v q) =
            2 * ∑ u : Fin n, μ u * vertexDist Γ ℓ u q := by
          have hsplit : ∀ u v : Fin n,
              μ u * μ v * (vertexDist Γ ℓ u q + vertexDist Γ ℓ v q) =
                (μ u * vertexDist Γ ℓ u q) * μ v + μ u * (μ v * vertexDist Γ ℓ v q) :=
            fun _ _ => by ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hA : ∑ u : Fin n, ∑ v : Fin n, (μ u * vertexDist Γ ℓ u q) * μ v =
              ∑ u : Fin n, μ u * vertexDist Γ ℓ u q := by
            apply Finset.sum_congr rfl; intro u _
            rw [← Finset.mul_sum, μ.sum_eq_one, mul_one]
          have hB : ∑ u : Fin n, ∑ v : Fin n, μ u * (μ v * vertexDist Γ ℓ v q) =
              ∑ v : Fin n, μ v * vertexDist Γ ℓ v q := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro v _
            rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
          rw [hA, hB]; ring
        have hsum_g : ∑ u : Fin n, μ u * vertexDist Γ ℓ u q ≤
            (∑ u : Fin n, μ u * g u) + 12 * ρ := by
          calc
            ∑ u : Fin n, μ u * vertexDist Γ ℓ u q
                ≤ ∑ u : Fin n, μ u * (g u + 12 * ρ) :=
                  Finset.sum_le_sum fun u _ =>
                    mul_le_mul_of_nonneg_left (hduq_le u) (le_of_lt (μ.pos u))
            _ = (∑ u : Fin n, μ u * g u) + (∑ u : Fin n, μ u) * (12 * ρ) := by
                  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun u _ => by ring
            _ = (∑ u : Fin n, μ u * g u) + 12 * ρ := by rw [μ.sum_eq_one, one_mul]
        dsimp only [ρ] at hsum_g
        linarith
      -- Lower-bound `lineSpread μ g ≥ (1 / 2) * ∑ u, μ u * g u` using `g = 0` on `S`.
      have hzero : ∀ z ∈ S, g z = 0 := fun z hz => vertexDistSet_eq_zero_of_mem Γ hℓ hz
      have hgnn : ∀ u : Fin n, 0 ≤ g u := fun u => vertexDistSet_nonneg Γ hℓ u S
      have hsum_compl : ∑ u ∈ Sᶜ, μ u * g u = ∑ u : Fin n, μ u * g u := by
        have hsplit : ∑ u : Fin n, μ u * g u = (∑ u ∈ S, μ u * g u) + (∑ u ∈ Sᶜ, μ u * g u) := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have hS0 : ∑ u ∈ S, μ u * g u = 0 :=
          Finset.sum_eq_zero fun z hz => by rw [hzero z hz, mul_zero]
        linarith
      have hspread_ge : 2 * μ.measure S * (∑ u : Fin n, μ u * g u) ≤ lineSpread μ g := by
        have hsplit : lineSpread μ g =
            (∑ u ∈ S, ∑ v : Fin n, μ u * μ v * |g u - g v|) +
            (∑ u ∈ Sᶜ, ∑ v : Fin n, μ u * μ v * |g u - g v|) := by
          unfold lineSpread
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have hp1 : μ.measure S * (∑ v : Fin n, μ v * g v) ≤
            ∑ u ∈ S, ∑ v : Fin n, μ u * μ v * |g u - g v| := by
          have hsub : ∑ u ∈ S, ∑ v ∈ Sᶜ, μ u * μ v * |g u - g v| ≤
              ∑ u ∈ S, ∑ v : Fin n, μ u * μ v * |g u - g v| :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
                mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v))) (abs_nonneg _)
          have heq : ∑ u ∈ S, ∑ v ∈ Sᶜ, μ u * μ v * |g u - g v| =
              μ.measure S * (∑ v ∈ Sᶜ, μ v * g v) := by
            unfold ProbMeasure.measure; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u hu
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            rw [hzero u hu, zero_sub, abs_neg, abs_of_nonneg (hgnn v)]; ring
          rw [heq, hsum_compl] at hsub; exact hsub
        have hp2 : μ.measure S * (∑ u : Fin n, μ u * g u) ≤
            ∑ u ∈ Sᶜ, ∑ v : Fin n, μ u * μ v * |g u - g v| := by
          have hsub : ∑ u ∈ Sᶜ, ∑ v ∈ S, μ u * μ v * |g u - g v| ≤
              ∑ u ∈ Sᶜ, ∑ v : Fin n, μ u * μ v * |g u - g v| :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
                mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v))) (abs_nonneg _)
          have heq : ∑ u ∈ Sᶜ, ∑ v ∈ S, μ u * μ v * |g u - g v| =
              μ.measure S * (∑ u ∈ Sᶜ, μ u * g u) := by
            rw [Finset.sum_comm]; unfold ProbMeasure.measure; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro v hv
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [hzero v hv, sub_zero, abs_of_nonneg (hgnn u)]; ring
          rw [heq, hsum_compl] at hsub; exact hsub
        linarith
      have h8_le_D : (8 : ℝ) ≤ D := by
        have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge3
        linarith
      have hdiv_le : Δ / D ≤ Δ / 8 :=
        div_le_div_of_nonneg_left (le_of_lt hΔ_pos) (by norm_num) h8_le_D
      have hmean_nn : 0 ≤ ∑ u : Fin n, μ u * g u := by linarith
      nlinarith only [hdiv_le, hmean_ge, hspread_ge, hq_ball, hmean_nn]
    · -- Outcome 2: two far sets `(A, W)` -> `g(v) := d_ℓ(v, A)`.
      let g : Fin n → ℝ := fun v => vertexDistSet Γ ℓ v A
      refine ⟨g, vertexDistSet_isEdgeVertexLip hconn hℓ A, ?_⟩
      have hA_ne : A.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp] at hA_meas; simp [ProbMeasure.measure] at hA_meas; linarith
      have hr_pos : 0 < r := by dsimp only [r]; positivity
      have hdisjAW : Disjoint A W := by
        rw [Finset.disjoint_left]; intro u huA huW
        have hgt := hAW_far u huA u huW
        rw [vertexDist_self Γ hℓ u] at hgt; linarith
      have hgA : ∀ u ∈ A, g u = 0 := fun u hu => vertexDistSet_eq_zero_of_mem Γ hℓ hu
      have hgW : ∀ w ∈ W, r ≤ g w := by
        intro w hw
        dsimp only [g, vertexDistSet]; rw [dif_pos hA_ne]
        apply Finset.le_inf' hA_ne; intro u hu
        rw [vertexDist_symm]
        exact le_of_lt (hAW_far u hu w hw)
      have hspread_ge : 2 * μ.measure A * μ.measure W * r ≤ lineSpread μ g := by
        have hsplit : (∑ u ∈ A, ∑ v ∈ W, μ u * μ v * |g u - g v|) +
            (∑ u ∈ W, ∑ v ∈ A, μ u * μ v * |g u - g v|) ≤ lineSpread μ g := by
          have h1 : (∑ u ∈ A, ∑ v ∈ W, μ u * μ v * |g u - g v|) +
              (∑ u ∈ W, ∑ v ∈ A, μ u * μ v * |g u - g v|) ≤
              (∑ u ∈ A, ∑ v : Fin n, μ u * μ v * |g u - g v|) +
              (∑ u ∈ W, ∑ v : Fin n, μ u * μ v * |g u - g v|) :=
            add_le_add
              (Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
                  mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v))) (abs_nonneg _))
              (Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
                  mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v))) (abs_nonneg _))
          have h2 : (∑ u ∈ A, ∑ v : Fin n, μ u * μ v * |g u - g v|) +
              (∑ u ∈ W, ∑ v : Fin n, μ u * μ v * |g u - g v|) =
              ∑ u ∈ A ∪ W, ∑ v : Fin n, μ u * μ v * |g u - g v| :=
            (Finset.sum_union hdisjAW).symm
          have h3 : ∑ u ∈ A ∪ W, ∑ v : Fin n, μ u * μ v * |g u - g v| ≤ lineSpread μ g :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
              Finset.sum_nonneg fun v _ =>
                mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v))) (abs_nonneg _)
          linarith
        have hAW : μ.measure A * μ.measure W * r ≤
            ∑ u ∈ A, ∑ v ∈ W, μ u * μ v * |g u - g v| := by
          have hrew : μ.measure A * μ.measure W * r = ∑ u ∈ A, ∑ v ∈ W, μ u * μ v * r := by
            unfold ProbMeasure.measure
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hrew]
          apply Finset.sum_le_sum; intro u hu
          apply Finset.sum_le_sum; intro v hv
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
          rw [hgA u hu, zero_sub, abs_neg, abs_of_nonneg (le_trans (le_of_lt hr_pos) (hgW v hv))]
          exact hgW v hv
        have hWA : μ.measure A * μ.measure W * r ≤
            ∑ u ∈ W, ∑ v ∈ A, μ u * μ v * |g u - g v| := by
          have hrew : μ.measure A * μ.measure W * r = ∑ u ∈ W, ∑ v ∈ A, μ u * μ v * r := by
            rw [mul_comm (μ.measure A) (μ.measure W)]
            unfold ProbMeasure.measure
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hrew]
          apply Finset.sum_le_sum; intro u hu
          apply Finset.sum_le_sum; intro v hv
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
          rw [hgA v hv, sub_zero, abs_of_nonneg (le_trans (le_of_lt hr_pos) (hgW u hu))]
          exact hgW u hu
        linarith
      have hr8 : Δ / D ≤ r / 8 := by
        have hr_eq : r / 8 = Δ / (768 * (J : ℝ)) := by
          dsimp only [r, ρ]; field_simp [ne_of_gt hJ_pos]; ring
        rw [hr_eq]
        exact div_le_div_of_nonneg_left (le_of_lt hΔ_pos) (by positivity) h768J_le_D
      have hprod_ge : (1 / 16 : ℝ) ≤ μ.measure A * μ.measure W := by
        nlinarith only [hA_meas, hW_meas]
      have h2prod : r / 8 ≤ 2 * μ.measure A * μ.measure W * r := by
        nlinarith only [hprod_ge, hr_pos]
      linarith

/-- **Unconditional Hereditary Average-Distortion Line-Embedding Theorem for Arbitrary `H`**:
for EVERY finite simple graph `H : SimpleGraph (Fin h)` and `Γ : SimpleGraph (Fin n)` with
`IsInducedMinorFree H Γ`, `Γ` unconditionally satisfies
`HasHereditaryLineAvgDistortion Γ (1536 * Real.log (4 * max h (max H.edgeFinset.card 2)))`
for ALL induced subgraphs, ALL vertex lengths `ℓ ≥ 0`, and ALL probability measures `μ`. -/
theorem inducedMinorFree_hasHereditaryLineAvgDistortion {h n : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (hfree : IsInducedMinorFree H Γ) :
    HasHereditaryLineAvgDistortion Γ
      (1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) := by
  intro k ι μ ℓ hconn hℓ
  have hcast : ((max h (max H.edgeFinset.card 2) : ℕ) : ℝ) =
      max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by push_cast; rfl
  simpa only [hcast] using inducedMinorFree_lineAvgDistortion hconn (hfree.comap ι) μ hℓ

end FarSetsAndLineEmbedding

/-! ## Section 5: Unconditional Arbitrary-`H` `γ_{5/3}` Bound & `tSpectralSolve` Corollaries -/

section UnconditionalGammaAndWordRAM

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-- Helper: `0 < 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))`. -/
private theorem arb_lineDistortion_pos {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    0 < 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) := by
  have hge2 : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog : 0 < Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) :=
    Real.log_pos (by linarith)
  positivity

/-- **Unconditional Balanced Reweighted Eigenvalue Bound (`γ_{5/3}`) for Arbitrary
`H`-Induced-Minor-Free Graphs**:
with ZERO intermediate hypotheses beyond `IsInducedMinorFree H Γ` (NO
`HasHereditaryLineAvgDistortion`, NO restriction to `K_h^{(1)}`), whenever `∀ v, π v ≤ 1 / 4`
and `∀ v, (deg Γ v : ℝ) * c v ≤ C` (`0 < C`),
`gammaKappa G π (vertexCostCapacities G c hc) (5 / 3) ≤
  80000 * (1536 * Real.log (4 * max h (max H.edgeFinset.card 2)))² *
    (h + H.edgeFinset.card + 1) * C`. -/
theorem inducedMinorFree_gamma_balanced_le {h n m : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (hfree : IsInducedMinorFree H Γ)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 4)
    {c : Fin n → ℝ} (hc : ∀ v, 0 < c v)
    {C : ℝ} (hC : 0 < C) (hdegC : ∀ v : Fin n, (deg Γ v : ℝ) * c v ≤ C) :
    gammaKappa G π (vertexCostCapacities G c hc) (5 / 3) ≤
      80000 * (1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) ^ 2 *
        ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) * C := by
  set M_edge : ℝ := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  set D : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  have hM_pos : 0 < M_edge := by dsimp only [M_edge]; positivity
  have hD_pos : 0 < D := arb_lineDistortion_pos H
  have h2C_pos : 0 < 2 * C := by positivity
  have hMC_pos : 0 < M_edge * (2 * C) := mul_pos hM_pos h2C_pos
  let Δ₀ : ℝ := 1 / (100 * Real.sqrt (M_edge * (2 * C)))
  have hΔ₀_pos : 0 < Δ₀ := by dsimp only [Δ₀]; positivity
  have hpi2 : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by linarith [hpi v]
  have hline : HasHereditaryLineAvgDistortion Γ D :=
    inducedMinorFree_hasHereditaryLineAvgDistortion hfree
  have hgam := gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 hc hΔ₀_pos hD_pos
    (fun k ι μ hμ hconn => by
      let c' : Fin k → ℝ := fun i => c (ι i) * μ i / π (ι i)
      have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
        div_pos (mul_pos (hc (ι i)) (μ.pos i)) (π.pos (ι i))
      have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by linarith [hμ i, hpi (ι i)]
      have hk_ge2 : 2 ≤ k := by
        by_contra hk1
        have hk_eq1 : k = 1 := by have := μ.pos_n; omega
        have h1 : (1 : ℝ) = ∑ i : Fin k, μ i := μ.sum_eq_one.symm
        have hle : ∑ i : Fin k, μ i ≤ ∑ _i : Fin k, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => hμ_half i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hk_eq1, Nat.cast_one, one_mul] at hle
        linarith
      have hdegC' : ∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * C := fun i => by
        have hc'_le : c' i ≤ 2 * c (ι i) := by
          dsimp only [c']
          rw [div_le_iff₀ (π.pos (ι i))]
          have h1 := mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hc (ι i)))
          linarith
        have hdeg_le : (deg (Γ.comap ι) i : ℝ) ≤ (deg Γ (ι i) : ℝ) :=
          Nat.cast_le.mpr (deg_comap_le Γ ι i)
        calc (deg (Γ.comap ι) i : ℝ) * c' i
            ≤ (deg Γ (ι i) : ℝ) * (2 * c (ι i)) :=
              mul_le_mul hdeg_le hc'_le (le_of_lt (hc' i)) (by positivity)
          _ = 2 * ((deg Γ (ι i) : ℝ) * c (ι i)) := by ring
          _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hdegC (ι i)) (by norm_num)
      obtain ⟨ℓ, hℓ_nn, hℓ_bud, hℓ_avg⟩ :=
        inducedMinorFree_exists_dualLengths_spread hk_ge2 hconn (hfree.comap ι)
          μ hμ_half hc' h2C_pos hdegC'
      obtain ⟨g, hLip, hspread⟩ := hline k ι μ ℓ hconn hℓ_nn
      exact ⟨ℓ, g, hℓ_nn, hℓ_bud, hℓ_avg, hLip, hspread⟩)
  have hrhs : 4 * D ^ 2 / Δ₀ ^ 2 = 80000 * D ^ 2 * M_edge * C := by
    dsimp only [Δ₀]
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hMC_pos)]
    field_simp [ne_of_gt hM_pos, ne_of_gt hC]
    ring
  exact hgam.trans_eq hrhs

/-- **Unconditional Arbitrary-`H` Dual Vertex-Length Guarantee for `SpectralSolveInput.accepts`**:
with ZERO external hypotheses beyond `IsInducedMinorFree H Γ`, at inverse-degree costs
`invDegCost x.1.n Γ` and `κ = 5 / 3` (`∀ v, π v ≤ 1 / 4`), the normalized embedding `f`
returned by `TSpectralSolve` admits edge-Lipschitz dual vertex lengths `ℓ ≥ 0` with
`∑ v, ℓ v ≤ (921600 * log(4 * max h (max |E(H)| 2)) * √(h + |E(H)| + 1) + 2 * √(δ / n)) *
  √(∑_v (deg_Γ(v) + 1))`
(i.e. `O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(2m + n))`). -/
theorem accepts_inducedMinorFree_dualLengths (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hpi : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4)
    (hc : x.1.toCapacities x.2 =
      vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
        (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hfree : IsInducedMinorFree H Γ) :
    let π := x.1.toMeasure x.2
    let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let D : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
    let L_ub : ℝ :=
      (600 * D * Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
          2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
    ∃ ℓ : Fin x.1.n → ℝ,
      (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
        (1 - 1 / (33554432 * κ_out)) := by
  dsimp only
  set π := x.1.toMeasure x.2
  set M_edge : ℝ := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  set D : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  have hM_pos : 0 < M_edge := by dsimp only [M_edge]; positivity
  have hsM_pos : 0 < Real.sqrt M_edge := Real.sqrt_pos.mpr hM_pos
  have hD_pos : 0 < D := arb_lineDistortion_pos H
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by linarith [hpi v]
  have h2n_pos : (0 : ℝ) < 2 * (x.1.n : ℝ) := by
    have : (0 : ℝ) < (x.1.n : ℝ) := Nat.cast_pos.mpr π.pos_n
    positivity
  have hline : HasHereditaryLineAvgDistortion Γ D :=
    inducedMinorFree_hasHereditaryLineAvgDistortion hfree
  have hsep := accepts_invDeg_lineAvgDistortion_sep x y hacc hbi hpi2 hc hk hκ
    (c₀ := 1 / 100) (h := Real.sqrt M_edge) (D := D) (by norm_num) hsM_pos hD_pos
    (fun k ι μ hμ hconn hdegC' => by
      let c' : Fin k → ℝ := fun i => invDegCost x.1.n Γ (ι i) * μ i / π (ι i)
      have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
        div_pos (mul_pos (invDegCost_pos Γ π.pos_n (ι i)) (μ.pos i)) (π.pos (ι i))
      have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by linarith [hμ i, hpi (ι i)]
      have hk_ge2 : 2 ≤ k := by
        by_contra hk1
        have hk_eq1 : k = 1 := by have := μ.pos_n; omega
        have h1 : (1 : ℝ) = ∑ i : Fin k, μ i := μ.sum_eq_one.symm
        have hle : ∑ i : Fin k, μ i ≤ ∑ _i : Fin k, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => hμ_half i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hk_eq1, Nat.cast_one, one_mul] at hle
        linarith
      obtain ⟨ℓ, hℓ_nn, hℓ_bud, hℓ_avg⟩ :=
        inducedMinorFree_exists_dualLengths_spread hk_ge2 hconn (hfree.comap ι)
          μ hμ_half hc' h2n_pos hdegC'
      obtain ⟨g, hLip, hspread⟩ := hline k ι μ ℓ hconn hℓ_nn
      refine ⟨ℓ, g, hℓ_nn, hℓ_bud, ?_, hLip, hspread⟩
      have heq : (1 / 100 : ℝ) / (Real.sqrt M_edge * Real.sqrt (2 * (x.1.n : ℝ))) =
          1 / (100 * Real.sqrt (M_edge * (2 * (x.1.n : ℝ)))) := by
        rw [Real.sqrt_mul (le_of_lt hM_pos)]; ring
      rwa [heq])
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, hRad, _⟩ := hsep
  have hLub_eq :
      (6 * D * Real.sqrt M_edge / (1 / 100 : ℝ) + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) =
      (600 * D * Real.sqrt M_edge + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) := by ring
  rw [hLub_eq] at hℓ_sum hBG hRad
  exact ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, hRad⟩

/-- **Unconditional `Õ(n + m)` Word-RAM Corollary (`tSpectralSolve`) for Arbitrary
`H`-Induced-Minor-Free Graphs**:
running `tSpectralSolve` with inverse-degree costs `invDegCost` at `κ = 5 / 3` (`∀ v, π v ≤ 1 / 4`)
returns in genuine `Õ(n + m)` Word-RAM time (`SolvesNearLinearMC`) a `(5 / 3)`-balanced embedding
admitting edge-Lipschitz dual vertex lengths `ℓ` of total weight
`O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(2m + n))`,
**unconditionally from `IsInducedMinorFree H Γ` alone**. -/
theorem tSpectralSolve_inducedMinorFree_dualLengths (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_minor : ℕ} {H : SimpleGraph (Fin h_minor)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let π := x.1.toMeasure x.2
          let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
            normalizeEmbed π (Output.embedding y)
          let D : ℝ :=
            1536 * Real.log (4 * max (h_minor : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          let L_ub : ℝ :=
            (600 * D * Real.sqrt ((h_minor : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
          ∃ ℓ : Fin x.1.n → ℝ,
            (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
            (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
            ∑ v : Fin x.1.n, ℓ v ≤ L_ub) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_Γ} hbi hpi hc hk hκ {_hm} {_H} _ hfree => by
      obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, _, _, _⟩ :=
        accepts_inducedMinorFree_dualLengths x y hacc hbi hpi hc hk hκ hfree
      exact ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum⟩⟩)

/-- **Unconditional `FarSets` Part III Rounding for Arbitrary `H`-Induced-Minor-Free Graphs**
(ZERO `HasCutOrCluster`, ZERO `HasHereditaryLineAvgDistortion`):
given a connected `H`-induced-minor-free graph `Γ`, a `κ`-balanced embedding `f` (`1 ≤ κ`,
centred, `3 / 4 ≤ normSq π f`, `∀ v, vecNormSq (f v) ≤ κ`), and edge-Lipschitz vertex lengths
`ℓ ≥ 0`, `(Γ, π)` admits a `(1 - 1 / (8 * κ))`-component separator of size at most
`192 * Real.log (4 * max h (max H.edgeFinset.card 2)) * ∑ v, ℓ v`. -/
theorem inducedMinorFree_farSets_round_sep {h n k : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected) (hfree : IsInducedMinorFree H Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v : Fin n, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    HasComponentSeparator Γ π
      (192 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) * ∑ v : Fin n, ℓ v)
      (1 - 1 / (8 * κ)) := by
  classical
  let M' : ℕ := max h (max H.edgeFinset.card 2)
  have hM'_ge2 : 2 ≤ M' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hhM : h ≤ M' := le_max_left _ _
  have heM : H.edgeFinset.card ≤ M' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM'_cast : (M' : ℝ) = max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
    dsimp only [M']; push_cast; rfl
  let J : ℕ := Nat.clog 2 (4 * M')
  have hJ_ge3 : 3 ≤ J := by
    have hpow : 4 * M' ≤ 2 ^ J := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
    by_contra hlt
    have h1 : J ≤ 2 := by omega
    have h2 : 2 ^ J ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlog_ge : (J : ℝ) ≤ 2 * Real.log (4 * (M' : ℝ)) := clog_four_mul_le_two_log hM'_ge2
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg fun v _ => hℓ v
  have hρ_pos : (0 : ℝ) < 1 / 48 := by norm_num
  rcases farSets_exists hM'_ge2 hhM heM hconn hfree π hℓ hρ_pos with
      ⟨q, hq_ball⟩ | ⟨A, W, hA_meas, hW_meas, hAW_far⟩
  · -- Outcome 1: heavy ball `K := {v | vertexDist Γ ℓ q v ≤ 1 / 4}` of mass `≥ 1 / 4`.
    let K : Finset (Fin n) := Finset.univ.filter (fun v => vertexDist Γ ℓ q v ≤ 12 * (1 / 48))
    let g : Fin n → ℝ := truncVertexDist Γ ℓ q (1 / 2)
    have hLip : IsEdgeVertexLip Γ ℓ g := truncVertexDist_isEdgeVertexLip Γ hℓ q (1 / 2)
    obtain ⟨θ, hθ_lo, hθ_hi, hcard, hcomp⟩ :=
      vertexDist_threshold_sweep_exists Γ hℓ hLip (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    let M : Finset (Fin n) :=
      Finset.univ.filter (fun u : Fin n => (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f q u))
    have hK_le : ∀ u ∈ K, g u ≤ 1 / 4 := by
      intro u hu
      have hdu : vertexDist Γ ℓ q u ≤ 1 / 4 := by
        have := (Finset.mem_filter.mp hu).2; linarith
      dsimp only [g, truncVertexDist]
      rw [if_pos (hconn q u)]
      exact (min_le_right _ _).trans hdu
    have hM_ge : ∀ u ∈ M, (1 / 2 : ℝ) ≤ g u := by
      intro u hu
      have hdist_u : (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f q u) := (Finset.mem_filter.mp hu).2
      dsimp only [g, truncVertexDist]
      split_ifs with hru
      · exact le_min le_rfl (hdist_u.trans (sqrt_sqDist_le_vertexDist hf_lip hru))
      · exact le_rfl
    have hM_mass : 1 / (8 * κ) ≤ π.measure M := farSet_measure_ge π hκ hcent hnorm hbound q
    have h18k_le14 : 1 / (8 * κ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
    have hmin_ge : 1 / (8 * κ) ≤ min (π.measure K) (π.measure M) :=
      le_min (h18k_le14.trans hq_ball) hM_mass
    refine ⟨threshS g ℓ θ, ?_, fun c => ?_⟩
    · have hcard4 : ((threshS g ℓ θ).card : ℝ) ≤ 4 * ∑ v : Fin n, ℓ v := by
        have heq : (∑ v : Fin n, ℓ v) / ((1 / 2 : ℝ) - 1 / 4) = 4 * ∑ v : Fin n, ℓ v := by ring
        linarith
      have h4_le : (4 : ℝ) ≤ 192 * Real.log (4 * (M' : ℝ)) := by
        have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge3
        linarith
      rw [← hM'_cast]
      exact hcard4.trans (mul_le_mul_of_nonneg_right h4_le hL_nn)
    · have hc := hcomp π K M hK_le hM_ge c
      linarith
  · -- Outcome 2: two far sets `A, W` of mass `≥ 1 / 4` at distance `> r = 1 / (96 * J)`.
    let r : ℝ := (1 / 48 : ℝ) / (2 * (J : ℝ))
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hA_ne : A.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hA_meas; simp [ProbMeasure.measure] at hA_meas; linarith
    let g : Fin n → ℝ := fun v => vertexDistSet Γ ℓ v A
    have hLip : IsEdgeVertexLip Γ ℓ g := vertexDistSet_isEdgeVertexLip hconn hℓ A
    obtain ⟨θ, _, _, hcard, hcomp⟩ :=
      vertexDist_threshold_sweep_exists Γ hℓ hLip hr_pos
    have hA_le : ∀ u ∈ A, g u ≤ 0 := fun u hu => by
      rw [show g u = 0 from vertexDistSet_eq_zero_of_mem Γ hℓ hu]
    have hW_ge : ∀ w ∈ W, r ≤ g w := by
      intro w hw
      dsimp only [g, vertexDistSet]; rw [dif_pos hA_ne]
      apply Finset.le_inf' hA_ne; intro u hu
      rw [vertexDist_symm]
      exact le_of_lt (hAW_far u hu w hw)
    refine ⟨threshS g ℓ θ, ?_, fun c => ?_⟩
    · have heq : (∑ v : Fin n, ℓ v) / (r - 0) = (96 * (J : ℝ)) * ∑ v : Fin n, ℓ v := by
        dsimp only [r]; field_simp [ne_of_gt hJ_pos]; ring
      rw [heq] at hcard
      rw [← hM'_cast]
      have hfac : 96 * (J : ℝ) ≤ 192 * Real.log (4 * (M' : ℝ)) := by linarith
      exact hcard.trans (mul_le_mul_of_nonneg_right hfac hL_nn)
    · have hc := hcomp π A W hA_le hW_ge c
      have hmin : (1 / 4 : ℝ) ≤ min (π.measure A) (π.measure W) := le_min hA_meas hW_meas
      have h18k_le14 : 1 / (8 * κ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith

/-- **Unconditional `Õ(n + m)` Word-RAM Optimal Separator Corollary for Connected Arbitrary
`H`-Induced-Minor-Free Graphs** (ZERO `HasCutOrCluster`, ZERO `HasHereditaryLineAvgDistortion`):
running `tSpectralSolve` with inverse-degree costs `invDegCost` at `κ = 5 / 3` (`∀ v, π v ≤ 1 / 4`)
returns a `(5 / 3)`-balanced embedding that rounds via `FarSets` to a
`(1 - 1 / (8 * κ_out))`-component separator of size
`O(√(|V(H)| + |E(H)| + 1) · log²(|V(H)| + |E(H)| + 2) · √(2m + n))`
in genuine `Õ(n + m)` Word-RAM time! -/
theorem tSpectralSolve_inducedMinorFree_unconditional_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        Γ.Connected →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_minor : ℕ} {H : SimpleGraph (Fin h_minor)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let π := x.1.toMeasure x.2
          let κ_out : ℝ := 1280 / (3 * x.1.ε)
          let logM : ℝ := Real.log (4 * max (h_minor : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          let L_ub : ℝ :=
            (921600 * logM * Real.sqrt ((h_minor : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
          HasComponentSeparator Γ π (192 * logM * L_ub) (1 - 1 / (8 * κ_out))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_Γ} hbi hconn hpi hc hk hκ {_hm} {_H} _ hfree => by
      dsimp only
      set π := x.1.toMeasure x.2
      set f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
      set κ_out : ℝ := 1280 / (3 * x.1.ε)
      set logM : ℝ := Real.log (4 * max (_hm : ℝ) (max (_H.edgeFinset.card : ℝ) 2))
      obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, _, _, _⟩ :=
        accepts_inducedMinorFree_dualLengths x y hacc hbi hpi hc hk hκ hfree
      have hε_pos : 0 < x.1.ε := x.2.eps_pos_real
      have hε_le1 : x.1.ε ≤ 1 := by
        unfold DirectedSpectralData.ε
        exact (div_le_one x.2.U_pos_real).mpr (by exact_mod_cast x.2.eps_le)
      have hκ_ge1 : (1 : ℝ) ≤ κ_out := by
        dsimp only [κ_out]
        rw [one_le_div (by positivity : (0 : ℝ) < 3 * x.1.ε)]
        linarith
      have heff : x.1.effKappa = 5 / 3 := by
        unfold DirectedSpectralData.effKappa; rw [if_neg hk, hκ]
      have hκ_eq : 8 * x.1.effKappa / (x.1.ε / 32) = κ_out := by
        rw [heff]; dsimp only [κ_out]; field_simp [ne_of_gt hε_pos]; ring
      obtain ⟨_, _, _, _, _, _, hf_bal_raw, _, _⟩ := hacc
      have hf_bal : IsBalanced π κ_out f := by rwa [hκ_eq] at hf_bal_raw
      obtain ⟨Z, hZc, hZcomp⟩ := inducedMinorFree_farSets_round_sep hconn hfree π hκ_ge1
        hf_bal.1.1 (by linarith [hf_bal.1.2]) hf_bal.2 hℓ_nn hℓ_lip
      have hlogM_nn : 0 ≤ logM := by
        have hpos : 0 < 1536 * logM := arb_lineDistortion_pos _H
        linarith
      have hsum_eq :
          (600 * (1536 * logM) * Real.sqrt ((_hm : ℝ) + (_H.edgeFinset.card : ℝ) + 1) +
              2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
            Real.sqrt (∑ v : Fin x.1.n, ((deg _Γ v : ℝ) + 1)) =
          (921600 * logM * Real.sqrt ((_hm : ℝ) + (_H.edgeFinset.card : ℝ) + 1) +
              2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
            Real.sqrt (∑ v : Fin x.1.n, ((deg _Γ v : ℝ) + 1)) := by ring
      rw [hsum_eq] at hℓ_sum
      exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hℓ_sum (by positivity)), hZcomp⟩⟩)

end UnconditionalGammaAndWordRAM

end Formalgo.Algorithms.DirectedSpectralCuts.Math
