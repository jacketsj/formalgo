import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Optimization

set_option linter.all false

/-!
# Reciprocal-Objective LP Dual Extraction and Exact Strong LP Duality

Pure-mathematics formalization of `THEORY.md` §3.1 and Lemma 7.3 from Spalding-Jamieson,
*Almost-Linear Time Convex Flows and Directed Spectral Cuts*:

- Gate network capacities `cGateV`, `cGateE` with `5 * cBar` on infinite capacities, and
  circulation bounds `z ≤ cBar`.
- Exact 1D breakpoint minimizer theorem (`exists_breakpoint_minimizer`,
  `breakpoint_minimizer_gap`) for `K(τ) = ∑_a c_gate(a) max(ℓ_a - τ (p_s - p_t), 0)`
  from the reciprocal-objective Lagrangian dual.
- `5 * cBar` infinite-capacity zeroing lemma (`zero_inf_dualCert`) and topological SCC
  potential shift (`topological_shift_dualCert`).
- Combined near-linear extraction theorem (`extract_dualCert_from_recipDual`) yielding
  `dualObj ≤ (1 + 3 ε₀) OPT + 3 ε₀ δ` (and `≤ 2 OPT + δ` at `ε₀ = 1/8`).
- Exact strong LP duality (`dualCost_eq_circCost`, Lemma 7.3) and Observation 10.1
  equality (`embedCost_vertexCost_eq_two_inf_dualPair`) via Hahn-Banach separation on
  the compact gate-box image.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Gate Capacities `c_gate` and Gate Circulations -/

/-- Sum of all finite vertex and arc capacities: `c̄ = ∑_{c(a) < ∞} c(a)`. -/
def cBar {n m : ℕ} (G : Digraph n m) (c : Capacities G) : ℝ :=
  (∑ v : Fin n, (c.cV v).toReal) + (∑ e : Fin m, (c.cE e).toReal)

theorem cBar_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G) :
    0 ≤ cBar G c := by
  unfold cBar
  apply add_nonneg
  · exact Finset.sum_nonneg (fun v _ =>
      Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v)))
  · exact Finset.sum_nonneg (fun e _ =>
      Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e)))

theorem cBar_pos_of_pos_m {n m : ℕ} (G : Digraph n m) (c : Capacities G) (hm : 0 < m) :
    0 < cBar G c := by
  let e0 : Fin m := ⟨0, hm⟩
  have hv_nonneg : ∀ v : Fin n, 0 ≤ (c.cV v).toReal := fun v =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
  have he_nonneg : ∀ e : Fin m, 0 ≤ (c.cE e).toReal := fun e =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e))
  unfold cBar
  rcases c.arc_finite e0 with hce | hcv
  · cases he : c.cE e0 with
    | none => simp [he] at hce
    | some r =>
      have hr : 0 < r := by
        have := c.cE_pos e0
        rwa [he] at this
      have hsumE : r ≤ ∑ e : Fin m, (c.cE e).toReal := by
        have h := Finset.single_le_sum (fun e _ => he_nonneg e) (Finset.mem_univ e0)
        rwa [he, Cap.toReal_some] at h
      have hsumV : 0 ≤ ∑ v : Fin n, (c.cV v).toReal :=
        Finset.sum_nonneg (fun v _ => hv_nonneg v)
      linarith
  · cases hv : c.cV (G.head e0) with
    | none => simp [hv] at hcv
    | some r =>
      have hr : 0 < r := by
        have := c.cV_pos (G.head e0)
        rwa [hv] at this
      have hsumV : r ≤ ∑ v : Fin n, (c.cV v).toReal := by
        have h := Finset.single_le_sum (fun v _ => hv_nonneg v) (Finset.mem_univ (G.head e0))
        rwa [hv, Cap.toReal_some] at h
      have hsumE : 0 ≤ ∑ e : Fin m, (c.cE e).toReal :=
        Finset.sum_nonneg (fun e _ => he_nonneg e)
      linarith

/-- Gate capacity on vertex gate `v^in → v^out`: `c(v)` if finite, `5 c̄` if `∞`. -/
def cGateV {n m : ℕ} (G : Digraph n m) (c : Capacities G) (v : Fin n) : ℝ :=
  match c.cV v with
  | some r => r
  | none => 5 * cBar G c

/-- Gate capacity on arc `u^out → v^in`: `c(e)` if finite, `5 c̄` if `∞`. -/
def cGateE {n m : ℕ} (G : Digraph n m) (c : Capacities G) (e : Fin m) : ℝ :=
  match c.cE e with
  | some r => r
  | none => 5 * cBar G c

theorem cGateV_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G) (v : Fin n) :
    0 ≤ cGateV G c v := by
  unfold cGateV
  cases hv : c.cV v with
  | none => linarith [cBar_nonneg G c]
  | some r =>
    have := c.cV_pos v
    rw [hv] at this
    exact le_of_lt this

theorem cGateE_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G) (e : Fin m) :
    0 ≤ cGateE G c e := by
  unfold cGateE
  cases he : c.cE e with
  | none => linarith [cBar_nonneg G c]
  | some r =>
    have := c.cE_pos e
    rw [he] at this
    exact le_of_lt this

/-- A feasible circulation `(zV, zE)` on the gate network `G_gate` with box bounds
`[0, cGateV]` and `[0, cGateE]`. -/
structure IsGateCirc {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (zV : Fin n → ℝ) (zE : Fin m → ℝ) : Prop where
  zV_nonneg : ∀ v, 0 ≤ zV v
  zV_le : ∀ v, zV v ≤ cGateV G c v
  zE_nonneg : ∀ e, 0 ≤ zE e
  zE_le : ∀ e, zE e ≤ cGateE G c e
  in_eq : ∀ v, G.inFlow zE v = zV v
  out_eq : ∀ v, G.outFlow zE v = zV v

namespace IsGateCirc

variable {n m : ℕ} {G : Digraph n m} {c : Capacities G} {zV : Fin n → ℝ} {zE : Fin m → ℝ}

theorem toIsCirculation (hz : IsGateCirc G c zV zE) : IsCirculation G c zE where
  nonneg := hz.zE_nonneg
  capE e := by
    cases he : c.cE e with
    | none => trivial
    | some r =>
      have h := hz.zE_le e
      unfold cGateE at h
      rwa [he] at h
  balanced v := (hz.in_eq v).trans (hz.out_eq v).symm
  capV v := by
    rw [hz.in_eq v]
    cases hv : c.cV v with
    | none => trivial
    | some r =>
      have h := hz.zV_le v
      unfold cGateV at h
      rwa [hv] at h

theorem zE_le_cBar (hz : IsGateCirc G c zV zE) (e : Fin m) : zE e ≤ cBar G c := by
  have hv_nonneg : ∀ v : Fin n, 0 ≤ (c.cV v).toReal := fun v =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
  have he_nonneg : ∀ e' : Fin m, 0 ≤ (c.cE e').toReal := fun e' =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e'))
  unfold cBar
  rcases c.arc_finite e with hce | hcv
  · cases he : c.cE e with
    | none => simp [he] at hce
    | some r =>
      have hz_le : zE e ≤ r := by
        have h := hz.zE_le e
        unfold cGateE at h
        rwa [he] at h
      have hr_le : r ≤ ∑ e' : Fin m, (c.cE e').toReal := by
        have h := Finset.single_le_sum (fun e' _ => he_nonneg e') (Finset.mem_univ e)
        rwa [he, Cap.toReal_some] at h
      have hsumV : 0 ≤ ∑ v : Fin n, (c.cV v).toReal :=
        Finset.sum_nonneg (fun v _ => hv_nonneg v)
      linarith
  · cases hv : c.cV (G.head e) with
    | none => simp [hv] at hcv
    | some r =>
      have he_le_in : zE e ≤ zV (G.head e) := by
        rw [← hz.in_eq (G.head e)]
        unfold Digraph.inFlow
        exact Finset.single_le_sum (fun e' _ => hz.zE_nonneg e') (by simp [Digraph.inArcs])
      have hz_le : zV (G.head e) ≤ r := by
        have h := hz.zV_le (G.head e)
        unfold cGateV at h
        rwa [hv] at h
      have hr_le : r ≤ ∑ v : Fin n, (c.cV v).toReal := by
        have h := Finset.single_le_sum (fun v _ => hv_nonneg v) (Finset.mem_univ (G.head e))
        rwa [hv, Cap.toReal_some] at h
      have hsumE : 0 ≤ ∑ e' : Fin m, (c.cE e').toReal :=
        Finset.sum_nonneg (fun e' _ => he_nonneg e')
      linarith

theorem zV_le_cBar (hz : IsGateCirc G c zV zE) (v : Fin n) : zV v ≤ cBar G c := by
  have hv_nonneg : ∀ u : Fin n, 0 ≤ (c.cV u).toReal := fun u =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos u))
  have he_nonneg : ∀ e : Fin m, 0 ≤ (c.cE e).toReal := fun e =>
    Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e))
  unfold cBar
  cases hv : c.cV v with
  | some r =>
    have hz_le : zV v ≤ r := by
      have h := hz.zV_le v
      unfold cGateV at h
      rwa [hv] at h
    have hr_le : r ≤ ∑ u : Fin n, (c.cV u).toReal := by
      have h := Finset.single_le_sum (fun u _ => hv_nonneg u) (Finset.mem_univ v)
      rwa [hv, Cap.toReal_some] at h
    have hsumE : 0 ≤ ∑ e : Fin m, (c.cE e).toReal :=
      Finset.sum_nonneg (fun e _ => he_nonneg e)
    linarith
  | none =>
    rw [← hz.in_eq v]
    unfold Digraph.inFlow
    have hin : ∑ e ∈ G.inArcs v, zE e ≤ ∑ e ∈ G.inArcs v, (c.cE e).toReal := by
      apply Finset.sum_le_sum
      intro e he
      simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases c.arc_finite e with hce | hcv
      · cases hce' : c.cE e with
        | none => simp [hce'] at hce
        | some r =>
          have h := hz.zE_le e
          unfold cGateE at h
          rw [hce'] at h
          simpa [hce'] using h
      · rw [he, hv] at hcv
        simp at hcv
    have hsub : ∑ e ∈ G.inArcs v, (c.cE e).toReal ≤ ∑ e : Fin m, (c.cE e).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => he_nonneg e)
    have hsumV : 0 ≤ ∑ u : Fin n, (c.cV u).toReal :=
      Finset.sum_nonneg (fun u _ => hv_nonneg u)
    linarith

/-- Gate-network potential telescoping for any gate circulation `(zV, zE)`. -/
theorem potential_sum_zero (hz : IsGateCirc G c zV zE) (pIn pOut : Fin n → ℝ) :
    (∑ v : Fin n, zV v * (pIn v - pOut v)) +
      (∑ e : Fin m, zE e * (pOut (G.tail e) - pIn (G.head e))) = 0 := by
  have h1 : ∑ v : Fin n, zV v * (pIn v - pOut v) =
      (∑ v : Fin n, pIn v * zV v) - (∑ v : Fin n, pOut v * zV v) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have h2 : ∑ e : Fin m, zE e * (pOut (G.tail e) - pIn (G.head e)) =
      (∑ v : Fin n, pOut v * G.outFlow zE v) - (∑ v : Fin n, pIn v * G.inFlow zE v) := by
    rw [G.sum_outFlow_mul zE pOut, G.sum_inFlow_mul zE pIn, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [h1, h2]
  have hIn : ∑ v : Fin n, pIn v * G.inFlow zE v = ∑ v : Fin n, pIn v * zV v :=
    Finset.sum_congr rfl (fun v _ => by rw [hz.in_eq v])
  have hOut : ∑ v : Fin n, pOut v * G.outFlow zE v = ∑ v : Fin n, pOut v * zV v :=
    Finset.sum_congr rfl (fun v _ => by rw [hz.out_eq v])
  rw [hIn, hOut]
  ring

end IsGateCirc

/-! ## General 1D Reciprocal-Objective Dual & Breakpoint Minimizer Theorem -/

/-- Box constraint `h ∈ [0, cap]` on a finite index type `ι`. -/
def InBox {ι : Type*} (cap h : ι → ℝ) : Prop :=
  ∀ a, 0 ≤ h a ∧ h a ≤ cap a

/-- Reciprocal-objective Lagrangian at box iterate `h`:
`1 / (⟨len, h⟩ + γ) + ∑_a dp_a h_a`. -/
noncomputable def recipDualObj {ι : Type*} [Fintype ι]
    (len dp : ι → ℝ) (γ : ℝ) (h : ι → ℝ) : ℝ :=
  1 / ((∑ a : ι, len a * h a) + γ) + ∑ a : ι, dp a * h a

/-- Reciprocal-objective box dual value `inf_{h ∈ [0, cap]} recipDualObj len dp γ h`. -/
noncomputable def recipDual {ι : Type*} [Fintype ι]
    (cap len dp : ι → ℝ) (γ : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ h : ι → ℝ, InBox cap h ∧ v = recipDualObj len dp γ h }

/-- 1D piecewise-linear dual objective `K(τ) = ∑_a cap_a * max(len_a - τ dp_a, 0)`. -/
noncomputable def piecewiseK {ι : Type*} [Fintype ι] (cap len dp : ι → ℝ) (τ : ℝ) : ℝ :=
  ∑ a : ι, cap a * max (len a - τ * dp a) 0

open Classical in
/-- Finite set of nonnegative breakpoints `{0} ∪ {len_a / dp_a : len_a > 0 ∧ dp_a > 0}`. -/
noncomputable def breakpoints {ι : Type*} [Fintype ι] (len dp : ι → ℝ) : Finset ℝ :=
  insert 0 ((Finset.univ.filter (fun a : ι => 0 < len a ∧ 0 < dp a)).image
    (fun a => len a / dp a))

theorem zero_mem_breakpoints {ι : Type*} [Fintype ι] (len dp : ι → ℝ) :
    (0 : ℝ) ∈ breakpoints len dp :=
  Finset.mem_insert_self 0 _

theorem breakpoints_nonneg {ι : Type*} [Fintype ι] (len dp : ι → ℝ) {b : ℝ}
    (hb : b ∈ breakpoints len dp) :
    0 ≤ b := by
  classical
  simp only [breakpoints, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hb
  rcases hb with rfl | ⟨a, ⟨hl, hd⟩, rfl⟩
  · exact le_rfl
  · exact le_of_lt (div_pos hl hd)

/-- Compactness of `[0, cap]` guarantees that `recipDual` is attained at some `h* ∈ [0, cap]`. -/
theorem recipDual_exists_min {ι : Type*} [Fintype ι]
    {cap len dp : ι → ℝ} (hcap : ∀ a, 0 ≤ cap a) (hlen : ∀ a, 0 ≤ len a)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ hstar : ι → ℝ, InBox cap hstar ∧
      recipDualObj len dp γ hstar = recipDual cap len dp γ ∧
      ∀ h : ι → ℝ, InBox cap h →
        recipDualObj len dp γ hstar ≤ recipDualObj len dp γ h := by
  let B : Set (ι → ℝ) := Set.univ.pi (fun a => Set.Icc 0 (cap a))
  have hB_eq : ∀ h : ι → ℝ, h ∈ B ↔ InBox cap h := by
    intro h
    simp only [B, Set.mem_univ_pi, Set.mem_Icc, InBox]
  have hB_comp : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hB_ne : B.Nonempty := ⟨0, (hB_eq 0).mpr (fun a => ⟨le_rfl, hcap a⟩)⟩
  have hcont : ContinuousOn (recipDualObj len dp γ) B := by
    unfold recipDualObj
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const
      · apply ContinuousOn.add
        · exact continuousOn_finsetSum _ (fun a _ =>
            continuousOn_const.mul (continuous_apply a).continuousOn)
        · exact continuousOn_const
      · intro h hh
        have hbox : InBox cap h := (hB_eq h).mp hh
        have hsum : 0 ≤ ∑ a : ι, len a * h a :=
          Finset.sum_nonneg (fun a _ => mul_nonneg (hlen a) (hbox a).1)
        linarith
    · exact continuousOn_finsetSum _ (fun a _ =>
        continuousOn_const.mul (continuous_apply a).continuousOn)
  obtain ⟨hstar, hhstarB, hmin⟩ := hB_comp.exists_isMinOn hB_ne hcont
  have hhstar : InBox cap hstar := (hB_eq hstar).mp hhstarB
  have hle_all : ∀ h : ι → ℝ, InBox cap h →
      recipDualObj len dp γ hstar ≤ recipDualObj len dp γ h :=
    fun h hh => hmin ((hB_eq h).mpr hh)
  refine ⟨hstar, hhstar, ?_, hle_all⟩
  apply le_antisymm
  · unfold recipDual
    refine le_csInf ?_ ?_
    · exact ⟨recipDualObj len dp γ hstar, hstar, hhstar, rfl⟩
    · rintro v ⟨h, hh, rfl⟩
      exact hle_all h hh
  · unfold recipDual
    apply csInf_le
    · refine ⟨recipDualObj len dp γ hstar, ?_⟩
      rintro v ⟨h, hh, rfl⟩
      exact hle_all h hh
    · exact ⟨hstar, hhstar, rfl⟩

/-- First-order box optimality for `recipDualObj` (purely algebraic, zero calculus). -/
theorem box_opt_eq_max {ι : Type*} [Fintype ι]
    {cap len dp : ι → ℝ} (hlen : ∀ a, 0 ≤ len a) {γ : ℝ} (hγ : 0 < γ)
    {hstar : ι → ℝ} (hhstar : InBox cap hstar)
    (hmin : ∀ h : ι → ℝ, InBox cap h →
      recipDualObj len dp γ hstar ≤ recipDualObj len dp γ h)
    (a : ι) :
    let ustar := ∑ b : ι, len b * hstar b
    let mustar := 1 / (ustar + γ) ^ 2
    (mustar * len a - dp a) * hstar a = cap a * max (mustar * len a - dp a) 0 := by
  classical
  intro ustar mustar
  have hustar_nonneg : 0 ≤ ustar :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hlen b) (hhstar b).1)
  have huγ_pos : 0 < ustar + γ := by linarith
  have hopt_x : ∀ x : ℝ, 0 ≤ x → x ≤ cap a →
      0 ≤ (x - hstar a) * (dp a - mustar * len a) := by
    intro x hx0 hxcap
    by_contra hlt
    push Not at hlt
    set ca : ℝ := (x - hstar a) * (dp a - mustar * len a)
    set Δ : ℝ := len a * (x - hstar a)
    set M : ℝ := Δ ^ 2 / ((ustar + γ) ^ 2 * γ)
    have hM_nonneg : 0 ≤ M := by positivity
    let t : ℝ := min (1 / 2 : ℝ) ((-ca) / (2 * (M + 1)))
    have ht_pos : 0 < t := by
      apply lt_min (by norm_num)
      exact div_pos (by linarith) (by linarith)
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht_le_bound : t ≤ (-ca) / (2 * (M + 1)) := min_le_right _ _
    let ht_vec : ι → ℝ := Function.update hstar a (hstar a + t * (x - hstar a))
    have hht_box : InBox cap ht_vec := by
      intro b
      by_cases hb : b = a
      · subst hb
        simp only [ht_vec, Function.update_self]
        constructor <;> nlinarith [(hhstar b).1, (hhstar b).2]
      · simp only [ht_vec, Function.update_of_ne hb]
        exact hhstar b
    have hsum_len : ∑ b : ι, len b * ht_vec b = ustar + t * Δ := by
      have hdiff : (∑ b : ι, len b * ht_vec b) - ustar = t * Δ := by
        change (∑ b : ι, len b * ht_vec b) - (∑ b : ι, len b * hstar b) = t * Δ
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
        · simp only [ht_vec, Function.update_self, Δ]
          ring
        · intro b _ hb
          simp [ht_vec, Function.update_of_ne hb]
        · intro hab
          exact absurd (Finset.mem_univ a) hab
      linarith
    have hsum_dp : ∑ b : ι, dp b * ht_vec b =
        (∑ b : ι, dp b * hstar b) + t * dp a * (x - hstar a) := by
      have hdiff : (∑ b : ι, dp b * ht_vec b) - (∑ b : ι, dp b * hstar b) =
          t * dp a * (x - hstar a) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
        · simp only [ht_vec, Function.update_self]
          ring
        · intro b _ hb
          simp [ht_vec, Function.update_of_ne hb]
        · intro hab
          exact absurd (Finset.mem_univ a) hab
      linarith
    have hut_nonneg : 0 ≤ ustar + t * Δ := by
      rw [← hsum_len]
      exact Finset.sum_nonneg (fun b _ => mul_nonneg (hlen b) (hht_box b).1)
    have hutγ_pos : 0 < ustar + t * Δ + γ := by linarith
    have hopt := hmin ht_vec hht_box
    unfold recipDualObj at hopt
    rw [hsum_len, hsum_dp] at hopt
    have halg : 1 / (ustar + t * Δ + γ) - 1 / (ustar + γ) + t * dp a * (x - hstar a) =
        t * (ca + t * (Δ ^ 2 / ((ustar + γ) ^ 2 * (ustar + t * Δ + γ)))) := by
      have hca : ca = (x - hstar a) * dp a - Δ / (ustar + γ) ^ 2 := by
        dsimp only [ca, Δ, mustar]
        ring
      rw [hca]
      have h1 : ustar + γ ≠ 0 := ne_of_gt huγ_pos
      have h2 : ustar + t * Δ + γ ≠ 0 := ne_of_gt hutγ_pos
      field_simp [h1, h2]
      ring
    have hpos_expr : 0 ≤ ca + t * (Δ ^ 2 / ((ustar + γ) ^ 2 * (ustar + t * Δ + γ))) := by
      have hmul : 0 ≤ t * (ca + t * (Δ ^ 2 / ((ustar + γ) ^ 2 * (ustar + t * Δ + γ)))) := by
        linarith
      nlinarith
    have hden_le : Δ ^ 2 / ((ustar + γ) ^ 2 * (ustar + t * Δ + γ)) ≤ M := by
      dsimp only [M]
      apply div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity)
      have h1 : (ustar + γ) ^ 2 * γ ≤ (ustar + γ) ^ 2 * (ustar + t * Δ + γ) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      exact h1
    have htM : t * M ≤ (-ca) / 2 := by
      have h1 : t * M ≤ t * (M + 1) := by nlinarith
      have h2 : t * (M + 1) ≤ ((-ca) / (2 * (M + 1))) * (M + 1) :=
        mul_le_mul_of_nonneg_right ht_le_bound (by linarith)
      have h3 : ((-ca) / (2 * (M + 1))) * (M + 1) = (-ca) / 2 := by
        have hne : M + 1 ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have hstep : t * (Δ ^ 2 / ((ustar + γ) ^ 2 * (ustar + t * Δ + γ))) ≤ t * M :=
      mul_le_mul_of_nonneg_left hden_le (le_of_lt ht_pos)
    linarith
  have hge0 : 0 ≤ (mustar * len a - dp a) * hstar a := by
    have h := hopt_x 0 le_rfl ((hhstar a).1.trans (hhstar a).2)
    linarith
  have hgeCap : (mustar * len a - dp a) * cap a ≤ (mustar * len a - dp a) * hstar a := by
    have h := hopt_x (cap a) ((hhstar a).1.trans (hhstar a).2) le_rfl
    linarith
  apply le_antisymm
  · rcases le_total (mustar * len a - dp a) 0 with hneg | hpos
    · rw [max_eq_right hneg, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hhstar a).1
    · rw [max_eq_left hpos, mul_comm (cap a)]
      exact mul_le_mul_of_nonneg_left (hhstar a).2 hpos
  · rcases le_total (mustar * len a - dp a) 0 with hneg | hpos
    · rw [max_eq_right hneg, mul_zero]
      exact hge0
    · rw [max_eq_left hpos, mul_comm (cap a)]
      exact hgeCap

/-- From a reciprocal-objective dual approximation
`1 / (u + γ) ≤ (1 + 2 ε₀) * recipDual cap len dp γ`, there exists `τ ≥ 0` such that
`piecewiseK cap len dp τ - u ≤ 2 ε₀ (u + γ)`. -/
theorem piecewiseK_le_of_recipDual {ι : Type*} [Fintype ι]
    {cap len dp : ι → ℝ} (hcap : ∀ a, 0 ≤ cap a) (hlen : ∀ a, 0 ≤ len a)
    {γ u ε₀ : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hε₀ : 0 ≤ ε₀)
    (happrox : 1 / (u + γ) ≤ (1 + 2 * ε₀) * recipDual cap len dp γ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ piecewiseK cap len dp τ - u ≤ 2 * ε₀ * (u + γ) := by
  obtain ⟨hstar, hhstar, hD_eq, hmin⟩ := recipDual_exists_min hcap hlen hγ
  set D : ℝ := recipDual cap len dp γ
  have hD_pos : 0 < D := by
    have hpos : 0 < 1 / (u + γ) := div_pos zero_lt_one (by linarith)
    nlinarith
  set ustar : ℝ := ∑ a : ι, len a * hstar a
  have hustar_nonneg : 0 ≤ ustar :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hlen a) (hhstar a).1)
  have huγ_pos : 0 < ustar + γ := by linarith
  set mustar : ℝ := 1 / (ustar + γ) ^ 2
  have hmu_pos : 0 < mustar := div_pos zero_lt_one (sq_pos_of_pos huγ_pos)
  let τ : ℝ := (ustar + γ) ^ 2
  have hτ_pos : 0 < τ := sq_pos_of_pos huγ_pos
  have hK_eq : piecewiseK cap len dp τ = (2 * ustar + γ) - τ * D := by
    have hterm : ∀ a : ι, cap a * max (len a - τ * dp a) 0 =
        τ * ((mustar * len a - dp a) * hstar a) := by
      intro a
      rw [box_opt_eq_max hlen hγ hhstar hmin a]
      have hmax : max (len a - τ * dp a) 0 = τ * max (mustar * len a - dp a) 0 := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hτ_pos), mul_zero]
        congr 1
        dsimp only [τ, mustar]
        have hne : (ustar + γ) ^ 2 ≠ 0 := ne_of_gt hτ_pos
        rw [mul_sub, ← mul_assoc, mul_one_div_cancel hne, one_mul]
      rw [hmax]
      ring
    unfold piecewiseK
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
    have hsum : ∑ a : ι, (mustar * len a - dp a) * hstar a =
        mustar * ustar - (D - 1 / (ustar + γ)) := by
      have hD_unfold : D = 1 / (ustar + γ) + ∑ a : ι, dp a * hstar a := hD_eq.symm
      have h1 : ∑ a : ι, (mustar * len a - dp a) * hstar a =
          mustar * ustar - ∑ a : ι, dp a * hstar a := by
        change ∑ a : ι, (mustar * len a - dp a) * hstar a =
          mustar * (∑ a : ι, len a * hstar a) - ∑ a : ι, dp a * hstar a
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      linarith
    rw [hsum]
    dsimp only [τ, mustar]
    have hne : ustar + γ ≠ 0 := ne_of_gt huγ_pos
    field_simp [hne]
    ring
  have hK_le_invD : piecewiseK cap len dp τ ≤ 1 / D - γ := by
    rw [hK_eq]
    have hsq : 0 ≤ (1 - (ustar + γ) * D) ^ 2 := sq_nonneg _
    have hmul : ((2 * ustar + γ) - τ * D + γ) * D ≤ 1 := by
      dsimp only [τ]
      nlinarith
    have h1 : (2 * ustar + γ) - τ * D + γ ≤ 1 / D :=
      (le_div_iff₀ hD_pos).mpr hmul
    linarith
  have hinvD_le : 1 / D ≤ (1 + 2 * ε₀) * (u + γ) := by
    rw [div_le_iff₀ hD_pos]
    have h1 := mul_le_mul_of_nonneg_right happrox (by linarith : 0 ≤ u + γ)
    have h2 : 1 / (u + γ) * (u + γ) = 1 := div_mul_cancel₀ 1 (by linarith)
    linarith
  refine ⟨τ, le_of_lt hτ_pos, ?_⟩
  linarith

/-- **Exact 1D Breakpoint Minimizer Theorem**: `piecewiseK cap len dp` attains its
global minimum on `[0, ∞)` at some `τ_opt ∈ breakpoints len dp`. -/
theorem exists_breakpoint_minimizer {ι : Type*} [Fintype ι]
    {cap len dp : ι → ℝ} (hcap : ∀ a, 0 ≤ cap a) (hlen : ∀ a, 0 ≤ len a) :
    ∃ τ_opt ∈ breakpoints len dp,
      ∀ τ : ℝ, 0 ≤ τ → piecewiseK cap len dp τ_opt ≤ piecewiseK cap len dp τ := by
  classical
  let B := breakpoints len dp
  have hB_ne : B.Nonempty := ⟨0, zero_mem_breakpoints len dp⟩
  obtain ⟨τ_opt, hτ_mem, hτ_min⟩ := Finset.exists_min_image B (piecewiseK cap len dp) hB_ne
  refine ⟨τ_opt, hτ_mem, fun τ hτ => ?_⟩
  by_cases hgt : ∃ b ∈ B, τ < b
  · let BL := B.filter (fun b => b ≤ τ)
    let BR := B.filter (fun b => τ < b)
    have hBL_ne : BL.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨zero_mem_breakpoints len dp, hτ⟩⟩
    have hBR_ne : BR.Nonempty := by
      obtain ⟨b, hbB, htb⟩ := hgt
      exact ⟨b, Finset.mem_filter.mpr ⟨hbB, htb⟩⟩
    let bL := BL.max' hBL_ne
    let bR := BR.min' hBR_ne
    have hbL_mem : bL ∈ B := (Finset.mem_filter.mp (Finset.max'_mem BL hBL_ne)).1
    have hbL_le : bL ≤ τ := (Finset.mem_filter.mp (Finset.max'_mem BL hBL_ne)).2
    have hbL_nonneg : 0 ≤ bL := breakpoints_nonneg len dp hbL_mem
    have hbR_mem : bR ∈ B := (Finset.mem_filter.mp (Finset.min'_mem BR hBR_ne)).1
    have hbR_gt : τ < bR := (Finset.mem_filter.mp (Finset.min'_mem BR hBR_ne)).2
    have hgap : ∀ b ∈ B, b ≤ bL ∨ bR ≤ b := by
      intro b hb
      rcases le_or_gt b τ with hle | hlt
      · exact Or.inl (Finset.le_max' BL b (Finset.mem_filter.mpr ⟨hb, hle⟩))
      · exact Or.inr (Finset.min'_le BR b (Finset.mem_filter.mpr ⟨hb, hlt⟩))
    have hdiff_pos : 0 < bR - bL := by linarith
    let θ : ℝ := (τ - bL) / (bR - bL)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hdiff_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
    have hτ_comb : τ = (1 - θ) * bL + θ * bR := by
      dsimp only [θ]
      field_simp [ne_of_gt hdiff_pos]
      ring
    have haffine : ∀ a : ι,
        max (len a - τ * dp a) 0 =
          (1 - θ) * max (len a - bL * dp a) 0 + θ * max (len a - bR * dp a) 0 := by
      intro a
      rcases le_or_gt (dp a) 0 with hdp | hdp
      · have hL : 0 ≤ len a - bL * dp a := by nlinarith [hlen a]
        have hR : 0 ≤ len a - bR * dp a := by nlinarith [hlen a]
        have hT : 0 ≤ len a - τ * dp a := by nlinarith [hlen a]
        rw [max_eq_left hT, max_eq_left hL, max_eq_left hR, hτ_comb]
        ring
      · rcases eq_or_lt_of_le (hlen a) with hl0 | hlpos
        · have hL : len a - bL * dp a ≤ 0 := by nlinarith
          have hR : len a - bR * dp a ≤ 0 := by nlinarith
          have hT : len a - τ * dp a ≤ 0 := by nlinarith
          rw [max_eq_right hT, max_eq_right hL, max_eq_right hR]
          ring
        · have hb_mem : len a / dp a ∈ B := by
            simp only [B, breakpoints, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨a, ⟨hlpos, hdp⟩, rfl⟩
          rcases hgap (len a / dp a) hb_mem with hleL | hgeR
          · have h1 : len a ≤ bL * dp a := (div_le_iff₀ hdp).mp hleL
            have hL : len a - bL * dp a ≤ 0 := by linarith
            have hR : len a - bR * dp a ≤ 0 := by nlinarith
            have hT : len a - τ * dp a ≤ 0 := by nlinarith
            rw [max_eq_right hT, max_eq_right hL, max_eq_right hR]
            ring
          · have h1 : bR * dp a ≤ len a := (le_div_iff₀ hdp).mp hgeR
            have hL : 0 ≤ len a - bL * dp a := by nlinarith
            have hR : 0 ≤ len a - bR * dp a := by linarith
            have hT : 0 ≤ len a - τ * dp a := by nlinarith
            rw [max_eq_left hT, max_eq_left hL, max_eq_left hR, hτ_comb]
            ring
    have hK_comb : piecewiseK cap len dp τ =
        (1 - θ) * piecewiseK cap len dp bL + θ * piecewiseK cap len dp bR := by
      unfold piecewiseK
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [haffine a]
      ring
    rw [hK_comb]
    have hL_ge := hτ_min bL hbL_mem
    have hR_ge := hτ_min bR hbR_mem
    nlinarith
  · push Not at hgt
    let bMax := B.max' hB_ne
    have hbMax_mem : bMax ∈ B := Finset.max'_mem B hB_ne
    have hbMax_le : bMax ≤ τ := hgt bMax hbMax_mem
    have hbMax_nonneg : 0 ≤ bMax := breakpoints_nonneg len dp hbMax_mem
    have hmono : piecewiseK cap len dp bMax ≤ piecewiseK cap len dp τ := by
      unfold piecewiseK
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hcap a)
      rcases le_or_gt (dp a) 0 with hdp | hdp
      · exact max_le_max_right 0 (by nlinarith)
      · rcases eq_or_lt_of_le (hlen a) with hl0 | hlpos
        · have hle : len a - bMax * dp a ≤ 0 := by nlinarith
          rw [max_eq_right hle]
          exact le_max_right _ _
        · have hb_mem : len a / dp a ∈ B := by
            simp only [B, breakpoints, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨a, ⟨hlpos, hdp⟩, rfl⟩
          have hleMax : len a / dp a ≤ bMax := Finset.le_max' B _ hb_mem
          have hle : len a - bMax * dp a ≤ 0 := by
            have := (div_le_iff₀ hdp).mp hleMax
            linarith
          rw [max_eq_right hle]
          exact le_max_right _ _
    exact (hτ_min bMax hbMax_mem).trans hmono

/-- Combined 1D breakpoint minimizer gap bound from the reciprocal-objective dual. -/
theorem breakpoint_minimizer_gap {ι : Type*} [Fintype ι]
    {cap len dp : ι → ℝ} (hcap : ∀ a, 0 ≤ cap a) (hlen : ∀ a, 0 ≤ len a)
    {γ u ε₀ : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hε₀ : 0 ≤ ε₀)
    (happrox : 1 / (u + γ) ≤ (1 + 2 * ε₀) * recipDual cap len dp γ) :
    ∃ τ_opt ∈ breakpoints len dp,
      (∀ τ : ℝ, 0 ≤ τ → piecewiseK cap len dp τ_opt ≤ piecewiseK cap len dp τ) ∧
      piecewiseK cap len dp τ_opt - u ≤ 2 * ε₀ * (u + γ) := by
  obtain ⟨τ0, hτ0, hgap0⟩ := piecewiseK_le_of_recipDual hcap hlen hγ hu hε₀ happrox
  obtain ⟨τ_opt, hmem, hmin⟩ := exists_breakpoint_minimizer hcap hlen
  refine ⟨τ_opt, hmem, hmin, ?_⟩
  linarith [hmin τ0 hτ0]

/-! ## Gate-Network Dual Extraction, Infinite-Capacity Zeroing, and SCC Shift -/

/-- Gate-network index capacities on `Fin n ⊕ Fin m`. -/
def gateCap {n m : ℕ} (G : Digraph n m) (c : Capacities G) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (cGateV G c) (cGateE G c)

/-- Gate-network arc lengths on `Fin n ⊕ Fin m` (`0` on vertex gates, `ℓ` on arcs). -/
def gateLen {n m : ℕ} (ℓ : Fin m → ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 0) ℓ

/-- Gate-network potential differences `p_s - p_t` on `Fin n ⊕ Fin m`. -/
def gateDp {n m : ℕ} (G : Digraph n m) (pIn pOut : Fin n → ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun v => pIn v - pOut v) (fun e => pOut (G.tail e) - pIn (G.head e))

/-- Gate-network 1D objective `K_gate(τ)` expanded over vertex gates and arcs. -/
noncomputable def gateK {n m : ℕ} (G : Digraph n m) (c : Capacities G) (ℓ : Fin m → ℝ)
    (pIn pOut : Fin n → ℝ) (τ : ℝ) : ℝ :=
  (∑ v : Fin n, cGateV G c v * max (τ * (pOut v - pIn v)) 0) +
    (∑ e : Fin m, cGateE G c e * max (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) 0)

theorem piecewiseK_gate_eq {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) (pIn pOut : Fin n → ℝ) (τ : ℝ) :
    piecewiseK (gateCap G c) (gateLen ℓ) (gateDp G pIn pOut) τ =
      gateK G c ℓ pIn pOut τ := by
  unfold piecewiseK gateK gateCap gateLen gateDp
  rw [Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp only [Sum.elim_inl]
  congr 2
  ring

/-- Gate-network reciprocal-objective dual value `recipDual` on `G_gate`. -/
noncomputable def gateRecipDual {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) (pIn pOut : Fin n → ℝ) (γ : ℝ) : ℝ :=
  recipDual (gateCap G c) (gateLen ℓ) (gateDp G pIn pOut) γ

/-- **`5 c̄` Infinite-Capacity Zeroing Lemma (`THEORY.md` §3.1 step 5)**:
given any gate circulation `(zV, zE)`, potentials `(pIn, pOut)`, and `τ ≥ 0` with
`gateK G c ℓ pIn pOut τ - ∑ e, zE e * ℓ e ≤ gap`, zeroing infinite-capacity dual
variables and shifting their slack onto finite partners yields a valid `IsDualCert`
with `dualObj G c yV yE ≤ (∑ e, zE e * ℓ e) + (5 / 4) * gap`. -/
theorem zero_inf_dualCert {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} {zV : Fin n → ℝ} {zE : Fin m → ℝ}
    (hz : IsGateCirc G c zV zE) (pIn pOut : Fin n → ℝ) {τ gap : ℝ}
    (hgap_nonneg : 0 ≤ gap)
    (hgap : gateK G c ℓ pIn pOut τ - ∑ e : Fin m, zE e * ℓ e ≤ gap) :
    ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧
      dualObj G c yV yE ≤ (∑ e : Fin m, zE e * ℓ e) + (5 / 4 : ℝ) * gap := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, 0, 0, ⟨fun _ => le_rfl, fun e => Fin.elim0 e, fun _ _ => rfl,
      fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩, ?_⟩
    rw [show dualObj G c 0 0 = 0 by simp [dualObj],
      show (∑ e : Fin 0, zE e * ℓ e) = 0 by simp]
    linarith
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hcBar_pos : 0 < cBar G c := cBar_pos_of_pos_m G c hm_pos
    let yTV : Fin n → ℝ := fun v => max (τ * (pOut v - pIn v)) 0
    let yTE : Fin m → ℝ := fun e => max (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) 0
    let φ : Fin n → ℝ := fun v => τ * pOut v
    have hyTV_nn : ∀ v, 0 ≤ yTV v := fun _ => le_max_right _ _
    have hyTE_nn : ∀ e, 0 ≤ yTE e := fun _ => le_max_right _ _
    have hcov_tilde : ∀ e : Fin m,
        ℓ e ≤ yTV (G.head e) + yTE e + φ (G.tail e) - φ (G.head e) := by
      intro e
      have h1 : τ * (pOut (G.head e) - pIn (G.head e)) ≤ yTV (G.head e) := le_max_left _ _
      have h2 : ℓ e - τ * (pOut (G.tail e) - pIn (G.head e)) ≤ yTE e := le_max_left _ _
      dsimp only [φ]
      linarith
    -- Complementary slackness: ∑ zV * yTV + ∑ zE * yTE ≥ ∑ zE * ℓ.
    have hcs : ∑ e : Fin m, zE e * ℓ e ≤
        (∑ v : Fin n, zV v * yTV v) + (∑ e : Fin m, zE e * yTE e) := by
      have hV : ∑ v : Fin n, zV v * (τ * (pOut v - pIn v)) ≤ ∑ v : Fin n, zV v * yTV v :=
        Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hz.zV_nonneg v))
      have hE : ∑ e : Fin m, zE e * (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) ≤
          ∑ e : Fin m, zE e * yTE e :=
        Finset.sum_le_sum (fun e _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hz.zE_nonneg e))
      have htel := hz.potential_sum_zero pIn pOut
      have hsum_eq : (∑ v : Fin n, zV v * (τ * (pOut v - pIn v))) +
          (∑ e : Fin m, zE e * (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e)))) =
          (∑ e : Fin m, zE e * ℓ e) -
            τ * ((∑ v : Fin n, zV v * (pIn v - pOut v)) +
              (∑ e : Fin m, zE e * (pOut (G.tail e) - pIn (G.head e)))) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        have hV' : ∑ v : Fin n, zV v * (τ * (pOut v - pIn v)) =
            -(∑ v : Fin n, τ * (zV v * (pIn v - pOut v))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        have hE' : ∑ e : Fin m, zE e * (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) =
            (∑ e : Fin m, zE e * ℓ e) -
              ∑ e : Fin m, τ * (zE e * (pOut (G.tail e) - pIn (G.head e))) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun e _ => by ring)
        linarith
      rw [htel, mul_zero, sub_zero] at hsum_eq
      linarith
    have hslack_le : (∑ v : Fin n, (cGateV G c v - zV v) * yTV v) +
        (∑ e : Fin m, (cGateE G c e - zE e) * yTE e) ≤ gap := by
      have hdecomp : (∑ v : Fin n, (cGateV G c v - zV v) * yTV v) +
          (∑ e : Fin m, (cGateE G c e - zE e) * yTE e) =
          gateK G c ℓ pIn pOut τ -
            ((∑ v : Fin n, zV v * yTV v) + (∑ e : Fin m, zE e * yTE e)) := by
        unfold gateK
        have hV : ∑ v : Fin n, (cGateV G c v - zV v) * yTV v =
            (∑ v : Fin n, cGateV G c v * yTV v) - ∑ v : Fin n, zV v * yTV v := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        have hE : ∑ e : Fin m, (cGateE G c e - zE e) * yTE e =
            (∑ e : Fin m, cGateE G c e * yTE e) - ∑ e : Fin m, zE e * yTE e := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun e _ => by ring)
        dsimp only [yTV, yTE] at hV hE ⊢
        linarith
      linarith
    let S_inf : ℝ :=
      (∑ v : Fin n, if c.cV v = none then yTV v else 0) +
        (∑ e : Fin m, if c.cE e = none then yTE e else 0)
    have hS_inf_nn : 0 ≤ S_inf := by
      apply add_nonneg
      · exact Finset.sum_nonneg (fun v _ => by
          split_ifs
          · exact hyTV_nn v
          · exact le_rfl)
      · exact Finset.sum_nonneg (fun e _ => by
          split_ifs
          · exact hyTE_nn e
          · exact le_rfl)
    have h4cBar_S : 4 * cBar G c * S_inf ≤ gap := by
      have hV_lb : 4 * cBar G c * (∑ v : Fin n, if c.cV v = none then yTV v else 0) ≤
          ∑ v : Fin n, (cGateV G c v - zV v) * yTV v := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hv
        · have hcg : cGateV G c v = 5 * cBar G c := by simp [cGateV, hv]
          have hzv := hz.zV_le_cBar v
          rw [hcg]
          nlinarith [hyTV_nn v]
        · rw [mul_zero]
          exact mul_nonneg (by linarith [hz.zV_le v]) (hyTV_nn v)
      have hE_lb : 4 * cBar G c * (∑ e : Fin m, if c.cE e = none then yTE e else 0) ≤
          ∑ e : Fin m, (cGateE G c e - zE e) * yTE e := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e _
        split_ifs with he
        · have hcg : cGateE G c e = 5 * cBar G c := by simp [cGateE, he]
          have hze := hz.zE_le_cBar e
          rw [hcg]
          nlinarith [hyTE_nn e]
        · rw [mul_zero]
          exact mul_nonneg (by linarith [hz.zE_le e]) (hyTE_nn e)
      dsimp only [S_inf]
      linarith
    let yV : Fin n → ℝ := fun v => if (c.cV v).isSome then yTV v + S_inf else 0
    let yE : Fin m → ℝ := fun e => if (c.cE e).isSome then yTE e + S_inf else 0
    refine ⟨yV, yE, φ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v; dsimp only [yV]; split_ifs <;> linarith [hyTV_nn v]
    · intro e; dsimp only [yE]; split_ifs <;> linarith [hyTE_nn e]
    · intro v hv; simp [yV, hv]
    · intro e he; simp [yE, he]
    · intro e
      have hy_ge : yTV (G.head e) + yTE e ≤ yV (G.head e) + yE e := by
        cases hv : c.cV (G.head e) with
        | some r =>
          cases he : c.cE e with
          | some s =>
            simp only [yV, yE, hv, he, Option.isSome_some, ↓reduceIte]
            linarith
          | none =>
            have hleS : yTE e ≤ S_inf := by
              have h1 : yTE e ≤ ∑ e' : Fin m, if c.cE e' = none then yTE e' else 0 := by
                have h := Finset.single_le_sum
                  (f := fun e' : Fin m => if c.cE e' = none then yTE e' else 0)
                  (fun e' _ => by
                    split_ifs
                    · exact hyTE_nn e'
                    · exact le_rfl)
                  (Finset.mem_univ e)
                simpa [he] using h
              have h2 : 0 ≤ ∑ v : Fin n, if c.cV v = none then yTV v else 0 :=
                Finset.sum_nonneg (fun v _ => by
                  split_ifs
                  · exact hyTV_nn v
                  · exact le_rfl)
              dsimp only [S_inf]
              linarith
            simp only [yV, yE, hv, he, Option.isSome_some, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, add_zero]
            linarith
        | none =>
          rcases c.arc_finite e with hce | hcv
          · cases he : c.cE e with
            | none => simp [he] at hce
            | some s =>
              have hleS : yTV (G.head e) ≤ S_inf := by
                have h1 : yTV (G.head e) ≤
                    ∑ v : Fin n, if c.cV v = none then yTV v else 0 := by
                  have h := Finset.single_le_sum
                    (f := fun v : Fin n => if c.cV v = none then yTV v else 0)
                    (fun v _ => by
                      split_ifs
                      · exact hyTV_nn v
                      · exact le_rfl)
                    (Finset.mem_univ (G.head e))
                  simpa [hv] using h
                have h2 : 0 ≤ ∑ e' : Fin m, if c.cE e' = none then yTE e' else 0 :=
                  Finset.sum_nonneg (fun e' _ => by
                    split_ifs
                    · exact hyTE_nn e'
                    · exact le_rfl)
                dsimp only [S_inf]
                linarith
              simp only [yV, yE, hv, he, Option.isSome_some, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, zero_add]
              linarith
          · simp [hv] at hcv
      linarith [hcov_tilde e]
    · have hobj_le : dualObj G c yV yE ≤ gateK G c ℓ pIn pOut τ + cBar G c * S_inf := by
        unfold dualObj gateK cBar
        have hV_le : ∑ v : Fin n, (c.cV v).toReal * yV v ≤
            (∑ v : Fin n, cGateV G c v * yTV v) + (∑ v : Fin n, (c.cV v).toReal) * S_inf := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro v _
          cases hv : c.cV v with
          | none =>
            simp only [yV, hv, Cap.toReal_none, zero_mul, add_zero, cGateV]
            exact mul_nonneg (by linarith [cBar_nonneg G c]) (hyTV_nn v)
          | some r =>
            simp only [yV, hv, Cap.toReal_some, Option.isSome_some, ↓reduceIte, cGateV]
            linarith
        have hE_le : ∑ e : Fin m, (c.cE e).toReal * yE e ≤
            (∑ e : Fin m, cGateE G c e * yTE e) + (∑ e : Fin m, (c.cE e).toReal) * S_inf := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro e _
          cases he : c.cE e with
          | none =>
            simp only [yE, he, Cap.toReal_none, zero_mul, add_zero, cGateE]
            exact mul_nonneg (by linarith [cBar_nonneg G c]) (hyTE_nn e)
          | some r =>
            simp only [yE, he, Cap.toReal_some, Option.isSome_some, ↓reduceIte, cGateE]
            linarith
        dsimp only [yTV, yTE] at hV_le hE_le
        linarith
      linarith

/-- **Topological SCC potential shift (`THEORY.md` §3.1 step 5)**:
given a topological ordering `comp : Fin n → ℕ` with `∀ e, comp (tail e) ≤ comp (head e)`
and a certificate `(yV, yE, φ₀)` valid on all intra-SCC arcs, shifting
`φ u := φ₀ u + K_top * (r - comp u)` covers all arcs without changing `dualObj`. -/
theorem topological_shift_dualCert {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} {yV : Fin n → ℝ} {yE : Fin m → ℝ} {φ₀ : Fin n → ℝ}
    (comp : Fin n → ℕ) (r : ℕ)
    (htop : ∀ e : Fin m, comp (G.tail e) ≤ comp (G.head e))
    (hyV_nn : ∀ v, 0 ≤ yV v) (hyE_nn : ∀ e, 0 ≤ yE e)
    (hyV_inf : ∀ v, c.cV v = none → yV v = 0)
    (hyE_inf : ∀ e, c.cE e = none → yE e = 0)
    (hintra : ∀ e : Fin m, comp (G.tail e) = comp (G.head e) →
      ℓ e ≤ yV (G.head e) + yE e + φ₀ (G.tail e) - φ₀ (G.head e)) :
    let K_top : ℝ := ∑ e : Fin m, max (ℓ e + φ₀ (G.head e) - φ₀ (G.tail e)) 0
    let φ : Fin n → ℝ := fun u => φ₀ u + K_top * ((r : ℝ) - (comp u : ℝ))
    IsDualCert G c ℓ yV yE φ := by
  intro K_top φ
  refine ⟨hyV_nn, hyE_nn, hyV_inf, hyE_inf, fun e => ?_⟩
  rcases eq_or_lt_of_le (htop e) with heq | hlt
  · have hdiff : φ (G.tail e) - φ (G.head e) = φ₀ (G.tail e) - φ₀ (G.head e) := by
      dsimp only [φ]
      rw [heq]
      ring
    linarith [hintra e heq]
  · have hK_nonneg : 0 ≤ K_top := Finset.sum_nonneg (fun e' _ => le_max_right _ _)
    have hK_ge : ℓ e + φ₀ (G.head e) - φ₀ (G.tail e) ≤ K_top :=
      (le_max_left _ 0).trans
        (Finset.single_le_sum
          (f := fun e' : Fin m => max (ℓ e' + φ₀ (G.head e') - φ₀ (G.tail e')) 0)
          (fun e' _ => le_max_right _ _) (Finset.mem_univ e))
    have hcomp_diff : (1 : ℝ) ≤ (comp (G.head e) : ℝ) - (comp (G.tail e) : ℝ) := by
      have hnat : comp (G.tail e) + 1 ≤ comp (G.head e) := hlt
      have hcast : (comp (G.tail e) : ℝ) + 1 ≤ (comp (G.head e) : ℝ) := by exact_mod_cast hnat
      linarith
    have hphi_diff : φ (G.tail e) - φ (G.head e) =
        (φ₀ (G.tail e) - φ₀ (G.head e)) +
          K_top * ((comp (G.head e) : ℝ) - (comp (G.tail e) : ℝ)) := by
      dsimp only [φ]
      ring
    have hmul : K_top ≤ K_top * ((comp (G.head e) : ℝ) - (comp (G.tail e) : ℝ)) := by
      nlinarith
    linarith [hyV_nn (G.head e), hyE_nn e]

/-- **Complete Near-Linear Dual Extraction Theorem (`THEORY.md` §3.1)**:
from any gate circulation `(zV, zE)` and potentials `(pIn, pOut)` satisfying the
reciprocal-objective dual approximation
`1 / (∑ e, zE e * ℓ e + δ) ≤ (1 + 2 ε₀) * gateRecipDual G c ℓ pIn pOut δ`,
extracting the optimal breakpoint `τ_opt` and zeroing infinite capacities produces
a valid `IsDualCert G c ℓ yV yE φ` with
`dualObj G c yV yE ≤ (1 + 3 ε₀) * circCost G c ℓ + 3 ε₀ * δ`. -/
theorem extract_dualCert_from_recipDual {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e)
    {zV : Fin n → ℝ} {zE : Fin m → ℝ} (hz : IsGateCirc G c zV zE)
    (pIn pOut : Fin n → ℝ) {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 ≤ ε₀)
    (happrox : 1 / ((∑ e : Fin m, zE e * ℓ e) + δ) ≤
      (1 + 2 * ε₀) * gateRecipDual G c ℓ pIn pOut δ) :
    ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧
      dualObj G c yV yE ≤ (1 + 3 * ε₀) * circCost G c ℓ + 3 * ε₀ * δ := by
  have hcap_nn : ∀ a : Fin n ⊕ Fin m, 0 ≤ gateCap G c a := by
    rintro (v | e)
    · exact cGateV_nonneg G c v
    · exact cGateE_nonneg G c e
  have hlen_nn : ∀ a : Fin n ⊕ Fin m, 0 ≤ gateLen ℓ a := by
    rintro (v | e)
    · exact le_rfl
    · exact hℓ e
  have hu_nn : 0 ≤ ∑ e : Fin m, zE e * ℓ e :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hz.zE_nonneg e) (hℓ e))
  obtain ⟨τ_opt, _, _, hgap⟩ :=
    breakpoint_minimizer_gap hcap_nn hlen_nn hδ hu_nn hε₀ happrox
  rw [piecewiseK_gate_eq] at hgap
  have hgap_nn : 0 ≤ 2 * ε₀ * ((∑ e : Fin m, zE e * ℓ e) + δ) := by positivity
  obtain ⟨yV, yE, φ, hcert, hobj⟩ :=
    zero_inf_dualCert G c hz pIn pOut hgap_nn hgap
  have hz_le_opt : ∑ e : Fin m, zE e * ℓ e ≤ circCost G c ℓ :=
    le_circCost G c ℓ hz.toIsCirculation
  have hopt_nn : 0 ≤ circCost G c ℓ := circCost_nonneg G c ℓ
  refine ⟨yV, yE, φ, hcert, ?_⟩
  nlinarith

/-- Specialization at constant `ε₀ = 1 / 8`: `dualObj ≤ 2 * circCost + δ`. -/
theorem extract_dualCert_eps_eighth {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e)
    {zV : Fin n → ℝ} {zE : Fin m → ℝ} (hz : IsGateCirc G c zV zE)
    (pIn pOut : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (happrox : 1 / ((∑ e : Fin m, zE e * ℓ e) + δ) ≤
      (5 / 4 : ℝ) * gateRecipDual G c ℓ pIn pOut δ) :
    ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧
      dualObj G c yV yE ≤ 2 * circCost G c ℓ + δ := by
  have happrox' : 1 / ((∑ e : Fin m, zE e * ℓ e) + δ) ≤
      (1 + 2 * (1 / 8 : ℝ)) * gateRecipDual G c ℓ pIn pOut δ := by
    have h54 : (1 + 2 * (1 / 8 : ℝ)) = 5 / 4 := by norm_num
    rw [h54]
    exact happrox
  obtain ⟨yV, yE, φ, hcert, hobj⟩ :=
    extract_dualCert_from_recipDual G c hℓ hz pIn pOut hδ (by norm_num) happrox'
  have hopt_nn : 0 ≤ circCost G c ℓ := circCost_nonneg G c ℓ
  refine ⟨yV, yE, φ, hcert, ?_⟩
  linarith

/-! ## Exact Strong LP Duality (Lemma 7.3) via Hahn-Banach Separation -/

/-- Existence of a dual certificate within any `ε > 0` of `circCost G c ℓ`. -/
theorem exists_dualCert_near_opt {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} (_hℓ : ∀ e, 0 ≤ ℓ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧
      dualObj G c yV yE ≤ circCost G c ℓ + ε := by
  let opt := circCost G c ℓ
  have hopt_nn : 0 ≤ opt := circCost_nonneg G c ℓ
  -- Pick a circulation `zE` within `ε / 4` of `opt`.
  have hlt_opt : opt - ε / 4 < circCost G c ℓ := by linarith
  obtain ⟨r, ⟨zE, hzE_mem, rfl⟩, hzE_gt⟩ :=
    exists_lt_of_lt_csSup (circCost_set_nonempty G c ℓ) hlt_opt
  let zV : Fin n → ℝ := fun v => G.inFlow zE v
  have hz_gate : IsGateCirc G c zV zE := by
    refine ⟨?_, ?_, hzE_mem.nonneg, ?_, fun _ => rfl, fun v => (hzE_mem.balanced v).symm⟩
    · intro v
      exact Finset.sum_nonneg (fun e _ => hzE_mem.nonneg e)
    · intro v
      unfold cGateV
      cases hv : c.cV v with
      | some cap =>
        have h := hzE_mem.capV v
        rwa [hv] at h
      | none =>
        -- When `cV v = none`, every incoming arc has finite capacity, so `inFlow zE v ≤ cBar`.
        have hin : G.inFlow zE v ≤ cBar G c := by
          unfold Digraph.inFlow cBar
          have h1 : ∑ e ∈ G.inArcs v, zE e ≤ ∑ e ∈ G.inArcs v, (c.cE e).toReal := by
            apply Finset.sum_le_sum
            intro e he
            simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases c.arc_finite e with hce | hcv
            · exact Cap.le_toReal_of_leReal hce (hzE_mem.capE e)
            · rw [he, hv] at hcv
              simp at hcv
          have h2 : ∑ e ∈ G.inArcs v, (c.cE e).toReal ≤ ∑ e : Fin m, (c.cE e).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun e _ _ => Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e)))
          have h3 : 0 ≤ ∑ u : Fin n, (c.cV u).toReal :=
            Finset.sum_nonneg (fun u _ => Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos u)))
          linarith
        linarith [cBar_nonneg G c]
    · intro e
      unfold cGateE
      cases he : c.cE e with
      | some cap =>
        have h := hzE_mem.capE e
        rwa [he] at h
      | none =>
        rcases c.arc_finite e with hce | hcv
        · simp [he] at hce
        · cases hv : c.cV (G.head e) with
          | none => simp [hv] at hcv
          | some cap =>
            have h1 : zE e ≤ G.inFlow zE (G.head e) :=
              Finset.single_le_sum (fun e' _ => hzE_mem.nonneg e') (by simp [Digraph.inArcs])
            have h2 : G.inFlow zE (G.head e) ≤ cap := by
              have h := hzE_mem.capV (G.head e)
              rwa [hv] at h
            have h3 : cap ≤ cBar G c := by
              unfold cBar
              have hV := Finset.single_le_sum
                (f := fun u : Fin n => (c.cV u).toReal)
                (fun u _ => Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos u)))
                (Finset.mem_univ (G.head e))
              rw [hv, Cap.toReal_some] at hV
              have hE : 0 ≤ ∑ e' : Fin m, (c.cE e').toReal :=
                Finset.sum_nonneg (fun e' _ =>
                  Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e')))
              linarith
            linarith [cBar_nonneg G c]
  -- Apply Hahn-Banach separation on the compact convex image of the gate box.
  let E := ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ
  let B : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (Set.univ.pi (fun v => Set.Icc 0 (cGateV G c v))) ×ˢ
      (Set.univ.pi (fun e => Set.Icc 0 (cGateE G c e)))
  let L : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) :=
    { toFun := fun h => ((fun v => G.inFlow h.2 v - h.1 v, fun v => h.1 v - G.outFlow h.2 v),
        ∑ e : Fin m, h.2 e * ℓ e)
      map_add' := fun h1 h2 => by
        refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) ?_
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Digraph.inFlow,
            Finset.sum_add_distrib]
          ring
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Digraph.outFlow,
            Finset.sum_add_distrib]
          ring
        · simp only [Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r h => by
        refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) ?_
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Digraph.inFlow, ← Finset.mul_sum]
          ring
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Digraph.outFlow, ← Finset.mul_sum]
          ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun e _ => by ring) }
  have hB_comp : IsCompact B :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
      (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hB_conv : Convex ℝ B :=
    (convex_pi (fun _ _ => convex_Icc _ _)).prod (convex_pi (fun _ _ => convex_Icc _ _))
  let K : Set E := L '' B
  have hK_comp : IsCompact K := hB_comp.image L.continuous_of_finiteDimensional
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_conv : Convex ℝ K := hB_conv.linear_image L
  let target : E := ((0, 0), opt + ε / 4)
  have htarget_not_mem : target ∉ K := by
    rintro ⟨⟨hV, hE⟩, ⟨hhV, hhE⟩, hEq⟩
    have hEq' : ((fun v => G.inFlow hE v - hV v, fun v => hV v - G.outFlow hE v),
        ∑ e : Fin m, hE e * ℓ e) = ((0, 0), opt + ε / 4) := hEq
    have hin : (fun v => G.inFlow hE v - hV v) = 0 := congrArg (fun q => q.1.1) hEq'
    have hout : (fun v => hV v - G.outFlow hE v) = 0 := congrArg (fun q => q.1.2) hEq'
    have hobj : ∑ e : Fin m, hE e * ℓ e = opt + ε / 4 := congrArg Prod.snd hEq'
    have hgate : IsGateCirc G c hV hE := by
      refine ⟨fun v => (hhV v (Set.mem_univ v)).1, fun v => (hhV v (Set.mem_univ v)).2,
        fun e => (hhE e (Set.mem_univ e)).1, fun e => (hhE e (Set.mem_univ e)).2, ?_, ?_⟩
      · intro v
        have h := congrFun hin v
        simp only [Pi.zero_apply] at h
        linarith
      · intro v
        have h := congrFun hout v
        simp only [Pi.zero_apply] at h
        linarith
    have hle : ∑ e : Fin m, hE e * ℓ e ≤ opt := le_circCost G c ℓ hgate.toIsCirculation
    linarith
  obtain ⟨f, u, hfK, hft⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed htarget_not_mem
  have h0_mem : ((0, 0), (0 : ℝ)) ∈ K := by
    refine ⟨(0, 0), ⟨fun v _ => ⟨le_rfl, cGateV_nonneg G c v⟩,
      fun e _ => ⟨le_rfl, cGateE_nonneg G c e⟩⟩, ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Digraph.inFlow, Digraph.outFlow,
      Pi.zero_apply, Finset.sum_const_zero, sub_self, zero_mul]
    rfl
  have hu_pos : 0 < u := by
    have h0 := hfK _ h0_mem
    have hf0 : f ((0, 0), (0 : ℝ)) = 0 := map_zero f
    linarith
  let α : ℝ := f ((0, 0), (1 : ℝ))
  have htarget_smul : target = (opt + ε / 4) • (((0, 0), (1 : ℝ)) : E) := by
    ext v
    · simp [target]
    · simp [target]
    · simp [target]
  have hft_eq : f target = (opt + ε / 4) * α := by
    rw [htarget_smul, map_smul, smul_eq_mul]
  have hα_pos : 0 < α := by
    have h1 : 0 < (opt + ε / 4) * α := by linarith
    have h2 : 0 < opt + ε / 4 := by linarith
    nlinarith
  let pIn : Fin n → ℝ := fun v => f ((Pi.single v (1 : ℝ), 0), 0) / α
  let pOut : Fin n → ℝ := fun v => f ((0, Pi.single v (1 : ℝ)), 0) / α
  have hf_expand : ∀ x1 x2 : Fin n → ℝ, ∀ s : ℝ,
      f ((x1, x2), s) =
        α * ((∑ v : Fin n, pIn v * x1 v) + (∑ v : Fin n, pOut v * x2 v) + s) := by
    intro x1 x2 s
    have hdecomp : (((x1, x2), s) : E) =
        (∑ v : Fin n, x1 v • (((Pi.single v (1 : ℝ), 0), (0 : ℝ)) : E)) +
          (∑ v : Fin n, x2 v • (((0, Pi.single v (1 : ℝ)), (0 : ℝ)) : E)) +
          s • (((0, 0), (1 : ℝ)) : E) := by
      refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) ?_
      · simp only [Prod.fst_add, Finset.sum_apply, Prod.fst_sum, Pi.add_apply, Prod.smul_fst,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        symm
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw
          simp [Ne.symm hw]
        · intro h
          exact absurd (Finset.mem_univ v) h
      · simp only [Prod.fst_add, Prod.snd_add, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
          Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          mul_zero, Finset.sum_const_zero, zero_add, add_zero]
        symm
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw
          simp [Ne.symm hw]
        · intro h
          exact absurd (Finset.mem_univ v) h
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
          mul_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [hdecomp, map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
    simp only [map_smul, smul_eq_mul]
    have h1 : ∑ v : Fin n, x1 v * f ((Pi.single v 1, 0), 0) =
        α * ∑ v : Fin n, pIn v * x1 v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [pIn]
      rw [show α * (f ((Pi.single v 1, 0), 0) / α * x1 v) =
        x1 v * f ((Pi.single v 1, 0), 0) * (α / α) by ring,
        div_self (ne_of_gt hα_pos), mul_one]
    have h2 : ∑ v : Fin n, x2 v * f ((0, Pi.single v 1), 0) =
        α * ∑ v : Fin n, pOut v * x2 v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [pOut]
      rw [show α * (f ((0, Pi.single v 1), 0) / α * x2 v) =
        x2 v * f ((0, Pi.single v 1), 0) * (α / α) by ring,
        div_self (ne_of_gt hα_pos), mul_one]
    rw [h1, h2]
    dsimp only [α]
    ring
  -- Evaluate on the box maximizer `(hV*, hE*)` to bound `gateK G c ℓ (-pIn) (-pOut) 1`.
  let hVstar : Fin n → ℝ := fun v => if 0 ≤ pOut v - pIn v then cGateV G c v else 0
  let hEstar : Fin m → ℝ :=
    fun e => if 0 ≤ ℓ e + pIn (G.head e) - pOut (G.tail e) then cGateE G c e else 0
  have hstar_mem : L (hVstar, hEstar) ∈ K := by
    refine ⟨(hVstar, hEstar), ⟨?_, ?_⟩, rfl⟩
    · intro v _
      dsimp only [hVstar]
      split_ifs
      · exact ⟨cGateV_nonneg G c v, le_rfl⟩
      · exact ⟨le_rfl, cGateV_nonneg G c v⟩
    · intro e _
      dsimp only [hEstar]
      split_ifs
      · exact ⟨cGateE_nonneg G c e, le_rfl⟩
      · exact ⟨le_rfl, cGateE_nonneg G c e⟩
  have hstar_lt : f (L (hVstar, hEstar)) < α * (opt + ε / 4) :=
    (hfK _ hstar_mem).trans (by linarith)
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hstar_lt
  rw [hf_expand] at hstar_lt
  have hlin_eq : (∑ v : Fin n, pIn v * (G.inFlow hEstar v - hVstar v)) +
      (∑ v : Fin n, pOut v * (hVstar v - G.outFlow hEstar v)) +
      (∑ e : Fin m, hEstar e * ℓ e) =
      gateK G c ℓ pIn pOut 1 := by
    have h1 : (∑ v : Fin n, pIn v * (G.inFlow hEstar v - hVstar v)) +
        (∑ v : Fin n, pOut v * (hVstar v - G.outFlow hEstar v)) +
        (∑ e : Fin m, hEstar e * ℓ e) =
        (∑ v : Fin n, hVstar v * (pOut v - pIn v)) +
          (∑ e : Fin m, hEstar e * (ℓ e - (pOut (G.tail e) - pIn (G.head e)))) := by
      have hA : ∑ v : Fin n, pIn v * (G.inFlow hEstar v - hVstar v) =
          (∑ e : Fin m, hEstar e * pIn (G.head e)) - ∑ v : Fin n, pIn v * hVstar v := by
        rw [← G.sum_inFlow_mul hEstar pIn, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hB : ∑ v : Fin n, pOut v * (hVstar v - G.outFlow hEstar v) =
          (∑ v : Fin n, pOut v * hVstar v) - ∑ e : Fin m, hEstar e * pOut (G.tail e) := by
        rw [← G.sum_outFlow_mul hEstar pOut, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [hA, hB]
      have hV : (∑ v : Fin n, pOut v * hVstar v) - (∑ v : Fin n, pIn v * hVstar v) =
          ∑ v : Fin n, hVstar v * (pOut v - pIn v) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hE : (∑ e : Fin m, hEstar e * ℓ e) + (∑ e : Fin m, hEstar e * pIn (G.head e)) -
          (∑ e : Fin m, hEstar e * pOut (G.tail e)) =
          ∑ e : Fin m, hEstar e * (ℓ e - (pOut (G.tail e) - pIn (G.head e))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun e _ => by ring)
      linarith
    rw [h1]
    unfold gateK
    congr 1
    · apply Finset.sum_congr rfl
      intro v _
      dsimp only [hVstar]
      rw [one_mul]
      split_ifs with h
      · rw [max_eq_left h]
      · push Not at h
        rw [max_eq_right (le_of_lt h), zero_mul, mul_zero]
    · apply Finset.sum_congr rfl
      intro e _
      dsimp only [hEstar]
      rw [one_mul]
      split_ifs with h
      · have h' : 0 ≤ ℓ e - (pOut (G.tail e) - pIn (G.head e)) := by linarith
        rw [max_eq_left h']
      · push Not at h
        have h' : ℓ e - (pOut (G.tail e) - pIn (G.head e)) ≤ 0 := by linarith
        rw [max_eq_right h', zero_mul, mul_zero]
  rw [hlin_eq] at hstar_lt
  have hK_le : gateK G c ℓ pIn pOut 1 ≤ opt + ε / 4 := by nlinarith
  have hgap : gateK G c ℓ pIn pOut 1 - ∑ e : Fin m, zE e * ℓ e ≤ ε / 2 := by linarith
  obtain ⟨yV, yE, φ, hcert, hobj⟩ := zero_inf_dualCert G c hz_gate pIn pOut (by linarith) hgap
  have hz_le_opt : ∑ e : Fin m, zE e * ℓ e ≤ opt := le_circCost G c ℓ hzE_mem
  refine ⟨yV, yE, φ, hcert, ?_⟩
  linarith

/-- **Lemma 7.3 (Exact Strong LP Duality)**: for every nonnegative arc-length function `ℓ`,
`dualCost G c ℓ = circCost G c ℓ`. -/
theorem dualCost_eq_circCost {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) :
    dualCost G c ℓ = circCost G c ℓ := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨yV, yE, φ, hcert, hobj⟩ := exists_dualCert_near_opt G c hℓ hε
    exact (csInf_le (dualCert_set_bddBelow G c ℓ) ⟨yV, yE, φ, hcert, rfl⟩).trans hobj
  · exact circCost_le_dualCost G c ℓ

/-- **Observation 10.1 (Exact Primal-Dual Equality)**: on a bidirected realization `G` of
a simple graph `Γ` with vertex costs `w`,
`embedCost G (vertexCostCapacities G w hw) f` equals twice the infimum over
`IsFeasibleDualPair Γ f y` of `∑_v w_v y_v`. -/
theorem embedCost_vertexCost_eq_two_inf_dualPair {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) (f : Fin n → Fin k → ℝ) :
    embedCost G (vertexCostCapacities G w hw) f =
      2 * sInf { r : ℝ | ∃ y : Fin n → ℝ,
        IsFeasibleDualPair Γ f y ∧ r = ∑ v : Fin n, w v * y v } := by
  unfold embedCost
  rw [← dualCost_eq_circCost G (vertexCostCapacities G w hw) (fun e => sqDist_nonneg f _ _)]
  exact dualCost_vertexCost_eq_two_inf_dualPair hbi hw f

end Formalgo.Algorithms.DirectedSpectralCuts.Math
