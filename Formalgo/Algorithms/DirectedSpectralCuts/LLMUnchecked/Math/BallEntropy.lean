import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Cut

set_option linter.all false

/-!
# Ball-Entropy Profile and Observation 7.1

Pure-mathematics formalization of the ball-entropy profile `Ξ_π(Γ)` from
Spalding-Jamieson, *Almost-Linear Time Convex Flows and Directed Spectral Cuts*
(§1.2, §7, Observation 7.1):

- Iterative hop balls `ball Γ v r` (`B_Γ(v, r)`), radius-`r` ball entropy
  `b_π^r(Γ) = ∑_v π(v) ln (π(B_Γ(v, r)) / π(v))`, harmonic numbers `H_r`, and
  `ballEntropyProfile π Γ` (`Ξ_π(Γ)`).
- **Observation 7.1**:
  - Universal lower bound `1 / 2 + Real.log 2 ≤ Ξ_π(Γ)` (hence `1 < Ξ_π(Γ)`).
  - Part (1): `Γ = ⊥ → Ξ_π(Γ) = 1 / 2 + Real.log 2` (and hence `O(1)` for directed
    edge conductance).
  - Part (2): `r = 1` bound `Ξ_π(Γ) ≤ b_π^1(Γ) + 1 / 2 + Real.log 2` and Jensen bound
    `Ξ_π(Γ) ≤ 1 / 2 + Real.log 2 + Real.log (1 + ∑_v π(v) deg_Γ(v))`.
  - Part (3): Shannon entropy bound `Ξ_π(Γ) ≤ 3 (1 + H(π)) / Real.log (2 + H(π))`.
  - Part (4): Polynomial ball growth bound `Ξ_π(Γ) ≤ Real.log C + 3 D`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Hop Balls and Vertex Degrees in `SimpleGraph (Fin n)` -/

open Classical in
/-- Iterative radius-`r` hop ball `B_Γ(v, r)` around `v` in a simple graph `Γ` on `Fin n`. -/
noncomputable def ball {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | r + 1 =>
    let prev := ball Γ v r
    prev ∪ Finset.univ.filter (fun u => ∃ w ∈ prev, Γ.Adj w u)

open Classical in
/-- Vertex degree `deg_Γ(v) = |{u : Γ.Adj v u}|` in a simple graph `Γ` on `Fin n`. -/
noncomputable def deg {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => Γ.Adj v u)).card

@[simp]
theorem ball_zero {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    ball Γ v 0 = {v} := rfl

theorem self_mem_ball {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    ∀ r : ℕ, v ∈ ball Γ v r
  | 0 => Finset.mem_singleton_self v
  | r + 1 => Finset.mem_union_left _ (self_mem_ball Γ v r)

theorem ball_subset_succ {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    ball Γ v r ⊆ ball Γ v (r + 1) :=
  Finset.subset_union_left

theorem ball_mono {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) :
    ball Γ v r₁ ⊆ ball Γ v r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (ball_subset_succ Γ v _)

theorem mem_ball_one {n : ℕ} (Γ : SimpleGraph (Fin n)) (v u : Fin n) :
    u ∈ ball Γ v 1 ↔ u = v ∨ Γ.Adj v u := by
  classical
  simp [ball]

theorem ball_bot {n : ℕ} (v : Fin n) :
    ∀ r : ℕ, ball (⊥ : SimpleGraph (Fin n)) v r = {v}
  | 0 => rfl
  | r + 1 => by
    classical
    unfold ball
    rw [ball_bot v r]
    ext u
    simp

theorem ball_measure_ge_weight {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n))
    (v : Fin n) (r : ℕ) :
    π v ≤ π.measure (ball Γ v r) := by
  unfold ProbMeasure.measure
  exact Finset.single_le_sum (fun u _ => le_of_lt (π.pos u)) (self_mem_ball Γ v r)

theorem ball_measure_pos {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n))
    (v : Fin n) (r : ℕ) :
    0 < π.measure (ball Γ v r) :=
  (π.pos v).trans_le (ball_measure_ge_weight π Γ v r)

theorem sum_ball_one_measure {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ∑ v : Fin n, π.measure (ball Γ v 1) = 1 + ∑ u : Fin n, π u * (deg Γ u : ℝ) := by
  classical
  have hball1 : ∀ v : Fin n,
      π.measure (ball Γ v 1) = π v + ∑ u : Fin n, if Γ.Adj v u then π u else 0 := by
    intro v
    have heq : ball Γ v 1 = insert v (Finset.univ.filter (fun u => Γ.Adj v u)) := by
      ext u
      simp [mem_ball_one]
    have hnot : v ∉ Finset.univ.filter (fun u => Γ.Adj v u) := by
      simp
    unfold ProbMeasure.measure
    rw [heq, Finset.sum_insert hnot, Finset.sum_filter]
  calc
    ∑ v : Fin n, π.measure (ball Γ v 1)
        = ∑ v : Fin n, (π v + ∑ u : Fin n, if Γ.Adj v u then π u else 0) :=
          Finset.sum_congr rfl (fun v _ => hball1 v)
    _ = (∑ v : Fin n, π v) + ∑ v : Fin n, ∑ u : Fin n, if Γ.Adj v u then π u else 0 :=
          Finset.sum_add_distrib
    _ = 1 + ∑ u : Fin n, ∑ v : Fin n, if Γ.Adj v u then π u else 0 := by
          rw [π.sum_eq_one, Finset.sum_comm]
    _ = 1 + ∑ u : Fin n, π u * (deg Γ u : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          symm
          unfold deg
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          by_cases huv : Γ.Adj u v
          · have hvu : Γ.Adj v u := huv.symm
            simp [huv, hvu]
          · have hvu : ¬ Γ.Adj v u := fun h => huv h.symm
            simp [huv, hvu]

/-! ## Harmonic Numbers, Ball Entropy, Shannon Entropy, and Profile `Ξ_π(Γ)` -/

/-- Radius-`r` ball entropy `b_π^r(Γ) := ∑_v π(v) ln (π(B_Γ(v, r)) / π(v))`. -/
noncomputable def ballEntropy {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n))
    (r : ℕ) : ℝ :=
  ∑ v : Fin n, π v * Real.log (π.measure (ball Γ v r) / π v)

/-- Shannon entropy `H(π) := - ∑_v π(v) ln π(v)` of a positive probability measure `π`. -/
noncomputable def shannonEntropy {n : ℕ} (π : ProbMeasure n) : ℝ :=
  - ∑ v : Fin n, π v * Real.log (π v)

/-- The `r`-th harmonic number `H_r := ∑_{i=1}^r 1 / i`. -/
noncomputable def harmonicNum (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ)

/-- The `r`-th term `(b_π^r(Γ) + (1/2 + ln 2) r) / H_r` in the ball-entropy profile. -/
noncomputable def profileTerm {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n))
    (r : ℕ) : ℝ :=
  (ballEntropy π Γ r + (1 / 2 + Real.log 2) * (r : ℝ)) / harmonicNum r

/-- Ball-entropy profile `Ξ_π(Γ) := inf_{r ≥ 1} (b_π^r(Γ) + (1/2 + ln 2) r) / H_r`
(§1.2, §7). -/
noncomputable def ballEntropyProfile {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) : ℝ :=
  sInf { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = profileTerm π Γ r }

/-! ### Harmonic Number Lemmas -/

private theorem Icc_one_succ (r : ℕ) :
    Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

theorem harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum]

theorem harmonicNum_succ (r : ℕ) :
    harmonicNum (r + 1) = harmonicNum r + 1 / ((r : ℝ) + 1) := by
  unfold harmonicNum
  have hnot : r + 1 ∉ Finset.Icc 1 r := by
    simp only [Finset.mem_Icc]
    omega
  rw [Icc_one_succ, Finset.sum_insert hnot]
  push_cast
  ring

theorem harmonicNum_one : harmonicNum 1 = 1 := by
  rw [harmonicNum_succ 0, harmonicNum_zero]
  norm_num

theorem one_le_harmonicNum {r : ℕ} (hr : 1 ≤ r) : 1 ≤ harmonicNum r := by
  unfold harmonicNum
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (1 : ℝ) / (i : ℝ))
      (fun i _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
  simpa using h1

theorem harmonicNum_pos {r : ℕ} (hr : 1 ≤ r) : 0 < harmonicNum r :=
  lt_of_lt_of_le zero_lt_one (one_le_harmonicNum hr)

theorem harmonicNum_le (r : ℕ) : harmonicNum r ≤ (r : ℝ) := by
  induction r with
  | zero =>
    rw [harmonicNum_zero]
    simp
  | succ r ih =>
    rw [harmonicNum_succ]
    have hstep : 1 / ((r : ℝ) + 1) ≤ 1 := by
      have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      exact (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
    push_cast
    linarith

/-- Elementary logarithmic lower bound `ln(r + 1) ≤ H_r` for all `r : ℕ`. -/
theorem log_add_one_le_harmonicNum (r : ℕ) :
    Real.log ((r : ℝ) + 1) ≤ harmonicNum r := by
  induction r with
  | zero =>
    rw [harmonicNum_zero]
    simp
  | succ r ih =>
    rw [harmonicNum_succ]
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have hdiff : Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) := by
      rw [← Real.log_div (ne_of_gt hr2) (ne_of_gt hr1)]
      have h1 : Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) ≤
          ((r : ℝ) + 2) / ((r : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hr2 hr1)
      have h2 : ((r : ℝ) + 2) / ((r : ℝ) + 1) - 1 = 1 / ((r : ℝ) + 1) := by
        field_simp [ne_of_gt hr1]; ring
      linarith
    have hcast : (((r + 1 : ℕ) : ℝ) + 1) = (r : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    linarith

/-! ### Ball Entropy and Shannon Entropy Bounds -/

theorem ballEntropy_nonneg {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) (r : ℕ) :
    0 ≤ ballEntropy π Γ r := by
  unfold ballEntropy
  apply Finset.sum_nonneg
  intro v _
  apply mul_nonneg (le_of_lt (π.pos v))
  apply Real.log_nonneg
  exact (one_le_div (π.pos v)).mpr (ball_measure_ge_weight π Γ v r)

theorem ballEntropy_bot {n : ℕ} (π : ProbMeasure n) (r : ℕ) :
    ballEntropy π (⊥ : SimpleGraph (Fin n)) r = 0 := by
  unfold ballEntropy
  apply Finset.sum_eq_zero
  intro v _
  rw [ball_bot v r]
  have hm : π.measure {v} = π v := by simp [ProbMeasure.measure]
  rw [hm, div_self (ne_of_gt (π.pos v)), Real.log_one, mul_zero]

theorem shannonEntropy_nonneg {n : ℕ} (π : ProbMeasure n) :
    0 ≤ shannonEntropy π := by
  unfold shannonEntropy
  have hle : ∑ v : Fin n, π v * Real.log (π v) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v _
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (π.pos v))
      (Real.log_nonpos (le_of_lt (π.pos v)) (π.le_one v))
  linarith

theorem ballEntropy_le_shannonEntropy {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) (r : ℕ) :
    ballEntropy π Γ r ≤ shannonEntropy π := by
  unfold ballEntropy shannonEntropy
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro v _
  have hlog : Real.log (π.measure (ball Γ v r) / π v) ≤ -Real.log (π v) := by
    rw [Real.log_div (ne_of_gt (ball_measure_pos π Γ v r)) (ne_of_gt (π.pos v))]
    have hm_le : Real.log (π.measure (ball Γ v r)) ≤ 0 :=
      Real.log_nonpos (le_of_lt (ball_measure_pos π Γ v r)) (π.measure_le_one _)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (π.pos v))
  linarith

/-- Jensen's inequality on `ln` for radius-`1` ball entropy:
`b_π^1(Γ) ≤ ln(1 + ∑_v π(v) deg_Γ(v))`. -/
theorem ballEntropy_one_le_log_avgDeg {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) :
    ballEntropy π Γ 1 ≤ Real.log (1 + ∑ v : Fin n, π v * (deg Γ v : ℝ)) := by
  set S : ℝ := 1 + ∑ v : Fin n, π v * (deg Γ v : ℝ)
  have hS_eq : ∑ v : Fin n, π.measure (ball Γ v 1) = S := sum_ball_one_measure π Γ
  have hS_pos : 0 < S := by
    have hdeg_nonneg : 0 ≤ ∑ v : Fin n, π v * (deg Γ v : ℝ) :=
      Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (Nat.cast_nonneg _))
    linarith
  have hdiff : ballEntropy π Γ 1 - Real.log S ≤ 0 := by
    calc
      ballEntropy π Γ 1 - Real.log S
          = (∑ v : Fin n, π v * Real.log (π.measure (ball Γ v 1) / π v)) -
              (∑ v : Fin n, π v) * Real.log S := by
            rw [ballEntropy, π.sum_eq_one, one_mul]
      _ = ∑ v : Fin n, π v * (Real.log (π.measure (ball Γ v 1) / π v) - Real.log S) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro v _
            ring
      _ ≤ ∑ v : Fin n, π v * ((π.measure (ball Γ v 1) / π v) / S - 1) := by
            apply Finset.sum_le_sum
            intro v _
            have hx_pos : 0 < π.measure (ball Γ v 1) / π v :=
              div_pos (ball_measure_pos π Γ v 1) (π.pos v)
            have hlog_step : Real.log (π.measure (ball Γ v 1) / π v) - Real.log S ≤
                (π.measure (ball Γ v 1) / π v) / S - 1 := by
              rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hS_pos)]
              exact Real.log_le_sub_one_of_pos (div_pos hx_pos hS_pos)
            exact mul_le_mul_of_nonneg_left hlog_step (le_of_lt (π.pos v))
      _ = (∑ v : Fin n, π.measure (ball Γ v 1)) / S - (∑ v : Fin n, π v) := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro v _
            have hpi : π v ≠ 0 := ne_of_gt (π.pos v)
            field_simp [hpi, ne_of_gt hS_pos]
      _ = 0 := by
            rw [hS_eq, π.sum_eq_one, div_self (ne_of_gt hS_pos), sub_self]
  linarith

/-! ## Observation 7.1 -/

private theorem half_add_log_two_gt_one : (1 : ℝ) < 1 / 2 + Real.log 2 := by
  linarith [Real.log_two_gt_d9]

theorem profileTerm_ge {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n))
    {r : ℕ} (hr : 1 ≤ r) :
    1 / 2 + Real.log 2 ≤ profileTerm π Γ r := by
  unfold profileTerm
  have hHpos : 0 < harmonicNum r := harmonicNum_pos hr
  have hc_pos : 0 < 1 / 2 + Real.log 2 := by linarith [half_add_log_two_gt_one]
  rw [le_div_iff₀ hHpos]
  have h1 : (1 / 2 + Real.log 2) * harmonicNum r ≤ (1 / 2 + Real.log 2) * (r : ℝ) :=
    mul_le_mul_of_nonneg_left (harmonicNum_le r) (le_of_lt hc_pos)
  linarith [ballEntropy_nonneg π Γ r]

theorem profile_set_nonempty {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = profileTerm π Γ r }.Nonempty :=
  ⟨profileTerm π Γ 1, 1, le_rfl, rfl⟩

theorem profile_set_bddBelow {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    BddBelow { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = profileTerm π Γ r } := by
  refine ⟨1 / 2 + Real.log 2, ?_⟩
  rintro x ⟨r, hr, rfl⟩
  exact profileTerm_ge π Γ hr

theorem ballEntropyProfile_le_of_pos {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) {r : ℕ} (hr : 1 ≤ r) :
    ballEntropyProfile π Γ ≤ profileTerm π Γ r :=
  csInf_le (profile_set_bddBelow π Γ) ⟨r, hr, rfl⟩

/-- **Observation 7.1 (lower bound)**: `1 / 2 + ln 2 ≤ Ξ_π(Γ)`. -/
theorem ballEntropyProfile_ge {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    1 / 2 + Real.log 2 ≤ ballEntropyProfile π Γ := by
  apply le_csInf (profile_set_nonempty π Γ)
  rintro x ⟨r, hr, rfl⟩
  exact profileTerm_ge π Γ hr

/-- **Observation 7.1**: `1 < Ξ_π(Γ)`. -/
theorem one_lt_ballEntropyProfile {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    1 < ballEntropyProfile π Γ :=
  lt_of_lt_of_le half_add_log_two_gt_one (ballEntropyProfile_ge π Γ)

/-- **Observation 7.1(1)**: if `Γ` has no edges (`Γ = ⊥`), then `Ξ_π(Γ) = 1 / 2 + ln 2`. -/
theorem ballEntropyProfile_edgeless {n : ℕ} (π : ProbMeasure n)
    {Γ : SimpleGraph (Fin n)} (hΓ : Γ = ⊥) :
    ballEntropyProfile π Γ = 1 / 2 + Real.log 2 := by
  subst hΓ
  apply le_antisymm
  · have hle := ballEntropyProfile_le_of_pos π (⊥ : SimpleGraph (Fin n)) le_rfl
    have h1 : profileTerm π (⊥ : SimpleGraph (Fin n)) 1 = 1 / 2 + Real.log 2 := by
      unfold profileTerm
      rw [ballEntropy_bot, harmonicNum_one]
      simp
    exact hle.trans_eq h1
  · exact ballEntropyProfile_ge π ⊥

/-- Directed edge conductance specialization of Observation 7.1(1):
`Ξ_{π_ω}(Γ_{c_ω}) = 1 / 2 + ln 2`. -/
theorem ballEntropyProfile_shadowGraph_edgeCapacities {n m : ℕ} (G : Digraph n m)
    (ω : Fin m → ℝ) (hn : 0 < n) (hω : ∀ e, 0 < ω e)
    (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    ballEntropyProfile (edgeMeasure G ω hn hdeg)
      (shadowGraph G (edgeCapacities G ω hn hω hdeg)) = 1 / 2 + Real.log 2 :=
  ballEntropyProfile_edgeless (edgeMeasure G ω hn hdeg)
    (shadowGraph_edgeCapacities G ω hn hω hdeg)

/-- **Observation 7.1(2) (radius-1 bound)**: `Ξ_π(Γ) ≤ b_π^1(Γ) + 1 / 2 + ln 2`. -/
theorem ballEntropyProfile_le_r1 {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤ ballEntropy π Γ 1 + (1 / 2 + Real.log 2) := by
  have hle := ballEntropyProfile_le_of_pos π Γ le_rfl
  unfold profileTerm at hle
  rw [harmonicNum_one] at hle
  simpa using hle

/-- **Observation 7.1(2) (Jensen bound)**:
`Ξ_π(Γ) ≤ 1 / 2 + ln 2 + ln(1 + ∑_v π(v) deg_Γ(v))`. -/
theorem ballEntropyProfile_le_log_avgDeg {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤
      (1 / 2 + Real.log 2) + Real.log (1 + ∑ v : Fin n, π v * (deg Γ v : ℝ)) := by
  have h1 := ballEntropyProfile_le_r1 π Γ
  have h2 := ballEntropy_one_le_log_avgDeg π Γ
  linarith

/-- **Observation 7.1(3) (exact ceiling bound)** at `r = ⌈1 + H(π)⌉`. -/
theorem ballEntropyProfile_le_entropy_exact {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤
      (shannonEntropy π + (1 / 2 + Real.log 2) * (2 + shannonEntropy π)) /
        Real.log (2 + shannonEntropy π) := by
  set H := shannonEntropy π
  have hH : 0 ≤ H := shannonEntropy_nonneg π
  let r : ℕ := Nat.ceil (1 + H)
  have hr_ge : 1 + H ≤ (r : ℝ) := Nat.le_ceil (1 + H)
  have hr_pos : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast h1
  have hr_lt : (r : ℝ) < (1 + H) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr_le : (r : ℝ) ≤ 2 + H := by linarith
  have hlog_pos : 0 < Real.log (2 + H) := Real.log_pos (by linarith)
  have hlog_le_harm : Real.log (2 + H) ≤ harmonicNum r :=
    (Real.log_le_log (by linarith) (by linarith : 2 + H ≤ (r : ℝ) + 1)).trans
      (log_add_one_le_harmonicNum r)
  have hc_pos : 0 < 1 / 2 + Real.log 2 := by linarith [half_add_log_two_gt_one]
  have hnum_le : ballEntropy π Γ r + (1 / 2 + Real.log 2) * (r : ℝ) ≤
      H + (1 / 2 + Real.log 2) * (2 + H) := by
    have hb := ballEntropy_le_shannonEntropy π Γ r
    have hm := mul_le_mul_of_nonneg_left hr_le (le_of_lt hc_pos)
    linarith
  have hnum_nonneg : 0 ≤ H + (1 / 2 + Real.log 2) * (2 + H) := by nlinarith
  calc
    ballEntropyProfile π Γ ≤ profileTerm π Γ r := ballEntropyProfile_le_of_pos π Γ hr_pos
    _ ≤ (H + (1 / 2 + Real.log 2) * (2 + H)) / harmonicNum r :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt (harmonicNum_pos hr_pos))
    _ ≤ (H + (1 / 2 + Real.log 2) * (2 + H)) / Real.log (2 + H) :=
          div_le_div_of_nonneg_left hnum_nonneg hlog_pos hlog_le_harm

/-- **Observation 7.1(3)**: `Ξ_π(Γ) ≤ 3 (1 + H(π)) / ln(2 + H(π))`. -/
theorem ballEntropyProfile_le_entropy {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤
      3 * (1 + shannonEntropy π) / Real.log (2 + shannonEntropy π) := by
  have hH : 0 ≤ shannonEntropy π := shannonEntropy_nonneg π
  have hlog_pos : 0 < Real.log (2 + shannonEntropy π) := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hnum : shannonEntropy π + (1 / 2 + Real.log 2) * (2 + shannonEntropy π) ≤
      3 * (1 + shannonEntropy π) := by
    nlinarith
  exact (ballEntropyProfile_le_entropy_exact π Γ).trans
    (div_le_div_of_nonneg_right hnum (le_of_lt hlog_pos))

/-- **Observation 7.1(4) (polynomial ball growth)**: if `π(B_Γ(v, D)) ≤ C D^D π(v)`
for all `v` with `C ≥ 1` and `D ≥ 1`, then `Ξ_π(Γ) ≤ ln C + 3 D`. -/
theorem ballEntropyProfile_le_polyGrowth {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hgrow : ∀ v : Fin n, π.measure (ball Γ v D) ≤ C * (D : ℝ) ^ D * π v) :
    ballEntropyProfile π Γ ≤ Real.log C + 3 * (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC
  have hbe : ballEntropy π Γ D ≤ Real.log C + (D : ℝ) * Real.log (D : ℝ) := by
    unfold ballEntropy
    calc
      ∑ v : Fin n, π v * Real.log (π.measure (ball Γ v D) / π v)
          ≤ ∑ v : Fin n, π v * (Real.log C + (D : ℝ) * Real.log (D : ℝ)) := by
            apply Finset.sum_le_sum
            intro v _
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (π.pos v))
            have hdiv : π.measure (ball Γ v D) / π v ≤ C * (D : ℝ) ^ D :=
              (div_le_iff₀ (π.pos v)).mpr (hgrow v)
            have hpos : 0 < π.measure (ball Γ v D) / π v :=
              div_pos (ball_measure_pos π Γ v D) (π.pos v)
            calc
              Real.log (π.measure (ball Γ v D) / π v)
                  ≤ Real.log (C * (D : ℝ) ^ D) := Real.log_le_log hpos hdiv
              _ = Real.log C + Real.log ((D : ℝ) ^ D) :=
                    Real.log_mul (ne_of_gt hC_pos) (ne_of_gt (pow_pos hD_pos D))
              _ = Real.log C + (D : ℝ) * Real.log (D : ℝ) := by
                    rw [Real.log_pow]
      _ = (∑ v : Fin n, π v) * (Real.log C + (D : ℝ) * Real.log (D : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
      _ = Real.log C + (D : ℝ) * Real.log (D : ℝ) := by
            rw [π.sum_eq_one, one_mul]
  have hH_ge_one : 1 ≤ harmonicNum D := one_le_harmonicNum hD
  have hH_pos : 0 < harmonicNum D := harmonicNum_pos hD
  have hlogD_le_H : Real.log (D : ℝ) ≤ harmonicNum D :=
    (Real.log_le_log hD_pos (by linarith : (D : ℝ) ≤ (D : ℝ) + 1)).trans
      (log_add_one_le_harmonicNum D)
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hnum : ballEntropy π Γ D + (1 / 2 + Real.log 2) * (D : ℝ) ≤
      (Real.log C + 3 * (D : ℝ)) * harmonicNum D := by
    have h1 : Real.log C ≤ Real.log C * harmonicNum D := by nlinarith
    have h2 : (D : ℝ) * Real.log (D : ℝ) ≤ (D : ℝ) * harmonicNum D :=
      mul_le_mul_of_nonneg_left hlogD_le_H (le_of_lt hD_pos)
    have h3 : (1 / 2 + Real.log 2) * (D : ℝ) ≤ 2 * (D : ℝ) * harmonicNum D := by
      nlinarith
    linarith
  exact (ballEntropyProfile_le_of_pos π Γ hD).trans
    ((div_le_iff₀ hH_pos).mpr hnum)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
