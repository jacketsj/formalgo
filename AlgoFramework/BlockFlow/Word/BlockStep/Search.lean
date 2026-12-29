import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts

/-! The tight search with a supplied probe. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-- `Regrid.tightSolveM_correct` for a supplied probe, with the projection
exact on every frame. -/
theorem search_correct_all {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (basis : OrthonormalBasis (Fin n) ℝ V)
    {u : V} {r R tol : ℝ} {good : V → Prop} (hr : 0 < r) (hR : 0 < R) (hd : 2 ≤ n)
    (hstart : Metric.closedBall u r ⊆ Metric.closedBall 0 R)
    (probe : Dense.DomainCall ℝ n) (probeRef : V → Option V)
    (hp : ∀ x, evalExact (probe (Dense.coordinates basis x)) =
      (probeRef x).map (Dense.coordinates basis))
    (hgood : ∀ x, ProbeSpec u r good x (probeRef x))
    (project : Dense.Frame ℝ n → Method (OpRet ℝ) (Dense.Frame ℝ n))
    (B M : ℕ) (hM : tightRootCap n B (B + B) ≤ M)
    (hl : ((2:ℝ)^B)⁻¹ ≤ r) (hu : R ≤ (2:ℝ)^B) (hb : R / r ≤ (2:ℝ)^(B+B))
    (hj : ∀ s, evalExact (project s) =
      Regrid.decode (grid n B) (frameWords (grid n B) (gamma n) s)) :
    ∃ x, (evalExact (searchM probe project (Dense.coordinates basis 0) R tol M (B+B))).1 =
      some (Dense.coordinates basis x) ∧ good x := by
  have hn : Module.finrank ℝ V = n := by simpa using Module.finrank_eq_card_basis basis.toBasis
  have hbound : TransposeBound (start (0 : V) R) (growth n 0 ((2:ℝ)^B)) := by
    rw [growth_zero]
    intro a
    exact (start_bound (0 : V) hR a).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hc0 : Dense.coordinates basis (0 : V) = Dense.coordinates basis (0 : V) := rfl
  unfold searchM
  rw [evalExact_bind, Dense.initialM_eval]
  let K := Regrid.fuel n (B + B)
  obtain ⟨out, he, hpost⟩ := tightRunM_correct basis hr hd probe probeRef hp hgood
    project B (B + B) M hl hj K 0 (start (0 : V) R)
    (start_valid (0 : V) u hR hstart) hbound (by omega) hM
  change _ = Dense.observe basis out at he
  rw [he]
  rcases ho : out.1 with _ | x
  · have hdet := hpost.2
    rw [ho] at hdet
    change |LinearMap.det out.2.factor| ≤ decay n (2 * roundedFuel n (B + B)) *
      |LinearMap.det (start (0 : V) R).factor| at hdet
    rw [decay_double basis] at hdet
    have hh := rounded_exhaustion hr hR hpost.1 hdet (start_det (0 : V) hR).le
    rw [hn] at hh
    exact ((not_lt_of_ge hh) (roundedFuel_gt n (B + B) hR hr hb)).elim
  · refine ⟨x, ?_, ?_⟩
    · change out.1.map (Dense.coordinates basis) = some (Dense.coordinates basis x)
      rw [ho]
      rfl
    · simpa only [ho] using hpost.2

/-- The analogue of `Regrid.tightSolveM_correct` for a supplied probe. The
projection only has to regrid frames within `frameBound B`. -/
theorem search_correct {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (basis : OrthonormalBasis (Fin n) ℝ V)
    {u : V} {r R tol : ℝ} {good : V → Prop} (hr : 0 < r) (hR : 0 < R) (hd : 2 ≤ n)
    (hstart : Metric.closedBall u r ⊆ Metric.closedBall 0 R)
    (probe : Dense.DomainCall ℝ n) (probeRef : V → Option V)
    (hp : ∀ x, evalExact (probe (Dense.coordinates basis x)) =
      (probeRef x).map (Dense.coordinates basis))
    (hgood : ∀ x, ProbeSpec u r good x (probeRef x))
    (project : Dense.Frame ℝ n → Method (OpRet ℝ) (Dense.Frame ℝ n))
    (B M : ℕ) (hM : tightRootCap n B (B + B) ≤ M)
    (hl : ((2:ℝ)^B)⁻¹ ≤ r) (hu : R ≤ (2:ℝ)^B) (hb : R / r ≤ (2:ℝ)^(B+B))
    (hproject : ∀ s : Dense.Frame ℝ n, (∀ j, |s.1 j| ≤ frameBound B) →
      (∀ j k, |s.2 j k| ≤ frameBound B) →
      evalExact (project s) =
        Regrid.decode (grid n B) (frameWords (grid n B) (gamma n) s)) :
    ∃ x, (evalExact (searchM probe project (Dense.coordinates basis 0) R tol M (B+B))).1 =
      some (Dense.coordinates basis x) ∧ good x := by
  have hn : Module.finrank ℝ V = n := by simpa using Module.finrank_eq_card_basis basis.toBasis
  have hbound : TransposeBound (start (0 : V) R) (growth n 0 ((2:ℝ)^B)) := by
    rw [growth_zero]
    intro a
    exact (start_bound (0 : V) hR a).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hunorm : ‖u‖ ≤ (2:ℝ)^B := by
    have h := hstart (Metric.mem_closedBall_self hr.le)
    rw [mem_closedBall_zero_iff] at h
    exact h.trans hu
  set U := upperBits B (B + B) with hU
  have hBU : (2:ℝ)^B ≤ 2^U := pow_le_pow_right₀ one_le_two (by rw [hU]; unfold upperBits; omega)
  have hK : ((frameBound B : ℕ) : ℝ) = 16^(U + 1) := by
    unfold frameBound
    push_cast
    rw [hU]
  have h1 : (1:ℝ) ≤ 2^U := one_le_pow₀ one_le_two
  have hsq : ((2:ℝ)^U)^2 ≤ 16^U := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) U
  have h16 : (1:ℝ) ≤ 16^U := one_le_pow₀ (by norm_num)
  have h2 : (2:ℝ)^U ≤ 16^U := pow_le_pow_left₀ (by norm_num) (by norm_num) U
  have hcen : ‖u‖ + (2:ℝ)^U ≤ (frameBound B : ℕ) := by
    rw [hK, pow_succ (16:ℝ)]
    have := hunorm.trans hBU
    linarith
  have hsha : ((2:ℝ)^U)^2 ≤ (frameBound B : ℕ) := by
    rw [hK, pow_succ (16:ℝ)]
    linarith
  unfold searchM
  rw [evalExact_bind, Dense.initialM_eval]
  obtain ⟨out, he, hpost⟩ := tightRunM_correct_bounded basis hr hd probe probeRef hp hgood
    project B (B + B) M hl (K := (frameBound B : ℕ)) hcen hsha
    hproject (Regrid.fuel n (B + B)) 0 (start (0 : V) R)
    (start_valid (0 : V) u hR hstart) hbound (by omega) hM
  change _ = Dense.observe basis out at he
  rw [he]
  rcases ho : out.1 with _ | x
  · have hdet := hpost.2
    rw [ho] at hdet
    change |LinearMap.det out.2.factor| ≤ decay n (2 * roundedFuel n (B + B)) *
      |LinearMap.det (start (0 : V) R).factor| at hdet
    rw [decay_double basis] at hdet
    have hh := rounded_exhaustion hr hR hpost.1 hdet (start_det (0 : V) hR).le
    rw [hn] at hh
    exact ((not_lt_of_ge hh) (roundedFuel_gt n (B + B) hR hr hb)).elim
  · refine ⟨x, ?_, ?_⟩
    · change out.1.map (Dense.coordinates basis) = some (Dense.coordinates basis x)
      rw [ho]
      rfl
    · simpa only [ho] using hpost.2

end BlockFlow.Word.BlockStep
