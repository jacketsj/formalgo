import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Search
import BlockFlow.Word.BlockStep.Correct.Residual
import BlockFlow.Word.BlockStep.Correct.SearchLink
import BlockFlow.Word.BlockStep.Sizes.Words

/-! Correctness of the local solve and the callback. -/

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

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- The coordinates used by the word program. -/
noncomputable def basisOf {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l) :
    OrthonormalBasis (Fin (l + 2)) ℝ (BlockSolver.Space c.saddle i) :=
  (EuclideanSpace.basisFun (BlockSolver.Axis c.saddle i) ℝ).reindex (axisOf c order)

theorem coords_apply {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (z : BlockSolver.Space c.saddle i) (a : Fin (l + 2)) :
    Dense.coordinates (basisOf c order) z a = z ((axisOf c order).symm a) := by
  unfold Dense.coordinates basisOf
  rw [OrthonormalBasis.repr_reindex, EuclideanSpace.basisFun_repr]

theorem coords_pt {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (y : Fin (l + 2) → ℚ) : Dense.coordinates (basisOf c order) (pt c order y) = castV y := by
  funext a
  rw [coords_apply]
  change (y (axisOf c order ((axisOf c order).symm a)) : ℝ) = _
  rw [Equiv.apply_symm_apply]

theorem pt_coords {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (z : BlockSolver.Space c.saddle i) (y : Fin (l + 2) → ℚ)
    (h : Dense.coordinates (basisOf c order) z = castV y) : pt c order y = z := by
  apply PiLp.ext
  intro α
  have := congrFun h (axisOf c order α)
  rw [coords_apply, Equiv.symm_apply_apply] at this
  exact this.symm

theorem repr_castV {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (y : Fin (l + 2) → ℚ) :
    (basisOf c order).repr.symm (WithLp.toLp 2 (castV y)) = pt c order y := by
  rw [← coords_pt c order y]
  exact (basisOf c order).repr.symm_apply_apply _

theorem pt_injective {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l) :
    Function.Injective (pt c order) := by
  intro y y' h
  funext a
  have := congrArg (Dense.coordinates (basisOf c order)) h
  rw [coords_pt, coords_pt] at this
  exact Rat.cast_injective (congrFun this a)

theorem pt_norm_sq {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (y : Fin (l + 2) → ℚ) : ‖pt c order y‖ ^ 2 = ((∑ a, y a * y a : ℚ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  rw [← Equiv.sum_comp (axisOf c order)]
  refine sum_congr rfl fun α _ => ?_
  change ‖(y (axisOf c order α) : ℝ)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- On a live state the exact replay returns a response at the stored
tolerance, and the answer words are its truncation in member order. Blocks
without evaluator calls (`loads = false` or no members) need no `Calls`. -/
theorem localSolve_correct {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T Hx : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T Hx) (hk : BlockWidth I k)
    {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} (hr : c.saddle.Dom r)
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c))
    (x : Packet) (hx : Gathered c k i order r v x) (hs : Slack c k i order r v x)
    (hcalls : (src c i order).loads = true → 0 < l →
      ∃ (B : Fin F.K) (hw : F.width B = l),
        Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x) :
    ∃ (z : Dense.Vec ℚ (x.size + 2)) (st : Dense.Frame ℚ (x.size + 2)),
      evalRat (solveQ E s x) = some (some z, st) ∧
      let w := responseOf c order (congrArg (· + 2) hx.size) r z
      c.saddle.IsApproxBlockResponse r v i (storedTolerance c k) w ∧
      (∀ a, |w a| ≤ R c) ∧
      (answer E s x).length = l ∧
      ∀ a : Fiber c.saddle i,
        value x.N (Storage.read (answer E s x) (order a).val) =
          value x.N (truncateReal x.N (w a.val)) := by
  obtain rfl : x.size = l := hx.size
  have hω : 0 < storedTolerance c k := storedTolerance_pos c k hk
  have hR : 0 < Cache.Live.R c := radius_pos c
  obtain ⟨a, b, ha, hb, hsmall, hret, hres⟩ :=
    residual_probe c k hE hk i order hr hlive hx hs hcalls
  set ω := storedTolerance c k with hωd
  set X := BlockSolver.Space c.saddle i with hXd
  have hreg := (live_bounds c k hr hlive i hk).1
  have hsize := (live_bounds c k hr hlive i hk).2.1
  have hrb := (live_bounds c k hr hlive i hk).2.2.1
  have hw := callResponse_spec c r v hr i
  have hω3 : 0 < ω/3 := by positivity
  set g0 := BlockSolver.Inexact.guardCertificate c.saddle i hr hw hreg hR hω3 hsize with hg0
  have hg0D : g0.D = {z | BlockSolver.Inexact.Inside (margin c k) z} := rfl
  have hg0r : g0.r = retained c.saddle i (Cache.Live.R c) (ω/3) (margin c k) (blockLip c k) := rfl
  have hρ : 0 < g0.ρ := g0.hρ
  set lo : ℝ := -1 / (src c i order).h + margin c k with hlo
  set sep : X → Option X := fun z =>
    ((List.finRange x.size).find? fun j => decide (z (.inr (order.symm j)) ≤ lo)).map
      fun j => EuclideanSpace.single (.inr (order.symm j)) (-1) with hsep
  have hloS : ∀ m : Fiber c.saddle i, c.saddle.lo m.val + margin c k = lo := fun _ => rfl
  let p : ProbeData X :=
    { BlockSolver.probe c.saddle i r v (Cache.Live.R c) (ω/3) with domain := sep }
  have hcut : ∀ z ∈ Metric.closedBall (0 : X) (Cache.Live.R c),
      match sep z with
      | none => z ∈ g0.D
      | some n => n ≠ 0 ∧ Metric.closedBall g0.u
          (monotoneRadius g0.ρ g0.K (ω/3) g0.μ) ⊆ {w | inner ℝ n (w - z) ≤ 0} := by
    intro z _
    simp only [hsep]
    cases hf : (List.finRange x.size).find? fun j => decide (z (.inr (order.symm j)) ≤ lo) with
    | none =>
      rw [Option.map_none, hg0D]
      intro m
      have h := List.find?_eq_none.1 hf (order m) (List.mem_finRange _)
      rw [order.symm_apply_apply] at h
      rw [hloS]
      simpa using h
    | some j =>
      rw [Option.map_some]
      have hzj : z (.inr (order.symm j)) ≤ lo := by simpa using List.find?_some hf
      refine ⟨?_, fun w hwb => ?_⟩
      · intro h0
        have := congrArg (fun t : X => t (.inr (order.symm j))) h0
        simp at this
      have hle : monotoneRadius g0.ρ g0.K (ω/3) g0.μ ≤ g0.ρ := by
        unfold monotoneRadius Ellipsoid.separationDistance
        refine (min_le_left _ _).trans ?_
        exact (div_le_div_of_nonneg_right (min_le_left g0.ρ (ω/3/g0.K))
          (by norm_num : (0:ℝ) ≤ 2)).trans (div_le_self hρ.le (by norm_num : (1:ℝ) ≤ 2))
      have hwD : w ∈ g0.D := g0.local_ball (Metric.closedBall_subset_closedBall hle hwb)
      have hwj : lo < w (.inr (order.symm j)) := by
        rw [← hloS (order.symm j)]
        exact hwD (order.symm j)
      change inner ℝ (EuclideanSpace.single (.inr (order.symm j)) (-1 : ℝ)) (w - z) ≤ 0
      rw [EuclideanSpace.inner_single_left]
      change (-1 : ℝ) * (w (.inr (order.symm j)) - z (.inr (order.symm j))) ≤ 0
      linarith
  let cert : MonotoneData p :=
    ⟨g0.D, g0.u, g0.ρ, g0.K, g0.μ, g0.hR, g0.htol, g0.hρ, g0.hK, g0.hμ, g0.stationary,
      g0.local_ball, g0.lipschitz, g0.mono, g0.start_ball, hcut⟩
  have hcr : cert.r = retained c.saddle i (Cache.Live.R c) (ω/3) (margin c k) (blockLip c k) :=
    hg0r
  -- the word residual at grid centers
  let Good (y : Fin (x.size + 2) → ℚ) : Prop :=
    OnGrid x.G y ∧ ‖pt c order y‖ ≤ Cache.Live.R c ∧
      BlockSolver.Inexact.Inside (margin c k) (pt c order y)
  have hres' : ∀ y, Good y → ∃ (A : X) (g : Fin (x.size + 2) → ℚ) (n : ℕ),
      ‖A - BlockSolver.residual c.saddle i r v (pt c order y)‖ ≤
          a + b * ‖BlockSolver.residual c.saddle i r v (pt c order y)‖ ∧
        evalRat (residualProbe E s x y) = some (if ‖A‖ ≤ ω/2 then none else some g) ∧
        pt c order g = ((2:ℝ) ^ n)⁻¹ • A := fun y h => hres y h.1 h.2.1 h.2.2
  choose Af gf nf hAerr hArun hAg using hres'
  classical
  let approx : X → X := fun z =>
    if h : ∃ y, Good y ∧ pt c order y = z then Af h.choose h.choose_spec.1
    else BlockSolver.residual c.saddle i r v z
  have happrox : ∀ y (h : Good y), approx (pt c order y) = Af y h := by
    intro y h
    have hex : ∃ y', Good y' ∧ pt c order y' = pt c order y := ⟨y, h, rfl⟩
    have he : hex.choose = y := pt_injective c order hex.choose_spec.2
    simp only [approx, dif_pos hex]
    congr 1
  have herr : ∀ z ∈ Metric.closedBall p.center p.radius, z ∈ cert.D →
      ‖approx z - p.gradient z‖ ≤ a + b * ‖p.gradient z‖ := by
    intro z _ _
    change ‖approx z - BlockSolver.residual c.saddle i r v z‖ ≤
      a + b * ‖BlockSolver.residual c.saddle i r v z‖
    by_cases h : ∃ y, Good y ∧ pt c order y = z
    · obtain ⟨y, hy, rfl⟩ := h
      rw [happrox y hy]
      exact hAerr y hy
    · simp only [approx, dif_neg h, sub_self, norm_zero]
      exact add_nonneg ha (mul_nonneg hb (norm_nonneg _))
  set base : X → Option X :=
    fun z => ({ p with gradient := approx, tolerance := (3/2 : ℝ) * p.tolerance }).probe z
    with hbase
  have hvalid := cert.probe_valid_inexact approx (ω := ω) (a := a) (b := b) rfl ha hb hsmall
    (by rw [hcr]; exact hret) herr
  -- the rational probe
  have hgridval : ∀ y : Fin (x.size + 2) → ℚ, OnGrid x.G y →
      ∃ o, evalRat (probeQ E s x y) = some o ∧
        ProbeSpec cert.u (cert.r/2)
          (fun z => z ∈ Metric.closedBall p.center p.radius ∧ z ∈ cert.D ∧
            ‖p.gradient z‖ ≤ ω) (pt c order y) (o.map (pt c order)) := by
    intro y hy
    have hv := hvalid (pt c order y)
    rw [evalRat_probe]
    have hball : (∑ a, y a * y a ≤ x.R ^ 2) ↔ ‖pt c order y‖ ≤ Cache.Live.R c := by
      rw [← Rat.cast_le (K := ℝ), ← sq_le_sq₀ (norm_nonneg _) hR.le, pt_norm_sq,
        Rat.cast_pow, hx.radius]
    have hbaseeq : base (pt c order y) =
        if Cache.Live.R c < ‖pt c order y - 0‖ then some (pt c order y - 0) else
          match sep (pt c order y) with
          | some n => some n
          | none => if ‖approx (pt c order y)‖ ≤ (3/2 : ℝ) * (ω/3) then none
              else some (approx (pt c order y)) := rfl
    rw [sub_zero] at hbaseeq
    change ProbeSpec _ _ _ (pt c order y) (base (pt c order y)) at hv
    rw [hbaseeq] at hv
    by_cases hin : ∑ a, y a * y a ≤ x.R ^ 2
    swap
    · rw [if_neg hin]
      rw [if_pos (not_le.1 (mt hball.2 hin))] at hv
      exact ⟨_, rfl, hv⟩
    rw [if_pos hin]
    have hyR := hball.1 hin
    rw [if_neg (not_lt.2 hyR)] at hv
    have hpred : (fun j : Fin x.size => decide (y ⟨j.val + 2, by omega⟩ ≤ -1 / x.h + x.rho)) =
        fun j => decide (pt c order y (.inr (order.symm j)) ≤ lo) := by
      funext j
      refine decide_eq_decide.2 ?_
      rw [pt_member, hlo, ← hx.h, ← hx.guard, ← Rat.cast_le (K := ℝ)]
      push_cast
      rfl
    have hsepy : sep (pt c order y) =
        ((List.finRange x.size).find? fun j =>
          decide (y ⟨j.val + 2, by omega⟩ ≤ -1 / x.h + x.rho)).map
            fun j => EuclideanSpace.single (.inr (order.symm j)) (-1) := by
      rw [hpred]
    rw [hsepy] at hv
    cases hf : (List.finRange x.size).find? fun j =>
        decide (y ⟨j.val + 2, by omega⟩ ≤ -1 / x.h + x.rho) with
    | some j =>
      rw [hf, Option.map_some] at hv
      refine ⟨_, rfl, ?_⟩
      have hcutpt : pt c order (cutQ x.size j) =
          EuclideanSpace.single (.inr (order.symm j)) (-1) := by
        refine pt_coords c order _ _ ?_
        funext a'
        rw [coords_apply, PiLp.single_apply]
        have hiff : (axisOf c order).symm a' = .inr (order.symm j) ↔ a'.val = j.val + 2 := by
          rw [Equiv.symm_apply_eq, axisOf_member, Fin.ext_iff]
          simp only [Equiv.apply_symm_apply]
        unfold castV cutQ
        by_cases h : a'.val = j.val + 2
        · rw [if_pos (hiff.2 h), if_pos h]
          norm_num
        · rw [if_neg (mt hiff.1 h), if_neg h]
          norm_num
      rw [Option.map_some, hcutpt]
      exact hv
    | none =>
      rw [hf, Option.map_none] at hv
      have hInside : BlockSolver.Inexact.Inside (margin c k) (pt c order y) := by
        intro m
        have h := List.find?_eq_none.1 hf (order m) (List.mem_finRange _)
        have h' := congrFun hpred (order m)
        rw [hloS]
        rw [h', order.symm_apply_apply] at h
        simpa using h
      have hG : Good y := ⟨hy, hyR, hInside⟩
      refine ⟨_, hArun y hG, ?_⟩
      dsimp only at hv
      rw [happrox y hG, show (3/2 : ℝ) * (ω/3) = ω/2 by ring] at hv
      by_cases hsm : ‖Af y hG‖ ≤ ω/2
      · rw [if_pos hsm] at hv ⊢
        exact hv
      · rw [if_neg hsm] at hv ⊢
        rw [Option.map_some, hAg y hG]
        exact probeSpec_smul (inv_pos.2 (by positivity)) hv
  choose ov hov hovspec using hgridval
  let probeRef : X → Option X := fun z =>
    if h : ∃ y, OnGrid x.G y ∧ pt c order y = z then
      (ov h.choose h.choose_spec.1).map (pt c order)
    else base z
  have href : ∀ y (h : OnGrid x.G y), probeRef (pt c order y) = (ov y h).map (pt c order) := by
    intro y h
    have hex : ∃ y', OnGrid x.G y' ∧ pt c order y' = pt c order y := ⟨y, h, rfl⟩
    have he : hex.choose = y := pt_injective c order hex.choose_spec.2
    simp only [probeRef, dif_pos hex]
    congr 2
  have hgood : ∀ z, ProbeSpec cert.u (cert.r/2)
      (fun z => z ∈ Metric.closedBall p.center p.radius ∧ z ∈ cert.D ∧ ‖p.gradient z‖ ≤ ω)
      z (probeRef z) := by
    intro z
    by_cases h : ∃ y, OnGrid x.G y ∧ pt c order y = z
    · obtain ⟨y, hy, rfl⟩ := h
      rw [href y hy]
      exact hovspec y hy
    · simp only [probeRef, dif_neg h]
      exact hvalid z
  let probeR : Dense.DomainCall ℝ (x.size + 2) := fun w =>
    pure ((probeRef ((basisOf c order).repr.symm (WithLp.toLp 2 w))).map
      (Dense.coordinates (basisOf c order)))
  have hp : ∀ z, evalExact (probeR (Dense.coordinates (basisOf c order) z)) =
      (probeRef z).map (Dense.coordinates (basisOf c order)) := by
    intro z
    have : (basisOf c order).repr.symm
        (WithLp.toLp 2 (Dense.coordinates (basisOf c order) z)) = z :=
      (basisOf c order).repr.symm_apply_apply z
    simp only [probeR, evalExact_pure, this]
  have hlink : ∀ y, OnGrid x.G y →
      Lifts (Option.map castV) (probeQ E s x y) (probeR (castV y)) := by
    intro y hy
    refine ⟨ov y hy, hov y hy, ?_⟩
    simp only [probeR, evalExact_pure, repr_castV, href y hy, Option.map_map]
    congr 1
    funext w
    exact coords_pt c order w
  -- the search
  have hret0 : 0 < retained c.saddle i (Cache.Live.R c) (ω/3) (margin c k) (blockLip c k) :=
    hcr ▸ cert.r_pos
  obtain ⟨hl₀, hu₀, hb₀⟩ := BlockSolver.bounds c.saddle i hR (ω := ω/3) (ρ := margin c k)
    (L := blockLip c k) hret0
  have hB := hx.radiusBits
  rw [← hωd] at hB
  unfold bitsAt at hB
  set B₀ := BlockSolver.bits c.saddle i (Cache.Live.R c) (ω/3) (margin c k) (blockLip c k)
    with hB₀
  have hpow : (2:ℝ) ^ (B₀ + 1) ≤ 2 ^ x.B := pow_le_pow_right₀ one_le_two hB
  have h2 : (0:ℝ) < 2 ^ B₀ := by positivity
  have hl : ((2:ℝ) ^ x.B)⁻¹ ≤ cert.r/2 := by
    refine (inv_anti₀ (by positivity) hpow).trans ?_
    rw [pow_succ, mul_inv, hcr, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hl₀ (by norm_num)
  have hu : Cache.Live.R c ≤ (2:ℝ) ^ x.B :=
    hu₀.trans (pow_le_pow_right₀ one_le_two (by omega))
  have hratio : Cache.Live.R c / (cert.r/2) ≤ (2:ℝ) ^ (x.B + x.B) := by
    calc
      _ = 2 * (Cache.Live.R c /
          retained c.saddle i (Cache.Live.R c) (ω/3) (margin c k) (blockLip c k)) := by
        rw [hcr]; ring
      _ ≤ 2 * (2:ℝ) ^ (B₀ + B₀) := mul_le_mul_of_nonneg_left hb₀ (by norm_num)
      _ = (2:ℝ) ^ (B₀ + B₀ + 1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
  have hstart : Metric.closedBall cert.u (cert.r/2) ⊆ Metric.closedBall 0 (Cache.Live.R c) :=
    (Metric.closedBall_subset_closedBall (half_le_self cert.r_pos.le)).trans cert.start_ball
  obtain ⟨z, hz, hzball, hzD, hzres⟩ := search_correct (basisOf c order) (u := cert.u)
    (r := cert.r/2) (R := Cache.Live.R c) (tol := ω/2) (half_pos cert.r_pos) hR (by omega)
    hstart probeR probeRef hp hgood (projectR x.G x.K) x.B
    (tightRootCap (x.size + 2) x.B (x.B + x.B)) le_rfl hl hu hratio
    (fun st h1 h2 => by
      rw [← hx.solverGrid]
      have hK : (frameBound x.B : ℝ) ≤ x.K := by exact_mod_cast hx.frameClamp
      exact projectR_bounded _ _ _ (fun j => (h1 j).trans hK) (fun j k => (h2 j k).trans hK))
  obtain ⟨o, ho, hoR⟩ := lifts_search x.G x.K (tightRootCap (x.size + 2) x.B (x.B + x.B))
    (probeQ E s x) probeR hlink x.R (x.omega/2) (x.B + x.B)
  have hc0 : Dense.coordinates (basisOf c order) (0 : X) =
      castV (fun _ : Fin (x.size + 2) => (0:ℚ)) := by
    funext a'
    rw [coords_apply]
    change (0:ℝ) = ((0:ℚ):ℝ)
    rw [Rat.cast_zero]
  have homega : ((x.omega / 2 : ℚ) : ℝ) = ω/2 := by
    push_cast
    rw [hx.omega]
  rw [hc0, ← hx.radius, ← homega] at hz
  rw [hoR] at hz
  rw [← solveQ_gathered c k E s hx] at ho
  obtain ⟨o1, st⟩ := o
  change o1.map castV = _ at hz
  obtain ⟨zq, hzq, hzc⟩ := Option.map_eq_some_iff.1 hz
  subst hzq
  have hpt : pt c order zq = z := pt_coords c order _ _ hzc.symm
  have hzR : ‖z‖ ≤ Cache.Live.R c := mem_closedBall_zero_iff.1 hzball
  have hInt : BlockSolver.Interior c.saddle i z := by
    intro m
    have h : c.saddle.lo m.val + margin c k < z (.inr m) := hzD m
    have hm : 0 < margin c k := by
      unfold margin blockRadius Local.radius
      positivity [blockProgress_nonneg c k, c.hyp.h_pos, d.curvature.1]
    linarith
  have hresp : responseOf c order (congrArg (· + 2) hx.size) r zq =
      BlockSolver.put c.saddle i r z := by
    funext a'
    unfold responseOf BlockSolver.put
    split
    · rename_i h
      rw [← hpt]
      change _ = (zq (axisOf c order (.inr ⟨a', h⟩)) : ℝ)
      rw [axisOf_member]
    · rfl
  refine ⟨zq, st, ho, ?_⟩
  dsimp only
  rw [hresp]
  have hlist : answer E s x =
      List.ofFn fun j : Fin x.size =>
        SignedRatio.convert x.N (encode (zq ⟨j.val + 2, by omega⟩)) := by
    unfold answer
    rw [ho]
  refine ⟨BlockSolver.accepted c.saddle i r v hr z hInt hzres, ?_, ?_, ?_⟩
  · intro a'
    unfold BlockSolver.put
    split
    · exact (abs_coord _ _).trans hzR
    · exact hrb a'
  · rw [hlist, List.length_ofFn]
  · intro m
    have hm : (order m).val < (answer E s x).length := by
      rw [hlist, List.length_ofFn]
      exact (order m).isLt
    have hread : Storage.read (answer E s x) (order m).val =
        SignedRatio.convert x.N (encode (zq ⟨(order m).val + 2, by omega⟩)) := by
      change ((answer E s x)[(order m).val]?).getD default = _
      rw [hlist, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (order m).isLt),
        List.getElem_ofFn]
      rfl
    have hw' : BlockSolver.put c.saddle i r z m.val =
        ((zq ⟨(order m).val + 2, by omega⟩ : ℚ) : ℝ) := by
      rw [BlockSolver.put_mem, ← hpt]
      change (zq (axisOf c order (.inr m)) : ℝ) = _
      rw [axisOf_member]
    rw [hread, SignedRatio.convert_eq, RationalWords.model_encode, hw']

/-- An empty block is answered by the current state. -/
theorem response_of_empty (i : Fin c.saddle.q) (h : IsEmpty (Fiber c.saddle i))
    {r : Fin c.saddle.N → ℝ} (v : Fin c.saddle.p → ℝ) (hr : c.saddle.Dom r)
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c)) (ω : ℝ) :
    c.saddle.IsApproxBlockResponse r v i ω r ∧ ∀ a, |r a| ≤ R c := by
  refine ⟨⟨hr, fun _ _ => rfl, fun a ha => (h.false ⟨a, ha⟩).elim⟩, fun a => ?_⟩
  have h1 : |r a| ≤ ∑ b, |r b| :=
    Finset.single_le_sum (f := fun b => |r b|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have h2 : 0 ≤ ∑ j, |v j| := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ cutoff (initialBound c) :=
    (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) h2).trans hlive.le
  have h4 : 0 ≤ initialBound c := by
    unfold cutoff at h3
    linarith
  change |r a| ≤ 7 * (initialBound c + cutoff (initialBound c))
  linarith

/-- A family of gathered packets, one per state and occupied block, gives the
`CallApprox` that the trial's law consumes, with the answers on the common
grid `n`. No packet contract is asked at empty blocks, which
`response_of_empty` answers. -/
theorem answer_callApprox {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T Hx : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T Hx) (hk : BlockWidth I k) (n : ℕ)
    (hn : 2 ^ storedBits c k ≤ n)
    (size : Fin c.saddle.q → ℕ)
    (order : ∀ i, Fiber c.saddle i ≃ Fin (size i))
    (packet : (Fin c.saddle.N → ℝ) → (Fin c.saddle.p → ℝ) → Fin c.saddle.q → Packet)
    (hpacket : ∀ r v, c.saddle.Dom r →
      (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) → ∀ i, 0 < size i →
      Gathered c k i (order i) r v (packet r v i) ∧
      Slack c k i (order i) r v (packet r v i) ∧ (packet r v i).N = n ∧
      ((src c i (order i)).loads = true → 0 < size i →
        ∃ (B : Fin F.K) (hw : F.width B = size i),
          Calls (S := S) (F := F) c k κ W₀ i B ((order i).trans (finCongr hw.symm)) r v
            (packet r v i))) :
    ∃ approx : Response c.saddle,
      CallApprox c k (storedResponse c n approx) ∧
      ∀ r v, c.saddle.Dom r → (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
        ∀ i (a : Fiber c.saddle i),
          value n (Storage.read (answer E s (packet r v i)) (order i a).val) =
            storedResponse c n approx r v i a.val := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hbound : 7 * (c.saddle.N + c.saddle.p + cutoff (initialBound c)) ≤ Cache.Live.R c := by
    obtain ⟨_, _, _, hu⟩ := call_initial c
    unfold Cache.Live.R responseBound
    linarith [hu.dim]
  have key : ∀ r v i, ∃ w : Fin c.saddle.N → ℝ, c.saddle.Dom r →
      (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
      (c.saddle.IsApproxBlockResponse r v i (storedTolerance c k) w ∧
        ∀ a, |w a| ≤ Cache.Live.R c) ∧
      ∀ a : Fiber c.saddle i,
        value n (Storage.read (answer E s (packet r v i)) (order i a).val) =
          value n (truncateReal n (w a.val)) := by
    intro r v i
    by_cases h : c.saddle.Dom r ∧ (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c)
    swap
    · exact ⟨r, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
    obtain ⟨hr, hlive⟩ := h
    by_cases hsize : 0 < size i
    swap
    · refine ⟨callResponse c r v i, fun _ _ => ⟨⟨?_, ?_⟩, fun a => ?_⟩⟩
      · have hex := callResponse_spec c r v hr i
        exact ⟨hex.1, hex.2.1, fun a ha => by
          rw [hex.2.2 a ha, sub_self, abs_zero]
          exact (storedTolerance_pos c k hk).le⟩
      · exact (exact_response_bound (callResponse_spec c) hr hlive hbound i).1
      · exact (hsize (by have := (order i a).isLt; omega)).elim
    obtain ⟨hx, hs, hN, hcalls⟩ := hpacket r v hr hlive i hsize
    obtain ⟨z, st, _, happ, hb, _, hread⟩ := localSolve_correct c k hE hk i (order i) hr hlive
      (packet r v i) hx hs (fun hl h0 => hcalls hl h0)
    refine ⟨_, fun _ _ => ⟨⟨happ, hb⟩, fun a => ?_⟩⟩
    rw [hN] at hread
    exact hread a
  choose approx happrox using key
  refine ⟨approx, stored_callApprox c k hk n hn approx
    (fun r v hr hlive i => (happrox r v i hr hlive).1), fun r v hr hlive i a => ?_⟩
  rw [(happrox r v i hr hlive).2 a]
  unfold storedResponse BlockSolver.GridResponse.rounded
  rw [if_pos a.property]

theorem gridVal_cast (n : ℕ) (p : Parts) : (gridVal n p : ℝ) = Engine.FixedGrid.value n p := by
  unfold gridVal Engine.FixedGrid.value raw
  push_cast
  rfl

/-- The packet depends on the state only through the decoded values. -/
theorem gather_congr (d : BlockData) (st st' : TickWords.Static) (z z' : Mutable) (i : ℕ)
    (hcols : columnsAt st i = columnsAt st' i) (hpt : st.2.1 = st'.2.1) (hn : st.2.2 = st'.2.2)
    (hprim : ∀ a, gridVal st'.2.2 (Storage.read z.1.1 a) = gridVal st'.2.2 (Storage.read z'.1.1 a))
    (hcol : ∀ j, gridVal st'.2.2 (Storage.read z.1.2.1 j).1 =
      gridVal st'.2.2 (Storage.read z'.1.2.1 j).1)
    (hdot : ∀ j, (((Storage.read z.1.2.1 j).2.1.1 : ℚ) - (Storage.read z.1.2.1 j).2.1.2) =
      ((Storage.read z'.1.2.1 j).2.1.1 : ℚ) - (Storage.read z'.1.2.1 j).2.1.2)
    (hweight : ∀ j, (Storage.read z.1.2.1 j).2.2 = (Storage.read z'.1.2.1 j).2.2) :
    gather d st z i = gather d st' z' i := by
  have hp : ∀ f n pt j, pt = st'.2.1 → n = st'.2.2 →
      predictQ f n pt z j = predictQ f n pt z' j := by
    intro f n pt j _ hn'
    subst hn'
    unfold predictQ
    simp only [hcol, hdot, hweight]
  have hnum : ∀ f cols j a, numerQ f st'.2.2 st'.2.1 cols z j a =
      numerQ f st'.2.2 st'.2.1 cols z' j a := by
    intro f cols j a
    unfold numerQ
    simp only [hp _ _ _ _ rfl rfl, hprim]
  have hrate : ∀ f0 ms cols, rateQ st'.2.2 f0 ms cols z = rateQ st'.2.2 f0 ms cols z' := by
    intro f0 ms cols
    unfold rateQ
    simp only [hcol, hprim]
  unfold gather
  simp only [hcols, hpt, hn, hrate, hnum, hprim]

theorem gather_live (n : ℕ) (hn : 0 < n) (slot : LocalBlock.Slots c.saddle)
    (offset offset' : Fin c.saddle.N → Parts) (d : BlockData) (z z' : Mutable)
    (hz : LiveState c n z) (hz' : LiveState c n z')
    (h : observe c.saddle n z = observe c.saddle n z') (i : Fin c.saddle.q) :
    gather d (staticOf c n slot offset) z i.val =
      gather d (staticOf c n slot offset') z' i.val := by
  have cast : ∀ a b : ℚ, (a : ℝ) = (b : ℝ) → a = b := fun a b h => Rat.cast_injective h
  have out : ∀ {A : Type} [Inhabited A] (xs ys : List A) (m a : ℕ), xs.length = m →
      ys.length = m → ¬ a < m → Storage.read xs a = Storage.read ys a := by
    intro A _ xs ys m a h1 h2 ha
    change (xs[a]?).getD default = (ys[a]?).getD default
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hprim : ∀ a, gridVal n (Storage.read z.1.1 a) = gridVal n (Storage.read z'.1.1 a) := by
    intro a
    by_cases ha : a < c.saddle.N
    · apply cast
      rw [gridVal_cast, gridVal_cast]
      exact congrFun (congrArg Prod.fst h) ⟨a, ha⟩
    · rw [out _ _ _ a hz.buffers.primals hz'.buffers.primals ha]
  have hcol : ∀ j, gridVal n (Storage.read z.1.2.1 j).1 =
        gridVal n (Storage.read z'.1.2.1 j).1 ∧
      (((Storage.read z.1.2.1 j).2.1.1 : ℚ) - (Storage.read z.1.2.1 j).2.1.2) =
        ((Storage.read z'.1.2.1 j).2.1.1 : ℚ) - (Storage.read z'.1.2.1 j).2.1.2 ∧
      (Storage.read z.1.2.1 j).2.2 = (Storage.read z'.1.2.1 j).2.2 := by
    intro j
    by_cases hj : j < c.saddle.p
    swap
    · rw [out _ _ _ j hz.buffers.columns hz'.buffers.columns hj]
      exact ⟨rfl, rfl, rfl⟩
    have hnr : (n:ℝ) ^ 2 ≠ 0 := by
      have : (0:ℝ) < n := by exact_mod_cast hn
      positivity
    refine ⟨?_, ?_, ?_⟩
    · apply cast
      rw [gridVal_cast, gridVal_cast]
      exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩
    · have h1 := hz.cache.dot ⟨j, hj⟩
      have h2 := hz'.cache.dot ⟨j, hj⟩
      rw [h] at h1
      have h3 := h1.trans h2.symm
      unfold Dot.dotValue raw at h3
      rw [div_left_inj' hnr] at h3
      exact_mod_cast h3
    · have h1 := hz.cache.weight ⟨j, hj⟩
      have h2 := hz'.cache.weight ⟨j, hj⟩
      rw [h] at h1
      have h3 := h1.trans h2.symm
      unfold Dot.weightValue at h3
      rw [div_left_inj' hnr] at h3
      exact_mod_cast h3
  refine gather_congr d _ _ z z' i.val ?_ rfl rfl hprim (fun j => (hcol j).1)
    (fun j => (hcol j).2.1) (fun j => (hcol j).2.2)
  rw [Sizes.columnsAt_static, Sizes.columnsAt_static]

/-- `LocalBlock.Accurate`, the premise of `mountApprox_ready`: one response,
fixed before the sampling words, whose stored form is the oracle's answer. -/
theorem provider_accurate {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T Hx : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T Hx) (hk : BlockWidth I k)
    (size : Fin c.saddle.q → ℕ) (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)) (n : ℕ)
    (enough : 2 ^ CallSetup.bits c hk ≤ n) (ctx : Ctx S) (hs : ctx.1 = s)
    (hg : CtxGood c k F κ W₀ size order n ctx) :
    ∃ (response : Response c.saddle)
      (approximate : CallApprox c k (storedResponse c n response)),
      ∀ (words : Cap.Stored.SampleWords
          (Cap.Stored.ofCall c k hk (storedResponse c n response) approximate) n)
        (g : FinalCheck.Provider),
        let slot := slotsBy c.saddle size order
        let f := oracle E ctx (staticOf c n slot (offsetWords words.primal))
        let l := CallSetup.mountApprox c hk n enough response approximate words slot f g
        LocalBlock.Accurate l.precision n l.layout slot f := by
  have hn : 2 ^ storedBits c k ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)).trans enough
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  set slot := slotsBy c.saddle size order with hslot
  have hbound : 7 * (c.saddle.N + c.saddle.p + cutoff (initialBound c)) ≤ Cache.Live.R c := by
    obtain ⟨_, _, _, hu⟩ := call_initial c
    unfold Cache.Live.R responseBound
    linarith [hu.dim]
  have key : ∀ r v i, ∃ w : Fin c.saddle.N → ℝ,
      (c.saddle.Dom r → (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
        c.saddle.IsApproxBlockResponse r v i (storedTolerance c k) w ∧
          ∀ a, |w a| ≤ Cache.Live.R c) ∧
      ∀ (z : Mutable) (offset : Fin c.saddle.N → Parts), LiveState c n z →
        observe c.saddle n z = (r, v) → ∀ a : Fiber c.saddle i,
        value n (Storage.read
            (answer E ctx.1 (gather ctx.2 (staticOf c n slot offset) z i.val))
            (order i a).val) =
          value n (truncateReal n (w a.val)) := by
    intro r v i
    by_cases h : 0 < size i ∧ ∃ z, LiveState c n z ∧ observe c.saddle n z = (r, v)
    · obtain ⟨hsize, z0, hz0, hob⟩ := h
      have hr : c.saddle.Dom r := by
        have := hz0.dom
        rwa [hob] at this
      have hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) := by
        have := hz0.norm
        rwa [hob] at this
      have hpk := hg.packet (fun _ => (0, 0)) z0 hz0 i hsize
      dsimp only at hpk
      rw [hob] at hpk
      dsimp only at hpk
      obtain ⟨hx, hsl, hcalls⟩ := hpk
      obtain ⟨y, st, _, happ, hb, _, hread⟩ := localSolve_correct c k hE hk i (order i) hr hlive
        _ hx hsl (fun hl h0 => hcalls hl h0)
      refine ⟨_, fun _ _ => ⟨happ, hb⟩, fun z offset hz hzo a => ?_⟩
      rw [hs, gather_live c n hn0 slot offset (fun _ => (0, 0)) ctx.2 z z0 hz hz0
        (hzo.trans hob.symm) i]
      have hN : (gather ctx.2 (staticOf c n slot (fun _ => (0, 0))) z0 i.val).N = n := rfl
      rw [hN] at hread
      exact hread a
    · by_cases hd : c.saddle.Dom r ∧ (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c)
      swap
      · refine ⟨r, fun h1 h2 => (hd ⟨h1, h2⟩).elim, fun z _ hz hzo a => ?_⟩
        exact (h ⟨by have := (order i a).isLt; omega, z, hz, hzo⟩).elim
      obtain ⟨hr, hlive⟩ := hd
      refine ⟨callResponse c r v i, fun _ _ => ?_, fun z _ hz hzo a => ?_⟩
      · have hex := callResponse_spec c r v hr i
        exact ⟨⟨hex.1, hex.2.1, fun a ha => by
          rw [hex.2.2 a ha, sub_self, abs_zero]
          exact (storedTolerance_pos c k hk).le⟩,
          (exact_response_bound (callResponse_spec c) hr hlive hbound i).1⟩
      · exact (h ⟨by have := (order i a).isLt; omega, z, hz, hzo⟩).elim
  choose response hresp hread using key
  have approximate : CallApprox c k (storedResponse c n response) :=
    stored_callApprox c k hk n hn response (fun r v hr hlive i => hresp r v i hr hlive)
  refine ⟨response, approximate, fun words g => ?_⟩
  intro slot' f l z hz hl i a ha
  have hcfg : Config l.precision n l.layout := Setup.config_with l.sample words
  have hlive : (∑ a, |(observe c.saddle n z).1 a|) + ∑ j, |(observe c.saddle n z).2 j| <
      cutoff (initialBound c) :=
    lt_of_not_ge (fun h => (not_le.mpr hl.2) ((hcfg.stopped hz.1).mpr h))
  have hzl : LiveState c n z := by
    refine ⟨hz.1.toBuffers, ⟨hz.2.dot, fun j => ?_⟩, hl.1, hlive⟩
    refine (hz.2.weight j).trans (sum_congr rfl fun b _ => ?_)
    rw [Words.Sampler.blockGridMass_scaled c.saddle hn0]
    rfl
  have hsl : slot' i a = (order i ⟨a, ha⟩).val := by
    change (if h : c.saddle.blk a = i then (order i ⟨a, h⟩).val else 0) = _
    rw [dif_pos ha]
  have h := hread (observe c.saddle n z).1 (observe c.saddle n z).2 i z
    (offsetWords words.primal) hzl rfl ⟨a, ha⟩
  rw [hsl]
  refine h.trans ?_
  change _ = storedResponse c n response _ _ i a
  unfold storedResponse BlockSolver.GridResponse.rounded
  rw [if_pos ha]

end BlockFlow.Word.BlockStep
