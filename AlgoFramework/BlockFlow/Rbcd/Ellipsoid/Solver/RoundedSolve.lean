import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedRun
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseInitial

/-! # Finite-root local ellipsoid solver

The actual method uses only opaque scalar requests and the
explicit domain/gradient callbacks. It does not need any exact
sqrt service. It starts from the same ball and uses a public
polynomial cut budget, with one fixed dyadic bisection schedule.
The retained-ball and good-point conditions can be supplied by
any valid separator proof, including strong convexity and strong
monotonicity hypotheses. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

variable {V : Type} {n : Nat}

/-- The parameter B bounds the absolute radii, and b their ratio. -/
def roundedSolveM [Inhabited V] (domain : DomainCall V n) (grad : GradCall V n)
    (c : Vec V n) (R tol : V) (B b : Nat) : Method (OpRet V) (DenseResult V n) := do
  let init ← initialM c R tol
  roundedRunM (probeM domain grad init.zero init.radiusSq init.tolSq c)
    (rootExponent n B (roundedFuel n b)) (roundedFuel n b) init.state

-- Sketch: Three scalar operations initialize the shape; every
-- iteration has the proved probe, normalization, dense cut and
-- root bisection fees. All bounds quantify over arbitrary replies.
theorem roundedSolveM_within [Inhabited V] (domain : DomainCall V n) (grad : GradCall V n)
    (c : Vec V n) (R tol : V) (B b hCost D G : Nat)
    (hD : ∀ x,(domain x).Within (opFee hCost) D)
    (hG : ∀ x,(grad x).Within (opFee hCost) G) :
    (roundedSolveM domain grad c R tol B b).Within (opFee hCost)
      (3+roundedFuel n b*((5*n+2+D+G)+(7*n^2+7*n+9+(3+4*Root.rounds n (rootExponent n B (roundedFuel n b)))))) := by
  unfold roundedSolveM
  refine (initialM_within c R tol hCost).bind ?_
  intro init
  exact roundedRunM_within _ _ _ hCost
    (fun x=>probeM_within domain grad init.zero init.radiusSq init.tolSq c x hCost D G hD hG) _ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Sketch: Start with the diagonal shape, then apply the reached
-- state and exhaustion theorem. The root schedule covers every
-- actual visit. The chosen cut budget strictly exceeds the log
-- determinant bound, forcing a successful output.
theorem roundedSolveM_correct (basis : OrthonormalBasis (Fin n) ℝ E) (p : ProbeData E)
    {u : E} {r : ℝ} {good : E→Prop} (hr : 0<r) (hR : 0<p.radius) (ht : 0≤p.tolerance)
    (hd : 2≤n) (hstart : Metric.closedBall u r ⊆ Metric.closedBall p.center p.radius)
    (hp : ∀ x,ProbeSpec u r good x (p.probe x))
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n)
    (hD : ∀ x,evalExact (domain (coordinates basis x))=(p.domain x).map (coordinates basis))
    (hG : ∀ x,evalExact (grad (coordinates basis x))=coordinates basis (p.gradient x))
    (B b : Nat) (hl : ((2:ℝ)^B)⁻¹≤r) (hu : p.radius≤(2:ℝ)^B) (hb : p.radius/r≤(2:ℝ)^b) :
    ∃ x, (evalExact (roundedSolveM domain grad (coordinates basis p.center) p.radius p.tolerance B b)).1=
      some (coordinates basis x) ∧ good x := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis basis.toBasis
  have hbound : TransposeBound (start p.center p.radius) ((2:ℝ)^(B+4*0)) := by
    intro a
    simp only [Nat.mul_zero,Nat.add_zero]
    exact (start_bound p.center hR a).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  unfold roundedSolveM
  rw [evalExact_bind,initialM_eval]
  let K := roundedFuel n b
  obtain ⟨out,he,hpost⟩ := roundedRunM_correct basis hr hd _ p.probe
    (fun x=>probeM_eval basis p domain grad x hR.le ht hD hG) hp B (rootExponent n B K) hl K 0 _
    (start_valid p.center u hR hstart) hbound (by simp)
  change _=observe basis out at he
  rw [he]
  rcases ho : out.1 with _|x
  · have hdet := hpost.2
    rw [ho] at hdet
    have hu := rounded_exhaustion hr hR hpost.1 hdet (start_det p.center hR).le
    rw [hn] at hu
    exact ((not_lt_of_ge hu) (roundedFuel_gt n b hR hr hb)).elim
  · refine ⟨x,?_,?_⟩
    · change out.1.map (coordinates basis)=some (coordinates basis x)
      rw [ho]
      rfl
    · simpa only [ho] using hpost.2

/-- Strong-convexity specialization of the general separator API. -/
theorem roundedSolveM_analytic (basis : OrthonormalBasis (Fin n) ℝ E) {p : ProbeData E} (h : Analytic p)
    (hd : 2≤n) (domain : DomainCall ℝ n) (grad : GradCall ℝ n)
    (hD : ∀ x,evalExact (domain (coordinates basis x))=(p.domain x).map (coordinates basis))
    (hG : ∀ x,evalExact (grad (coordinates basis x))=coordinates basis (p.gradient x))
    (B b : Nat) (hl : ((2:ℝ)^B)⁻¹≤h.r) (hu : p.radius≤(2:ℝ)^B) (hb : p.radius/h.r≤(2:ℝ)^b) :
    ∃ x, (evalExact (roundedSolveM domain grad (coordinates basis p.center) p.radius p.tolerance B b)).1=
      some (coordinates basis x) ∧ h.good x :=
  roundedSolveM_correct basis p h.r_pos h.hR h.htol.le hd h.start_ball (probe_valid h) domain grad hD hG B b hl hu hb

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
