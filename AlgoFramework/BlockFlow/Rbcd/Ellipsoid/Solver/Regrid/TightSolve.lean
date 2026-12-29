import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightRun

/-! # Finite search with sharp root and covariance widths

Twice the finite-root fuel compensates for the extra enlargement.
A completed exhausted run would contradict the retained-ball
volume estimate. A successful probe therefore certifies the
actual rounded search point. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine BlockFlow.Spec

variable {V : Type} {n : Nat}

/-- Use the existing probe, initialization and root primitives, and
the explicit supplied projection after every rejected center. -/
def tightSolveM [Inhabited V] (domain : Dense.DomainCall V n) (grad : Dense.GradCall V n)
    (project : Dense.Frame V n→Method (OpRet V) (Dense.Frame V n))
    (c : Dense.Vec V n) (R tol : V) (B b : Nat) :
    Method (OpRet V) (Dense.DenseResult V n) := do
  let init ← Dense.initialM c R tol
  tightRunM (Dense.probeM domain grad init.zero init.radiusSq init.tolSq c) project
    (tightRootCap n B b) (fuel n b) init.state

-- Sketch: add the all-reply projection allowance to every visit
-- of the original initialization and finite-root loop estimate.
theorem tightSolveM_within [Inhabited V] (domain : Dense.DomainCall V n)
    (grad : Dense.GradCall V n)
    (project : Dense.Frame V n→Method (OpRet V) (Dense.Frame V n))
    (c : Dense.Vec V n) (R tol : V) (B b hCost D G H : Nat)
    (hD : ∀ x,(domain x).Within (opFee hCost) D)
    (hG : ∀ x,(grad x).Within (opFee hCost) G)
    (hj : ∀ x,(project x).Within (opFee hCost) H) :
    (tightSolveM domain grad project c R tol B b).Within (opFee hCost)
      (3+fuel n b*((5*n+2+D+G)+(7*n^2+7*n+9+
        (3+4*Root.rounds (rootBits n) (tightRootCap n B b)))+H)) := by
  unfold tightSolveM
  refine (Dense.initialM_within c R tol hCost).bind ?_
  intro init
  exact tightRunM_within _ _ _ _ _ hCost
    (fun x=>Dense.probeM_within domain grad init.zero init.radiusSq init.tolSq c x hCost D G hD hG)
    hj _ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Sketch: the retained-ball run invariant bounds determinant
-- exhaustion by the original budget at half the new visit count.
-- That budget is strictly greater than the maximum possible
-- count, so a successful output must be an actual good point.
theorem tightSolveM_correct (basis : OrthonormalBasis (Fin n) ℝ E) (p : ProbeData E)
    {u : E} {r : ℝ} {good : E→Prop} (hr : 0<r) (hR : 0<p.radius)
    (ht : 0≤p.tolerance) (hd : 2≤n)
    (hstart : Metric.closedBall u r ⊆ Metric.closedBall p.center p.radius)
    (hp : ∀ x,ProbeSpec u r good x (p.probe x))
    (domain : Dense.DomainCall ℝ n) (grad : Dense.GradCall ℝ n)
    (hD : ∀ x,evalExact (domain (Dense.coordinates basis x))=(p.domain x).map (Dense.coordinates basis))
    (hG : ∀ x,evalExact (grad (Dense.coordinates basis x))=Dense.coordinates basis (p.gradient x))
    (project : Dense.Frame ℝ n→Method (OpRet ℝ) (Dense.Frame ℝ n))
    (B b : Nat) (hl : ((2:ℝ)^B)⁻¹≤r) (hu : p.radius≤(2:ℝ)^B) (hb : p.radius/r≤(2:ℝ)^b)
    (hj : ∀ s,evalExact (project s)=decode (grid n B) (frameWords (grid n B) (gamma n) s)) :
    ∃ x, (evalExact (tightSolveM domain grad project (Dense.coordinates basis p.center)
      p.radius p.tolerance B b)).1=some (Dense.coordinates basis x) ∧ good x := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis basis.toBasis
  have hbound : TransposeBound (start p.center p.radius) (growth n 0 ((2:ℝ)^B)) := by
    rw [growth_zero]
    intro a
    exact (start_bound p.center hR a).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  unfold tightSolveM
  rw [evalExact_bind,Dense.initialM_eval]
  let K := fuel n b
  obtain ⟨out,he,hpost⟩ := tightRunM_correct basis hr hd _ p.probe
    (fun x=>Dense.probeM_eval basis p domain grad x hR.le ht hD hG) hp
    project B b (tightRootCap n B b) hl hj K 0 _
    (start_valid p.center u hR hstart) hbound (by simp [K]) le_rfl
  change _=Dense.observe basis out at he
  rw [he]
  rcases ho : out.1 with _|x
  · have hdet := hpost.2
    rw [ho] at hdet
    change |LinearMap.det out.2.factor|≤decay n (2*roundedFuel n b)*
      |LinearMap.det (start p.center p.radius).factor| at hdet
    rw [decay_double basis] at hdet
    have hh := rounded_exhaustion hr hR hpost.1 hdet (start_det p.center hR).le
    rw [hn] at hh
    exact ((not_lt_of_ge hh) (roundedFuel_gt n b hR hr hb)).elim
  · refine ⟨x,?_,?_⟩
    · change out.1.map (Dense.coordinates basis)=some (Dense.coordinates basis x)
      rw [ho]
      rfl
    · simpa only [ho] using hpost.2

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
