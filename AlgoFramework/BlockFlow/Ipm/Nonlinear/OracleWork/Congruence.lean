import BlockFlow.Ipm.Nonlinear.OracleWork.Service

/-! # Exact response independence from the priced oracle implementation

The actual dense iteration only observes the outputs of its domain
and gradient probes. Equal exact probe evaluations lead to equal
central-cut states on every recursive visit, and therefore the
same final response. This is an equality of deterministic
interpretations, not merely equality of their success properties. -/
namespace BlockFlow.Ipm.Nonlinear.OracleWork
open Engine BlockFlow.Spec Rbcd Rbcd.BlockSolver
open Rbcd.BlockSolver.Arithmetic Rbcd.Ellipsoid.Solver.Dense

variable {n : Nat}

-- Sketch: Evaluate the domain answer first. The domain-cut
-- branch is immediate; the accepted branch uses the common
-- gradient and then the same squared-norm comparison.
theorem insideM_congr_eval (domain₁ domain₂ : DomainCall ℝ n) (grad₁ grad₂ : GradCall ℝ n)
    (hD : ∀ x,evalExact (domain₁ x)=evalExact (domain₂ x))
    (hG : ∀ x,evalExact (grad₁ x)=evalExact (grad₂ x)) (zero tolSq : ℝ) (x : Vec ℝ n) :
    evalExact (insideM domain₁ grad₁ zero tolSq x)=evalExact (insideM domain₂ grad₂ zero tolSq x) := by
  unfold insideM
  simp only [evalExact_bind,hD]
  cases he : evalExact (domain₂ x)
  · simp only [evalExact_bind,hG]
  · rfl

-- Sketch: The starting-ball test and its outside cut depend
-- only on the common center and scalar data. The inside branch
-- uses the already proved equality of the domain/gradient test.
theorem probeM_congr_eval (domain₁ domain₂ : DomainCall ℝ n) (grad₁ grad₂ : GradCall ℝ n)
    (hD : ∀ x,evalExact (domain₁ x)=evalExact (domain₂ x))
    (hG : ∀ x,evalExact (grad₁ x)=evalExact (grad₂ x)) (zero radiusSq tolSq : ℝ) (c x : Vec ℝ n) :
    evalExact (probeM domain₁ grad₁ zero radiusSq tolSq c x)=
      evalExact (probeM domain₂ grad₂ zero radiusSq tolSq c x) := by
  unfold probeM
  simp only [evalExact_bind]
  split
  · exact insideM_congr_eval _ _ _ _ hD hG _ _ _
  · rfl

-- Sketch: Equal probes give the same cut or the same accepted
-- center. In the cut branch the deterministic rounded update
-- is identical, so the inductive equality applies at that state.
theorem roundedRunM_congr_eval (probe₁ probe₂ : DomainCall ℝ n)
    (hp : ∀ x,evalExact (probe₁ x)=evalExact (probe₂ x))
    (M k : Nat) (s : Frame ℝ n) :
    evalExact (roundedRunM probe₁ M k s)=evalExact (roundedRunM probe₂ M k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [roundedRunM,evalExact_bind,hp]
    cases he : evalExact (probe₂ s.1) with
    | none => rfl
    | some a =>
      simp only [evalExact_bind]
      exact ih _

-- Sketch: Both solvers share the actual initial matrix and
-- public schedule. Use probe congruence on the reached state.
theorem roundedSolveM_congr_eval (domain₁ domain₂ : DomainCall ℝ n) (grad₁ grad₂ : GradCall ℝ n)
    (hD : ∀ x,evalExact (domain₁ x)=evalExact (domain₂ x))
    (hG : ∀ x,evalExact (grad₁ x)=evalExact (grad₂ x)) (c : Vec ℝ n) (R ω : ℝ) (B b : Nat) :
    evalExact (roundedSolveM domain₁ grad₁ c R ω B b)=evalExact (roundedSolveM domain₂ grad₂ c R ω B b) := by
  unfold roundedSolveM
  simp only [evalExact_bind]
  exact roundedRunM_congr_eval _ _
    (fun x=>probeM_congr_eval _ _ _ _ hD hG _ _ _ _ x) _ _ _

variable {S : SaddleSystem} {i : Fin S.q}

-- Sketch: Every input vector is represented by the inverse
-- orthonormal basis. Both FSpec providers satisfy the same actual
-- residual theorem on that represented vector, so the two
-- gradient evaluations agree on arbitrary inputs.
theorem gradient_congr_eval (F₁ F₂ : BlockCall S i ℝ) (h₁ : FSpec S i F₁) (h₂ : FSpec S i F₂)
    (r : Fin S.N→ℝ) (v : Fin S.p→ℝ) (a : Vec ℝ (dim S i)) :
    evalExact (gradientM (axisIndex S i) F₁ (S.blockRate r v i) (fun c=>BlockSolver.rhs S i r v c.val) a)=
      evalExact (gradientM (axisIndex S i) F₂ (S.blockRate r v i) (fun c=>BlockSolver.rhs S i r v c.val) a) := by
  let x := (basis S i).repr.symm (WithLp.toLp 2 a)
  have hx : coordinates (basis S i) x=a := by
    unfold coordinates x
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← hx,gradientM_eval S i F₁ h₁ r v x,gradientM_eval S i F₂ h₂ r v x]

-- Sketch: Compare the two represented solver results, which have
-- the same basis and schedule. The original response observes
-- the accepted point or exhausted fallback identically.
theorem implementation_response_congr (F₁ F₂ : BlockCall S i ℝ) (h₁ : FSpec S i F₁) (h₂ : FSpec S i F₂)
    (r : Fin S.N→ℝ) (v : Fin S.p→ℝ) (R ω ρ L : ℝ) :
    (implementation S i r v F₁ h₁).response R ω ρ L=(implementation S i r v F₂ h₂).response R ω ρ L := by
  unfold Implementation.response
  simp only [implementation]
  rw [roundedSolveM_congr_eval _ _ _ _ (fun _=>rfl) (gradient_congr_eval F₁ F₂ h₁ h₂ r v)
    (coordinates (basis S i) 0) R ω (bits S i R ω ρ L) (bits S i R ω ρ L+bits S i R ω ρ L)]
  generalize he : (evalExact (roundedSolveM (domainM (axisIndex S i) (fun c=>S.lo c.val))
    (gradientM (axisIndex S i) F₂ (S.blockRate r v i) (fun c=>BlockSolver.rhs S i r v c.val))
    (coordinates (basis S i) (0:Space S i)) R ω (bits S i R ω ρ L) (bits S i R ω ρ L+bits S i R ω ρ L))).1=out
  cases out <;> rfl

end BlockFlow.Ipm.Nonlinear.OracleWork
