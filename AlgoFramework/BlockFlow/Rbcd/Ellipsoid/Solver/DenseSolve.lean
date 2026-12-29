import BlockFlow.Rbcd.Ellipsoid.Solver.DenseRun
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseInitial

/-! # Local ellipsoid solver with opaque scalar operations

The public method constructs its dense starting shape, performs
bounded central-cut iteration, and returns a successful center or
an exhausted status. Its exact interpretation satisfies the local
small-gradient theorem. Domain, gradient and square-root methods
are explicit dependencies, with independent scalar fees. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

variable {V : Type} {n : Nat}

def solveM [Inhabited V] (domain : DomainCall V n) (grad : GradCall V n)
    (root : V → Method (OpRet V) V) (c : Vec V n) (R tol : V) (b : Nat) :
    Method (OpRet V) (DenseResult V n) := do
  let init ← initialM c R tol
  runM (probeM domain grad init.zero init.radiusSq init.tolSq c) root
    (Solver.fuel n b) init.state

-- Sketch: Materialize the initial shape with three scalar
-- requests, then use the bounded recursion's all-reply price.
-- The three callbacks have separate, explicitly supplied bounds.
theorem solveM_within [Inhabited V] (domain : DomainCall V n) (grad : GradCall V n)
    (root : V → Method (OpRet V) V) (c : Vec V n) (R tol : V) (b hCost D G B : Nat)
    (hD : ∀ x,(domain x).Within (opFee hCost) D)
    (hG : ∀ x,(grad x).Within (opFee hCost) G)
    (hr : ∀ z,(root z).Within (opFee hCost) B) :
    (solveM domain grad root c R tol b).Within (opFee hCost)
      (3+Solver.fuel n b*((5*n+2+D+G)+(6*n^2+4*n+7+B))) := by
  unfold solveM
  refine (initialM_within c R tol hCost).bind ?_
  intro init
  exact runM_within _ _ hCost _ B
    (fun x => probeM_within domain grad init.zero init.radiusSq init.tolSq c x hCost D G hD hG)
    hr _ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Sketch: The diagonal starting shape represents the proved
-- initial ball. The squared-norm probe has exact semantics,
-- so the represented recursion produces the same observation
-- as the deterministic reference solver.
theorem solveM_rep (basis : OrthonormalBasis (Fin n) ℝ E) {p : ProbeData E} (h : Analytic p)
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n) (root : ℝ → Method (OpRet ℝ) ℝ)
    (hD : ∀ x,evalExact (domain (coordinates basis x))=(p.domain x).map (coordinates basis))
    (hG : ∀ x,evalExact (grad (coordinates basis x))=coordinates basis (p.gradient x))
    (hr : ∀ z,evalExact (root z)=Real.sqrt z) (hd : 2≤n) (b : Nat) :
    evalExact (solveM domain grad root (coordinates basis p.center) p.radius p.tolerance b)=
      observe basis (solveExact p b) := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis basis.toBasis
  unfold solveM solveExact
  rw [evalExact_bind,initialM_eval]
  rw [hn]
  exact runM_rep basis h _ root
    (fun x=>probeM_eval basis p domain grad x h.hR.le h.htol.le hD hG) hr hd _ _
    (start_valid p.center h.u h.hR h.start_ball)

-- Sketch: Apply the retained-ball cut-count termination theorem
-- to the represented execution. The sufficient public dyadic
-- ratio permits no exhausted return on the exact interpretation.
theorem solveM_correct (basis : OrthonormalBasis (Fin n) ℝ E) {p : ProbeData E} (h : Analytic p)
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n) (root : ℝ → Method (OpRet ℝ) ℝ)
    (hD : ∀ x,evalExact (domain (coordinates basis x))=(p.domain x).map (coordinates basis))
    (hG : ∀ x,evalExact (grad (coordinates basis x))=coordinates basis (p.gradient x))
    (hr : ∀ z,evalExact (root z)=Real.sqrt z) (hd : 2≤n) (b : Nat) (hb : p.radius/h.r≤2^b) :
    ∃ x, (evalExact (solveM domain grad root (coordinates basis p.center) p.radius p.tolerance b)).1=
        some (coordinates basis x) ∧ h.good x := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis basis.toBasis
  obtain ⟨x,hx,hgood⟩ := solveExact_correct h (hn ▸ hd) b hb
  refine ⟨x,?_,hgood⟩
  rw [solveM_rep basis h domain grad root hD hG hr hd b]
  change (solveExact p b).1.map (coordinates basis)=some (coordinates basis x)
  rw [hx]
  rfl

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
