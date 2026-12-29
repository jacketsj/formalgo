import BlockFlow.Rbcd.BlockSolver.Arithmetic.DomainExact
import BlockFlow.Rbcd.BlockSolver.Arithmetic.GradientExact
import BlockFlow.Rbcd.BlockSolver.Rounded

/-! # Concrete rounded block-solver service

The reference implementation record is instantiated with the
actual domain and gradient methods. The independently callable
opaque service takes precomputed local lower bounds, rate, right
hand side and a block F oracle. Its scalar cost includes preparing
the zero starting center and the complete finite-root solver. -/
namespace BlockFlow.Rbcd.BlockSolver.Arithmetic
open Engine BlockFlow.Spec Ellipsoid.Solver Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {V : Type}

def serviceM [Inhabited V] (axis : Layout S i) (lo : Fiber S i→V)
    (FCall : BlockCall S i V) (rate : V) (rhs : Fiber S i→V) (R ω : V) (B b : Nat) :
    Method (OpRet V) (DenseResult V (dim S i)) := do
  let zero : V ← Method.ask (R:=OpRet V) (.const 0)
  roundedSolveM (domainM axis lo) (gradientM axis FCall rate rhs) (fun _=>zero) R ω B b

/-- Public scalar fee for a supplied exact-H fee and local F fee. -/
def serviceFee (n B b hCost Ffee : Nat) :=
  let K := roundedFuel n b
  let M := rootExponent n B K
  1+(3+K*((5*n+2+(n+2)+(Ffee+n*(hCost+3)))+(7*n^2+7*n+9+(3+4*Root.rounds n M))))

-- Sketch: Pay once for the zero start, then substitute the
-- actual callback bounds into the finite-root solver's price.
theorem serviceM_within [Inhabited V] (axis : Layout S i) (lo : Fiber S i→V)
    (FCall : BlockCall S i V) (rate : V) (rhs : Fiber S i→V) (R ω : V)
    (B b hCost Ffee : Nat) (hF : ∀ a,(FCall a).Within (opFee hCost) Ffee) :
    (serviceM axis lo FCall rate rhs R ω B b).Within (opFee hCost) (serviceFee (dim S i) B b hCost Ffee) := by
  unfold serviceM serviceFee
  refine (Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind ?_
  intro zero
  exact roundedSolveM_within _ _ _ R ω B b hCost _ _
    (fun x=>domainM_within axis lo x hCost)
    (fun x=>gradientM_within axis FCall rate rhs x hCost Ffee hF)

/-- Instantiation of the reference solver interface, with the
exact proof fields supplied by the arithmetic methods. -/
noncomputable def implementation (S : SaddleSystem) (i : Fin S.q) (r : Fin S.N→ℝ) (v : Fin S.p→ℝ)
    (FCall : BlockCall S i ℝ) (hF : FSpec S i FCall) : Implementation S i r v where
  n := dim S i
  basis := basis S i
  test := domainM (axisIndex S i) (fun c=>S.lo c.val)
  grad := gradientM (axisIndex S i) FCall (S.blockRate r v i) (fun c=>BlockSolver.rhs S i r v c.val)
  test_eq := domainM_eval S i
  grad_eq := gradientM_eval S i FCall hF r v

-- Sketch: The zero scalar start represents the reference origin
-- in the fixed orthonormal basis, and both callbacks reduce to
-- the same methods as the implementation record.
theorem serviceM_eval (S : SaddleSystem) (i : Fin S.q) (r : Fin S.N→ℝ) (v : Fin S.p→ℝ)
    (FCall : BlockCall S i ℝ) (hF : FSpec S i FCall) (R ω : ℝ) (B b : Nat) :
    let m := implementation S i r v FCall hF
    evalExact (serviceM (axisIndex S i) (fun c=>S.lo c.val) FCall (S.blockRate r v i)
      (fun c=>BlockSolver.rhs S i r v c.val) R ω B b)=
      evalExact (roundedSolveM m.test m.grad (coordinates m.basis 0) R ω B b) := by
  unfold serviceM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero]
  have hz : coordinates (basis S i) (0:Space S i)=(fun _=>0) := by
    funext j
    rw [basis_coordinates]
    rfl
  change _=evalExact (roundedSolveM _ _ (coordinates (basis S i) (0:Space S i)) R ω B b)
  rw [hz]
  rfl

end BlockFlow.Rbcd.BlockSolver.Arithmetic
