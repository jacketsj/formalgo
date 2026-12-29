import BlockFlow.Rbcd.BlockSolver.Arithmetic.Gradient

/-! The coordinate callback is exactly the block equation scaled
by its precomputed rate. The explicit F provider contract is on
the selected fiber of the zero extension, and its call receives
only those local coordinates. -/
namespace BlockFlow.Rbcd.BlockSolver.Arithmetic
open Engine BlockFlow.Spec Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q}

def FSpec (S : SaddleSystem) (i : Fin S.q) (FCall : BlockCall S i ℝ) : Prop :=
  ∀ x : Space S i, evalExact (FCall (fun c=>x (.inr c)))=fun c=>S.F (put S i 0 x) c.val

theorem gradientCellM_eval (axis : Layout S i) (rate : ℝ) (rhs : Fiber S i→ℝ)
    (x : Vec ℝ (dim S i)) (f : Fiber S i→ℝ) (j : Fin (dim S i)) :
    evalExact (gradientCellM axis rate rhs x f j)=
      H (x j)+Sum.elim (fun _=>0) (fun c=>f c/rate-rhs c) (axis.symm j) := by
  unfold gradientCellM
  rw [evalExact_bind]
  cases he : axis.symm j with
  | inl a => simp [evalExact_ask,evalOp]
  | inr c =>
    simp only [evalExact_bind,evalExact_ask,evalOp,Sum.elim_inr]
    rfl

-- Sketch: Recover the fiber input to F from the coordinate layout.
-- Apply its exact contract once and evaluate each gathered entry.
-- Reindexing the mathematical residual yields the same formula.
theorem gradientM_eval (S : SaddleSystem) (i : Fin S.q) (FCall : BlockCall S i ℝ)
    (hF : FSpec S i FCall) (r : Fin S.N→ℝ) (v : Fin S.p→ℝ) (x : Space S i) :
    evalExact (gradientM (axisIndex S i) FCall (S.blockRate r v i) (fun c=>rhs S i r v c.val)
      (coordinates (basis S i) x))=coordinates (basis S i) (residual S i r v x) := by
  unfold gradientM
  rw [evalExact_bind]
  have he : (fun c : Fiber S i=>coordinates (basis S i) x (axisIndex S i (.inr c)))=(fun c=>x (.inr c)) :=
    funext fun c=>basis_at_axis S i x (.inr c)
  rw [he,hF x,eval_gather]
  funext j
  rw [gradientCellM_eval,basis_coordinates,basis_coordinates]
  rfl

-- Sketch: Every H call takes one coordinate of the submitted
-- center. The starting-ball test gives an absolute bound on
-- these scalar arguments whenever this callback is entered.
theorem gradient_input_range (S : SaddleSystem) (i : Fin S.q) (x : Space S i) {R : ℝ}
    (hx : x∈Metric.closedBall (0:Space S i) R) (j : Fin (dim S i)) :
    |coordinates (basis S i) x j|≤R := by
  rw [mem_closedBall_zero_iff] at hx
  rw [basis_coordinates]
  exact (abs_coord x _).trans hx

end BlockFlow.Rbcd.BlockSolver.Arithmetic
