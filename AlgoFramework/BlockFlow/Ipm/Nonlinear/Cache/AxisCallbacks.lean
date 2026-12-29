import BlockFlow.Ipm.Nonlinear.Cache.AxisLoop
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

/-!
# Arbitrary local axis layouts implement the same callbacks

The domain scan keeps the least violating original fiber key, so
that key is independent of the enumeration order. The block F
call observes fiber coordinates, also independent of their dense
position. The resulting probe callbacks are related by a permutation.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockSolver
open BlockSolver.Arithmetic Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q}

/-- From a new axis index recover its previous axis index. -/
def axisPerm (old new : Layout S i) : Equiv.Perm (Fin (dim S i)) := new.symm.trans old

-- Sketch: Both scans have the same hit set, so their minimum
-- original fiber key is identical.
theorem leastSpec_unique {A : Type} [LinearOrder A] (P : A → Prop) {x y : Option A}
    (hx : LeastSpec P x) (hy : LeastSpec P y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact (hx _ hy.1).elim
  · exact (hy _ hx.1).elim
  · exact congrArg some (le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1))

-- Sketch: Full local scans enumerate all axes. The violation at
-- each original member is preserved by renaming its dense position.
theorem scanM_perm (old new : Layout S i) (lo : Fiber S i → ℝ) (x : Vec ℝ (dim S i)) :
    evalExact (scanM new lo (permVec (axisPerm old new) x) (List.finRange (dim S i))) =
      evalExact (scanM old lo x (List.finRange (dim S i))) := by
  have he (c : Fiber S i) : Hit new lo (permVec (axisPerm old new) x) (List.finRange (dim S i)) c ↔
      Hit old lo x (List.finRange (dim S i)) c := by
    simp [Hit,permVec,axisPerm]
  exact leastSpec_unique _ ((least_congr he _).mp (scanM_spec new lo _ _)) (scanM_spec old lo x _)

-- Sketch: The selected original key is the same. Its unit-axis
-- separator is then just written at the renamed position.
theorem domainM_perm (old new : Layout S i) (lo : Fiber S i → ℝ) (x : Vec ℝ (dim S i)) :
    evalExact (domainM new lo (permVec (axisPerm old new) x)) =
      (evalExact (domainM old lo x)).map (permVec (axisPerm old new)) := by
  unfold domainM
  rw [evalExact_bind,evalExact_bind,scanM_perm]
  cases he : evalExact (scanM old lo x (List.finRange (dim S i))) with
  | none => rfl
  | some c =>
    simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,eval_gather,evalExact_pure,Option.map_some]
    congr 1
    funext j
    change (if new.symm j = .inr c then _ else _) =
      if old.symm (axisPerm old new j) = .inr c then _ else _
    simp [axisPerm]

-- Sketch: The F callback receives the same original fiber vector.
-- Each gathered gradient entry has the same axis type and value
-- as in the previous layout.
theorem gradientM_perm (old new : Layout S i) (FCall : BlockCall S i ℝ)
    (rate : ℝ) (rhs : Fiber S i → ℝ) (x : Vec ℝ (dim S i)) :
    evalExact (gradientM new FCall rate rhs (permVec (axisPerm old new) x)) =
      permVec (axisPerm old new) (evalExact (gradientM old FCall rate rhs x)) := by
  unfold gradientM
  rw [evalExact_bind,evalExact_bind]
  have he : (fun c : Fiber S i => permVec (axisPerm old new) x (new (.inr c))) =
      fun c => x (old (.inr c)) := by
    funext c
    simp [permVec,axisPerm]
  rw [he,eval_gather,eval_gather]
  funext j
  change evalExact (gradientCellM new rate rhs (permVec (axisPerm old new) x) _ j) =
    evalExact (gradientCellM old rate rhs x _ (axisPerm old new j))
  rw [gradientCellM_eval,gradientCellM_eval]
  simp [permVec,axisPerm]

-- Sketch: Both services initialize at zero. Their domain and
-- gradient callbacks commute with the same permutation, so the
-- finite rounded solve does as well.
theorem serviceM_perm (old new : Layout S i) (lo : Fiber S i → ℝ) (FCall : BlockCall S i ℝ)
    (rate : ℝ) (rhs : Fiber S i → ℝ) (R ω : ℝ) (B b : ℕ) :
    evalExact (serviceM new lo FCall rate rhs R ω B b) =
      permResult (axisPerm old new) (evalExact (serviceM old lo FCall rate rhs R ω B b)) := by
  unfold serviceM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero]
  exact roundedSolveM_perm _ _ _ _ _ (domainM_perm old new lo)
    (gradientM_perm old new FCall rate rhs) (fun _ => 0) R ω B b

end BlockFlow.Ipm.Nonlinear.Cache
