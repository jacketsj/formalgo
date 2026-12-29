import BlockFlow.Spec.EvalRatGather
import BlockFlow.Impl.Fair.Response
import Engine.RationalOrientedBox

/-!
# From the interval optimizer to rational edge words

Both endpoints read the same vertex table. The comparison is weak
to agree with the routing rule on equal potentials and self-loops.
-/

namespace BlockFlow.Impl.Fair.BoxWords
open Engine Engine.RationalWords Engine.RationalWords.OrientedBox BlockFlow.Spec

variable {n m : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (p : Fin n → ℚ)

def edge (i : Fin m) : Edge :=
  ((G.tail i).val, (G.head i).val, encode (u.fwd i), encode (u.back i))

def input : Input :=
  (List.ofFn (edge G u), List.ofFn (fun i => encode (p i)))

def optimum (i : Fin m) : ℚ :=
  if p (G.head i) ≤ p (G.tail i) then -u.back i else u.fwd i

-- Sketch: Resolve the comparison before executing the selected branch.
theorem optimum_eval : evalRat (optimizerM G u 0 p) = some (optimum G u p) := by
  unfold optimizerM
  apply evalRat_gather
  intro i
  simp only [evalRat_bind, evalRat_ask, replyRat, optimum]
  simp only [Option.bind_some, decide_eq_true_eq]
  split
  · change some (0 - u.back i) = _
    rw [zero_sub]
  · rfl

-- Sketch: Lookup at each typed endpoint is in bounds. The cross
-- product comparison and swap implement the two scalar operations.
theorem output_eq :
    output (input G u p) = List.ofFn (fun i => encode (optimum G u p i)) := by
  simp only [output, input, List.map_ofFn]
  congr 1
  funext i
  simp [Function.comp, select, edge, List.getD, choose_eq, le_encode,
    opposite_encode, optimum, apply_ite encode]

-- Sketch: The map traverses one record per edge.
theorem work_eq : work (input G u p) = m * 5 + 2 := by
  simp [work, input]

end BlockFlow.Impl.Fair.BoxWords
