import BlockFlow.Ipm.Nonlinear.Cache.Live.StoredAnswer
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Members

/-! # Stored local answer words and the member transaction

The local solve emits one word per member in the specified index
order. The existing member scan reads the same slots, preserving
every old off-block word. This identifies its finite primal target
with the stored response used by the trial's mathematical law. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockSolver BlockSolver.Arithmetic BlockSolver.GridResponse BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cache.Live

variable {S : SaddleSystem} {i : Fin S.q} {l : Nat}

/-- Encode the represented rank on the selected fiber. The other
indices never occur in this block's member table. -/
def memberSlot (index : Fiber S i ≃ Fin l) (a : Fin S.N) : Nat :=
  if h : S.blk a=i then (index ⟨a,h⟩).val else 0

-- Sketch: each member reads exactly its rank in the emitted answer.
theorem memberSlot_on (index : Fiber S i ≃ Fin l) (a : Fiber S i) :
    memberSlot index a.val=(index a).val := by
  unfold memberSlot
  rw [dif_pos a.property]

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap)

/-- An answer in the selected fiber order represents precisely the
stored response in the common ordinary grid. -/
def AnswerRep (n : Nat) (approx : Response c.saddle) (z : Mutable)
    (i : Fin c.saddle.q) {L : Nat} (index : Fiber c.saddle i≃Fin L) (answer : List Parts) : Prop :=
  answer.length=L ∧ ∀ a : Fiber c.saddle i,
    value n (Storage.read answer (index a).val) =
      storedResponse c n approx (observe c.saddle n z).1 (observe c.saddle n z).2 i a.val

-- Sketch: member writes use the represented answer's rank. Off
-- the block, the current word is retained and the stored response
-- has exactly the same value.
theorem AnswerRep.updated {n : Nat} {approx : Response c.saddle} {z : Mutable}
    {i : Fin c.saddle.q} {L : Nat} {index : Fiber c.saddle i≃Fin L} {answer : List Parts}
    (ha : AnswerRep c n approx z i index answer) :
    (fun a=>value n (Members.updated c.saddle i (memberSlot index) z answer a)) =
      storedResponse c n approx (observe c.saddle n z).1 (observe c.saddle n z).2 i := by
  funext a
  by_cases h : c.saddle.blk a=i
  · rw [Members.updated_on i _ _ _ a h,memberSlot_on index ⟨a,h⟩]
    exact ha.2 ⟨a,h⟩
  · rw [Members.updated_off i _ _ _ a h]
    change (observe c.saddle n z).1 a = _
    unfold storedResponse
    exact (rounded_off n a h).symm

-- Sketch: the exact grouped solver has a successful local dense
-- answer at live inputs. Expose its actual member words and use
-- the common grid, without changing any other coordinate.
theorem grouped_answer_rep (k : Nat) (hk : BlockWidth I k) (n : Nat)
    (approx : Response c.saddle) (himpl : GroupedImplementation c k (storedTolerance c k) approx)
    (z : Mutable) (hr : c.saddle.Dom (observe c.saddle n z).1)
    (hlive : (∑ a, |(observe c.saddle n z).1 a|)+∑ j, |(observe c.saddle n z).2 j| <
      cutoff (initialBound c))
    (i : Fin c.saddle.q) {L : Nat} (order : Fiber c.saddle i≃Fin L) :
    ∃ (l : Nat) (index : Fiber c.saddle i≃Fin l)
      (data : Cache.Data ℝ c.saddle.N c.saddle.p c.saddle.q)
      (st : Cache.State ℝ c.saddle.N c.saddle.p c.saddle.q)
      (cost : Oracle.CostCall ℝ l) (ans : Fin (BlockFlow.Rbcd.BlockSolver.dim c.saddle i)→ℝ),
      data.Rep c.saddle ∧ st.Rep c.saddle (observe c.saddle n z).1 (observe c.saddle n z).2 ∧
      BlockFlow.Spec.evalExact (Cache.localResponseM (data.guarded (margin c k)) st (Cache.layoutFromIndex order)
        (Oracle.blockMapM index (src c i index) cost) (R c) (storedTolerance c k/2)
        (bitsAt c k i (storedTolerance c k))
        (bitsAt c k i (storedTolerance c k)+bitsAt c k i (storedTolerance c k)))=some (st,ans) ∧
      AnswerRep c n approx z i order (Cache.answerWords n order ans) := by
  exact stored_grouped_answer c k hk n approx himpl _ _ hr hlive i order

end BlockFlow.Ipm.Nonlinear.Words.Runtime
