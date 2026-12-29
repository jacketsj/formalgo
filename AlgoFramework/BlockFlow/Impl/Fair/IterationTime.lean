import BlockFlow.Impl.Fair.IterationExact
import BlockFlow.Impl.Fair.StepTime

/-! # Price all completed steps and the final test -/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine BlockFlow.Spec BlockFlow.Gen StepWords
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

theorem stopped_charge (j : Nat) (x : State) (h : flag x ≠ 0) :
    Countdown.charge flag step price j x = 1 := by
  cases j <;> simp [Countdown.charge,h]

theorem cost (h : Room p a D d w l j) (v : Valid p l r) :
    work (input p a j) ≤ j * (p.stepCap+3) + 1 := by
  induction j generalizing D d w a with
  | zero => exact le_of_eq (by rw [Nat.zero_mul]; rfl)
  | succ j ih =>
    have hx : price (input p a (j+1)) ≤ p.stepCap + 1 :=
      Nat.add_le_add_right (h.live.time_le v) _
    change Countdown.charge flag step price (j+1) (input p a (j+1)) ≤ _
    rw [Countdown.charge,if_pos (show flag (input p a (j+1)) = 0 from rfl),Nat.succ_mul]
    suffices rest : Countdown.charge flag step price j (step (input p a (j+1))) ≤
        j * (p.stepCap+3) + 1 by omega
    obtain ⟨z,_,ho,hs⟩ := h.live.exact_step v
    change Countdown.charge flag step price j (finish (StepWords.output (p.input a),j+1,0)) ≤ _
    rw [ho]
    cases z with
    | inl b =>
      rw [stopped_charge]
      · omega
      · exact Nat.one_ne_zero
    | inr b =>
      exact ih (h.next v (b := b) hs)

def length (p : Data n m L) :=
  8*m+n+4*L+p.rows.vertexSize+p.rows.edgeSize+28

theorem input_length (p : Data n m L) (a : IterationData ℚ n m) (j : ℕ) :
    (Formalgo.Code.encode (Value := Nat) (input p a j)).length = length p := by
  have hn (i : Nat) : (Formalgo.Code.encode (Value := Nat) i).length = 1 := rfl
  have hq (x : ℚ) : (Formalgo.Code.encode (Value := Nat) (RationalWords.encode x)).length = 3 := rfl
  simp only [input,Data.input,Data.config,ResidualBoxWords.input,ProgressWords.raw,
    ProgressWords.input,CMGPrep.EndpointCells.graphEdges,RoutingWords.pairLength,
    WeightLoop.Solve.segments_length,DynamicRoute.vertex_count,DynamicRoute.edge_count,
    length,hn,hq]
  rw [WordMetric.listLength _ (k := 1) (fun _ => rfl),
    WordMetric.listLength _ (k := 2) (fun _ => rfl),
    WordMetric.listLength _ (k := 3) (fun _ => rfl),
    WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp only [List.length_ofFn,SweepWords.marks,List.length_map,Vector.length_toList]
  omega

theorem total_le (h : Room p a D d w l j) (v : Valid p l r) :
    total work (input p a j) ≤ j*(p.stepCap+3) + length p + 2 := by
  have hl : (words (input p a j)).length = length p := input_length p a j
  rw [total,hl]
  have := cost h v
  omega

end BlockFlow.Impl.Fair.IterationWords
