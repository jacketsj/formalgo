import BlockFlow.Impl.Fair.CorrectionWords.Price

/-! # Total time for all contractions, including the early failure test -/

namespace BlockFlow.Impl.Fair.CorrectionWords.Loop
open Engine BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

theorem stopped_charge (j : Nat) (x : State) (h : flag x ≠ 0) :
    Countdown.charge flag step price j x = 1 := by
  cases j <;> simp [Countdown.charge,h]

theorem cost (h : Room p a D d w l j) (v : Valid p l r) :
    work (p.start a j) ≤ j * (p.stepCap+3) + 1 := by
  induction j generalizing D d w a with
  | zero => exact le_of_eq (by rw [Nat.zero_mul]; rfl)
  | succ j ih =>
    have hx : price (p.start a (j+1)) ≤ p.stepCap + 1 :=
      Nat.add_le_add_right (h.step_price v) _
    change Countdown.charge flag step price (j+1) (p.start a (j+1)) ≤ _
    rw [Countdown.charge,if_pos (show flag (p.start a (j+1)) = 0 from rfl),Nat.succ_mul]
    suffices rest : Countdown.charge flag step price j (step (p.start a (j+1))) ≤
        j * (p.stepCap+3) + 1 by omega
    change Countdown.charge flag step price j (finish (CorrectionWords.output (p.input a),j+1,0)) ≤ _
    rcases h.step v with ⟨_,ho⟩ | ⟨f,b,_,_,ho,hn⟩
    · rw [ho,stopped_charge j _ (show flag (finish ((0,p.input a),j+1,0)) ≠ 0 from Nat.one_ne_zero)]
      omega
    · rw [ho]
      exact ih hn

def length (p : Data n m L) :=
  8*m+4*n+4*L+p.rows.vertexSize+p.rows.edgeSize+23

theorem input_length (p : Data n m L) (a : Point n m) (j : ℕ) :
    (Formalgo.Code.encode (Value := Nat) (p.start a j)).length = length p := by
  have hn (i : Nat) : (Formalgo.Code.encode (Value := Nat) i).length = 1 := rfl
  have hq (x : ℚ) : (Formalgo.Code.encode (Value := Nat) (RationalWords.encode x)).length = 3 := rfl
  simp only [Data.start,Data.input,Data.config,ProgressWords.raw,
    ProgressWords.input,CMGPrep.EndpointCells.graphEdges,RoutingWords.pairLength,
    WeightLoop.Solve.segments_length,DynamicRoute.vertex_count,DynamicRoute.edge_count,
    length,hn,hq]
  rw [WordMetric.listLength _ (k := 1) (fun _ => rfl),
    WordMetric.listLength _ (k := 2) (fun _ => rfl),
    WordMetric.listLength _ (k := 3) (fun _ => rfl),
    WordMetric.listLength _ (k := 3) (fun _ => rfl),
    WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp only [List.length_ofFn,SweepWords.marks,List.length_map,Vector.length_toList]
  omega

theorem total_le (h : Room p a D d w l j) (v : Valid p l r) :
    total work (p.start a j) ≤ j*(p.stepCap+3) + length p + 2 := by
  have hl : (words (p.start a j)).length = length p := input_length p a j
  rw [total,hl]
  have := cost h v
  omega

end BlockFlow.Impl.Fair.CorrectionWords.Loop
