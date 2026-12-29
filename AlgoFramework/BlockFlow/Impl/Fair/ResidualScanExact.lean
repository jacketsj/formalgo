import BlockFlow.Impl.Fair.ResidualScan
import BlockFlow.Impl.Fair.ResidualBoxExact
import BlockFlow.Impl.Fair.RowWords
import BlockFlow.Impl.Fair.Advance
import BlockFlow.Impl.Fair.BalanceCost

/-! # The guarded residual scan computes the exact source sum -/

namespace BlockFlow.Impl.Fair.ResidualScan
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open SegmentSums (accum accum_succ accum_final)

variable {n m D d w l W : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (S : Vector Bool n)

def input (W : Nat) : Input :=
  (2^W,m,List.ofFn (BoxWords.edge G u),SweepWords.marks S)

def value := ((List.finRange m).map (residualVal G u S 0)).sum

theorem source : evalRat (residualM G u S) = some (value G u S) := by
  rw [residualM,evalRat_bind]
  exact RowWords.sum_zero (f := residualVal G u S 0) (List.finRange m)

theorem term_eq (i : Fin m) :
    term (input G u S W).2 i.val = (1,encode (residualVal G u S 0 i)) := by
  have h : Coordinates.read (input G u S W).2.2.1 i.val = BoxWords.edge G u i := by
    simp [input,Coordinates.read,i.isLt]
  rw [term,h]
  simp only [input,BoxWords.edge,ProgressWords.mark,residualVal,contribution]
  cases S[(G.tail i).val] <;> cases S[(G.head i).val] <;> rfl

-- Sketch: One enumerated row covers the edges. Its grid bound controls
-- every partial sum, including prefixes of the two candidate masks.
theorem exact_output (hu : Trace.Box D w u) (hd : GridSize d D) (hm : m ≤ 2^l)
    (hw : d + (l+w) + 1 ≤ W) :
    output (input G u S W) = (input G u S W,1,encode (value G u S)) := by
  let f := residualVal G u S 0
  let xs := List.finRange m
  have hcell : Trace.Cells D w f := by
    intro i
    unfold f residualVal
    split_ifs
    · exact hu.1 i
    · exact hu.2 i
    · exact GridValue.zero
  have safe := RowWords.grid (fun _ : Fin 1 => xs) hcell hd (fun _ => by simpa [xs] using hm) hw
  let ref (i : Nat) := encode (accum f xs i)
  have hstep (i : Nat) (hi : i < m) :
      term (input G u S W).2 i = (1,encode (f (xs[i]'(by simpa [xs] using hi)))) := by
    simpa [xs,f] using term_eq (W := W) G u S ⟨i,hi⟩
  have last : ref m = encode (value G u S) := by
    have h := congrArg encode (accum_final (f := f) (List.finRange m))
    rw [List.length_finRange] at h
    exact h
  unfold output
  refine Prod.ext rfl ?_
  rw [← last]
  apply IndexFold.output_exact size term (start (input G u S W)) ref
  · simp [start,ref,accum,show zero = encode 0 from rfl]
  · exact fun i _ => safe.partials 0 i
  · intro i hi
    change Guard.within (2^W) (term (input G u S W).2 i).2
    rw [hstep i hi]
    exact safe.cell _
  · intro i hi
    change i < m at hi
    simp only [start,hstep i hi]
    simp [ref,Service.reply,add_encode,accum_succ xs i (by simpa [xs] using hi)]

theorem price : work (input G u S W) = m * (24 * (W+1)+75) + 4 := by
  change 1+(m*(Guard.work (2^W,0,zero,zero)+4)+3) = _
  rw [BalanceWords.guard_work]
  omega

end BlockFlow.Impl.Fair.ResidualScan
