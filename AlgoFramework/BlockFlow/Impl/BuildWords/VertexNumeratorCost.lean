import BlockFlow.Impl.BuildWords.VertexNumeratorExact

/-! The physical table visits the original incidence payload once.
Midpoint rows are empty; each split vertex has exactly one scalar
postprocessing request. These charges are independent of numeric
acceptance. -/

namespace BlockFlow.Impl.BuildWords.VertexNumerator
open Engine Engine.RationalWords

theorem output_length (x : Input) : (output x).length = count x := by
  unfold output RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  simp [RowBatch.allocated,prepare]

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ) (C : Nat)

def volume (x : IpmIn ℚ n m J L K) : Nat :=
  (List.ofFn (fun v : Fin n => (x.inc v).length)).sum

theorem row_volume (u : Fin (n+m)) :
    size (view (prepare (pack x bal cap C)).2.1
      (RowBatch.header (prepare (pack x bal cap C)) u.val)) =
      Fin.addCases (fun v => (x.inc v).length) (fun _ => 0) u := by
  refine Fin.addCases (fun v => ?_) (fun e => ?_) u
  · rw [Fin.addCases_left]
    exact orig_size x bal cap C v
  · rw [Fin.addCases_right]
    change size (view (prepare (pack x bal cap C)).2.1
      (RowBatch.header (prepare (pack x bal cap C)) (n+e.val))) = _
    rw [header_mid]
    simp [size,view]

theorem volume_exact :
    RowBatch.volume size view (RowBatch.allocated (prepare (pack x bal cap C))) = volume x := by
  unfold RowBatch.volume
  have h : ((List.range (n+m)).map (fun i =>
      size (view (prepare (pack x bal cap C)).2.1
        (RowBatch.header (prepare (pack x bal cap C)) i)))) =
      List.ofFn (fun u : Fin (n+m) =>
        Fin.addCases (fun v => (x.inc v).length) (fun _ => 0) u) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let u : Fin (n+m) := ⟨i,by simpa using hj⟩
      simpa [u] using row_volume x bal cap C u
  change ((List.range (prepare (pack x bal cap C)).2.2.1).map (fun i =>
      size (view (prepare (pack x bal cap C)).2.1
        (RowBatch.header (prepare (pack x bal cap C)) i)))).sum = _
  rw [prepare_count,h,List.ofFn_add]
  simp [volume]
  congr 1
  apply congrArg List.ofFn
  funext v
  change Fin.addCases (fun v => (x.inc v).length) (fun _ : Fin m => 0)
    (Fin.castAdd m v) = (x.inc v).length
  simp

theorem work_pack :
    work (pack x bal cap C) =
      4*(n+m)+10+volume x*(Guard.work (C,0,zero,zero)+4)+(n+m)*(Guard.work (C,0,zero,zero)+8) := by
  unfold work RowBatch.buildWork
  rw [RowBatch.work_eq,volume_exact]
  change 3*(count (pack x bal cap C))+6+
    ((prepare (pack x bal cap C)).2.2.1+1+
      (volume x*(Guard.work (C,0,zero,zero)+4)+(prepare (pack x bal cap C)).2.2.1*(Guard.work (C,0,zero,zero)+8)+3)) = _
  rw [prepare_count]
  have he : count (pack x bal cap C) = n+m := prepare_count x bal cap C
  rw [he]
  omega

end BlockFlow.Impl.BuildWords.VertexNumerator
