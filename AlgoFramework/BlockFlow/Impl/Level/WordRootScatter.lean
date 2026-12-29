import BlockFlow.Impl.Level.WordSourceChildren

/-! # Root scatter

The recursive controller writes its complete label table at
offset zero and stride one. Its ordered updates agree with
vector scatter even on a list containing repeated vertices.
-/
namespace BlockFlow.Impl.Level.WordController
open Engine BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
variable {n : ℕ}

theorem root_scatter (out : Labels n) (s : Vector Nat n) :
    writeRecords s.toList out 0 1 = (out.scatter s).toList := by
  induction out generalizing s with
  | nil => rfl
  | cons z out ih =>
    simp only [writeRecords,Labels.scatter,List.foldl_cons,one_mul,zero_add]
    have h := ih (s.set z.1.val z.2)
    rw [Vector.toList_set] at h
    simpa only [writeRecords,Labels.scatter,one_mul,zero_add] using h

theorem scatter_read (out : Labels n) :
    writeRecords (List.replicate n 0) out 0 1 =
      List.ofFn (Method.readVector (out.scatter (Vector.replicate n 0))) := by
  have h := root_scatter out (Vector.replicate n 0)
  rw [Vector.toList_replicate] at h
  rw [h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Method.readVector]

theorem root_scratch :
    scratchWords (Scratch.empty n).marks (Scratch.empty n).ranks =
      (List.replicate n 0,List.replicate n 0) := by
  simp [scratchWords,Scratch.empty,markWord]

end BlockFlow.Impl.Level.WordController
