import BlockFlow.Impl.Hierarchy.SuffixShape

/-! # Physical size of backward refinement

Each step can add at most N to the length of either array and
to any cumulative end. The width N is immutable, so this is
linear growth in the number of steps, even on arbitrary inputs.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords
open Engine Engine.Library MachineKit.Control

variable {m : Nat} {s : State}

-- Sketch: Translate old ends by exactly the new volume.
-- New vertices and ends already fit the old width bound.
theorem add_live (hw : width s < m) (h : SizeOK m (table s)) :
    SizeOK (m+width s) (add (table s) (records s)) := by
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hl,he⟩ := SizeOK.list_iff.mp ha
  obtain ⟨hp,hv⟩ := SizeOK.list_iff.mp hb
  change (table s).1.length < m at hl
  change (table s).2.length < m at hp
  have hr := count_le s
  rw [add_eq,volume_eq]
  apply SizeOK.pair_iff.mpr
  constructor
  · apply SizeOK.list_iff.mpr
    constructor
    · rw [List.length_append, List.length_map, Segments.encode_count]
      omega
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · have h' := Segments.ends_bounded hi
        change i ≤ (records s).flatten.length at h'
        rw [volume_eq] at h'
        omega
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        specialize he j hj
        omega
  · apply SizeOK.list_iff.mpr
    constructor
    · rw [List.length_append,volume_eq]
      omega
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact (valid s i hi).trans_le (Nat.le_add_left _ _)
      · exact (hv i hi).trans_le (Nat.le_add_right _ _)

theorem step_live (h : SizeOK m s) : SizeOK (m+width s) (step s) := by
  obtain ⟨_,h₀⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hh,ht⟩ := SizeOK.pair_iff.mp h₀
  obtain ⟨hf,hw⟩ := SizeOK.pair_iff.mp hh
  have hn : width s < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hw).1
  rw [step_eq]
  refine SizeOK.pair_iff.mpr ⟨?_,SizeOK.pair_iff.mpr
    ⟨SizeOK.pair_iff.mpr ⟨?_,hw.widen (by omega)⟩,add_live hn ht⟩⟩
  · apply SizeOK.list_iff.mpr
    refine ⟨by rw [List.length_ofFn]; omega, ?_⟩
    intro i hi
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hi
    exact ((Method.readVector (current s).ranks v).isLt).trans_le (Nat.le_add_left _ _)
  · have : fuel s < m := SizeOK.nat_iff.mp hf
    apply SizeOK.nat_iff.mpr
    omega

def envelope : Envelope where
  eval m i := m+i*m
  mono hm hi := Nat.add_le_add hm (Nat.mul_le_mul hi hm)
  covers _ _ := Nat.le_add_right _ _
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    infer_instance

def live (price : State → Nat) : IterationBound (Kernel.call step price) where
  cap := envelope
  inv m k s := width s < m ∧ SizeOK (m+k*m) s
  start := by
    intro m s hs
    have hn := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hs).2).1
    exact ⟨SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hn).2).1,
      by simpa using hs⟩
  step := by
    intro m k s y j h hr
    rw [hr.1]
    refine ⟨h.1, (step_live h.2).widen ?_⟩
    have := h.1
    rw [Nat.succ_mul]
    omega
  fits := by intro m k s _ hs; exact hs.2

end BlockFlow.Impl.Hierarchy.SuffixWords
