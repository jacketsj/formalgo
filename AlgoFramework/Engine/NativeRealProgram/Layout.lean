import Engine.NativeRealProgram.Loop

/-! A concrete flat representation for the interpreter, with the same
eleven control cells followed by the bank and its packed code. This
initialization uses only natural addresses, original scalar inputs,
literal constants and explicit padding. -/

namespace Engine.NativeReal.RegisterProgram
open Formalgo

def bank (N : Nat) : Segment := ⟨11,N⟩

def stream (N : Nat) : Nat := 11+N

def header {N : Nat} (p : Program N) : List ℝ :=
  [(stream N : ℝ), ((stream N + 4*p.length : Nat) : ℝ), 1] ++ List.replicate 8 0

def inputWords {N : Nat} (p : Program N) (v : Fin N → ℝ) : List ℝ :=
  header p ++ List.ofFn v ++ words (bank N) p

theorem header_length {N : Nat} (p : Program N) : (header p).length = 11 := by
  simp [header]

theorem inputWords_length {N : Nat} (p : Program N) (v : Fin N → ℝ) :
    (inputWords p v).length = cells p := by
  simp [inputWords,header_length,words_length,cells,Nat.add_assoc] <;> rfl

def initialMemory {N : Nat} (p : Program N) (v : Fin N → ℝ) : Memory :=
  ⟨fun a => (inputWords p v).getD a 0⟩

theorem packed_of_words (s : Segment) (p : Nat) (is : Program s.length)
    (t : Memory) (h : ∀ a < 4*is.length, t.read (p+a) = (words s is).getD a 0) :
    Packed s p is t := by
  induction is generalizing p with
  | nil => trivial
  | cons i is ih =>
    refine ⟨?_,?_⟩
    · intro j
      rw [h _ (by simp; omega)]
      simp only [words,List.flatMap_cons,List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa using j.isLt),
        List.getElem?_eq_getElem (by simpa using j.isLt)]
      rw [List.getElem_ofFn]
      rfl
    · apply ih
      intro a ha
      rw [show p+4+a=p+(4+a) by omega,h _ (by simp; omega)]
      simp only [words,List.flatMap_cons,List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_ofFn,show 4+a-4=a by omega]

theorem initial_bank {N : Nat} (p : Program N) (v : Fin N → ℝ) :
    (bank N).Rep v (initialMemory p v) := by
  intro j
  change (inputWords p v).getD (11+j.val) 0 = v j
  simp only [inputWords,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [header_length])]
  simp only [header_length,show 11+j.val-11=j.val by omega]
  have hj : j.val < N := j.isLt
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using hj),
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj)]
  rw [List.getElem_ofFn]
  rfl

theorem initial_packed {N : Nat} (p : Program N) (v : Fin N → ℝ) :
    Packed (bank N) (stream N) p (initialMemory p v) := by
  apply packed_of_words
  intro a ha
  change (inputWords p v).getD (stream N+a) 0 = _
  simp only [inputWords,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [header_length,stream])]
  simp only [List.length_append,header_length,List.length_ofFn,stream,
    show 11+N+a-(11+N)=a by omega]

-- Sketch: The layout places the bank immediately after the controls
-- and the stream immediately after the bank, establishing all
-- disjointness obligations for the general interpreter.
theorem initial_runs {N : Nat} (p : Program N) (v : Fin N → ℝ) :
    ∃ u w, w ≤ 27*p.length+1 ∧ (code 0).Runs sem (initialMemory p v) u w ∧
      (bank N).Rep (run p v) u ∧
      PreservesOutside (initialMemory p v) u (fun a => a < 11+N) := by
  obtain ⟨u,w,hw,hr,hb,_,_,_,hf⟩ := runs 0 (stream N) (bank N) p v
    (initialMemory p v) (initial_bank p v) (by rfl) (by rfl) (by rfl)
    (initial_packed p v) (by
      intro a ha
      simp [Segment.contains,bank,reserved] at *
      omega) (by
      intro a ha _
      simp [stream,Segment.contains,bank,reserved] at *
      omega)
  refine ⟨u,w,hw,hr,hb,hf.mono ?_⟩
  intro a ha
  simp [reserved,Segment.contains,bank] at ha
  omega

end Engine.NativeReal.RegisterProgram
