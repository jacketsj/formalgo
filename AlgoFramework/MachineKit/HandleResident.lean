import MachineKit.HandleRegion
import MachineKit.Mobile
import MachineKit.Spans

/-! # Typed inputs and outputs for nested handle programs

The input view forgets trailing columns. The result appends those
same columns to the output layout, including when either layout is empty.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR Layout

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
  {W limit : Nat} {s u : State} {x : A} {y : B} {c : C}

theorem fits_env (h : Resident limit W x s) (i : Nat) (hi : i < width (A := A)) :
    s.env i < W := by
  rw [h.values i (by simpa using hi)]
  exact h.fits _ (List.getElem_mem ..)

theorem front (h : Resident limit W (x,c) s) :
    Resident limit W x (localState s (width (A := A)) (count (A := A))) := by
  have full : s.heap = arrays x ++ arrays c := h.heap
  have ht : s.heap.take (count (A := A)) = arrays x := by
    simpa only [blocks] using (show s.heap.take (arrays x).length = arrays x by
      rw [full,List.take_left])
  refine ⟨h.room,h.input,h.output,ht,?_,?_,?_,?_⟩
  · simp only [localState,List.length_take]
    exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) h.space
  · intro a ha
    apply h.bounded a
    exact List.mem_of_mem_take ha
  · intro v hv
    exact h.fits _ (List.mem_append_left _ hv)
  · intro i hi
    have h' := h.values i (show i < (fields x ++ fields c).length by simp at hi ⊢; omega)
    simp only [fields, List.getElem_append_left hi] at h'
    simp [localState,inherits,show i < width (A := A) by simpa using hi,h']

theorem resident_joined (h : Resident limit W (x,c) s) (g : Resident limit W y u)
    (r : State) (room : count (A := B) + count (A := C) < W) :
    Resident limit W (y,c) (joined s u r (width (A := A)) (width (A := B))
      (width (A := C)) (count (A := A))) := by
  have full : s.heap = arrays x ++ arrays c := h.heap
  have ht : s.heap.drop (count (A := A)) = arrays c := by
    simpa only [blocks] using (show s.heap.drop (arrays x).length = arrays c by
      rw [full,List.drop_left])
  refine ⟨g.room,g.input,g.output,?_,?_,?_,?_,?_⟩
  · simp only [joined,g.heap,ht]
    rfl
  · simpa only [joined,g.heap,ht,List.length_append,blocks] using room
  · intro a ha
    simp only [joined,ht,List.mem_append] at ha
    rcases ha with ha | ha
    · exact g.bounded _ ha
    · exact h.bounded _ (by rw [full]; exact List.mem_append_right _ ha)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact g.fits v hv
    · exact h.fits v (List.mem_append_right _ hv)
  · have span : Span 0 (fields x ++ fields c) s.env := by
      intro i hi
      rw [Nat.zero_add]
      exact h.values i hi
    have tail := (Span.append.mp span).2
    simp only [length,Nat.zero_add] at tail
    suffices goal : Span 0 (fields y ++ fields c)
        (restored s u r (width (A := A)) (width (A := B)) (width (A := C))) by
      intro i hi
      have eq := goal i hi
      rw [Nat.zero_add] at eq
      exact eq
    apply Span.append.mpr
    constructor
    · intro i hi
      have hi' : i < width (A := B) := by simpa using hi
      rw [Nat.zero_add,restored,outside (by intros; omega)]
      exact (inside (dst := id) Function.injective_id hi').trans (g.values i hi)
    · rw [length,Nat.zero_add]
      intro i hi
      have hi' : i < width (A := C) := by simpa using hi
      unfold restored
      rw [inside (fun _ _ h => Nat.add_left_cancel h) hi']
      exact tail i hi

end MachineKit.Control.Handles.Isolation
