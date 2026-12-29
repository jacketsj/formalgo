import MachineKit.HandleRoute

/-! # State outside a routed scope

The handle layer uses the translated registers, scratch and the
address image. A caller can save finite scalar data in temporary
registers and retain blocks outside that image during the call.
-/

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

structure PreservedFrame (n : Nat) (a b : State) : Prop extends Frame a b where
  saved : ∀ i, b.env (tmp i) = a.env (tmp i)
  hidden : ∀ i, i < a.heap.length → (∀ j, address n a.env j ≠ i) →
    b.heap[i]? = a.heap[i]?

namespace PreservedFrame

variable {n : Nat} {a b c : State}

theorem refl (a : State) : PreservedFrame n a a :=
  ⟨.refl _,fun _ => rfl,fun _ _ _ => rfl⟩

-- Sketch: Each hidden block stays in range and the address image
-- is the same at the next boundary.
theorem trans (h : PreservedFrame n a b) (k : PreservedFrame n b c) : PreservedFrame n a c := by
  refine ⟨h.toFrame.trans k.toFrame,fun i => (k.saved i).trans (h.saved i),?_⟩
  intro i hi ha
  have hb : i < b.heap.length :=
    (List.getElem?_eq_some_iff.mp ((h.hidden i hi ha).trans (List.getElem?_eq_getElem hi))).choose
  have he : ∀ j, address n b.env j ≠ i := by rw [h.toFrame.same]; exact ha
  exact (k.hidden i hb he).trans (h.hidden i hi ha)

theorem setReg (t : State) (i v : Nat) :
    PreservedFrame n t {t with env := t.env.set (reg i) v} := by
  refine ⟨Frame.setReg ..,?_,fun _ _ _ => rfl⟩
  intro j
  simp [Env.set,tmp,reg,show 4*j+2 ≠ 4*i by omega]

theorem setScratch (t : State) (v : Nat) :
    PreservedFrame n t {t with env := t.env.set scratch v} := by
  refine ⟨Frame.setScratch ..,?_,fun _ _ _ => rfl⟩
  intro j
  simp [Env.set,tmp,scratch,show 4*j+2 ≠ 7 by omega]

theorem env (h : PreservedFrame n a b) (he : c.env = b.env) : Frame a c := by
  constructor
  · rw [he,h.offset]
  · intro i
    rw [he,h.pointers]

theorem keep (h : PreservedFrame n a b) (he : c.env = b.env) (hh : c.heap = b.heap) :
    PreservedFrame n a c :=
  ⟨h.env he,fun i => he ▸ h.saved i,by rw [hh]; exact h.hidden⟩

theorem take (h : PreservedFrame n a b) :
    PreservedFrame n a {b with heap := b.heap.take a.heap.length} := by
  refine ⟨h.env rfl,h.saved,?_⟩
  intro i hi ha
  simpa [List.getElem?_take,hi] using h.hidden i hi ha

theorem alloc (a : State) (v : Nat) (xs : Array Nat) :
    PreservedFrame n a {a with env := a.env.set scratch v, heap := a.heap ++ [xs]} := by
  have h := setScratch (n := n) a v
  refine ⟨h.env rfl,h.saved,?_⟩
  intro i hi _
  exact List.getElem?_append_left hi

theorem store (a : State) (v j : Nat) (xs : Array Nat) :
    PreservedFrame n a {a with
      env := a.env.set scratch v
      heap := a.heap.set (address n a.env j) xs} := by
  have h := setScratch (n := n) a v
  refine ⟨h.env rfl,h.saved,?_⟩
  intro i hi ha
  simp [List.getElem?_set,ha j,Ne.symm (ha j)]

end PreservedFrame
end MachineKit.Control.Handles
