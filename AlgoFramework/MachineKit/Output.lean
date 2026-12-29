import MachineKit.Products

/-! An output observation writes encoded data from a resident state,
preserving that state for subsequent observations. -/

namespace MachineKit.Control
open Formalgo.Lib.IR Layout

structure Output {S B : Type} [Layout S] [Formalgo.Code B Nat]
    (limit : Nat) (f : S → B) where
  stmt : Stmt
  formed : stmt.wfCalls []
  factor : Nat
  sound : ∀ {W x st}, Resident limit W x {st with outStream := []} →
    ∃ out k, Exec [] W stmt st out k ∧ k ≤ factor * (heapWords st.heap + 1) ∧
      out.inStream = st.inStream ∧ out.outStream = st.outStream ++ words (f x) ∧
      Resident limit W x {out with outStream := []}

private theorem Slice.heapWords_le {d : Nat} {part whole : FullHeap}
    (h : Slice d part whole) : heapWords part ≤ heapWords whole := by
  obtain ⟨l, r, _, rfl⟩ := h
  simp only [heapWords, List.map_append, List.sum_append]
  omega

variable {S B C : Type} [Layout S] [Formalgo.Code B Nat] [Formalgo.Code C Nat]
  {limit : Nat} {f : S → B} {g : S → C}

/-- Observe a field using its ordinary writer, with all live fields
below the writer's scratch boundary. -/
def Field.output [Layout B] [w : Writer B] (r : Field (ready S limit) f) :
    Output limit f :=
  let t := width (A := S) + r.pos + width (A := B)
  { stmt := w.write r.pos r.block t
    formed := w.formed _ _ _
    factor := w.factor
    sound := by
      intro W x st hr
      have hslice := r.buffers hr
      have hwords := r.words hr
      have hfits := r.fits hr
      obtain ⟨out, k, he, hk, hi, ho, hh, frame⟩ :=
        w.sound (st := st) (t := t) (x := f x) hr.one hr.space hr.bounded
          (by dsimp [t]; omega) hwords hfits hslice
      refine ⟨out, k, he, hk.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right hslice.heapWords_le 1)), hi, ho, ?_⟩
      refine ⟨hr.room, hi.trans hr.input, rfl, hh.trans hr.heap, ?_, ?_, hr.fits, ?_⟩
      · change out.heap.length < W
        rw [hh]
        exact hr.space
      · change Bounded W out.heap
        rw [hh]
        exact hr.bounded
      · intro i h
        refine (frame i ?_).trans (hr.values i h)
        rw [length] at h
        dsimp [t]
        omega }

/-- Observe a natural value directly without allocating a local field. -/
def Scalar.output {f : S → Nat} (r : Scalar (ready S limit) f) : Output limit f where
  stmt := .writeOut r.expr
  formed := trivial
  factor := 1
  sound := by
    intro W x st hr
    let out := { st with outStream := st.outStream ++ [f x] }
    have he := r.sound hr
    have h : Exec [] W (.writeOut r.expr) st out 1 := Exec.writeOut st he
    refine ⟨out, 1, h, ?_, rfl, rfl, hr⟩
    simp

namespace Output

/-- The product encoding concatenates the independently observed outputs. -/
def pair (a : Output limit f) (b : Output limit g) :
    Output limit (fun x => (f x, g x)) where
  stmt := .seq a.stmt b.stmt
  formed := ⟨a.formed, b.formed⟩
  factor := a.factor + b.factor
  sound := by
    intro W x st hr
    obtain ⟨mid, i, hi, hc, hinput, hout, hs⟩ := a.sound hr
    obtain ⟨out, j, hj, hd, hi', ho', ht⟩ := b.sound hs
    have hh : mid.heap = st.heap := hs.heap.trans hr.heap.symm
    rw [hh] at hd
    refine ⟨out, i + j, Exec.seq hi hj, ?_, hi'.trans hinput, ?_, ht⟩
    · rw [Nat.add_mul]
      exact Nat.add_le_add hc hd
    · change out.outStream = st.outStream ++ (words (f x) ++ words (g x))
      rw [ho', hout, List.append_assoc]

end Output
end MachineKit.Control
