import MachineKit.Monotone

/-! A local block reference is independent of the order of allocations.
The first n visible blocks have individual addresses. Blocks allocated
by a subprogram occupy a consecutive suffix until the next boundary.
Source registers, addresses and scratch registers are disjoint. -/

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

def reg (i : Nat) : Var := 4*i
def ptr (i : Nat) : Var := 4*i + 1
def tmp (i : Nat) : Var := 4*i + 2
def gap : Var := 3
def scratch : Var := 7

/-- Translate a block number. The gap counts retired blocks in the real heap. -/
def address (n : Nat) (e : Env) (b : Nat) :=
  if b < n then e (ptr b) else b + e gap

/-- Physical blocks not named by the logical state are private. -/
structure View (n : Nat) (s t : State) : Prop where
  vars : ∀ i, t.env (reg i) = s.env i
  input : t.inStream = s.inStream
  output : t.outStream = s.outStream
  base : n ≤ s.heap.length
  size : t.heap.length = s.heap.length + t.env gap
  unique : Function.Injective (address n t.env)
  block : ∀ b, t.heap[address n t.env b]? = s.heap[b]?

/-- Translating a raw command preserves the addresses of its input blocks. -/
structure Frame (a b : State) : Prop where
  offset : b.env gap = a.env gap
  pointers : ∀ i, b.env (ptr i) = a.env (ptr i)

variable {a b c s t : State} {n : Nat}

theorem Frame.refl (a : State) : Frame a a := ⟨rfl, fun _ => rfl⟩

theorem Frame.trans (h : Frame a b) (k : Frame b c) : Frame a c :=
  ⟨k.offset.trans h.offset, fun i => (k.pointers i).trans (h.pointers i)⟩

theorem Frame.same (h : Frame a b) (n : Nat) : address n b.env = address n a.env := by
  funext i
  simp [address, h.offset, h.pointers]

theorem Frame.setReg (t : State) (i v : Nat) :
    Frame t { t with env := t.env.set (reg i) v } := by
  constructor
  · simp [Env.set, reg, gap, show 3 ≠ 4*i by omega]
  · intro j
    simp [Env.set, reg, ptr, show 4*j+1 ≠ 4*i by omega]

theorem Frame.setScratch (t : State) (v : Nat) :
    Frame t { t with env := t.env.set scratch v } := by
  constructor
  · rfl
  · intro j
    simp [Env.set, scratch, ptr, show 4*j+1 ≠ 7 by omega]

theorem View.setReg (h : View n s t) (i v : Nat) :
    View n { s with env := s.env.set i v } { t with env := t.env.set (reg i) v } := by
  have f := Frame.setReg t i v
  refine ⟨?_,h.input,h.output,h.base,?_,?_,?_⟩
  · intro j
    simp [Env.set, reg, show t.env (4*j) = s.env j from h.vars j, show 4*j = 4*i ↔ j = i by omega]
  · rw [f.offset]
    exact h.size
  · rw [f.same]
    exact h.unique
  · rw [f.same]
    exact h.block

theorem View.setScratch (h : View n s t) (v : Nat) :
    View n s { t with env := t.env.set scratch v } := by
  have f := Frame.setScratch t v
  refine ⟨?_,h.input,h.output,h.base,?_,?_,?_⟩
  · intro j
    simp [Env.set, reg, scratch, show 4*j ≠ 7 by omega, show t.env (4*j) = s.env j from h.vars j]
  · rw [f.offset]
    exact h.size
  · rw [f.same]
    exact h.unique
  · rw [f.same]
    exact h.block

theorem View.address_lt (h : View n s t) {i : Nat} (hi : i < s.heap.length) :
    address n t.env i < t.heap.length := by
  by_contra! bad
  have hnone := List.getElem?_eq_none (l := t.heap) bad
  rw [h.block, List.getElem?_eq_getElem hi] at hnone
  contradiction

theorem View.initial (xs : List Nat) :
    View 0 ⟨Env.empty, [], xs, []⟩ ⟨Env.empty, [], xs, []⟩ := by
  refine ⟨fun _ => rfl, rfl, rfl, le_rfl, rfl, ?_, fun _ => rfl⟩
  intro i j h
  simpa [address, Env.empty] using h

end MachineKit.Control.Handles
