import Engine.Scope
import MachineKit.Pass

/-! Realize private storage scopes by releasing the trailing arena blocks. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {limit : Nat}

/-- Truncation to the original number of blocks preserves the leading
output when its layout owns exactly that number of blocks. -/
theorem Resident.releaseScope {W V : Nat} {x : A} {y : B} {extra : C} {st last : State}
    (start : Resident limit W x st) (finish : Resident limit V (y, extra) last)
    (same : count (A := A) = count (A := B)) :
    Resident limit V y { last with heap := last.heap.take st.heap.length } := by
  have hn : st.heap.length = (arrays y).length := by
    rw [start.heap, Layout.blocks, Layout.blocks, same]
  have hh : last.heap.take st.heap.length = arrays y := by
    rw [hn, finish.heap]
    exact List.take_append_length
  refine ⟨finish.room, finish.input, finish.output, hh, ?_, ?_, ?_, ?_⟩
  · change (last.heap.take st.heap.length).length < V
    rw [List.length_take]
    exact (Nat.min_le_right _ _).trans_lt finish.space
  · intro a ha n hword
    exact finish.bounded a (List.mem_of_mem_take ha) n hword
  · intro v hv
    exact finish.fits v (List.mem_append_left (fields extra) hv)
  · intro i hi
    have hspan : Span 0 (fields y ++ fields extra) last.env := by
      change Span 0 (fields (y, extra)) last.env
      intro j hj
      simpa only [Nat.zero_add] using finish.values j hj
    simpa only [Nat.zero_add] using (Span.append.mp hspan).1 i hi

/-- The target arena automatically releases all trailing private blocks. -/
def Pass.scope {q : Kernel A (B × C)} (body : Pass q limit)
    (same : count (A := A) = count (A := B)) : Pass (Kernel.scope q) limit where
  stmt := .withArena body.stmt
  formed := body.formed
  factor := max 1 body.factor
  range := body.range
  sound := by
    intro W x y k st h hs
    obtain ⟨extra, j, hbody, rfl⟩ := h
    obtain ⟨last, steps, he, hr, hc⟩ := body.sound hbody hs
    have le := body.range.mono (Nat.le_refl W) (Nat.le_add_right j 1)
    refine ⟨_, steps + 1, Exec.withArena (widen_exec he le),
      (hs.releaseScope hr same).widen le, ?_⟩
    have hcost := hc.trans (Nat.mul_le_mul_right j (le_max_right 1 body.factor))
    have hfixed : 1 ≤ max 1 body.factor := le_max_left _ _
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The same scoped release for cap-preserving code. -/
def Compiled.scope {q : Kernel A (B × C)} (body : Compiled q limit)
    (same : count (A := A) = count (A := B)) : Compiled (Kernel.scope q) limit where
  stmt := .withArena body.stmt
  formed := body.formed
  factor := max 1 body.factor
  sound := by
    intro W x y k st h hs
    obtain ⟨extra, j, hbody, rfl⟩ := h
    obtain ⟨last, steps, he, hr, hc⟩ := body.sound hbody hs
    refine ⟨_, steps + 1, Exec.withArena he, hs.releaseScope hr same, ?_⟩
    have hcost := hc.trans (Nat.mul_le_mul_right j (le_max_right 1 body.factor))
    have hfixed : 1 ≤ max 1 body.factor := le_max_left _ _
    rw [Nat.mul_add, Nat.mul_one]
    omega

end MachineKit.Control
