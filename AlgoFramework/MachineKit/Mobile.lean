import MachineKit.HandleBoundary
import MachineKit.Pass
import MachineKit.Scope

/-! Block handles are local to this implementation of a kernel. Direct
implementations can be lifted at any boundary. Clients keep exactly the
same state types, mathematical specifications and pricing rules. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout Handles

/-- A pass whose result can replace or reorder the incoming blocks. -/
structure Mobile {A B : Type} [Layout A] [Layout B] (p : Kernel A B) (limit : Nat) where
  stmt : Stmt
  formed : stmt.wfCalls []
  factor : Nat
  range : Envelope
  sound : ∀ {W x y k st}, p.run x y k → Resident limit W x st →
    ∃ out steps, Run (range.eval W k) stmt st out steps ∧
      Resident limit (range.eval W k) y out ∧ steps ≤ factor * k

namespace Mobile
variable {A B C : Type} [Layout A] [Layout B] [Layout C] {limit : Nat}
  {p : Kernel A B}

def lift (a : Pass p limit) : Mobile p limit where
  stmt := adapt (count (A := A)) (count (A := B)) a.stmt
  formed := adapt_formed ..
  factor := overhead (count (A := A)) (count (A := B)) * a.factor
  range := a.range
  sound := by
    intro W x y k st h hr
    obtain ⟨out,j,run,last,work⟩ := a.sound h hr
    refine ⟨out,_,Run.direct run ?_ ?_,last,?_⟩
    · rw [hr.heap, blocks]
    · rw [last.heap, blocks]
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ work

def thenDo {q : Kernel B C} (a : Mobile p limit) (b : Mobile q limit) :
    Mobile (p.thenDo q) limit where
  stmt := .seq a.stmt b.stmt
  formed := ⟨a.formed, b.formed⟩
  factor := max a.factor b.factor
  range := a.range.thenDo b.range
  sound := by
    intro W x z k st h hr
    obtain ⟨y, i, j, hp, hq, rfl⟩ := h
    obtain ⟨mid, m, hm, hs, hmc⟩ := a.sound hp hr
    obtain ⟨out, n, hn, ht, hnd⟩ := b.sound hq hs
    have hle : b.range.eval (a.range.eval W i) j ≤
        (a.range.thenDo b.range).eval W (i + j) :=
      b.range.mono (a.range.mono le_rfl (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    have hmid := (b.range.covers (a.range.eval W i) j).trans hle
    refine ⟨out, m + n, Run.seq (hm.widen hmid) (hn.widen hle),
      ht.widen hle, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (hmc.trans (Nat.mul_le_mul_right i (le_max_left _ _)))
      (hnd.trans (Nat.mul_le_mul_right j (le_max_right _ _)))

/-- Retire the trailing blocks by deleting their handles. No live block
needs to be moved back to its old position. -/
def scope {q : Kernel A (B × C)} (body : Mobile q limit)
    (same : count (A := A) = count (A := B)) : Mobile (Kernel.scope q) limit where
  stmt := .seq body.stmt (shuffle (count (A := B × C)) (count (A := B × C))
    (List.range (count (A := B))))
  formed := ⟨body.formed,shuffle_formed ..⟩
  factor := max (2 * count (A := B) + 3) body.factor
  range := body.range
  sound := by
    intro W x y k st h hs
    obtain ⟨extra,j,hbody,rfl⟩ := h
    obtain ⟨last,steps,he,hr,hc⟩ := body.sound hbody hs
    have size : st.heap.length = count (A := B) := by rw [hs.heap, blocks, same]
    have lastSize : last.heap.length = count (A := B × C) := by rw [hr.heap, blocks]
    have enough : st.heap.length ≤ last.heap.length := by
      rw [lastSize, size]
      exact Nat.le_add_right _ _
    have le := body.range.mono (le_refl W) (Nat.le_add_right j 1)
    have trim := Run.select (W := body.range.eval W j)
      (s := last) (Selection.take _ _ enough) lastSize
    rw [List.length_range] at trim
    rw [← size] at *
    refine ⟨_,_,(he.seq trim).widen le,(hs.releaseScope hr same).widen le,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (le_max_right _ _))) (le_max_left _ _)

end Mobile
end MachineKit.Control
