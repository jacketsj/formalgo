import MachineKit.MobileLoop
import MachineKit.MobileAssign
import MachineKit.Rearrange
import MachineKit.Expansion
import Engine.Workspace
import Engine.Allocate

namespace MachineKit.Control
open Engine Layout Handles

/-- A temporary array has the lifetime of the body. The extra cost of
retiring it is absorbed by the allocation's positive charge. -/
def Mobile.localArray {A B : Type} [Layout A] [Layout B] {limit : Nat}
    {len init : A → Nat} {p : Kernel (A × List Nat) (B × List Nat)}
    (start : Mobile (Kernel.allocate len init) limit) (body : Mobile p limit)
    (same : count (A := A) = count (A := B)) :
    Mobile (Kernel.localArray len init p) limit :=
  let all := (start.thenDo body).scope same
  { stmt := all.stmt
    formed := all.formed
    factor := all.factor * 2
    range := all.range.scale 2
    sound := by
      intro W x y k st h resident
      obtain ⟨extra,j,run,rfl⟩ := h
      have H : (Kernel.scope ((Kernel.allocate len init).thenDo p)).run x y
          (len x + 1 + j + 1) :=
        ⟨extra,_,⟨_,_,_,Kernel.allocate_correct _ _ _,run,rfl⟩,rfl⟩
      obtain ⟨r,m,exec,view,work⟩ := all.sound H resident
      have le : all.range.eval W (len x + 1 + j + 1) ≤
          (all.range.scale 2).eval W (len x + 1 + j) := all.range.mono le_rfl (by omega)
      refine ⟨r,m,exec.widen le,view.widen le,?_⟩
      rw [Nat.mul_assoc]
      exact work.trans (Nat.mul_le_mul_left _ (by omega)) }

end MachineKit.Control
