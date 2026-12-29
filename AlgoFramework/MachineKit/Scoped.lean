import MachineKit.Workspace
import MachineKit.Pass

/-! A scoped allocation is stable in numeric range. A growing body supplies
the envelope for the whole arena, with all executions widened to that cap. -/
namespace MachineKit.Control.Pass
open Engine Formalgo.Lib.IR Layout

variable {A B : Type} [Layout A] [Layout B] {limit : Nat}

/-- Scope a fresh array around a pass without increasing its growth envelope. -/
def localArray {f g : A → Nat} {p : Kernel (A × List Nat) (B × List Nat)}
    (len : Scalar (ready A limit) f) (init : Scalar (ready A limit) g)
    (body : Pass p limit) (same : count (A := A) = count (A := B))
    (space : count (A := A) ≤ limit) : Pass (Kernel.localArray f g p) limit where
  stmt := .withArena (.seq (Workspace.allocate (width (A := A)) len.expr init.expr) body.stmt)
  formed := ⟨Workspace.allocate_formed .., body.formed⟩
  factor := max 6 body.factor
  range := body.range
  sound := by
    intro W x y total st hr hs
    obtain ⟨ys, k, hbody, rfl⟩ := hr
    obtain ⟨mid, ha, hm⟩ := Workspace.allocate_sound len init space hs
    obtain ⟨last, steps, hb, hl, hcost⟩ := body.sound hbody hm
    have hle := body.range.mono (show W ≤ W from le_rfl) (Nat.le_add_left k (f x + 1))
    have hw := (body.range.covers W k).trans hle
    refine ⟨_, f x + 5 + steps + 1,
      Exec.withArena (Exec.seq (widen_exec ha hw) (widen_exec hb hle)),
      Workspace.release (hs.widen hw) (hl.widen hle) same, ?_⟩
    have hfixed : 6 ≤ max 6 body.factor := le_max_left _ _
    have hpos : 1 ≤ max 6 body.factor := (by decide : 1 ≤ 6).trans hfixed
    have hpay : f x ≤ max 6 body.factor * f x := by
      simpa using Nat.mul_le_mul_right (f x) hpos
    have hstep := hcost.trans (Nat.mul_le_mul_right k (le_max_right 6 body.factor))
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

end MachineKit.Control.Pass
