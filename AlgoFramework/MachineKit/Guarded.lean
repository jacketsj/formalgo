import MachineKit.Testing
import Engine.Computes

/-! A loop body only runs at states satisfying its guard. Restricting the
mathematical body to those states can supply a tighter drift invariant
without changing the concrete statements of the body or the loop. -/
namespace Engine.Kernel
variable {A : Type} {p : Kernel A A}

/-- Restrict a body's runs to inputs permitted by the loop guard. -/
def during (g : A → Prop) (p : Kernel A A) : Kernel A A where
  run x y k := g x ∧ p.run x y k

theorem Computes.during {u : A → A} (h : p.Computes u) (g : A → Prop) (v : A → A)
    (eq : ∀ x, g x → u x = v x) : (Kernel.during g p).Computes v :=
  ⟨fun hr => (h.eq hr.2).trans (eq _ hr.1)⟩

/-- Every actual loop iteration already carries the needed guard fact. -/
theorem Repeat.during {g : A → Prop} {x y : A} {k : Nat} (h : Repeat g p x y k) :
    Repeat g (Kernel.during g p) x y k := by
  induction h with
  | stop hg => exact .stop hg
  | step hg hb _ ih => exact .step hg ⟨hg, hb⟩ ih

end Engine.Kernel

namespace MachineKit.Control.Pass
open Engine

variable {A : Type} [Layout A] {limit : Nat} {p : Kernel A A}

/-- A compiled body can run with the more restrictive mathematical
specification at exactly the same cost and cap. -/
def during (body : Pass p limit) (g : A → Prop) : Pass (Kernel.during g p) limit where
  stmt := body.stmt
  formed := body.formed
  factor := body.factor
  range := body.range
  sound h hr := body.sound h.2 hr

private def fromDuringLoop {g : A → Prop} (c : Pass (Kernel.loop g (Kernel.during g p)) limit) :
    Pass (Kernel.loop g p) limit where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  range := c.range
  sound h hr := c.sound (Kernel.Repeat.during h) hr

/-- Compile a loop using a drift proof valid only when its guard holds. -/
def loopDuring {g : A → Prop} (test : Guard g (ready A limit))
    (body : Pass p limit) (d : Drift (Kernel.during g p)) : Pass (Kernel.loop g p) limit :=
  fromDuringLoop (Pass.loopDrift test (body.during g) d)

/-- The same guard restriction for a statement-based binary test. -/
def loopByDuring {g : A → Prop} {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1)
    (c : Pass p limit) (d : Drift (Kernel.during g p)) : Pass (Kernel.loop g p) limit :=
  fromDuringLoop (Pass.loopByDrift test iff binary (c.during g) d)

end MachineKit.Control.Pass
