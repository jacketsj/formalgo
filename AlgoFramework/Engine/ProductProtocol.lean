import Engine.Protocol
import Mathlib.Logic.Function.Basic

/-! The product of independent mathematical interfaces. Addressing one
object leaves all other logical states unchanged. -/
namespace Engine

namespace Protocol
variable {K I O M : Type} [DecidableEq K]

/-- The product of independently initialized protocols, addressed by key. -/
def each (spec : K → Protocol I O M) : Protocol (K × I) O (K → M) where
  initial k := (spec k).initial
  step req m o n := ∃ next, (spec req.1).step req.2 (m req.1) o next ∧
    n = Function.update m req.1 next

omit [DecidableEq K] in
/-- Admissibility is local to the addressed object. -/
def eachLegal (legal : K → M → I → Prop) (m : K → M) (req : K × I) : Prop :=
  legal req.1 (m req.1) req.2

omit [DecidableEq K] in
/-- A bounded table additionally requires each addressed key to fit. -/
def eachWithin (index : K → Nat) (capacity : Nat) (legal : K → M → I → Prop)
    (m : K → M) (req : K × I) : Prop :=
  index req.1 < capacity ∧ eachLegal legal m req

end Protocol

namespace Protocol

variable {K I O M N : Type} [DecidableEq K]

/-- Each key can use its own representation relation. -/
theorem each_refines {a : K → Protocol I O M} {b : K → Protocol I O N}
    (h : ∀ k, (a k).Refines (b k)) : (each a).Refines (each b) := by
  refine ⟨fun s t => ∀ k, (h k).choose (s k) (t k),
    fun k => (h k).choose_spec.1, ?_⟩
  rintro ⟨k, i⟩ s t o _ rel ⟨m, hm, rfl⟩
  obtain ⟨n, hn, next⟩ := (h k).choose_spec.2 i _ _ o m (rel k) hm
  refine ⟨Function.update t k n, ⟨n, hn, rfl⟩, ?_⟩
  intro j
  by_cases hj : j = k
  · subst j
    simpa using next
  · simpa [Function.update_of_ne hj] using rel j

end Protocol
end Engine
