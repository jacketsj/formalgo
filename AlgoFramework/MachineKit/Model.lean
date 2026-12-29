import MachineKit.Source
import Formalgo.Core.IOSpec

/-!
# Mathematical contracts, independent of instructions and time models

LLM-generated; not checked by a human.
-/

namespace MachineKit
open Formalgo

def spec (f : Update) : IOSpec Input (List ℕ) :=
  ⟨fun p y => y = run f p⟩

def rows (f : ℕ → ℕ → ℕ) : IOSpec Requests ℕ :=
  ⟨fun xs y => y = xs.foldl (fun z p => z + f p.1 p.2) 0⟩

def scalar {V : Type} (f : V → V → V) : IOSpec (V × V) V :=
  ⟨fun p y => y = f p.1 p.2⟩

variable {I O : Type*}

/-- Every valid output of the implementation meets the stated contract. -/
def Refines (impl goal : IOSpec I O) : Prop :=
  ∀ i o, impl.valid i o → goal.valid i o

theorem Refines.trans {a b c : IOSpec I O} (ab : Refines a b) (bc : Refines b c) :
    Refines a c := fun i o h => bc i o (ab i o h)

theorem refines_of_correct {f : Update} {goal : IOSpec Input (List ℕ)}
    (h : ∀ i, goal.valid i (run f i)) : Refines (spec f) goal :=
  fun i _ e => (show _ = run f i from e).symm ▸ h i

end MachineKit
