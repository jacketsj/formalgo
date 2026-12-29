import BlockFlow.MaxFlow.Bridge.WideCertificate
import BlockFlow.Algo.WordRAMFlow

/-! # Installed portable source program

The concrete packed fair provider supplies both replay and the
uniform node price needed for the physical controller. Thus the
full graph, numerical search and verifier yield the funded source
certificate without any remaining provider premise.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Engine Formalgo Formalgo.Lib.IR

/-- A fixed natural program with its actual sparse resource charge.
Its funded inputs and exact output relation are those of the public
word machine. -/
-- Sketch: Apply the generic portable certificate to the installed
-- search, preserving the explicit public verifier at the boundary.
theorem installed_portable :
    ∃ (p : Prog) (budget : Raw → ℕ), MachineKit.Portable.Certificate p
      ⟨fun (x : Raw) (y : Return.Output) => y = output call x⟩ budget ∧
      ∀ a : ℕ, ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
        budget (funded P a xs) + 1 ≤ C * (P.m + 1) * (Pack.labelBits P + 1) ^ d :=
  portable_funded search priced

end BlockFlow.MaxFlow.WordFlow.Installed
