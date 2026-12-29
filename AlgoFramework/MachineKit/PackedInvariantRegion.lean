import MachineKit.QuoteInvariantProgram
import MachineKit.QuoteRecords

/-! Reuse the ordinary compiler's checked internal record and
constructor representation in a retained invariant-guided
region. Its public endpoint layouts are already primitive,
so the internal recoding is an exact work-preserving expansion.
This handles local Boolean decisions without a new scalar opcode. -/
namespace Engine.Kernel.Recode

-- Sketch: The checked internal recoding preserves the complete
-- run when both public views are identity, including its work.
theorem expansion {A B : Type} {p q : Kernel A B} (h : Recode id id p q) : Expansion p q 1 where
  run := by
    intro x y k r
    exact ⟨k,h.run r,by simp⟩

end Engine.Kernel.Recode

namespace MachineKit.Control
open Engine

/-- Convert the already checked internal representation into
an expansion node whose source still has the caller's layout. -/
def packedTree {A B : Type} {p q : Kernel A B} (h : Kernel.Recode id id p q) : InvariantProgram p :=
  .expand h.expansion (.infer _)

namespace Quote
open Lean Meta Elab Term

/-- The existing structural packing pass identifies only the
private nonprimitive types. If both external layouts remain
unchanged, the resulting checked recoding can be cached and
lifted like any other invariant program. -/
elab "packed_invariant_tree" "(" p:term ")" : term => do
  let src ← Term.elabTerm p none
  Term.synthesizeSyntheticMVarsNoPostponing
  let src ← instantiateMVars src
  let result ← withOptions (MachineKit.nativeDivision.set · true) do
    if let some recode ← Packing.region? src then
      mkAppM ``packedTree #[recode]
    else mkAppM ``InvariantProgram.infer #[src]
  check result
  return result

end Quote
end MachineKit.Control
