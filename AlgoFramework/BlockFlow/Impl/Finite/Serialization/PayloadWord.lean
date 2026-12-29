import BlockFlow.Impl.Finite.Serialization.PayloadWordsBounds
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! Word target for every actual sparse payload field. The four
numeric traversals allocate their respective output arrays, while
the row and column length vectors and column keys are retained. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open MachineKit.Control

attribute [charge_atom] work

def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 10000000 in
-- Check four batch traversals with the retained sparse structure and stackless division.
set_option synthInstance.maxSize 4096 in
-- Each traversal has a packed layout for its own record type and the retained arrays.
set_option synthInstance.maxHeartbeats 2000000 in
-- Resolve all source and destination array layouts.
noncomputable def code := compile_invariant_region(tree)

set_option synthInstance.maxSize 4096 in
-- Retain the same full input and output layouts for composition.
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

set_option synthInstance.maxSize 4096 in
-- The public input has several independently packed arrays.
set_option maxHeartbeats 3000000 in
-- Publish the whole sparse conversion with its loader and writer.
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Finite.Serialization.PayloadWords
