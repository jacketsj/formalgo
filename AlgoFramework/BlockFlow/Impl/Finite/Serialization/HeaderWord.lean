import BlockFlow.Impl.Finite.Serialization.HeaderWordsBounds
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! Complete static header word target. The scalar calculations use
stackless division and capped powers, retaining the input payload
through a single frame. The header is available as a checked Mobile
region for composition with the retry program. -/

namespace BlockFlow.Impl.Finite.Serialization.HeaderWords
open MachineKit.Control

attribute [charge_atom] work

def tree : InvariantProgram plan.kernel := .infer _

set_option synthInstance.maxSize 4096 in
-- The retained scalar and array frame has many nested product fields.
set_option synthInstance.maxHeartbeats 2000000 in
-- Resolve its internal packed layout at every call boundary.
set_option maxHeartbeats 12000000 in
-- Check all parameter and threshold loops with the original sparse payload retained.
noncomputable def code := compile_invariant_region(tree)

set_option synthInstance.maxSize 4096 in
-- Reuse the same large input and output layouts in the cache.
set_option synthInstance.maxHeartbeats 2000000 in
-- Instantiate the retained source tree and its checked code.
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

set_option synthInstance.maxSize 4096 in
-- The complete public header carries several packed arrays.
set_option synthInstance.maxHeartbeats 2000000 in
-- Resolve their public input and output layouts.
set_option maxHeartbeats 2000000 in
-- Publish the packed header with its standard word loader and writer.
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Finite.Serialization.HeaderWords
