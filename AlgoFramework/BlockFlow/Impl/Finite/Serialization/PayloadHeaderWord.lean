import BlockFlow.Impl.Finite.Serialization.PayloadHeader

/-! Complete rational-payload-to-header machine service, reusing the
compiled static header region without intermediate reconstruction of
its arrays. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadHeader
open MachineKit.Control

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.infer prefixPlan.kernel) HeaderWords.cachedTree

set_option synthInstance.maxSize 4096 in
-- Both the raw sparse records and scalar configuration remain in the input layout.
set_option synthInstance.maxHeartbeats 3000000 in
-- Resolve the large retained source frame across the batch traversals.
set_option maxHeartbeats 20000000 in
-- Compile the payload traversals and reuse the checked header region.
noncomputable def code := compile_invariant_region(tree)

set_option synthInstance.maxSize 4096 in
-- Reuse the large input and output layouts of the compiled region.
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

set_option synthInstance.maxSize 4096 in
-- The public input includes both scalar words and several sparse arrays.
set_option maxHeartbeats 6000000 in
-- Publish using the standard finite input decoder.
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Finite.Serialization.PayloadHeader
