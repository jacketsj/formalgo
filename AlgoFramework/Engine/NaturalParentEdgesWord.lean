import Engine.NaturalParentEdges

/-! The compiled parent incidence region retains the original
CSR, tails and membership marks. Its charged work is the actual
queried incidence volume, with no full graph read in an enclosing
retained controller. -/

namespace Engine.NaturalParentEdges

open MachineKit.Control Engine.Library

instance : Growth work := by
  letI : Growth (fun x : Input => 6*(queryCount x*(csr x).2.length)+14*queryCount x+25) := by
    unfold queryCount vertices csr
    infer_instance
  exact Growth.of_le (g := fun x : Input => 6*(queryCount x*(csr x).2.length)+14*queryCount x+25)
    (by
      intro x
      have h := FlatRuns.Expand.volume_le (expandInput x)
      have hl : FlatRuns.Expand.len (expandInput x) = queryCount x := by
        simp [FlatRuns.Expand.len,expandInput,queries]
      rw [hl] at h
      unfold work volume
      gcongr
      exact h)

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
-- Compile the two retained indexed expansion loops and the final filter.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.NaturalParentEdges
