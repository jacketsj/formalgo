import Engine.NaturalParentCutSingles
import Engine.Library.SparseRowsLengths

/-! The complete retained parent restriction has one sparse
membership expansion, two sparse rank dictionaries, and one
local CSR completion pass. Its charge depends on the actual
selected volume, including on malformed decoded inputs. -/

namespace Engine.NaturalParentCuts

open Engine Engine.Library MachineKit.Control

-- Sketch: Compression's rank histogram has no more bins
-- than distinct full keys, and the payload contains exactly
-- those keys after sorting and coalescing.
theorem grouped_size (x : Input) :
    (grouped x).2.1.length ≤ volume x ∧ (grouped x).2.2.length ≤ volume x := by
  let z := sparseInput (swapped (expanded x))
  have hcount : SparseRows.cellCount z = volume x := by
    change ((expanded x).2.map (swap x)).length = volume x
    rw [List.length_map,expanded_length]
  have h := SparseRows.output_size z
  rw [hcount] at h
  exact h

def fullWork (x : Input) : Nat := work x+6*volume x+33

-- Sketch: The local singleton pass copies at most one
-- word per existing local offset or payload entry, and
-- appends at most four additional entries to each array.
set_option maxHeartbeats 3000000 in
theorem full_solves : fullPlan.kernel.Solves (fun x y => y = output x) fullWork := by
  intro x
  have hs := singles_cost (grouped x)
  have hv := grouped_size x
  have hs' : singlesPlan.cost (grouped x) ≤ 6*volume x+33 := by omega
  have hnext : ∀ y, y = grouped x → singlesPlan.kernel.Meets y (fun z => z = output x) (6*volume x+33) := by
    rintro _ rfl
    exact (singlesPlan.correct (grouped x)).weaken (fun _ h => h) hs'
  have h := (solves x).thenDo hnext
  exact h.weaken (fun _ h => h) (by unfold fullWork; omega)

instance : Growth fullWork := by
  let B (x : Input) := active x*(members x).2.length
  have hB (x : Input) : volume x ≤ B x := by
    simpa [volume,B,expandInput,FlatRuns.Expand.len,queries] using FlatRuns.Expand.volume_le (expandInput x)
  haveI : Growth B := by unfold B active vertices members; infer_instance
  letI : Growth (fun x : Input => work x+6*B x+33) := by infer_instance
  exact Growth.of_le (g := fun x : Input => work x+6*B x+33) (by
    intro x
    unfold fullWork
    gcongr
    exact hB x)

attribute [charge_atom] fullWork

noncomputable def expandTree : InvariantProgram expandPlan.kernel := .infer _
noncomputable def swapTree : InvariantProgram swapPlan.kernel := .infer _

set_option maxHeartbeats 5000000 in
noncomputable def groupTree : InvariantProgram groupPlan.kernel :=
  .thenDo (.thenDo (.infer _) (SparseRows.tree.first Input)) (.infer _)

set_option maxHeartbeats 5000000 in
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo expandTree swapTree) groupTree

noncomputable def singlesTree : InvariantProgram singlesPlan.kernel := .infer _

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
-- Compile the selected-row walks and local sparse grouping
-- in a retained frame containing the original inverse family.
noncomputable def code := compile_invariant_region(tree)

set_option maxHeartbeats 4000000 in
noncomputable def fullTree : InvariantProgram fullPlan.kernel :=
  .thenDo (.cached code tree) singlesTree

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
noncomputable def fullCode := compile_invariant_region(fullTree)

build_word compiled from (Mobile.certificate fullCode full_solves)

end Engine.NaturalParentCuts
