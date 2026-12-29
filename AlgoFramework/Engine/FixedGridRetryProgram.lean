import Engine.FixedGridRetryGrowth
import Engine.FlagRetrySeed

/-!
# Reusable checked program for the complete sliced retry loop

An attempted solve starts from the primitive sparse inputs. The
result buffer has independent ownership of both of its arrays.
Its size bound follows from the compiled attempt, including when
the raw words encode malformed data.
-/

namespace Engine.FixedGrid.Storage.Retry

open MachineKit.Control

def initPlan : Algorithm (fun x : Input => (x, (default : Dynamic))) :=
  let primals := Algorithm.appendRowsDefault Parts (fun _ : Input => 0)
  let cols := Algorithm.appendRowsDefault ColumnState (fun _ : Input × List Parts => 0)
  (primals.thenDo cols).map (fun z => (z.1.1, z.1.2, z.2, 0))

def callTree : InvariantProgram flagCallPlan.kernel :=
  let decode := (BitWords.plan.second Begin.Input).first Residual.CheckControls
  .thenDo (.infer (Kernel.act trial))
    (.thenDo (.infer decode.kernel) Attempt.flagTree)

-- Sketch: Every packed word is clamped by the header magnitude,
-- independently of the original tape length or digit count.
private theorem entry_le (x : BitWords.Input) (i : Nat) :
    BitWords.entry x i ≤ x.2.2.1 := by
  have aux (is : List Nat) (v : Nat) (hv : v ≤ x.2.2.1) :
      is.foldl (BitWords.step (BitWords.view x i)) v ≤ x.2.2.1 := by
    induction is generalizing v with
    | nil => exact hv
    | cons j is ih => exact ih _ (Nat.min_le_left _ _)
  exact aux _ _ (Nat.zero_le _)

private theorem expand_size {m : Nat} {x : Header × List Nat}
    (hx : SizeOK m x) : SizeOK m (BitAttempt.expand (trial x)) := by
  have hd := (SizeOK.pair_iff.mp hx).1
  obtain ⟨ha, ht⟩ := SizeOK.pair_iff.mp hd
  obtain ⟨hw, ht⟩ := SizeOK.pair_iff.mp ht
  obtain ⟨_, ht⟩ := SizeOK.pair_iff.mp ht
  obtain ⟨hc, he⟩ := SizeOK.pair_iff.mp ht
  refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨ha, ?_⟩, he⟩
  refine SizeOK.list_iff.mpr ⟨?_, ?_⟩
  · simpa [BitAttempt.expand, trial, BitWords.build] using (SizeOK.nat_iff.mp hw)
  · intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact (entry_le _ j).trans_lt (SizeOK.nat_iff.mp hc)

def callBound (h : OutputBound Attempt.flagResult) : OutputBound flagCall where
  cap := h.cap
  size hx := h.size (expand_size hx)

def retryTree (h : OutputBound Attempt.flagResult) : InvariantProgram ownedPlan.kernel :=
  FlagRetry.seededProgram copyHeader flagCallPlan callTree (callBound h) initPlan
    (k := 3) (fun _ => le_rfl)

set_option synthInstance.maxSize 4096 in
-- Derive the metric bound for all seven header arrays and the controls.
noncomputable def fromAttempt {limit : Nat} (code : Mobile Attempt.flagPlan.kernel limit) :
    InvariantProgram ownedPlan.kernel :=
  retryTree (Classical.choice (code.outputBound Attempt.flagSolves))

end Engine.FixedGrid.Storage.Retry
