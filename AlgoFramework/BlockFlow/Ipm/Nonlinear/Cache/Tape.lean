import BlockFlow.Ipm.Nonlinear.Cache.RawWork
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-!
# Exact cached numerical replay on the shared binary tape

The actual scalar retries consume the trial tables produced by the
existing contiguous tape decoder. Their output agrees pointwise
with the raw funded trial, and the cursor advances by its entire
public reservation even when a retry succeeds early.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockSolver Rbcd.Budget
open BlockSolver.Arithmetic Driver Loop Raw BlockFlow.Gen BinaryReplay

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
local notation "S" => saddle d a j.ok j.cuts
local notation "U" => config d a j.ok j.cuts

/-- Replay the cached scalar program with the existing binary table decoder. -/
noncomputable def jobTapeResult (p : Program S ℝ) (xs : List ℕ) (i : ℕ) :
    Option (IpmState I) × ℕ :=
  (jobResult j p (Tape.trialsAt xs i (U).b.bits (U).b.K (2*chosenRetries d.R a)),
    i+Tape.requestedBits d a j.ok j.cuts)

-- Sketch: Expand the existing capped tape method to the explicit
-- decoded trial list. Apply exact retry replay and the same final
-- refinement update. The second coordinate is its reserved length.
theorem jobTapeResult_eq {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hF : ∀ i, FSpec S i (FCall i))
    (xs : List ℕ) (i : ℕ) :
    jobTapeResult j (jobProgram j data cols FCall) xs i =
      run xs (Tape.rawTrialM d a j.ok j.cuts) i := by
  unfold Tape.rawTrialM
  dsimp only
  rw [run_map, Tape.cappedM_run]
  let p := jobProgram j data cols FCall
  have hp := jobProgram_rep j hd hc hF
  have he := p.retryM_spec hp (D := (U).b.D) (K := (U).b.K) (2 / (width I : ℝ))
    (Tape.trialsAt xs i (U).b.bits (U).b.K (2*chosenRetries d.R a))
  unfold jobTapeResult jobResult
  change ((evalExact (p.retryM (Cap.limit (U).b.K (2 / (width I : ℝ))) _)).map _, _) = _
  rw [he]
  apply Prod.ext
  · change Option.map _ (Option.map Subtype.val _) = Option.map _ _
    rw [Option.map_map]
    rfl
  · rfl

-- Sketch: On a funded job the fitted guard selects the same raw
-- numerical trial. The tape consumption and actual result agree.
theorem jobTapeResult_funded {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hF : ∀ i, FSpec S i (FCall i))
    (hf : Tape.Funded d a j.ok j.cuts) (xs : List ℕ) (i : ℕ) :
    jobTapeResult j (jobProgram j data cols FCall) xs i =
      run xs (Tape.fundedTrialM d a j.ok j.cuts) i := by
  rw [Tape.fundedTrialM, if_pos hf]
  exact jobTapeResult_eq j hd hc hF xs i

end BlockFlow.Ipm.Nonlinear.Cache
