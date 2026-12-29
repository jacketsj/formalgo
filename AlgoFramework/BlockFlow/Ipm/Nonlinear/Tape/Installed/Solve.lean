import BlockFlow.Ipm.Nonlinear.Tape.Installed.Run
import BlockFlow.Ipm.Nonlinear.Raw.Solve

/-! # The complete guarded raw solve on a shared fair-bit tape

All random queries come from the binary source, with one public
all-path allowance for every scheduled action. The proof uses
coverage of the original successful reference trajectories.
The existing final check retains the certificate guarantee even
on malformed, short or adversarial tapes.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine Engine.Independent BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a)

noncomputable def totalBudget : ℕ := actionLimit d.schedule * refinementBudget src

noncomputable def solveM : Method Ret (Option (ExitResult I)) :=
  (Raw.check d ∘ Raw.output) <$>
    runM src (actionLimit d.schedule) (Work.initial d).val

noncomputable def solveLaw : PMF (Option (ExitResult I)) :=
  (runLaw src (actionLimit d.schedule) (Work.initial d).val).map (Raw.check d ∘ Raw.output)

theorem solveM_law : (solveM src).interpret fair = solveLaw src := by
  rw [solveM, Method.interpret_pmf_map, runM_law, solveLaw]

theorem solveM_within : (solveM src).Within (fun _ => 1) (totalBudget src) :=
  (runM_within src _ _).map _

-- Sketch: The checked successful reference results retain their
-- distribution. Coverage permits any remaining raw trajectory.
theorem solveLaw_failure_le :
    solveLaw src none ≤ referenceLaw src none := by
  let n := actionLimit d.schedule
  have he : referenceLaw src =
      (runActions d.bounds d.facts (referenceActions src) n (Work.initial d)).map outputState := by
    change (runActions d.bounds d.facts (referenceActions src)
      (rank d.schedule (Work.initial d).val) (Work.initial d)).map outputState = _
    rw [show rank d.schedule (Work.initial d).val = n from d.schedule.rank_initial]
  rw [← reference_checked src, he, PMF.map_comp]
  apply covers_run src n (Work.initial d)
    (fun s => PMF.pure (Raw.check d (outputState s)))
    (fun s => PMF.pure (Raw.check d (Raw.output s)))
  · exact PMF.pure_apply_self _
  · rintro ⟨s,hs⟩
    cases s <;> exact le_rfl

theorem solveLaw_failure :
    solveLaw src none ≤ ENNReal.ofReal (1 / d.R ^ a) :=
  (solveLaw_failure_le src).trans (reference_failure src)

/-- Actual binary replay reads natural digit cells and retains
the consumed offset for a following adaptive call. -/
noncomputable def solveTape (xs : List ℕ) (i : ℕ) : Option (ExitResult I) × ℕ :=
  run xs (solveM src) i

theorem solveTape_count (xs : List ℕ) (i : ℕ) :
    i ≤ (solveTape src xs i).2 ∧ (solveTape src xs i).2 ≤ i + totalBudget src :=
  run_count xs (solveM src) i _ (solveM_within src)

theorem solveTape_law (N : ℕ) (h : totalBudget src ≤ N) :
    (tapePMF (Law.uniform (Fin 2)) N).map (fun xs => (solveTape src (xs.map Fin.val) 0).1) =
      solveLaw src := by
  have he : (fun xs : List (Fin 2) => (solveTape src (xs.map Fin.val) 0).1) =
      play (solveM src) := funext fun xs => run_bits xs _
  rw [he, law ((solveM_within src).mono h)]
  exact solveM_law src

theorem solveTape_almost (N : ℕ) (h : totalBudget src ≤ N) :
    Almost (tapePMF (Law.uniform (Fin 2)) N)
      (fun xs => (solveTape src (xs.map Fin.val) 0).1 ≠ none)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  have hf := solveLaw_failure src
  rw [← solveTape_law src N h, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hf
  simpa [Almost, Set.preimage] using hf

-- Sketch: Even on arbitrary raw bytes the deterministic final
-- check is the last action. Its successful branch explicitly
-- checks strict feasibility and the certificate.
theorem solveTape_certified (xs : List ℕ) (i : ℕ) {out : ExitResult I}
    (h : (solveTape src xs i).1 = some out) :
    I.Certified d.ε d.δ out.flow out.price := by
  unfold solveTape solveM at h
  rw [run_map] at h
  change Raw.check d (Raw.output ((run xs _ i).1)) = some out at h
  generalize he : Raw.output ((run xs (runM src (actionLimit d.schedule) (Work.initial d).val) i).1) = o at h
  cases o with
  | none => contradiction
  | some z =>
      simp only [Raw.check] at h
      split at h
      · split at h
        · cases Option.some.inj h
          exact ⟨‹_›, (Concrete.exitTest_passes I out d.ε d.δ).mp ‹_›⟩
        · contradiction
      · contradiction

end BlockFlow.Ipm.Nonlinear.Tape.Installed
