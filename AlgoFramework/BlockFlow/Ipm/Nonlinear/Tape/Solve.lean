import BlockFlow.Ipm.Nonlinear.Tape.RunRaw
import BlockFlow.Ipm.Nonlinear.Raw.Solve

/-! # The complete guarded raw solve on a shared fair-bit tape

All random queries come from the binary source, with one public
all-path allowance for every scheduled action. The proof uses
coverage of the original successful reference trajectories.
The existing final check retains the certificate guarantee even
on malformed, short or adversarial tapes.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine Engine.Independent BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def totalBudget : ℕ := actionLimit d.schedule * refinementBudget d a

noncomputable def solveM : Method Ret (Option (ExitResult I)) :=
  (Raw.check d ∘ Raw.output) <$>
    runM d a (actionLimit d.schedule) (Work.initial d).val

noncomputable def solveLaw : PMF (Option (ExitResult I)) :=
  (runLaw d a (actionLimit d.schedule) (Work.initial d).val).map (Raw.check d ∘ Raw.output)

theorem solveM_law : (solveM d a).interpret fair = solveLaw d a := by
  rw [solveM, Method.interpret_pmf_map, runM_law, solveLaw]

theorem solveM_within : (solveM d a).Within (fun _ => 1) (totalBudget d a) :=
  (runM_within d a _ _).map _

-- Sketch: The checked successful reference results retain their
-- distribution. Coverage permits any remaining raw trajectory.
theorem solveLaw_failure_le :
    solveLaw d a none ≤ Block.Capped.law d a none := by
  let n := actionLimit d.schedule
  have he : Block.Capped.law d a =
      (runActions d.bounds d.facts (Work.actions d a) n (Work.initial d)).map outputState := by
    change (runActions d.bounds d.facts (Work.actions d a)
      (rank d.schedule (Work.initial d).val) (Work.initial d)).map outputState = _
    rw [show rank d.schedule (Work.initial d).val = n from d.schedule.rank_initial]
  rw [← Raw.checked_eq d a, he, PMF.map_comp]
  apply covers_run d a n (Work.initial d)
    (fun s => PMF.pure (Raw.check d (outputState s)))
    (fun s => PMF.pure (Raw.check d (Raw.output s)))
  · exact PMF.pure_apply_self _
  · rintro ⟨s,hs⟩
    cases s <;> exact le_rfl

theorem solveLaw_failure :
    solveLaw d a none ≤ ENNReal.ofReal (1 / d.R ^ a) :=
  (solveLaw_failure_le d a).trans (Block.Capped.failure d a)

/-- Actual binary replay reads natural digit cells and retains
the consumed offset for a following adaptive call. -/
noncomputable def solveTape (xs : List ℕ) (i : ℕ) : Option (ExitResult I) × ℕ :=
  run xs (solveM d a) i

theorem solveTape_count (xs : List ℕ) (i : ℕ) :
    i ≤ (solveTape d a xs i).2 ∧ (solveTape d a xs i).2 ≤ i + totalBudget d a :=
  run_count xs (solveM d a) i _ (solveM_within d a)

theorem solveTape_law (N : ℕ) (h : totalBudget d a ≤ N) :
    (tapePMF (Law.uniform (Fin 2)) N).map (fun xs => (solveTape d a (xs.map Fin.val) 0).1) =
      solveLaw d a := by
  have he : (fun xs : List (Fin 2) => (solveTape d a (xs.map Fin.val) 0).1) =
      play (solveM d a) := funext fun xs => run_bits xs _
  rw [he, law ((solveM_within d a).mono h)]
  exact solveM_law d a

theorem solveTape_almost (N : ℕ) (h : totalBudget d a ≤ N) :
    Almost (tapePMF (Law.uniform (Fin 2)) N)
      (fun xs => (solveTape d a (xs.map Fin.val) 0).1 ≠ none)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  have hf := solveLaw_failure d a
  rw [← solveTape_law d a N h, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hf
  simpa [Almost, Set.preimage] using hf

-- Sketch: Even on arbitrary raw bytes the deterministic final
-- check is the last action. Its successful branch explicitly
-- checks strict feasibility and the certificate.
theorem solveTape_certified (xs : List ℕ) (i : ℕ) {out : ExitResult I}
    (h : (solveTape d a xs i).1 = some out) :
    I.Certified d.ε d.δ out.flow out.price := by
  unfold solveTape solveM at h
  rw [run_map] at h
  change Raw.check d (Raw.output ((run xs _ i).1)) = some out at h
  generalize he : Raw.output ((run xs (runM d a (actionLimit d.schedule) (Work.initial d).val) i).1) = o at h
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

end BlockFlow.Ipm.Nonlinear.Tape
