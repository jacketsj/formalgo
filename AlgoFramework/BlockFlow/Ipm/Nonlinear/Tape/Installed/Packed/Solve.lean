import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Controller
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Solve

/-! # End-to-end shared tape for the generic controller

The actual interpreted controller preserves the success probability
of its conditional reference. Its final deterministic certificate
check also protects all malformed or short tapes. -/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
open Engine Engine.Independent BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {a : Nat}

-- Sketch: on the successful branch the final check tested both
-- strict feasibility and the explicit exit comparison.
theorem checked_certified (d : Problem I) {x : Option (State I)} {out : ExitResult I}
    (h : Raw.check d (Raw.output x)=some out) :
    I.Certified d.ε d.δ out.flow out.price := by
  cases e : Raw.output x with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    simp only [Raw.check] at h
    split at h
    · split at h
      · cases Option.some.inj h
        exact ⟨‹_›,(Concrete.exitTest_passes I out d.ε d.δ).mp ‹_›⟩
      · contradiction
    · contradiction

namespace Controller
variable {src : CutSource d a} {b : d.Backend a} (c : Controller src b)

noncomputable def solveM : Method Ret (Option (ExitResult I)) :=
  (Raw.check d ∘ Raw.output) <$>
    c.runM (actionLimit d.schedule) (Work.initial d).val

noncomputable def solveLaw : PMF (Option (ExitResult I)) :=
  c.solveM.interpret fair

theorem solveM_within : c.solveM.Within (fun _=>1) (totalBudget src) :=
  (c.runM_within _ _).map _

-- Sketch: compare continuations of every covered reference state.
-- Successful reference outputs pass the unchanged final test.
theorem solveLaw_failure_le : c.solveLaw none ≤ referenceLaw src b none := by
  let n := actionLimit d.schedule
  have he : referenceLaw src b =
      (runActions d.bounds d.facts (referenceActions src b) n (Work.initial d)).map outputState := by
    change (runActions d.bounds d.facts (referenceActions src b)
      (rank d.schedule (Work.initial d).val) (Work.initial d)).map outputState = _
    rw [show rank d.schedule (Work.initial d).val=n from d.schedule.rank_initial]
  rw [← reference_checked src b,he,PMF.map_comp,solveLaw,solveM,Method.interpret_pmf_map]
  apply c.covers_run n (Work.initial d)
    (fun s=>PMF.pure (Raw.check d (outputState s)))
    (fun s=>PMF.pure (Raw.check d (Raw.output s)))
  · exact PMF.pure_apply_self _
  · rintro ⟨s,hs⟩
    cases s <;> exact le_rfl

theorem solveLaw_failure : c.solveLaw none≤ENNReal.ofReal (1/d.R^a) :=
  c.solveLaw_failure_le.trans (reference_failure src b)

-- Sketch: membership in the mapped support supplies an actual
-- output of the deterministic final certificate check.
theorem solveLaw_certified {out : ExitResult I} (ho : some out∈c.solveLaw.support) :
    I.Certified d.ε d.δ out.flow out.price := by
  rw [solveLaw,solveM,Method.interpret_pmf_map,PMF.support_map] at ho
  obtain ⟨s,_,he⟩ := ho
  exact checked_certified d he

/-- Indexed shared-tape playback, including the final cursor. -/
noncomputable def solveTape (xs : List Nat) (i : Nat) : Option (ExitResult I) × Nat :=
  BinaryReplay.run xs c.solveM i

-- Sketch: the original action count and refinement budget bound
-- every completed path of the actual bit method.
theorem solveTape_count (xs : List Nat) (i : Nat) :
    i≤(c.solveTape xs i).2 ∧ (c.solveTape xs i).2 ≤ i+totalBudget src :=
  run_count xs c.solveM i _ c.solveM_within

theorem solveTape_law (N : Nat) (h : totalBudget src≤N) :
    (tapePMF (Law.uniform (Fin 2)) N).map (fun xs=>(c.solveTape (xs.map Fin.val) 0).1)=
      c.solveLaw := by
  have he : (fun xs : List (Fin 2)=>(c.solveTape (xs.map Fin.val) 0).1) =
      play c.solveM := funext fun xs=>run_bits xs _
  rw [he,law (c.solveM_within.mono h)]
  rfl

theorem solveTape_almost (N : Nat) (h : totalBudget src≤N) :
    Almost (tapePMF (Law.uniform (Fin 2)) N)
      (fun xs=>(c.solveTape (xs.map Fin.val) 0).1≠none)
      (ENNReal.ofReal (1/d.R^a)) := by
  have hf := c.solveLaw_failure
  rw [← c.solveTape_law N h,← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hf
  simpa [Almost,Set.preimage] using hf

-- Sketch: the replay runs the same final check even on arbitrary
-- digit cells and at any starting cursor.
theorem solveTape_certified (xs : List Nat) (i : Nat) {out : ExitResult I}
    (h : (c.solveTape xs i).1=some out) :
    I.Certified d.ε d.δ out.flow out.price := by
  unfold solveTape solveM at h
  rw [run_map] at h
  exact checked_certified d h

end Controller
end BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
