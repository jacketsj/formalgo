import BlockFlow.Ipm.Nonlinear.Tape.Installed.Public

/-! # Boolean replay with any installed hierarchy at the original budget -/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine Engine.Independent BlockFlow.Gen Driver

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a)

-- Sketch: use solveTape_law with the uniform Boolean equivalence
-- and solveLaw_failure. The final check is deterministic even for
-- tapes outside the support of the specified experiment.
theorem transfer (h : totalBudget src ≤ installedBudget a d) :
    let run := fun bits : List Bool => solveTape src (bits.map Bool.toNat) 0
    (tapePMF (Law.uniform Bool) (installedBudget a d)).toOuterMeasure
      {bits | (run bits).1 = none} ≤ ENNReal.ofReal (1 / d.R ^ a) ∧
    ∀ bits, (run bits).2 ≤ installedBudget a d ∧
      ∀ o, (run bits).1 = some o → I.Certified d.ε d.δ o.flow o.price := by
  intro run
  constructor
  · have he : (tapePMF (Law.uniform Bool) (installedBudget a d)).map
        (fun bits => (run bits).1) = solveLaw src := by
      rw [← solveTape_law src _ h, ← uniform_tape_equiv finTwoEquiv.symm, PMF.map_comp]
      congr 1
      funext xs
      simp only [run,Function.comp_def,List.map_map]
      have hword : (fun b => (finTwoEquiv.symm b).val) = Bool.toNat := funext boolWord_eq
      rw [hword]
    have hp := solveLaw_failure src
    rw [← he, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at hp
    exact hp
  intro bits
  have hcount := (solveTape_count src (bits.map Bool.toNat) 0).2
  rw [zero_add] at hcount
  exact ⟨hcount.trans h,fun _ => solveTape_certified src _ _⟩

end BlockFlow.Ipm.Nonlinear.Tape.Installed
