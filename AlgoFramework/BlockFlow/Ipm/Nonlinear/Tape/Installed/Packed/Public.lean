import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Solve
import BlockFlow.Ipm.Nonlinear.Tape.Installed.TotalBound

/-! # Packed trials on the installed hierarchy's public tape

The public tape size is unchanged: the actual hierarchy and all
reserved trial tables consume the original budget. All existing
near-linear public bit allowance bounds therefore apply. -/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
open Engine Engine.Independent BlockFlow.Gen BinaryReplay Driver
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat}

namespace Controller
variable {src : CutSource d a} {b : d.Backend a} (c : Controller src b)

-- Sketch: use the existing uniform equivalence of Boolean digits
-- and Fin 2, retaining exactly the original natural-word playback.
theorem solveTape_boolLaw (N : Nat) (h : totalBudget src≤N) :
    (tapePMF (Law.uniform Bool) N).map (fun xs=>(c.solveTape (xs.map Bool.toNat) 0).1)=c.solveLaw := by
  rw [← c.solveTape_law N h,← uniform_tape_equiv finTwoEquiv.symm N,PMF.map_comp]
  congr 1
  funext xs
  simp only [Function.comp_def,List.map_map]
  have hw : (fun b=>(finTwoEquiv.symm b).val)=Bool.toNat := funext boolWord_eq
  rw [hw]

-- Sketch: the fair tape induces the same actual law. Its rejection
-- event is bounded by the reference driver, and its cursor and
-- success certificate hold on all Boolean lists.
theorem transfer (N : Nat) (h : totalBudget src≤N) :
    let run := fun bits : List Bool=>c.solveTape (bits.map Bool.toNat) 0
    (tapePMF (Law.uniform Bool) N).toOuterMeasure
      {bits | (run bits).1=none}≤ENNReal.ofReal (1/d.R^a) ∧
    ∀ bits,(run bits).2≤N ∧
      ∀ o,(run bits).1=some o→I.Certified d.ε d.δ o.flow o.price := by
  intro run
  constructor
  · have hf := c.solveLaw_failure
    rw [← c.solveTape_boolLaw N h,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply] at hf
    exact hf
  · intro bits
    exact ⟨(c.solveTape_count _ _).2.trans (by simpa using h),fun _=>c.solveTape_certified _ _⟩

end Controller

variable {hk : BlockWidth I (Raw.width I)} {f : Family d a hk} (p : Programs f)

/-- The complete shared binary replay of the packed numerical family
and the existing installed hierarchy. -/
noncomputable def installedTape : List Nat → Nat → Option (ExitResult I) × Nat :=
  (controller p (source d a)).solveTape

theorem installedTape_count (xs : List Nat) (i : Nat) :
    i≤(installedTape p xs i).2 ∧ (installedTape p xs i).2 ≤ i+installedBudget a d :=
  (controller p (source d a)).solveTape_count xs i

theorem installedTape_certified (xs : List Nat) (i : Nat) {out : ExitResult I}
    (ho : (installedTape p xs i).1=some out) :
    I.Certified d.ε d.δ out.flow out.price :=
  (controller p (source d a)).solveTape_certified xs i ho

theorem installedTape_boolLaw (N : Nat) (h : installedBudget a d≤N) :
    (tapePMF (Law.uniform Bool) N).map (fun xs=>(installedTape p (xs.map Bool.toNat) 0).1) =
      (controller p (source d a)).solveLaw :=
  (controller p (source d a)).solveTape_boolLaw N h

-- Sketch: substitute the actual hierarchy source into the generic
-- controller theorem. The original installedBudget suffices for both
-- the hierarchy and the packed stored trials.
theorem installedTransfer :
    let run := fun bits : List Bool=>installedTape p (bits.map Bool.toNat) 0
    (tapePMF (Law.uniform Bool) (installedBudget a d)).toOuterMeasure
      {bits | (run bits).1=none}≤ENNReal.ofReal (1/d.R^a) ∧
    ∀ bits,(run bits).2 ≤ installedBudget a d ∧
      ∀ o,(run bits).1=some o→I.Certified d.ε d.δ o.flow o.price :=
  (controller p (source d a)).transfer (installedBudget a d) le_rfl

end BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
