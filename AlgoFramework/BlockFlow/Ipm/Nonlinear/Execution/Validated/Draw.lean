import BlockFlow.Ipm.Nonlinear.Execution.Validated.Pack
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Charged

/-! # Retain the measured hierarchy reply before validation

Replay the actual measured builder without erasing its family rows.
The cut-list projection and cursor agree with the installed binary
source, and all-reply size bounds pay for the structural validation. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Validated

open Engine Spec Driver PriceRep Gen BinaryReplay Impl Impl.Sampling Impl.Hierarchy
open Tape.Installed Execution.Hierarchy Approx Approx.Level Impl.Services

variable {I : BlockInstance} (d : Problem I) (a : Nat)

abbrev DrawResult (n : Nat) := (Option (Family n) × Nat) × Nat

noncomputable def familyM (X : I.Coord → ℝ) (xs : List Nat) (i : Nat) :
    Method (OpRet ℝ) (DrawResult (I.n+I.m)) := chargedFamilyM d a X xs i

-- Sketch: The measured family's projection erases the structural
-- meter before applying the same original familyCuts observation.
theorem familyM_eval (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List Nat) (i : Nat) :
    let z := evalExact (familyM d a X xs i)
    (familyCuts z.1.1,z.1.2) = run xs ((source d a).draw X hX) i :=
  chargedFamilyM_cuts d a X hX xs i

-- Sketch: Every sign reply is a legal branch of the original
-- method, and scalar replay retains its original reply type.
theorem replay_ensures {V A : Type} (xs : List Nat) (p : Method (Level.Ret V) A)
    (i : Nat) {P : A → Prop} (h : p.Ensures P) :
    (replayM xs p i).Ensures (fun z => P z.1) := by
  induction p generalizing i with
  | done a => exact h
  | call q next ih =>
    cases q with
    | scalar q =>
      rw [replayM,Method.ensures_bind]
      exact Method.any_reply _ _ (fun z => ih z _ (h z))
    | signs n t =>
      exact ih _ _ (h _)

theorem familyM_good (X : I.Coord → ℝ) (xs : List Nat) (i : Nat) :
    (familyM d a X xs i).Ensures (fun z => RowGood z.1.1) := by
  unfold familyM chargedFamilyM familyMeasuredM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro w
  rw [Method.ensures_bind]
  exact replay_ensures xs _ i (measured_rows _ _ _ _ _)

/-- The Boolean guard's complete structural allowance, including
the member packing before the checked word region. -/
noncomputable def validationFee : Nat := guardBudget (I.n+I.m) (cutSize d.R)

-- Sketch: The measured hierarchy has the original all-reply scalar
-- and sign allowance, structural meter and sparse size bounds.
-- Replay transports the three postconditions together.
theorem familyM_accounts (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List Nat) (i hCost : Nat) :
    (familyM d a X xs i).Accounts (opFee hCost)
      (fun z t => i ≤ z.1.2 ∧ z.2 ≤ structuralFee d a ∧
        (guardPlan (cutOverlap d.R) z.1.1).cost ≤ validationFee d ∧
        t+(z.1.2-i) ≤ chargedFee d a) := by
  have hg : (familyM d a X xs i).Ensures
      (fun z => (guardPlan (cutOverlap d.R) z.1.1).cost ≤ validationFee d) := by
    let e := hX.envelope d.data.two_le d.size
    unfold familyM chargedFamilyM familyMeasuredM
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro w
    rw [Method.ensures_bind]
    let m := roundedFullMeasuredBuilderM (roundM (installedBracket d a))
      (splitGraph I.G) w (cutSize d.R) (a+1)
    refine replay_ensures xs m i (P := fun z =>
      (guardPlan (cutOverlap d.R) z.1).cost ≤ validationFee d) ?_
    apply (Method.ensures_map Prod.fst m
      (fun f => (guardPlan (cutOverlap d.R) f).cost ≤ validationFee d)).mp
    unfold m
    rw [roundedFullMeasuredBuilderM_value]
    refine (roundedBuilderM_size_weight (roundM (installedBracket d a))
      (splitGraph I.G) w (cutSize d.R) (a+1) e.vertices e.edges (fun _=>1)).weaken ?_
    intro f hf
    exact guardBudget_le (cutOverlap d.R) (cutSize d.R) f
      (fun g hg => ⟨(hf g hg).1,(hf g hg).2.1⟩)
  exact ((chargedFamilyM_accounts d a X hX xs i hCost).and_ensures hg).weaken
    (fun _ _ h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩)

theorem familyM_within (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List Nat) (i hCost : Nat) :
    (familyM d a X xs i).Within (opFee hCost) (chargedFee d a) :=
  (familyM_accounts d a X hX xs i hCost).weaken (fun _ _ h => by omega)

-- The representation certificate is derived from actual rows.
noncomputable def familyEntry (X : I.Coord → ℝ) (xs : List Nat) (i : Nat) :
    Code {z : DrawResult (I.n+I.m) // RowGood z.1.1} :=
  checked ((familyM d a X xs i).link exact) (fun z => RowGood z.1.1)
    (Execution.sound ((familyM_good d a X xs i).link exact))

theorem familyEntry_eval (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List Nat) (i : Nat) :
    let z := (observe (familyEntry d a X xs i)).val
    (familyCuts z.1.1,z.1.2) = run xs ((source d a).draw X hX) i := by
  unfold familyEntry
  rw [observe_checked]
  simp only [observe_link]
  exact familyM_eval d a X hX xs i

theorem familyEntry_within (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List Nat) (i hCost : Nat) :
    (familyEntry d a X xs i).Within (opFee hCost) (chargedFee d a) :=
  checked_within _ _ _ (link_exact_within (familyM_within d a X hX xs i hCost))

end BlockFlow.Ipm.Nonlinear.Execution.Validated
