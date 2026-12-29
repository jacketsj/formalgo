import BlockFlow.Ipm.Nonlinear.Parameters.PrecisionGuard
import BlockFlow.Ipm.Nonlinear.Parameters.SquareCeil
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Full numerical guard for the raw tape trial

The cut-list overlap and nonemptiness checks are supplied as
discrete Booleans. The remaining checks use the actual computed
settings: one squared iteration-cap comparison, one bounded
precision search per local axis count, and the natural tape-size
comparison. The scalar bill is independent of all replies.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Rbcd BlockFlow.Rbcd.BlockSolver
variable {V : Type}

/-- Check every numerical field of the funded trial. The natural
randomness comparison multiplies only the public integer counts. -/
def fundedGuardM (u : SettingsOutput V) (k : Nat) {q : Nat} (axis : Fin q→Nat)
    (eps scale : V) (precisionFuel retries budget : Nat) (sparse live : Bool) :
    Method (OpRet V) Bool := do
  let steps ← stepGuardM eps scale u.b.K
  let precision ← settingsPrecisionGuardM u k axis precisionFuel
  let enough := decide (Tape.retryBits u.b.bits u.b.K (2*retries) ≤ budget)
  pure (sparse && live && steps && precision && enough)

/-- Observable conjunction on the exact saddle system. -/
theorem fundedGuardM_eval (u : SettingsOutput ℝ) (k : Nat) (S : SaddleSystem)
    (eps scale : ℝ) (precisionFuel retries budget : Nat) (sparse live : Bool) :
    evalExact (fundedGuardM u k (fun i : Fin S.q=>Fintype.card (Axis S i))
      eps scale precisionFuel retries budget sparse live)=true ↔
      sparse=true ∧ live=true ∧ ((u.b.K:ℝ)^2*eps ≤ scale^2) ∧
      (∀ i,u.raw.precision k S i ≤ precisionFuel) ∧
      Tape.retryBits u.b.bits u.b.K (2*retries) ≤ budget := by
  unfold fundedGuardM
  simp only [evalExact_bind,evalExact_pure,stepGuardM_eval,Bool.and_eq_true,decide_eq_true_eq,
    settingsPrecisionGuardM_eval]
  tauto

-- Sketch: The two counted scalar methods consume six requests
-- and the common precision setup plus one local search per block.
-- The discrete guards and natural tape comparison use no scalar requests.
theorem fundedGuardM_within (u : SettingsOutput V) (k : Nat) {q : Nat} (axis : Fin q→Nat)
    (eps scale : V) (precisionFuel retries budget hCost : Nat) (sparse live : Bool) :
    (fundedGuardM u k axis eps scale precisionFuel retries budget sparse live).Within (opFee hCost)
      (36+q*(2*precisionFuel+70)) := by
  unfold fundedGuardM
  refine ((stepGuardM_within eps scale u.b.K hCost).bind
    (m:=30+q*(2*precisionFuel+70)) ?_).mono (by omega)
  intro steps
  exact (settingsPrecisionGuardM_within u k axis precisionFuel hCost).bind (m:=0)
    (fun _=>Method.within_pure _ _)

-- Sketch: Substitute the actual raw settings, step scale,
-- precision cap and retry counts. The two externally represented
-- cut checks give the first two fields of Fits; the final
-- natural comparison is exactly Tape.Funded's added condition.
theorem fundedGuardM_raw {I : BlockInstance} (d : Problem I) (a : Nat)
    {s : IpmState I} (h : Ready d s) (cs : Cuts I) (u : SettingsOutput ℝ)
    (hu : u.raw=config d a h cs) (sparse live : Bool)
    (hs : sparse=true ↔ CutCoords.Overlap cs (cutOverlap d.R))
    (hl : live=true ↔ ∀ C∈cs,C.Nonempty) :
    evalExact (fundedGuardM u (width I)
      (fun i : Fin (saddle d a h cs).q=>Fintype.card (Axis (saddle d a h cs) i))
      d.ε (stepScale d a) (Work.bitBudget d a) (chosenRetries d.R a)
      (Tape.numericalBudget d a) sparse live)=true ↔ Tape.Funded d a h cs := by
  rw [fundedGuardM_eval,hs,hl]
  change _ ∧ _ ∧ ((u.raw.b.K:ℝ)^2*d.ε ≤ (stepScale d a)^2) ∧
    (∀ i,u.raw.precision (width I) (saddle d a h cs) i ≤ Work.bitBudget d a) ∧
    Tape.retryBits u.raw.b.bits u.raw.b.K (2*chosenRetries d.R a) ≤ Tape.numericalBudget d a ↔ _
  rw [hu]
  constructor
  · rintro ⟨hs,hl,hk,hp,hbudget⟩
    exact ⟨⟨hs,hl,hk,hp⟩,hbudget⟩
  · rintro ⟨hf,hbudget⟩
    exact ⟨hf.sparse,hf.live,hf.steps,hf.precision,hbudget⟩

end BlockFlow.Ipm.Nonlinear.Parameters
