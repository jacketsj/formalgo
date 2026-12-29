import BlockFlow.Ipm.Nonlinear.Parameters.Precision
import BlockFlow.Ipm.Nonlinear.Parameters.All
import BlockFlow.Ipm.Nonlinear.Raw.Budget

/-! # Check all local ellipsoid precision caps

The guard reads the stored local axis counts once per declared block.
Each comparison search is capped by the public precision budget.
This works for arbitrary scalar replies as well as valid trials.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm.Nonlinear.Refine
variable {V : Type}

def precisionGuardM (s : ResponseScales V) {q : Nat} (axis : Fin q→Nat) (fuel : Nat) :
    Method (OpRet V) Bool :=
  allM (fun i=>Option.isSome <$> precisionM s (axis i) fuel) (List.finRange q)

-- Sketch: A local bounded precision search succeeds exactly
-- when the source precision fits the public exponent. Enumerate
-- all declared blocks, including empty ones.
theorem precisionGuardM_eval (s : ResponseScales ℝ) {q : Nat} (axis : Fin q→Nat) (fuel : Nat) :
    evalExact (precisionGuardM s axis fuel)=true ↔ ∀ i,precisionValue s (axis i) ≤ fuel := by
  unfold precisionGuardM
  rw [allM_eval]
  simp only [List.mem_finRange,forall_true_left,← bind_pure_comp,evalExact_bind,
    precisionM_eval,evalExact_pure]
  constructor
  · intro h i
    have hh := h i
    by_contra! hn
    simp [not_le_of_gt hn] at hh
  · intro h i
    simp [h i]

theorem precisionGuardM_within (s : ResponseScales V) {q : Nat} (axis : Fin q→Nat) (fuel hCost : Nat) :
    (precisionGuardM s axis fuel).Within (opFee hCost) (q*(2*fuel+70)) := by
  unfold precisionGuardM
  simpa using allM_within _ (List.finRange q) hCost (2*fuel+70)
    (fun i=>(precisionM_within s (axis i) fuel hCost).map Option.isSome)

/-- Use the common root tolerance once before the per-block checks. -/
def settingsPrecisionGuardM (u : SettingsOutput V) (k : Nat) {q : Nat}
    (axis : Fin q→Nat) (fuel : Nat) : Method (OpRet V) Bool := do
  let s ← responseScalesM u k
  precisionGuardM s axis fuel

theorem settingsPrecisionGuardM_eval (u : SettingsOutput ℝ) (k : Nat) (S : SaddleSystem) (fuel : Nat) :
    evalExact (settingsPrecisionGuardM u k (fun i : Fin S.q=>Fintype.card (Axis S i)) fuel)=true ↔
      ∀ i,u.raw.precision k S i ≤ fuel := by
  unfold settingsPrecisionGuardM
  rw [evalExact_bind,responseScalesM_eval,precisionGuardM_eval]
  rfl

theorem settingsPrecisionGuardM_within (u : SettingsOutput V) (k : Nat) {q : Nat}
    (axis : Fin q→Nat) (fuel hCost : Nat) :
    (settingsPrecisionGuardM u k axis fuel).Within (opFee hCost) (30+q*(2*fuel+70)) :=
  (responseScalesM_within u k hCost).bind (fun s=>precisionGuardM_within s axis fuel hCost)

end BlockFlow.Ipm.Nonlinear.Parameters
