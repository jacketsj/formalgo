import BlockFlow.Applications.Scaling.Piecewise.ArithmeticChain
import BlockFlow.Ipm.Nonlinear.CostTable.Arithmetic

/-! # Tangent clipping at the actual local block oracle boundary

Each supplied base callback receives the retained materialized
row input, returns its own local value and sized gradient, and
records its structural work. The clipping wrapper processes only
that sized gradient, retaining its recorded base bill.
-/
namespace BlockFlow.Applications.Scaling.Piecewise.Arithmetic

open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Applications.Power.Arithmetic

variable {J K n : ℕ} {V : Type} [Inhabited V]

/-- Structural allowance for normalization, the scalar binary power
recursion, row enumeration, indexed gathers, and final materialization. -/
def clipStructure (p n : ℕ) : ℕ := 12 * bits p + 12 * n + 20

def clipReplyM (p : ℕ) (r : V) (base : Charged (V × Vector V n)) :
    Method (OpRet V) (Charged (V × Vector V n)) := do
  let out ← scaledClipM p r base.value.1 (vectorFn base.value.2)
  pure ⟨(out.1, Vector.ofFn out.2), base.cost + clipStructure p n⟩

def clippedCalls (L : Layout J K) (p : ℕ) (r : V) (calls : Calls L V) : Calls L V :=
  fun B u => do
    let base ← calls B u
    clipReplyM p r base

theorem clipReplyM_exact (p : ℕ) (r : ℝ) (base : Charged (ℝ × Vector ℝ n)) :
    (evalExact (clipReplyM p r base)).value.1 = clipped p (base.value.1 / r) ∧
    vectorFn (evalExact (clipReplyM p r base)).value.2 =
      fun j => (slope p (base.value.1 / r) / r) * vectorFn base.value.2 j := by
  simp only [clipReplyM, evalExact_bind, scaledClipM_exact, evalExact_pure]
  refine ⟨True.intro, ?_⟩
  funext j
  simp [vectorFn]

/-- Both the scalar work and the recorded structural overhead are
charged in addition to the complete base provider bill. -/
def clipFee (p n : ℕ) : ℕ := 14 * bits p + 13 * n + 28

theorem clipReplyM_accounts (p : ℕ) (r : V) (base : Charged (V × Vector V n))
    (hCost : ℕ) : (clipReplyM p r base).Accounts (opFee hCost)
      (fun out t => out.cost + t ≤ base.cost + clipFee p n) := by
  unfold clipReplyM
  rw [Method.accounts_bind]
  refine (scaledClipM_work p r base.value.1 (vectorFn base.value.2) hCost).weaken ?_
  intro out t ht
  change base.cost + clipStructure p n + (t + 0) ≤ base.cost + clipFee p n
  unfold clipStructure clipFee
  omega

-- Sketch: The base callback is invoked once. Keep both its
-- recorded structural bill and its scalar requests in the bound.
theorem clippedCalls_accounts (L : Layout J K) (p : ℕ) (r : V) (calls : Calls L V)
    (B : Fin K) (u : Fin (width L B) → V) (hCost T : ℕ)
    (hbase : (calls B u).Accounts (opFee hCost) (fun out t => out.cost + t ≤ T)) :
    (clippedCalls L p r calls B u).Accounts (opFee hCost)
      (fun out t => out.cost + t ≤ T + clipFee p (width L B)) := by
  unfold clippedCalls
  rw [Method.accounts_bind]
  refine hbase.weaken ?_
  intro base t ht
  exact (clipReplyM_accounts p r base hCost).weaken fun _ _ h => by omega

end BlockFlow.Applications.Scaling.Piecewise.Arithmetic
