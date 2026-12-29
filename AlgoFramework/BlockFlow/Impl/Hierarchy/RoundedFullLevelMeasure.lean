import BlockFlow.Impl.Level.RoundedPublicLevel
import BlockFlow.Impl.Hierarchy.LevelMeasure
import BlockFlow.Impl.Level.RoundedFullMeasureBounds
import BlockFlow.Impl.Hierarchy.RoundedGridPlan

/-!
# Fully measured public level with eager nodes

The integer public setup is shared as before. The measured driver now
executes the eager measured game, matching decomposition and residual
fair providers within every actual compact parent. Its meter accounts
for all these internal calls in addition to sparse preparation.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.Fair

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))}

/-- Execute the public level while retaining the driver and public
setup plan charges. The fixed block is the public rational expression
evaluation, measured in arithmetic-expression operations. -/
def roundedFullMeasuredPublicLevelM (round : ℕ → V → Method (OpRet V) V)
    (x : Level.Input V G cuts L) (B r : ℕ) :
    Method (Level.Ret V) ((Fin n → ℕ) × ℕ) := do
  let counts := Level.levelCountsPlan n m B r
  let c ← Level.liftScalar (Level.constantsM counts.value.rounds counts.value.depth L)
  let plan := hierarchyCountsPlan B r
  let grid := cmgGridPlan B r counts.value.rounds
  let out ← Level.fullMeasuredLevelM x
    (Level.roundedPackedNodeMeasured plan.value c.φ c.ε c.roundQ c.repairQ counts.value.rounds (round grid.value))
    counts.value.depth
  pure (out.1, out.2 + counts.cost + plan.cost + 65 + grid.cost)

-- Sketch: The public integer plan values and numerical injections are
-- the same. Removing the final charge reduces to erasing the represented
-- level driver's structural meter.
theorem roundedFullMeasuredPublicLevelM_value (round : ℕ → V → Method (OpRet V) V)
    (x : Level.Input V G cuts L) (B r : ℕ) :
    Prod.fst <$> roundedFullMeasuredPublicLevelM round x B r = Level.roundedPublicLevelM round x B r := by
  unfold roundedFullMeasuredPublicLevelM Level.roundedPublicLevelM
  rw [← bind_pure_comp, bind_assoc]
  let counts := Level.levelCountsPlan n m B r
  apply congrArg (fun f => Level.liftScalar
    (Level.constantsM counts.value.rounds counts.value.depth L) >>= f)
  funext c
  rw [bind_assoc]
  simp only [pure_bind]
  rw [bind_pure_comp]
  rw [Level.fullMeasuredLevelM_value, Level.roundedPackedNodeMeasured_value, cmgGridPlan_value]
  rfl

/-- One level's structural allowance per original-incidence size unit. -/
def roundedFullPublicStructuralPolynomial (B r : ℕ) : ℕ :=
  Level.fullLevelStructuralPolynomial B r + (publicSetupPolynomial B r + gridSetupPolynomial B r)

-- Sketch: Bound the actual public integer plan charges by their
-- polynomial estimates. The fair-count plan is independent of the
-- numerical replies. Then apply the measured driver's all-reply
-- structural bound at its exact public depth.
theorem roundedFullMeasuredPublicLevelM_work (round : ℕ → V → Method (OpRet V) V)
    (x : Level.Input V G cuts L) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hne : ∀ C ∈ cuts, C.Nonempty) :
    (roundedFullMeasuredPublicLevelM round x B r).Ensures (fun out =>
      out.2 ≤ roundedFullPublicStructuralPolynomial B r * (1 + n + 2 * m)) := by
  unfold roundedFullMeasuredPublicLevelM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro c
  let counts := Level.levelCountsPlan n m B r
  let plan := hierarchyCountsPlan B r
  have hcounts := Level.levelCountsPlan_poly B r n m hn hm
  change counts.cost ≤ _ at hcounts
  have hplan := hierarchyProviderPlan_cost (n := n) (m := m) B r c.ε c.roundQ c.repairQ
  change plan.cost + 1 ≤ _ at hplan
  have hr : Nat.clog 2 (r + 8) ≤ r + 8 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hp : counts.cost + plan.cost + 65 ≤ publicSetupPolynomial B r := by
    unfold publicSetupPolynomial
    have h := hplan.trans (by omega : _ ≤ 437 + 34 * logCount B + 12 * (r + 8))
    omega
  obtain ⟨hT, hd⟩ := Level.publicCounts_le B r n m hn hm
  let grid := cmgGridPlan B r counts.value.rounds
  have hg : grid.cost ≤ gridSetupPolynomial B r := cmgGridPlan_cost B r _ hT
  rw [Method.ensures_bind]
  rw [show plan.value = publicCounts B r from hierarchyCountsPlan_value B r]
  refine (Level.roundedPackedMeasuredLevelM_poly x B r counts.value.rounds counts.value.depth
    hn hm hL hT hd hne c.φ c.ε c.roundQ c.repairQ (round grid.value)).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  change out.2 + counts.cost + plan.cost + 65 + grid.cost ≤ _
  let w := 1 + n + 2 * m
  have hw : 1 ≤ w := by dsimp [w]; omega
  change out.2 ≤ Level.fullLevelStructuralPolynomial B r * w at hout
  unfold roundedFullPublicStructuralPolynomial
  calc
    _ ≤ Level.fullLevelStructuralPolynomial B r * w + (publicSetupPolynomial B r + gridSetupPolynomial B r) := by omega
    _ ≤ Level.fullLevelStructuralPolynomial B r * w + (publicSetupPolynomial B r + gridSetupPolynomial B r) * w :=
      Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (publicSetupPolynomial B r + gridSetupPolynomial B r) hw) _
    _ = _ := by simp only [Nat.add_mul, w]

end BlockFlow.Impl.Hierarchy
