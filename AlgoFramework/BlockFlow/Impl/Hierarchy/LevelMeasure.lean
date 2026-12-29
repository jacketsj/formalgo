import BlockFlow.Impl.Level.PublicWork
import BlockFlow.Impl.Level.StructuralBounds

/-!
# Structural measurement of one actual public level

Retain the explicit integer round/depth and fair-count plan meters,
the constant-size public rational parameter expressions, and the
represented driver's measured local packing and label-list visits.
Erasing the meter yields the same opaque level method. The internal
work of the supplied numerical node is accounted separately.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Fair

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))}

/-- Execute the public level while retaining the driver and public
setup plan charges. The fixed block is the public rational expression
evaluation, measured in arithmetic-expression operations. -/
def measuredPublicLevelM (x : Level.Input V G cuts L) (B r : ℕ) :
    Method (Level.Ret V) ((Fin n → ℕ) × ℕ) := do
  let counts := Level.levelCountsPlan n m B r
  let c ← Level.liftScalar (Level.constantsM counts.value.rounds counts.value.depth L)
  let plan := hierarchyProviderPlan (n := n) (m := m) B r c.ε c.roundQ c.repairQ
  let calls : Level.Providers V n m := plan.value
  let out ← Level.measuredLevelM x (Level.concreteNode c.φ c.ε counts.value.rounds calls)
    counts.value.depth
  pure (out.1, out.2 + counts.cost + plan.cost + 64)

-- Sketch: The public integer plan values and numerical injections are
-- the same. Removing the final charge reduces to erasing the represented
-- level driver's structural meter.
theorem measuredPublicLevelM_value (x : Level.Input V G cuts L) (B r : ℕ) :
    Prod.fst <$> measuredPublicLevelM x B r = Level.publicLevelM x B r := by
  unfold measuredPublicLevelM Level.publicLevelM
  rw [← bind_pure_comp, bind_assoc]
  let counts := Level.levelCountsPlan n m B r
  apply congrArg (fun f => Level.liftScalar
    (Level.constantsM counts.value.rounds counts.value.depth L) >>= f)
  funext c
  rw [bind_assoc]
  simp only [pure_bind]
  rw [bind_pure_comp]
  exact Level.measuredLevelM_value x _ _

/-- Evidence-free envelope for the two public integer plans together
with the fixed rational setup expressions. -/
def publicSetupPolynomial (B r : ℕ) : ℕ :=
  54 + r + 2 * (r + 10) * logCount B + (437 + 34 * logCount B + 12 * (r + 8)) + 64

/-- One level's structural allowance per original-incidence size unit. -/
def publicStructuralPolynomial (B r : ℕ) : ℕ :=
  Level.structuralPolynomial B r + publicSetupPolynomial B r

-- Sketch: Bound the actual public integer plan charges by their
-- polynomial estimates. The fair-count plan is independent of the
-- numerical replies. Then apply the measured driver's all-reply
-- structural bound at its exact public depth.
theorem measuredPublicLevelM_work (x : Level.Input V G cuts L) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hne : ∀ C ∈ cuts, C.Nonempty) :
    (measuredPublicLevelM x B r).Ensures (fun out =>
      out.2 ≤ publicStructuralPolynomial B r * (1 + n + 2 * m)) := by
  unfold measuredPublicLevelM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro c
  let counts := Level.levelCountsPlan n m B r
  let plan := hierarchyProviderPlan (n := n) (m := m) B r c.ε c.roundQ c.repairQ
  let calls : Level.Providers V n m := plan.value
  have hcounts := Level.levelCountsPlan_poly B r n m hn hm
  have hplan := hierarchyProviderPlan_cost (n := n) (m := m) B r c.ε c.roundQ c.repairQ
  have hr : Nat.clog 2 (r + 8) ≤ r + 8 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hp : counts.cost + plan.cost + 64 ≤ publicSetupPolynomial B r := by
    unfold publicSetupPolynomial
    exact Nat.add_le_add_right (Nat.add_le_add hcounts
      (hplan.trans (by omega))) _
  have hd := (Level.publicCounts_le B r n m hn hm).2
  rw [Method.ensures_bind]
  refine (Level.measuredLevelM_poly x
    (Level.concreteNode c.φ c.ε counts.value.rounds calls) B r counts.value.depth hn hL hd hne).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  change out.2 + counts.cost + plan.cost + 64 ≤ _
  let w := 1 + n + 2 * m
  have hw : 1 ≤ w := by dsimp [w]; omega
  change out.2 ≤ Level.structuralPolynomial B r * w at hout
  unfold publicStructuralPolynomial
  calc
    _ ≤ Level.structuralPolynomial B r * w + publicSetupPolynomial B r := by omega
    _ ≤ Level.structuralPolynomial B r * w + publicSetupPolynomial B r * w :=
      Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (publicSetupPolynomial B r) hw) _
    _ = _ := by rw [Nat.add_mul]

end BlockFlow.Impl.Hierarchy
