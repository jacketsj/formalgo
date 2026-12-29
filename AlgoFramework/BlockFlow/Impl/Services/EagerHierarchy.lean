import BlockFlow.Impl.Services.Hierarchy
import BlockFlow.Impl.Hierarchy.FullMeasure
import BlockFlow.Impl.Settings.ParameterPlan

/-!
# Measured graph service and eager hierarchy installation

The actual trimmed split-graph request checks its public dimensions,
constructs its dyadic scale and gathers scaled capacities once. It
then runs the eager measured hierarchy. Unscaling the sparse guarantee
is a consequence of homogeneity: the same represented row family is
returned, with no additional family traversal.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy

variable {V : Type} [Inhabited V]

/-- Local structural allowance for the public integer scale and size
guards, plus the split-graph and scaled-capacity record passes.
Integer arithmetic is counted in expression operations here. -/
def graphSetupBill (n m ell : ℕ) : ℕ :=
  64 * (ell + 1) + 16 * (1 + n + 5 * m)

/-- Actual measured graph service. Rejected sizes still pay the
public guard allowance. A legal graph retains the complete eager
hierarchy charge together with its own local setup. -/
def fullMeasuredGraphM (a : ℕ) (r : Online.Request V) :
    Method (Level.Ret V) (Option (Sampling.Family (r.n + r.m)) × ℕ) := do
  let B := Online.bound r.ell
  let bill := graphSetupBill r.n r.m r.ell
  if r.n + r.m ≤ B ∧ r.m + r.m ≤ B then
    let w ← Level.liftScalar (scaleM r.weights r.ell)
    let out ← fullMeasuredBuilderM (splitGraph r.graph) w B (a + 1)
    pure (out.1, out.2 + bill)
  else pure (none, bill)

-- Sketch: The scale and size guard are the original operations.
-- Erasing the measured hierarchy gives the original graph result
-- on every opaque reply path.
theorem fullMeasuredGraphM_value (a : ℕ) (r : Online.Request V) :
    Prod.fst <$> fullMeasuredGraphM a r = graphM (builderM (V := V)) a r := by
  unfold fullMeasuredGraphM graphM
  dsimp only
  split
  · rw [← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => Level.liftScalar (scaleM r.weights r.ell) >>= f)
    funext w
    rw [bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp, fullMeasuredBuilderM_value]
  · rfl

/-- Structural coefficient of the complete measured graph channel,
including the public scale and guard. -/
def graphStructuralCoefficient (a B : ℕ) : ℕ :=
  fullHierarchyStructuralPolynomial B (a + 1) + 64 * (logCount B + 1) + 16

-- Sketch: The public scale exponent controls the logarithm of the
-- guarded size envelope. Thus both branches' setup fits the common
-- incidence-size fee; the accepted branch adds the hierarchy charge.
theorem fullMeasuredGraphM_work (a : ℕ) (r : Online.Request V) :
    (fullMeasuredGraphM a r).Ensures (fun out =>
      out.2 ≤ graphStructuralCoefficient a (Online.bound r.ell) * (1 + r.n + 5 * r.m)) := by
  let B := Online.bound r.ell
  let w := 1 + r.n + 5 * r.m
  let H := fullHierarchyStructuralPolynomial B (a + 1)
  let S := 64 * (logCount B + 1) + 16
  have hb : graphSetupBill r.n r.m r.ell ≤ S * w := by
    have hlog : logCount B = 35 * r.ell + 2 := Settings.bound_logCount _
    have hw : 1 ≤ w := by unfold w; omega
    change 64 * (r.ell + 1) + 16 * w ≤ S * w
    unfold S
    rw [Nat.add_mul]
    apply Nat.add_le_add_right
    calc
      _ ≤ 64 * (logCount B + 1) := by omega
      _ ≤ 64 * (logCount B + 1) * w := Nat.le_mul_of_pos_right _ hw
  unfold fullMeasuredGraphM
  dsimp only
  split
  · rename_i h
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro cap
    rw [Method.ensures_bind]
    refine (fullMeasuredBuilderM_work (splitGraph r.graph) cap B (a + 1) h.1 h.2).weaken ?_
    intro out hout
    apply (Method.ensures_pure _ _).mpr
    have hh : out.2 ≤ H * w := hout.trans (Nat.mul_le_mul_left _ (by unfold w; omega))
    change out.2 + graphSetupBill r.n r.m r.ell ≤ (H + 64 * (logCount B + 1) + 16) * w
    rw [Nat.add_assoc]
    change _ ≤ (H + S) * w
    rw [Nat.add_mul]
    exact Nat.add_le_add hh hb
  · apply (Method.ensures_pure _ _).mpr
    change graphSetupBill r.n r.m r.ell ≤ (H + 64 * (logCount B + 1) + 16) * w
    rw [Nat.add_assoc]
    change _ ≤ (H + S) * w
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- Eager graph channel retaining the implementation of the measured
hierarchy and its structural setup. -/
def eagerGraphM (a : ℕ) (r : Online.Request V) :
    Method (Level.Ret V) (Option (Sampling.Family (r.n + r.m))) :=
  Prod.fst <$> fullMeasuredGraphM a r

-- Sketch: Use the measured service's exact erasure equality.
theorem eagerGraphM_eq (a : ℕ) (r : Online.Request V) :
    eagerGraphM a r = graphM (builderM (V := V)) a r :=
  fullMeasuredGraphM_value a r

/-- Install the eager graph channel and retain the numerical settings
channel. -/
def withEagerHierarchy (a : ℕ) (f : Controls V) : Program V :=
  ⟨eagerGraphM a, f⟩

-- Sketch: The graph channel has the same method tree and the
-- settings channel is unchanged.
theorem withEagerHierarchy_eq (a : ℕ) (f : Controls V) :
    withEagerHierarchy a f = withHierarchy a f := by
  unfold withEagerHierarchy withHierarchy install
  congr 1
  funext r
  exact eagerGraphM_eq a r

-- Sketch: Homogeneity transfers the sparse guarantee for the
-- exact same represented rows.
theorem withEagerHierarchy_ok (a : ℕ) (f : Controls ℝ) :
    Sampling.FamiliesOK a (withEagerHierarchy a f).kernel.family := by
  rw [withEagerHierarchy_eq]
  exact withHierarchy_ok a f

-- Sketch: Equality of the request trees transports the original
-- scalar and random-bit prices.
theorem withEagerHierarchy_fits (a : ℕ) {f : Controls V} {hCost u : ℕ}
    (hf : ∀ x, (f x).Within (opFee hCost) u) (t : Scope) :
    (withEagerHierarchy a f).Fits t hCost (t.graphFee (graphCoefficient a)) u := by
  rw [withEagerHierarchy_eq]
  exact withHierarchy_fits a hf t

end BlockFlow.Impl.Services
