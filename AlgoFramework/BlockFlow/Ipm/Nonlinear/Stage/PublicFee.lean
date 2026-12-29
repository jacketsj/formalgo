import BlockFlow.Ipm.Nonlinear.Stage.Bounds
import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Scale
import BlockFlow.Ipm.Driver.PathWork

/-!
# Uniform public price of initialization, stage transitions and exit check

Even an unsuccessful raw path has no more than the public action
limit of phase increments. Bound all powers by that index allowance,
including indices greater than the number of legal objective stages.
The cost blocks, including empty ones, contribute their declared
local oracle costs through the same mass as sparse refinements.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec Driver Loop BlockFlow.Gen BlockFlow.Applications.Power.Arithmetic
open Concrete Sparse.Bounds

variable {I : BlockInstance} (d : Problem I)

/-- One common conservative public scalar allowance. -/
noncomputable def publicFee (T : ℕ) : ℕ := 10000*mass I T*(scaleBits d.R)^2

-- Sketch: The chosen action cap is quadratic in the scale bits.
-- The power schedule is even smaller, but the quadratic bound
-- already suffices for all reached raw phases.
theorem actionBits_le : bits (actionLimit d.schedule+1) ≤ 4002*(scaleBits d.R)^2 := by
  have h := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
  have hn : actionLimit d.schedule ≤ 4000*(scaleBits d.R)^2 := by exact_mod_cast h
  have h1 : 1 ≤ (scaleBits d.R)^2 := Nat.succ_le_of_lt (pow_pos (scaleBits_pos d.data.two_le) _)
  have hb : bits (actionLimit d.schedule+1) ≤ actionLimit d.schedule+2 := by
    unfold bits
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  omega

-- Sketch: The public dyadic scale dominates the edge count.
theorem edgeLog_le : Nat.clog 2 I.m ≤ scaleBits d.R := by
  apply Nat.clog_le_of_le_pow
  have hh := d.data.edges_le.trans (le_dyadicScale d.R)
  rw [dyadicScale] at hh
  exact_mod_cast hh

-- Sketch: The main mass covers at least one unit and all original
-- edge/group counts; connectedness covers the vertices. The
-- declared cost-block term covers its local oracle budget.
theorem publicFee_components (T : ℕ) :
    let A := mass I T*(scaleBits d.R)^2
    1 ≤ A ∧ I.m ≤ A ∧ I.n ≤ 2*A ∧ I.J ≤ A ∧ I.K ≤ A ∧ I.K*T ≤ A ∧
      I.m*Nat.clog 2 I.m ≤ A ∧ bits (actionLimit d.schedule+1) ≤ 4002*A := by
  let M := mass I T
  let ell := scaleBits d.R
  let A := M*ell^2
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hM : 1 ≤ M := hm.trans (edges_le_mass I T)
  have h1 : 1 ≤ ell^2 := Nat.succ_le_of_lt (pow_pos (scaleBits_pos d.data.two_le) _)
  have hMA : M ≤ A := Nat.le_mul_of_pos_right _ (by omega)
  have heA : ell^2 ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hn := Work.size_le d.connected hm
  have hgm := groups_le (I:=I)
  have hme := (edges_le_mass I T).trans hMA
  have hk := (blocks_le_mass I T).trans hMA
  have hkt : I.K*T ≤ A := calc
    _ ≤ I.K*(1+T) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M := Nat.le_add_left _ _
    _ ≤ A := hMA
  have hel : ell ≤ ell^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (scaleBits_pos d.data.two_le)
  have hlog := Nat.mul_le_mul (edges_le_mass I T) ((edgeLog_le d).trans hel)
  have hb := (actionBits_le d).trans (Nat.mul_le_mul_left _ heA)
  exact ⟨hM.trans hMA,hme,hn.trans (Nat.mul_le_mul_left _ hme),hgm.trans hme,hk,hkt,hlog,hb⟩

-- Sketch: Substitute the linear incidence, full provider, and
-- scheduled power work into the common mass allowance.
theorem controllerCap_public (T : ℕ) :
    controllerCap I (actionLimit d.schedule) (CostTable.fullFee I.J I.K T) ≤ publicFee d T := by
  obtain ⟨h1,hm,hn,hj,hk,hT,hlog,hbits⟩ := publicFee_components d T
  unfold controllerCap exitFee statusFee strictFee CostTable.fullFee publicFee
  rw [Nat.mul_assoc 10000]
  omega

-- Sketch: All incoming raw phase indices up to the action limit
-- are covered by the same public fee.
theorem controllerFee_public (T : ℕ) (p : Phase) (hp : phaseIndex p ≤ actionLimit d.schedule) :
    controllerFee I d.schedule.halvings (CostTable.fullFee I.J I.K T) p ≤ publicFee d T :=
  (controllerFee_le I _ _ _ p hp).trans (controllerCap_public d T)

-- Sketch: Initialization uses only linear arrays and one full cost call.
theorem initialFee_public (T : ℕ) :
    initialFee I (CostTable.fullFee I.J I.K T) ≤ publicFee d T := by
  obtain ⟨h1,hm,hn,hj,hk,hT,hlog,hbits⟩ := publicFee_components d T
  unfold initialFee CostTable.fullFee publicFee
  rw [Nat.mul_assoc 10000]
  omega

-- Sketch: The final acceptance check has no stage arithmetic or forest.
theorem statusFee_public (T : ℕ) :
    statusFee I.n I.m (CostTable.fullFee I.J I.K T) ≤ publicFee d T := by
  obtain ⟨h1,hm,hn,hj,hk,hT,hlog,hbits⟩ := publicFee_components d T
  unfold statusFee strictFee CostTable.fullFee publicFee
  rw [Nat.mul_assoc 10000]
  omega

variable {L : CostTable.Layout I.J I.K} (hl : CostTable.Valid L I.block) (calls : CostTable.Calls L ℝ)
    (hCost T : ℕ) (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun out t => out.cost+t ≤ T))

include hl hc

-- Sketch: Enlarge the actual initialization fee to the public allowance.
theorem startM_public_within : (startM d calls).Within (opFee hCost) (publicFee d T) :=
  (startM_within d hl calls hCost T hc).mono (initialFee_public d T)

-- Sketch: Enlarge the stage arithmetic fee using the public index cap.
theorem stageM_public_within (initial : Params I ℝ) (p : Phase) (s : IpmState I)
    (hp : phaseIndex p ≤ actionLimit d.schedule) :
    (stageM d calls initial p s).Within (opFee hCost) (publicFee d T) :=
  (stageM_within d hl calls initial p s hCost T hc).mono (controllerFee_public d T p hp)

-- Sketch: Enlarge the guarded final check fee to the same allowance.
theorem checkM_public_within (o : Option (ExitResult I)) :
    (checkM calls d o).Within (opFee hCost) (publicFee d T) :=
  (checkM_within calls hl d o hCost T hc).mono (statusFee_public d T)

end BlockFlow.Ipm.Nonlinear.Stage
