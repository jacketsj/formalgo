import BlockFlow.Applications.Power.ServicesLocal
import BlockFlow.Ipm.Nonlinear.Adaptive.Services

/-! # Actual weighted-power services for the adaptive driver

Prepare the common sparse group layout and inverse ranks once.
The local weighted-power provider uses those arrays on every
value/gradient invocation, and its original cost contract is
proved for the very same arithmetic method.
-/
namespace BlockFlow.Applications.Power.Services
open Engine BlockFlow.Spec
open BlockFlow.Ipm.Nonlinear.CostTable BlockFlow.Ipm.Nonlinear.Adaptive

variable {m n J K r : Nat} {P : Partition m J K}
  (W : Weights P r) (N : Network n m) (p : Nat)

/-- Actual prepared layout and local provider family, including
the one-time structural charge of the two static passes. -/
def prepare : Charged (Costs (W.problem N p)) :=
  let lp := preparePlan P.block
  let hl : Valid lp.value P.block := by rw [preparePlan_value]; exact rows_valid _
  let rp := rankPlan lp.value
  let hr := rankPlan_rep hl
  ⟨⟨lp.value,hl,rp.value,hr,calls W lp.value p,calls_spec W hl rp.value hr N p⟩,
    lp.cost+rp.cost⟩

-- Sketch: Both static passes visit the original grouped entries
-- only once, plus one linear pass over declared block records.
theorem prepare_cost : (prepare W N p).cost ≤ 18*J+9*K := by
  let lp := preparePlan P.block
  have hl : Valid lp.value P.block := by rw [preparePlan_value]; exact rows_valid _
  have h₁ := preparePlan_cost P.block
  have h₂ := rankPlan_cost hl
  change lp.cost ≤ _ at h₁
  change (rankPlan lp.value).cost ≤ _ at h₂
  change lp.cost+(rankPlan lp.value).cost ≤ _
  omega

/-- The genuine adaptive services for the weighted-power application.
This record can be passed unchanged to the public nonlinear driver. -/
def costs : Costs (W.problem N p) := (prepare W N p).value

/-- Uniform local callback allowance in the original maximum
block arity, using the exact number of weighted rows. -/
noncomputable def fee : Nat := blockFee r (W.problem N p).arity p

-- Sketch: For each block use the fixed sparse layout's true
-- width and the measured local provider. The original maximum
-- arity dominates this width even for empty blocks.
theorem costs_priced (hCost : Nat) : (costs W N p).Priced hCost (fee W N p) := by
  intro B u
  let c := costs W N p
  have h := calls_accounts W (L:=c.layout) p B u hCost
  refine h.weaken ?_
  intro z t hz
  exact hz.trans (blockFee_mono r p (width_le_arity (W.problem N p) c.valid B))

/-- Use any declared common bound on the application's block
arity without changing the actual methods. -/
theorem costs_priced_of_arity (hCost k : Nat) (hk : (W.problem N p).arity ≤ k) :
    (costs W N p).Priced hCost (blockFee r k p) := by
  intro B u
  exact (costs_priced W N p hCost B u).weaken
    (fun _ _ h=>h.trans (blockFee_mono r p hk))

-- Sketch: The fee is linear in the number of weighted rows and
-- in the local dimension, with a logarithmic power factor.
theorem blockFee_bound (r k p : Nat) :
    blockFee r k p ≤ 30*(r+1)*(k+Arithmetic.bits p+1) := by
  unfold blockFee
  have h₁ : 4*k+4 ≤ 30*(k+Arithmetic.bits p+1) := by omega
  have h₂ : 24*k+10*Arithmetic.bits p+30 ≤ 30*(k+Arithmetic.bits p+1) := by omega
  calc
    _ ≤ 30*(k+Arithmetic.bits p+1)+r*(30*(k+Arithmetic.bits p+1)) :=
      Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
    _ = _ := by ring

end BlockFlow.Applications.Power.Services
