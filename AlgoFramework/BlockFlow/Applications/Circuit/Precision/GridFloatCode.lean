import BlockFlow.Applications.Circuit.Precision.GridFloat
import BlockFlow.Applications.Circuit.Precision.FloatWordCode

/-! Checked word implementation of the grid-to-float conversion:
one binary logarithm, one capped power, one rounded quotient.
The cap and the numerator bound are expressed directly from the
actual raw inputs, even when their declared scale is malformed.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine Engine.Library MachineKit.Control

abbrev GridFrame := Nat × GridInput

def gridLogPlan := (Library.log2.first GridInput).prepare (fun x : GridInput => (x.2.2,x))

def gridPowerPlan := (cappedPowerLogPlan.first GridFrame).prepare
  (fun x : GridFrame => (gridPowerInput x.1 x.2,x))

def gridFloatPlan : Algorithm gridToFloat :=
  ((gridLogPlan.thenDo gridPowerPlan).thenDo
    (finishPlan.prepare (fun x : Nat × GridFrame => gridRequest x.2.1 x.1 x.2.2))).congr
      (fun _ => rfl)

def gridDividendCap (x : GridInput) : Nat := x.2.2*(max x.2.1 x.2.2+1)

theorem gridRequest_cap (x : GridInput) (k q : Nat) (hq : q ≤ max x.2.1 x.2.2) :
    (gridRequest k q x).1.1 ≤ gridDividendCap x := by
  have h1 := Nat.mul_le_mul_left x.2.2 hq
  have h2 : x.2.2 ≤ gridDividendCap x := by unfold gridDividendCap; nlinarith
  unfold gridRequest
  split
  · simp [zeroRequest]
  · split
    · exact h2
    · unfold gridDividendCap
      nlinarith only [h1]

def gridFloatWork (x : GridInput) : Nat :=
  2*x.2.2.log2+2*((max x.2.1 x.2.2).log2+1)+16+4*(gridDividendCap x).log2

theorem grid_float_cost (x : GridInput) : gridFloatPlan.cost x ≤ gridFloatWork x := by
  let k := x.2.2.log2
  let p := gridPowerInput k x
  let q := cappedPower p.1 p.2
  have hq : q ≤ max x.2.1 x.2.2 := cappedPower_le _ _
  have hf := finish_cost (gridRequest k q x)
  have hlog := Nat.log_mono_right (b := 2) (gridRequest_cap x k q hq)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hlog
  change (1+Library.log2.cost x.2.2+(1+cappedPowerLogPlan.cost p))+
    (1+finishPlan.cost (gridRequest k q x)) ≤ _
  rw [cappedPowerLogPlan_cost]
  change 1+(2*x.2.2.log2+3)+(1+(2*((max x.2.1 x.2.2).log2+1)+3))+
    (1+finishPlan.cost (gridRequest k q x)) ≤ _
  unfold gridFloatWork finishWork at *
  omega

theorem grid_float_bits (b W m : Nat) (hm : m ≤ 2^W) :
    gridFloatWork (b,scale b,m) ≤ 12*(b+W)+22 := by
  have hcap : max (scale b) m ≤ 2^(max b W) :=
    max_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      (hm.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  have hcap' : max (scale b) m+1 ≤ 2^(max b W+1) := by
    have hpow : 0 < 2^(max b W) := by positivity
    rw [Nat.pow_succ]
    omega
  have hdiv : gridDividendCap (b,scale b,m) ≤ 2^(W+(max b W+1)) := by
    change m*(max (scale b) m+1) ≤ _
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hm hcap'
  have h1 := Nat.log_mono_right (b := 2) hm
  have h2 := Nat.log_mono_right (b := 2) hcap
  have h3 := Nat.log_mono_right (b := 2) hdiv
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at h1 h2 h3
  unfold gridFloatWork
  dsimp only
  omega

instance : Growth gridFloatWork := by unfold gridFloatWork gridDividendCap; infer_instance

theorem gridFloatSolves : gridFloatPlan.kernel.Solves
    (fun x y => y = gridToFloat x) gridFloatWork :=
  gridFloatPlan.correct.bound grid_float_cost

build_word gridFloatCompiled from gridFloatSolves

end BlockFlow.Applications.Circuit.Precision.FloatWords
