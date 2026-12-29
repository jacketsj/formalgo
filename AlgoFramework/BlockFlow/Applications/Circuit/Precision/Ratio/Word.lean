import BlockFlow.Applications.Circuit.Precision.Ratio.Width

/-! # Compile rational normalization and bound its word work -/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
open Engine.FixedGrid Engine.Library Precision.Physical.Width

open Engine MachineKit.Control

abbrev NumFrame := Nat × RatInput
abbrev LogsFrame := Nat × NumFrame
abbrev PowerFrame := Nat × LogsFrame

def numPlan := (Library.log2.first RatInput).prepare (fun x : RatInput => (x.2.1,x))

def denPlan := (Library.log2.first NumFrame).prepare
  (fun x : NumFrame => (x.2.2.2,x))

def alignPlan := (cappedPowerLogPlan.first LogsFrame).prepare
  (fun x : LogsFrame => (powerInput x.2.1 x.1 x.2.2,x))

def convertedPlan : Algorithm convert :=
  (((numPlan.thenDo denPlan).thenDo alignPlan).thenDo
    (divPlan.prepare (fun x : PowerFrame => aligned x.2.2.1 x.2.1 x.1 x.2.2.2))).congr
      (fun _ => rfl)

def dividendCap (x : RatInput) := 2*x.1*x.2.1*(max x.2.1 x.2.2+1)

theorem aligned_num_le (x : RatInput) (k l p : Nat) (hp : p≤ max x.2.1 x.2.2) :
    (aligned k l p x).2.1.2≤x.2.1*(max x.2.1 x.2.2+1) := by
  unfold aligned
  split
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.le_mul_of_pos_right _ (by omega)

theorem dividend_bound (x : RatInput) (k l p : Nat) (hp : p≤ max x.2.1 x.2.2) :
    (divRequest (aligned k l p x)).1.1 ≤ dividendCap x := by
  refine (div_request_growth _).trans ?_
  have he : (aligned k l p x).1=x.1 := by unfold aligned; split <;> rfl
  rw [he]
  unfold dividendCap
  have h := Nat.mul_le_mul_left (2*x.1) (aligned_num_le x k l p hp)
  simpa [Nat.mul_assoc] using h

def convertWork (x : RatInput) := 2*x.2.1.log2+2*x.2.2.log2+
  2*((max x.2.1 x.2.2).log2+1)+4*(dividendCap x).log2+32

-- Sketch: two leading-bit scans, one capped alignment power, then
-- the same checked divPlan used for the circuit arithmetic. Charge
-- each actual subcall on its local argument, even malformed inputs.
theorem convert_cost (x : RatInput) : convertedPlan.cost x ≤ convertWork x := by
  let k := x.2.1.log2
  let l := x.2.2.log2
  let p := powerInput k l x
  let a := cappedPower p.1 p.2
  have ha : a≤ max x.2.1 x.2.2 := cappedPower_le _ _
  have hdiv := div_cost (aligned k l a x)
  have hlog := Nat.log_mono_right (b:=2) (dividend_bound x k l a ha)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hlog
  change ((1+Library.log2.cost x.2.1)+(1+Library.log2.cost x.2.2))+
    (1+cappedPowerLogPlan.cost p)+(1+divPlan.cost (aligned k l a x)) ≤ _
  rw [cappedPowerLogPlan_cost]
  change ((1+(2*x.2.1.log2+3))+(1+(2*x.2.2.log2+3)))+
    (1+(2*((max x.2.1 x.2.2).log2+1)+3))+
    (1+divPlan.cost (aligned k l a x)) ≤ _
  unfold convertWork divWork finishWork at *
  omega

-- Sketch: the aligned numerator never exceeds the product of
-- the two operand envelopes times two; the scale contributes b bits.
theorem convert_bits (b W n d : Nat) (hn : n≤2^W) (hd : d≤2^W) :
    convertWork (scale b,n,d) ≤ 4*b+14*W+42 := by
  have hm := max_le hn hd
  have hv : max n d+1≤2^(W+1) := by
    have hp : 0<2^W := by positivity
    rw [Nat.pow_succ]
    omega
  have hcap : dividendCap (scale b,n,d) ≤ 2^(b+2*W+2) := by
    unfold dividendCap scale
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left (2*2^b) hn) hv
    refine h.trans_eq ?_
    rw [← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add]
    congr 1
    omega
  have h1 : n.log2≤W := by simpa [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hn
  have h2 : d.log2≤W := by simpa [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hd
  have h3 : (max n d).log2≤W := by simpa [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hm
  have h4 : (dividendCap (scale b,n,d)).log2≤b+2*W+2 := by
    simpa [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hcap
  unfold convertWork
  dsimp only
  omega

instance : Growth convertWork := by unfold convertWork dividendCap; infer_instance

theorem convertSolves : convertedPlan.kernel.Solves (fun x y => y=convert x) convertWork :=
  convertedPlan.correct.bound convert_cost

build_word ratioCompiled from convertSolves

end BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
