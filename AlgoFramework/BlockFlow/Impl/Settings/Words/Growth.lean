import BlockFlow.Impl.Settings.Words.Plan
import MachineKit.MobileGrowth

/-! Polynomial machine cap for the fixed natural-fraction
blocks. Height bounds use operand sums and products, and
the guarded powers remain below their supplied cap even on
arbitrary raw inputs. This theorem is only a machine sizing
envelope; the arithmetic-work estimate uses actual logarithms. -/

namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control Formalgo

def height (a : Q) := a.1+a.2+1

variable {X : Type} [Formalgo.Code X ℕ]

instance : Growth height := by unfold height; infer_instance

instance (priority := low) heightPath (u : X → Q) [Growth.MetricPath u] :
    Growth (fun x => height (u x)) := Growth.comp height u Growth.MetricPath.le

instance natHeight {f : X → ℕ} [Growth f] : Growth (fun x => height (q (f x))) :=
  Growth.of_le (g:=fun x => f x+2) (fun _ => le_rfl)

-- Sketch: The sum of numerator and denominator is bounded
-- by the product of the two input augmented heights.
theorem height_plus (a b : Q) : height (plus a b) ≤ height a*height b := by
  unfold height plus NatFraction.add
  nlinarith

theorem height_times (a b : Q) : height (times a b) ≤ height a*height b := by
  unfold height times NatFraction.mul
  nlinarith

theorem height_quot (a b : Q) : height (quot a b) ≤ height a*height b+2 := by
  unfold quot NatFraction.div
  split
  · change 0+1+1≤_
    omega
  · unfold height
    nlinarith

theorem height_lower (a b : Q) : height (lower a b) ≤ height a+height b := by
  unfold lower NatFraction.min
  split <;> omega

theorem height_higher (a b : Q) : height (higher a b) ≤ height a+height b := by
  unfold higher NatFraction.max
  split <;> omega

instance plusHeight {a b : X → Q} [Growth fun x => height (a x)] [Growth fun x => height (b x)] :
    Growth (fun x => height (plus (a x) (b x))) :=
  Growth.of_le (g:=fun x => height (a x)*height (b x)) (fun x => height_plus _ _)
instance timesHeight {a b : X → Q} [Growth fun x => height (a x)] [Growth fun x => height (b x)] :
    Growth (fun x => height (times (a x) (b x))) :=
  Growth.of_le (g:=fun x => height (a x)*height (b x)) (fun x => height_times _ _)
instance quotHeight {a b : X → Q} [Growth fun x => height (a x)] [Growth fun x => height (b x)] :
    Growth (fun x => height (quot (a x) (b x))) :=
  Growth.of_le (g:=fun x => height (a x)*height (b x)+2) (fun x => height_quot _ _)
instance lowerHeight {a b : X → Q} [Growth fun x => height (a x)] [Growth fun x => height (b x)] :
    Growth (fun x => height (lower (a x) (b x))) :=
  Growth.of_le (g:=fun x => height (a x)+height (b x)) (fun x => height_lower _ _)
instance higherHeight {a b : X → Q} [Growth fun x => height (a x)] [Growth fun x => height (b x)] :
    Growth (fun x => height (higher (a x) (b x))) :=
  Growth.of_le (g:=fun x => height (a x)+height (b x)) (fun x => height_higher _ _)

theorem clog_le (n : ℕ) : clog n≤n := by
  unfold clog
  split
  · have h := Nat.log2_le_self (n-1)
    omega
  · omega

instance clogGrowth {f : X → ℕ} [Growth f] : Growth (fun x => clog (f x)) :=
  Growth.of_le (g:=f) (fun x => clog_le _)

instance logGrowth {f : X → Q} [Growth fun x => height (f x)] : Growth (fun x => log (f x)) :=
  Growth.of_le (g:=fun x => height (f x)) (fun x => by
    unfold log
    have h := clog_le (ceil (f x))
    exact h.trans (Nat.div_le_self _ _ |>.trans (by unfold height; omega)))

instance paramGrowth : Growth paramWork := by
  haveI : Growth (fun x : Input => exponent x) := by
    letI : Growth (fun x : Input => x.2.2.1) :=
      Growth.comp (fun n : ℕ => n) (fun x : Input => x.2.2.1)
        (fun x => Growth.MetricPath.le (u:=fun x : Input => x.2.2.1) x)
    letI : Growth (fun x : Input => 169*x.2.2.1) :=
      Growth.mul (f:=fun _ : Input => 169) (g:=fun x : Input => x.2.2.1)
    apply Growth.of_le (g:=fun x : Input => 169*x.2.2.1)
    intro x
    unfold exponent ell left
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  haveI : Growth (fun x : Input => clog (1+1300*m x+dim (m x) (count x))) := by
    unfold m count dim
    infer_instance
  unfold paramWork
  infer_instance

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 3000000 in
instance rangeGrowth : Growth rangeWork := by
  change Growth (fun x : RangeInput => 4*upLog x.2.2+6*log (downRatio x.2.2 (upLog x.2.2))+30)
  haveI : Growth (fun x : RangeInput => upLog x.2.2) := by
    unfold upLog cutoff U
    infer_instance
  haveI : Growth (fun x : RangeInput => height (downRatio x.2.2 (upLog x.2.2))) := by
    unfold downRatio lo hi rate mass U
    infer_instance
  infer_instance

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 3000000 in
instance iterationGrowth : Growth iterationWork := by
  unfold iterationWork
  haveI : Growth (fun x : PrecisionInput => height (halfRatio x)) := by
    unfold halfRatio gap U mass lo hi h eta Y bound sq
    infer_instance
  infer_instance

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 3000000 in
instance finishGrowth : Growth finishWork := by
  unfold finishWork
  haveI : Growth (fun x : FinishInput => height (bitRatio x)) := by
    unfold bitRatio mass pCount qCount U allowance
    infer_instance
  haveI : Growth (fun x : FinishInput => height (bisRatio x)) := by
    unfold bisRatio hi h downPow upPow error bound
    infer_instance
  infer_instance

end BlockFlow.Impl.Settings.Words
