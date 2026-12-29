import BlockFlow.Impl.Fair.FinalizeWords.Scalar
import BlockFlow.Impl.Fair.TraceFinalize
import BlockFlow.Impl.Finite.GuardBinary

/-! # The exact guarded finalization constants -/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open BlockFlow.Impl.Finite.RationalService (guard_add guard_div binary)

variable {l W : ℕ} {ε q : ℚ}

theorem guard_mul {a b : ℚ} (ha : RatWidth W a) (hb : RatWidth W b) (hp : RatWidth W (a*b)) :
    Guard.run (2^W,3,encode a,encode b) = Service.scalar (encode (a*b)) :=
  binary ha hb hp (by simp [Service.reply,mul_encode])

theorem inv_eq {x : ℚ} (hx : RatWidth W x) (hw : 1 ≤ W) :
    scalar (inv (2^W,encode x)) = (2^W,encode (1/x)) := by
  have hr : RatWidth W (1/x) := by rw [one_div]; exact hx.inv
  have ho : ((1,0),1) = encode 1 := rfl
  simp only [scalar,inv,ho,guard_div (RatWidth.one.mono hw) hx hr]
  rfl

theorem rate_width (hq : RatWidth l q) : RatWidth (2+l) (1/(2*q)) := by
  have h2 : RatWidth 2 2 := by unfold RatWidth; decide
  rw [one_div]
  exact (h2.mul_tight hq).inv

theorem rate_eq (hq : RatWidth l q) (hw : 2+l ≤ W) :
    rate (2^W,encode q) = (2^W,encode (1/(2*q))) := by
  have h2 : RatWidth 2 2 := by unfold RatWidth; decide
  have hd := (h2.mul_tight hq).mono hw
  have ht : scalar (twice (2^W,encode q)) = (2^W,encode (2*q)) := by
    change (2^W, (Guard.run (2^W,3,encode 2,encode q)).2.1) = _
    rw [guard_mul (h2.mono (by omega)) (hq.mono (by omega)) hd]
    rfl
  rw [rate,ht,inv_eq hd (by omega)]

theorem reserve_eq (he : RatWidth l ε) (hw : l+5 ≤ W) :
    reserve (2^W,encode ε) = (2^W,encode (ε/24)) := by
  have ht : RatWidth 5 24 := by unfold RatWidth; decide
  have hd : RatWidth W (ε/24) := by
    rw [div_eq_mul_inv]
    exact (he.mul_tight ht.inv).mono hw
  change (2^W,(Guard.run (2^W,4,encode ε,encode 24)).2.1) = _
  rw [guard_div (he.mono (by omega)) (ht.mono (by omega)) hd]
  rfl

theorem part_width (he : RatWidth l ε) : RatWidth (l+4) (ε/8) := by
  have h8 : RatWidth 4 8 := by unfold RatWidth; decide
  rw [div_eq_mul_inv]
  exact he.mul_tight h8.inv

theorem shrink_width (he : RatWidth l ε) : RatWidth (l+6) (Grid.shrink ε) := by
  rw [Grid.shrink,one_div]
  exact (RatWidth.one.add_tight (part_width he)).inv.mono (by omega)

theorem shrink_eq (he : RatWidth l ε) (hw : l+6 ≤ W) :
    shrink (2^W,encode ε) = (2^W,encode (Grid.shrink ε)) := by
  have h8 : RatWidth 4 8 := by unfold RatWidth; decide
  have hp := (part_width he).mono (show l+4 ≤ W by omega)
  have hd := (RatWidth.one.add_tight (part_width he)).mono (show 1+(l+4)+1 ≤ W by omega)
  have ha : scalar (eighth (2^W,encode ε)) = (2^W,encode (ε/8)) := by
    change (2^W,(Guard.run (2^W,4,encode ε,encode 8)).2.1) = _
    rw [guard_div (he.mono (by omega)) (h8.mono (by omega)) hp]
    rfl
  have hb : scalar (plusOne (2^W,encode (ε/8))) = (2^W,encode (1+ε/8)) := by
    change (2^W,(Guard.run (2^W,1,encode 1,encode (ε/8))).2.1) = _
    rw [guard_add (RatWidth.one.mono (by omega)) hp hd]
    rfl
  rw [shrink,ha,hb,inv_eq hd (by omega)]
  rfl

end BlockFlow.Impl.Fair.FinalizeWords
