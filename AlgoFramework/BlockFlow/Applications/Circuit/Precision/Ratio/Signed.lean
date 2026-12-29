import BlockFlow.Applications.Circuit.Precision.Ratio.Word

/-! # Load nonnegative values from signed numerator pairs -/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
open Engine.FixedGrid Engine.Library Precision.Physical.Width

open Engine MachineKit.Control

/-- The source rational arithmetic already uses signed numerator
parts. A nonnegative leaf can use their natural difference without
any gcd or reduction, including on noncanonical raw parts. -/
def sourceInput (x : Nat × SignedRatio.Ratio) : RatInput :=
  (x.1,x.2.1.1-x.2.1.2,x.2.2)

def sourceConvert (x : Nat × SignedRatio.Ratio) : Words := convert (sourceInput x)

theorem source_value (b : ℕ) (x : SignedRatio.Ratio) (hx : 0≤SignedRatio.model x) :
    sourceConvert (scale b,x)=literalRound b (SignedRatio.model x) := by
  unfold sourceConvert sourceInput literalRound
  rw [convert_pack]
  congr 2
  unfold SignedRatio.model raw at *
  by_cases hd : x.2=0
  · simp [hd]
  · have hpos : 0 < (x.2:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have h : (x.1.2:ℝ)≤x.1.1 := by
      by_contra! hn
      have hh := div_neg_of_neg_of_pos (sub_neg.mpr hn) hpos
      linarith
    rw [Nat.cast_sub (by exact_mod_cast h)]

theorem source_width (b W : ℕ) (x : SignedRatio.Ratio) (hx : SignedRatio.Fits x W) :
    LeafWidth b (2*W+1) (sourceConvert (scale b,x)) := by
  unfold sourceConvert sourceInput
  dsimp only
  exact convert_width b W _ _ ((Nat.sub_le _ _).trans ((part_le_magnitude _).1.trans hx.num)) hx.den

theorem source_rep (b : ℕ) (x : SignedRatio.Ratio) (hx : 0≤SignedRatio.model x) :
    Valid b (sourceConvert (scale b,x)) ∧
      real b (sourceConvert (scale b,x))=floatingRound b (SignedRatio.model x) := by
  rw [source_value b x hx]
  exact literal_valid _ _

def sourcePlan : Algorithm sourceConvert := convertedPlan.prepare sourceInput

def sourceWork (x : Nat × SignedRatio.Ratio) := 1+convertWork (sourceInput x)

theorem source_cost (x : Nat × SignedRatio.Ratio) : sourcePlan.cost x ≤ sourceWork x :=
  Nat.add_le_add_left (convert_cost _) _

theorem source_bits (b W : Nat) (x : SignedRatio.Ratio) (hx : SignedRatio.Fits x W) :
    sourceWork (scale b,x)≤4*b+14*W+43 := by
  have h := convert_bits b W (x.1.1-x.1.2) x.2
    ((Nat.sub_le _ _).trans ((part_le_magnitude _).1.trans hx.num)) hx.den
  unfold sourceWork sourceInput
  dsimp only
  omega

instance : Growth sourceWork := by unfold sourceWork convertWork dividendCap sourceInput; dsimp only; infer_instance

theorem sourceSolves : sourcePlan.kernel.Solves (fun x y => y=sourceConvert x) sourceWork :=
  sourcePlan.correct.bound source_cost

build_word sourceCompiled from sourceSolves

end BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
