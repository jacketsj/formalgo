import BlockFlow.Applications.Circuit.Precision.GridFloatCode
import BlockFlow.Applications.Circuit.Precision.FloatDivision
import BlockFlow.Applications.Circuit.Precision.SignedRound
import BlockFlow.Applications.Circuit.Precision.FloatBackGate

/-! # Signed finite rescaling

The sign of the grid adjoint is carried separately. Its magnitude
is converted to a normalized float before multiplying by the
nonnegative circuit value and dividing by the positive input
coordinate. All three magnitude-rounding operations are the
finite providers already related to significant-bit rounding.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid

abbrev SignedWords := Nat × Words
abbrev RescaleInput := Nat × Nat × Words × Parts × Words -- b,S,output,adjoint,input

noncomputable def signedReal (b : Nat) (w : SignedWords) : ℝ :=
  if w.1=0 then real b w.2 else -real b w.2

def adjMagnitude (x : RescaleInput) : Nat := magnitude (Engine.FixedGrid.normalize x.2.2.2.1)

def convertArg (x : RescaleInput) : GridInput := (x.1,x.2.1,adjMagnitude x)

def mulArg (f : Words) (x : RescaleInput) : Input := (x.2.1,x.2.2.1,f)

def divArg (f : Words) (x : RescaleInput) : Input := (x.2.1,f,x.2.2.2.2)

def rescaleWords (x : RescaleInput) : SignedWords :=
  let f := gridToFloat (convertArg x)
  let y := mulWords (mulArg f x)
  let z := divWords (divArg y x)
  let t := x.2.2.2.1
  (if t.1<t.2 then 1 else 0,z)

theorem signedRound_neg (b : Nat) (x : ℝ) :
    signedRound b (-x) = -signedRound b x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h' : 0 ≤ -x := by linarith
    simp [signedRound,h',not_le.mpr h]
  · simp [signedRound,floatingRound,encode,decode]
  · have h' : ¬0 ≤ -x := by linarith
    simp [signedRound,h.le,h']

theorem rescale_neg (b : Nat) (Y T X : ℝ) :
    rescale b Y (-T) X = -rescale b Y T X := by
  unfold rescale
  rw [signedRound_neg]
  simp only [mul_neg,signedRound_neg,neg_div]

theorem real_grid_magnitude (b : Nat) (t : Parts) :
    (magnitude (Engine.FixedGrid.normalize t) : ℝ)/(scale b : ℝ) =
      |Engine.FixedGrid.value (scale b) t| := by
  rw [magnitude_eq_abs _ (normalize_canonical _),raw_normalize,
    Engine.FixedGrid.value,abs_div,abs_of_nonneg (by positivity : 0 ≤ (scale b : ℝ))]

-- Sketch: At every operation use the represented nonnegative
-- magnitude theorem. For a negative original adjoint use the
-- oddness of signed significant-bit rounding; the sign bit is
-- selected by a direct comparison of its two raw parts.
theorem rescale_correct (b : Nat) (y x : Words) (t : Parts)
    (hy : Valid b y) (hx : Valid b x) :
    signedReal b (rescaleWords (b,scale b,y,t,x)) =
      rescale b (real b y) (Engine.FixedGrid.value (scale b) t) (real b x) ∧
      Valid b (rescaleWords (b,scale b,y,t,x)).2 := by
  let w := (b,scale b,y,t,x)
  let f := gridToFloat (convertArg w)
  let p := mulWords (mulArg f w)
  let q := divWords (divArg p w)
  have hf := grid_to_float_correct b (magnitude (Engine.FixedGrid.normalize t))
  have hf' : real b f = floatingRound b |Engine.FixedGrid.value (scale b) t| := by
    change real b (gridToFloat (b,scale b,magnitude (Engine.FixedGrid.normalize t))) = _
    rw [hf.1,real_grid_magnitude]
  have hv : Valid b f := hf.2
  have hp := mul_correct b y f hy hv
  have hq := div_correct b p x hp.2 hx
  change signedReal b (rescaleWords w) = _ ∧ Valid b q
  refine ⟨?_,hq.2⟩
  have hnn : 0 ≤ |Engine.FixedGrid.value (scale b) t| := abs_nonneg _
  have hfr := (floating_error b _ hnn).1
  have hmid := (floating_error b (real b y*floatingRound b |Engine.FixedGrid.value (scale b) t|)
    (mul_nonneg (real_nonneg b y) hfr)).1
  have hcalc : real b q =
      rescale b (real b y) |Engine.FixedGrid.value (scale b) t| (real b x) := by
    have hqp : real b q = floatingRound b (real b p/real b x) := hq.1
    have hpp : real b p = floatingRound b (real b y*real b f) := hp.1
    rw [hqp,hpp,hf']
    unfold rescale
    rw [show signedRound b |Engine.FixedGrid.value (scale b) t| =
        floatingRound b |Engine.FixedGrid.value (scale b) t| by simp [signedRound]]
    rw [show signedRound b (real b y*floatingRound b |Engine.FixedGrid.value (scale b) t|) =
        floatingRound b (real b y*floatingRound b |Engine.FixedGrid.value (scale b) t|)
      by simp [signedRound,mul_nonneg (real_nonneg b y) hfr]]
    rw [show signedRound b (floatingRound b (real b y*floatingRound b |Engine.FixedGrid.value (scale b) t|)/real b x) =
        floatingRound b (floatingRound b (real b y*floatingRound b |Engine.FixedGrid.value (scale b) t|)/real b x)
      by simp [signedRound,div_nonneg hmid (real_nonneg b x)]]
  by_cases h : t.1<t.2
  · have hT : Engine.FixedGrid.value (scale b) t ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      unfold raw
      have hh : (t.1 : ℝ) < t.2 := by exact_mod_cast h
      linarith
    change signedReal b (if t.1<t.2 then 1 else 0,q) = _
    simp only [h,if_true,signedReal,one_ne_zero,if_false]
    rw [hcalc,abs_of_nonpos hT,rescale_neg,neg_neg]
  · have hT : 0 ≤ Engine.FixedGrid.value (scale b) t := by
      apply div_nonneg _ (by positivity)
      unfold raw
      have hh : (t.2 : ℝ) ≤ t.1 := by exact_mod_cast (le_of_not_gt h)
      linarith
    change signedReal b (if t.1<t.2 then 1 else 0,q) = _
    simp only [h,if_false,signedReal,if_true]
    rw [hcalc,abs_of_nonneg hT]

end BlockFlow.Applications.Circuit.Precision.FloatWords
