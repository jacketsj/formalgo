import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Precision
import Engine.RationalWords

/-! # Exact signed-ratio projection

Each center component uses one signed quotient on the common grid.
Each shape component uses a fixed rational dilation, one quotient,
and an integer diagonal addition. The same routines work on raw
ratios with positive or zero denominators. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid

variable {n : Nat}

abbrev RatioFrame (n : Nat) := Dense.Frame SignedRatio.Ratio n

def gammaDen (n : Nat) : Nat := 32*(n+1)^2

/-- Rational dilation (1+gamma)^2, using only natural fields. -/
def stretchRatio (n : Nat) : SignedRatio.Ratio :=
  (((gammaDen n+1)^2,0),(gammaDen n)^2)

theorem stretchRatio_model (n : Nat) :
    SignedRatio.model (stretchRatio n)=(1+gamma n)^2 := by
  unfold stretchRatio gammaDen SignedRatio.model raw gamma
  push_cast
  have hp : (n:ℝ)+1≠0 := by positivity
  field_simp
  ring

/-- Projection consumes the raw post-cut ratios, without any
intermediate rational normalization. -/
def projectWords (S : Nat) (s : RatioFrame n) : WordFrame n :=
  (fun i=>SignedRatio.convert S (s.1 i),
   fun i j=>add (SignedRatio.convert S (SignedRatio.mul (stretchRatio n) (s.2 i j)))
     (diagonalWord i j))

noncomputable def ratioFrame (s : RatioFrame n) : Dense.Frame ℝ n :=
  (fun i=>SignedRatio.model (s.1 i),fun i j=>SignedRatio.model (s.2 i j))

-- Sketch: the same signed quotient defines the mathematical
-- truncation, after exact multiplication of the shape entry.
theorem projectWords_eq (S : Nat) (s : RatioFrame n) :
    projectWords S s=frameWords S (gamma n) (ratioFrame s) := by
  apply Prod.ext
  · funext i
    exact SignedRatio.convert_eq S (s.1 i)
  · funext i j
    simp only [projectWords,frameWords,shapeWords,SignedRatio.convert_eq,
      SignedRatio.model_mul,stretchRatio_model,ratioFrame]

def packRat (s : Dense.Frame ℚ n) : RatioFrame n :=
  (fun i=>RationalWords.encode (s.1 i),fun i j=>RationalWords.encode (s.2 i j))

def realFrame (s : Dense.Frame ℚ n) : Dense.Frame ℝ n :=
  (fun i=>(s.1 i:ℝ),fun i j=>(s.2 i j:ℝ))

theorem ratioFrame_packRat (s : Dense.Frame ℚ n) :
    ratioFrame (packRat s)=realFrame s := by
  apply Prod.ext
  · funext i
    exact RationalWords.model_encode _
  · funext i j
    exact RationalWords.model_encode _

/-- Use numerator and grid denominator as exact rational words. -/
def decodeRat (S : Nat) (s : WordFrame n) : Dense.Frame ℚ n :=
  (fun i=>RationalWords.decode (s.1 i,S),fun i j=>RationalWords.decode (s.2 i j,S))

theorem decodeRat_real (S : Nat) (s : WordFrame n) :
    realFrame (decodeRat S s)=decode S s := by
  have h (p : Parts) : (RationalWords.decode (p,S):ℝ)=value S p := by
    rw [RationalWords.decode_eq,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,value,raw_eq_signed]
  exact Prod.ext (funext fun i=>h _) (funext fun i=>funext fun j=>h _)

/-- Concrete exact rational projection result. The physical
version may retain the unnormalized grid words until its next
rational arithmetic call. -/
def projectRat (S : Nat) (s : Dense.Frame ℚ n) : Dense.Frame ℚ n :=
  decodeRat S (projectWords S (packRat s))

-- Sketch: observation of the new rational frame is exactly the
-- mathematical regridding used by the geometric proof.
theorem projectRat_real (S : Nat) (s : Dense.Frame ℚ n) :
    realFrame (projectRat S s)=decode S (frameWords S (gamma n) (realFrame s)) := by
  rw [projectRat,decodeRat_real,projectWords_eq,ratioFrame_packRat]

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
