import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Magnitude
import BlockFlow.Gen.RatWidthLinear
import Engine.RationalReduction

/-! # Widths of stored grid words and rational dilations

The storage width depends on the grid and the geometric upper
exponent, with no dependence on the previous rational denominators.
The shape inflation needs only a logarithmic number of extra bits. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid BlockFlow.Gen

variable {n : Nat}

def stretchBits (n : Nat) : Nat := 12+4*Nat.clog 2 (n+1)

-- Sketch: bound gammaDen by 2^(5+2*clog(n+1)), allow one
-- additional bit for its successor, and then square both fields.
theorem stretchRatio_fits (n : Nat) : SignedRatio.Fits (stretchRatio n) (stretchBits n) := by
  let k := Nat.clog 2 (n+1)
  have h : n+1≤2^k := Nat.le_pow_clog (by decide) _
  have hd : gammaDen n≤2^(5+2*k) := by
    unfold gammaDen
    rw [pow_add,show 2*k=k*2 by omega,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  have hp : gammaDen n+1≤2^(6+2*k) := by
    rw [show 6+2*k=(5+2*k)+1 by omega,pow_succ]
    have hp : 0<2^(5+2*k) := by positivity
    omega
  have hq : (gammaDen n+1)^2≤2^stretchBits n := by
    unfold stretchBits
    change _≤2^(12+4*k)
    rw [show 12+4*k=(6+2*k)*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left hp _
  exact ⟨by simpa [stretchRatio,magnitude] using hq,
    (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans hq⟩

/-- Uniform exponent for center and shape numerators when the
retained center and factor bound both fit the geometric exponent. -/
def storageBits (n B J : Nat) : Nat := gridBits n B+2*J+1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Sketch: multiply the grid by the coordinate bound 2*2^J
-- or by the shape bound (2^J)^2. Both fit the common envelope.
theorem stored_fits (basis : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u : E} {r : ℝ} (B J : Nat) (hr : 0≤r)
    (hu : ‖u‖≤(2:ℝ)^J) (hs : s.Valid u r) (hb : TransposeBound s ((2:ℝ)^J))
    (w : WordFrame n)
    (hc : (∀ i,canonical (w.1 i)) ∧ ∀ i j,canonical (w.2 i j))
    (hf : Dense.frame basis s=decode (grid n B) w) :
    (∀ i,SignedRatio.Fits (w.1 i,grid n B) (storageBits n B J)) ∧
      ∀ i j,SignedRatio.Fits (w.2 i j,grid n B) (storageBits n B J) := by
  have hu' : ‖u‖≤((2^J:Nat):ℝ) := by simpa using hu
  have hb' : TransposeBound s ((2^J:Nat):ℝ) := by simpa using hb
  obtain ⟨hc',hs'⟩ := wordFrame_magnitude basis hr (by unfold grid; positivity)
    hu' hs hb' w hc hf
  have hden : grid n B≤2^storageBits n B J := by
    unfold grid storageBits
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · intro i
    refine ⟨(hc' i).trans ?_,hden⟩
    rw [grid,storageBits,Nat.pow_add,Nat.pow_add,Nat.pow_one]
    have hj : (2:Nat)^J≤2^(2*J) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_assoc,Nat.mul_two]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hj hj)
  · intro i j
    refine ⟨(hs' i j).trans ?_,hden⟩
    rw [grid,storageBits,←Nat.pow_mul,show J*2=2*J by omega,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

-- Sketch: canonical rational reduction only decreases the two
-- integer fields. One spare bit yields the strict RatWidth form.
theorem decodeWidth {a : SignedRatio.Ratio} {w : Nat} (ha : SignedRatio.Fits a w) :
    RatWidth (w+1) (RationalWords.decode a) := by
  have h := RationalWords.reduce_fits ha
  rw [RationalWords.reduce_eq] at h
  have hn := h.num
  rw [RationalWords.encode_magnitude] at hn
  exact ⟨hn.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    h.den.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
