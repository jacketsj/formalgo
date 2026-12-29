import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightGrowth

/-! # Root bisection with logarithmic dimension precision

The root algorithm depends on its first argument only through the
number of halvings. The same method with the ceiling log dimension
has sufficient relative accuracy, keeping endpoint widths small. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine BlockFlow.Spec

/-- Number of dimension-dependent bits in a root approximation. -/
def rootBits (n : Nat) : Nat := Nat.clog 2 (n+1)

/-- The actual bisection routine with logarithmic extra precision. -/
def shortRootM {V : Type} (n M : Nat) := Root.rootM (V:=V) (rootBits n) M

-- Sketch: the bracket length is 2^-M/(4*2^k), where k is
-- a dyadic dimension envelope. The same estimate as the original
-- root proof applies since 2^k≥n+1.
theorem shortRootM_close (n M : Nat) (t : ℝ) (ht : 0<t)
    (hl : ((2:ℝ)^M)⁻¹ ≤ Real.sqrt t) (hh : Real.sqrt t ≤ (2:ℝ)^M) :
    RootClose (n:ℝ) t (evalExact (shortRootM n M t)) := by
  let k := rootBits n
  have hbr := Root.bisectM_bracket t ht.le (Root.rounds k M) (0,(2:ℝ)^M)
    le_rfl (Real.sqrt_nonneg _) hh
  let s := evalExact (Root.bisectM t 2 (Root.rounds k M) (0,(2:ℝ)^M))
  change 0 ≤ s.1 ∧ s.1 ≤ Real.sqrt t ∧ Real.sqrt t ≤ s.2 ∧
    s.2-s.1=((2:ℝ)^M-0)/(2^(Root.rounds k M)) at hbr
  have he : evalExact (shortRootM n M t)=s.2 := by
    unfold shortRootM Root.rootM
    simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,Rat.cast_pow,
      Rat.cast_ofNat,evalExact_pure]
    rfl
  rw [he]
  refine ⟨ht,hbr.2.2.1,?_⟩
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^k := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (n+1)
  have hp : (0:ℝ)<2^M := by positivity
  have hw : (2:ℝ)^M/(2^(Root.rounds k M)) ≤ rootMargin n*Real.sqrt t := by
    calc
      _ = ((2:ℝ)^M)⁻¹/(4*2^k) := by
        unfold Root.rounds
        rw [pow_add,pow_add,show 2*M=M+M by omega,pow_add]
        norm_num
        field_simp
      _  ≤  ((2:ℝ)^M)⁻¹/(4*((n:ℝ)+1)) :=
        div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity) (by linarith)
      _  ≤  Real.sqrt t/(4*((n:ℝ)+1)) := div_le_div_of_nonneg_right hl (by positivity)
      _ = _ := by unfold rootMargin; ring
  rw [sub_zero] at hbr
  nlinarith [hbr.2.2.2,hbr.2.1]

/-- Root upper exponent using the factor bound and logarithmic
dimension envelope, while the lower exponent remains B. -/
def rootCap (n B U : Nat) : Nat := max B (U+rootBits n)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : Nat}

-- Sketch: the normalized normal has norm between one and n.
-- The pullback mass therefore lies in the stated public bracket.
theorem short_root_range (b : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u a : E} {r : ℝ} (hr : 0<r) (hs : s.Valid u r)
    (ha : a ≠ 0) {B U M : Nat} (hlo : ((2:ℝ)^B)⁻¹ ≤ r)
    (hup : TransposeBound s ((2:ℝ)^U)) (hM : rootCap n B U ≤ M) :
    RootClose (n:ℝ) (cutMass s.factor s.transpose (Dense.normalized b a))
      (evalExact (shortRootM n M (cutMass s.factor s.transpose (Dense.normalized b a)))) := by
  obtain ⟨_,h1,h2⟩ := Dense.normalized_spec b ha (0:E)
  have hn : Dense.normalized b a ≠ 0 := by
    intro he
    rw [he,norm_zero] at h1
    norm_num at h1
  have hp := pullback_ne_zero hr hs hn
  apply shortRootM_close _ _ _ (cutMass_pos hs.1 hp)
  · rw [cutMass_eq hs.1,Real.sqrt_sq (norm_nonneg _)]
    calc
      _  ≤  ((2:ℝ)^B)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ (by norm_num) ((le_max_left _ _).trans hM))
      _  ≤  r := hlo
      _  ≤  r*‖Dense.normalized b a‖ := by simpa using mul_le_mul_of_nonneg_left h1 hr.le
      _  ≤  _ := transpose_lower hr hs hn
  · rw [cutMass_eq hs.1,Real.sqrt_sq (norm_nonneg _)]
    have hn' : (n:ℝ) ≤ (2:ℝ)^rootBits n := by
      have hh : (n:ℝ)+1 ≤ (2:ℝ)^rootBits n := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (n+1)
      linarith
    calc
      _  ≤  (2:ℝ)^U*‖Dense.normalized b a‖ := hup _
      _  ≤  (2:ℝ)^U*(2:ℝ)^rootBits n :=
        mul_le_mul_of_nonneg_left (h2.trans hn') (by positivity)
      _ = (2:ℝ)^(U+rootBits n) := by rw [pow_add]
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hM)

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
