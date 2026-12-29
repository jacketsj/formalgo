import BlockFlow.Applications.Circuit.Precision.FiniteService

/-! # A combined scalar-work bound

The forward pass costs at most one floating arithmetic invocation
per gate. The reverse pass uses one split and at most two signed
transfers per gate, and the final rescaling is charged once for
each input coordinate. The public adjoint-width cap is supplied
by the weighted absolute-mass estimate.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid Gen.Curvature

variable {J : Nat}

theorem seed_canonical (b : Nat) (c : Circuit J) : CanonicalVector (seed b c) := by
  intro i
  by_cases h : i=c.out
  · subst i; simp [seed,canonical]
  · have hn : c.out.val ≠ i.val := fun h' => h (Fin.ext h'.symm)
    simp [seed,Vector.getElem_set_ne c.out.isLt i.isLt hn,canonical]

theorem zeros_canonical (J : Nat) : CanonicalVector (zeros J) := by
  intro i; simp [zeros,canonical]

theorem seed_map (b : Nat) (c : Circuit J) :
    (seed b c).map (Engine.FixedGrid.value (scale b)) =
      (Vector.replicate c.size (0 : ℝ)).set c.out.val 1 := by
  simp [seed,Engine.FixedGrid.value,raw,div_self (show (scale b : ℝ) ≠ 0 by unfold scale; positivity)]

theorem zeros_map (b J : Nat) :
    (zeros J).map (Engine.FixedGrid.value (scale b)) = Vector.replicate J (0 : ℝ) := by
  simp [zeros,Engine.FixedGrid.value,raw]

/-- The arithmetic work of the entire represented value-gradient
service, with W bounding the signed grid adjoint magnitudes.
Only the explicitly represented table executor and input packing
remain outside this scalar-work allowance. -/
theorem finite_service_work (b W : Nat) (hb : 1 ≤ b) (c : Circuit J)
    (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ)
    (hl : LeafRep b literal input x) (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (hW : (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*Q) ≤ 2^W) :
    (finiteService b c literal input).scalarWork ≤
      c.size*(32*b+8*W+85)+J*(28*b+12*W+58) := by
  let F := forwardCounted b literal input c.dag
  let v := F.1
  let z := normalizedWords b c v
  let η := 2/(scale b : ℝ)
  let M := (c.formalDegree : ℝ)+2*(c.size : ℝ)*η*Q
  have hη : 0 ≤ η := by dsimp [η,scale]; positivity
  have hf := forward_exact b literal input x c.dag hl.1 hl.2
  have hv : ∀ i : Fin c.size, Valid b v[i.val] := fun i => (hf.1 i).1
  have hfm : v.map (real b) = forward (floatingRound b) x c.dag :=
    forward_table_map b literal input x c hl
  have htrace := normalized_trace c x hs hx Q hQ hdegree (floatingRound b) (gridRound b)
    (gridRound b) hη hη (floating_rounds b hb) (grid_split b) (grid_abs b)
  have htrace' : Routes.TraceMass (gridRound b) M (routes (gridRound b) c.dag (v.map (real b)))
      c.dag.degrees ((seed b c).map (Engine.FixedGrid.value (scale b)))
      ((zeros J).map (Engine.FixedGrid.value (scale b))) := by
    rw [hfm,seed_map,zeros_map]
    exact htrace
  have hback := backward_bill_bound b W M c.dag v hv (seed b c) (zeros J)
    (seed_canonical b c) (zeros_canonical J) hW htrace'
  have hcanon := normalized_words_canonical b c v
  have hzAbs : ∀ j : Fin J, magnitude z[j.val] ≤ 2^W := by
    intro j
    have he := normalized_coordinate b literal input x c hl j
    have hm := normalized_abs c x hs hx Q hQ hdegree (floatingRound b) (gridRound b)
      (gridRound b) hη hη (floating_rounds b hb) (grid_split b) (grid_abs b) j
    have hg : |Engine.FixedGrid.value (scale b) z[j.val]| ≤ M := by
      change |Engine.FixedGrid.value (scale b) (normalizedWords b c v)[j.val]| ≤ _
      rw [he]
      exact hm
    have h : (magnitude z[j.val] : ℝ) ≤ (2:ℝ)^W := by
      rw [grid_magnitude b _ (hcanon j)]
      exact (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans hW
    exact_mod_cast h
  have hres : ∀ j : Fin J, rescaleWork (finishArg b c v z input j) ≤ 28*b+12*W+58 :=
    fun j => rescale_work_bits b W v[c.out.val] (input j) z[j.val]
      (hv c.out) (hl.2 j).1 (hzAbs j)
  have hsum : (∑ j : Fin J, rescaleWork (finishArg b c v z input j)) ≤ J*(28*b+12*W+58) := by
    calc
      _ ≤ ∑ _j : Fin J, (28*b+12*W+58) := Finset.sum_le_sum (fun j _ => hres j)
      _ = _ := by simp
  change F.2+backwardBill b c.dag v (seed b c) (zeros J)+
    (∑ j : Fin J, rescaleWork (finishArg b c v z input j)) ≤ _
  nlinarith only [hf.2,hback,hsum]

/-- One public exponent for the grid adjoints. If R bounds the
size and all formal degrees, the magnitude cap is S*Q+4nQ,
at most 8*S*R². -/
theorem adjoint_bits_public (b : Nat) (c : Circuit J) (Q R : Nat)
    (hR : 1 ≤ R) (hn : c.size ≤ R) (hQ : Q ≤ R) (hdeg : c.formalDegree ≤ Q) :
    (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*Q) ≤
      (2 : ℝ)^(b+2*Nat.clog 2 R+3) := by
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hS1 : (1 : ℝ) ≤ scale b := by exact_mod_cast (show 1 ≤ scale b from Nat.one_le_two_pow)
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hNR : (c.size : ℝ) ≤ R := by exact_mod_cast hn
  have hQR : (Q : ℝ) ≤ R := by exact_mod_cast hQ
  have hdR : (c.formalDegree : ℝ) ≤ R := by exact_mod_cast hdeg.trans hQ
  have he : (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*Q) =
      (scale b : ℝ)*c.formalDegree+4*(c.size : ℝ)*Q := by field_simp [hS.ne']; ring
  rw [he]
  have hNQ := mul_le_mul hNR hQR (Nat.cast_nonneg Q) (by positivity : 0 ≤ (R : ℝ))
  have hSD := mul_le_mul_of_nonneg_left hdR hS.le
  have hR2 : (R : ℝ) ≤ (R : ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) by positivity) (sub_nonneg.mpr hr)]
  have hS2 : (R : ℝ)^2 ≤ (scale b : ℝ)*(R : ℝ)^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hS1 (sq_nonneg (R:ℝ))
  have hp : (R : ℝ) ≤ (2:ℝ)^Nat.clog 2 R := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) R
  calc
    _ ≤ 8*(scale b : ℝ)*(R : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hR2 hS.le]
    _ ≤ 8*(scale b : ℝ)*((2:ℝ)^Nat.clog 2 R)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp _) (by positivity)
    _ = _ := by
      unfold scale
      push_cast
      rw [show b+2*Nat.clog 2 R+3 = b+(Nat.clog 2 R*2)+3 by omega,
        pow_add (2:ℝ) (b+Nat.clog 2 R*2) 3,pow_add (2:ℝ) b (Nat.clog 2 R*2),
        pow_mul (2:ℝ) (Nat.clog 2 R) 2]
      norm_num
      ring

end BlockFlow.Applications.Circuit.Precision.FloatWords
