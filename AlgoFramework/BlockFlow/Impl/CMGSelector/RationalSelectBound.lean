import BlockFlow.Impl.CMGSelector.RationalSelectorWidth

/-!
# Width of the complete scalar RST selector

The weighted moments, centered energies and near-mass scans use
their checked common grids. Only a constant number of scalar
divisions and products connect these scans. Their composed public
bit envelope is linear in the input grid and magnitude bit bounds
and the logarithm of the active-list size.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n D F U M N H k W R : ℕ}

-- Sketch: The fixed expressions have depth bounded by three
-- multiplication/division stages. The near and far scans use
-- the shared centered grid and the original degree-mass grid.
theorem thresholdPhase_trace (d p : Fin n → ℚ) (active : List (Fin n))
    (S Q neg μ two nine nineQuarter : ℚ)
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v))
    (hμ : GridBound U H μ) (hD : 0 < D) (hF : 0 < F) (hU : 0 < U)
    (hlen : active.length ≤ R) (hMass : gridWidth D (R*M) ≤ W)
    (hSq : 4*gridWidth (centerGrid F U) (N+H)+1 ≤ W)
    (hS : RatWidth k S) (hQ : RatWidth k Q) (hneg : RatWidth k neg)
    (h2 : RatWidth k two) (h9 : RatWidth k nine) (h94 : RatWidth k nineQuarter)
    (hz : RatWidth W 0) (hW : 64*k+32 ≤ W) :
    RatWidthTrace W (thresholdPhase d p active S Q neg μ 0 two nine nineQuarter) := by
  unfold thresholdPhase
  have hk : k ≤ W := by omega
  refine (fixedDiv hQ h2 hk).1.bind (fixedDiv hQ h2 hk).2 fun halfQ hhQ => ?_
  refine (fixedLe (hhQ.mono (by omega : 4*k+1 ≤ W)) (hneg.mono hk) le_rfl).1.bind
    (post := fun _ => True) (fun _ _ => trivial) fun negEnough _ => ?_
  refine (fixedMul h9 hS hk).1.bind (fixedMul h9 hS hk).2 fun den hden => ?_
  have hr := fixedDiv (hQ.mono (show k ≤ 4*k+1 by omega)) hden (show 4*k+1 ≤ W by omega)
  refine hr.1.bind hr.2 fun radius hrad => ?_
  have hrd : RatWidth W radius := hrad.mono (by omega)
  have hnear := nearScan_bound d p μ radius (!negEnough) active hd hp hμ hD hF hU hlen
    hMass hSq hrd hz
  refine hnear.1.bind hnear.2 fun near hnm => ?_
  have hnw := (gridWidth_of hnm hD).mono hMass
  refine (fixedDiv hS h2 hk).1.bind (fixedDiv hS h2 hk).2 fun halfS hhS => ?_
  refine (fixedLe (hhS.mono (show 4*k+1 ≤ W by omega)) hnw le_rfl).1.bind
    (post := fun _ => True) (fun _ _ => trivial) fun hasHalf _ => ?_
  cases hasHalf
  · exact signScan_trace p μ (!negEnough) active hp hμ hF hU (by omega) hz
  · have ht := fixedMul (h94.mono (show k ≤ 4*(4*k+1)+1 by omega)) hrad
      (show 4*(4*k+1)+1 ≤ W by omega)
    refine ht.1.bind ht.2 fun threshold hth => ?_
    exact (farScan_trace p μ threshold (!negEnough) active hp hμ hF hU hSq
      (hth.mono (by omega)) hz).bind (post := fun _ => True) (fun _ _ => trivial)
      fun _ _ => RatTrace.pure _

-- Sketch: Initial constants fit the public envelope. The moment
-- and energy traces provide their checked summed operands. Between
-- them the one division computes the shared mean, whose canonical
-- denominator gives the centered grid. Apply the threshold trace
-- with a uniform width enlarged for the constant-depth expressions.
set_option maxHeartbeats 500000 in
theorem select_trace (d p : Fin n → ℚ) (active : List (Fin n))
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v))
    (hD : 0 < D) (hF : 0 < F) (hDb : D ≤ 2^k) (hFb : F ≤ 2^k)
    (hMb : M ≤ 2^k) (hNb : N ≤ 2^k)
    (hlen : active.length ≤ R) (hRb : R ≤ 2^k) :
    RatWidthTrace (selectorBits k) (select d p active) := by
  unfold select
  let W := selectorBits k
  let b := 5*k+3
  let u := 4*b+1
  let e := 5*k+4*u+8
  have hW : W = 20000*(k+1) := rfl
  have hz : RatWidth W 0 := (show RatWidth 1 (0:ℚ) by unfold RatWidth; decide).mono (by omega)
  have h2 : RatWidth 4 (2:ℚ) := by unfold RatWidth; decide
  have h9 : RatWidth 4 (9:ℚ) := by unfold RatWidth; decide
  have h94 : RatWidth 4 ((9:ℚ)/4) := by norm_num [RatWidth, Rat.div_def, Rat.num_intCast, Rat.den_intCast]
  refine (ratWidthTrace_ask W (.const 0) hz).atValue rfl ?_
  refine (ratWidthTrace_ask W (.const 2) (h2.mono (by omega))).atValue rfl ?_
  refine (ratWidthTrace_ask W (.const 9) (h9.mono (by omega))).atValue rfl ?_
  refine (ratWidthTrace_ask W (.const (9/4)) (h94.mono (by omega))).atValue rfl ?_
  have hmw : gridWidth (D*F) (momentMass M N R) ≤ b :=
    momentWidth_le hDb hFb hMb hNb hRb
  have hm := (momentScan_bound d p active hd hp hD hF hlen).widen (hmw.trans (by omega : b ≤ W))
  refine hm.1.bind hm.2 fun mom hmom => ?_
  obtain ⟨S,moment⟩ := mom
  have hSw := (gridWidth_of hmom.1 (Nat.mul_pos hD hF)).mono hmw
  have hmw' := (gridWidth_of hmom.2 (Nat.mul_pos hD hF)).mono hmw
  have hmean := fixedDiv hmw' hSw (show b ≤ W by omega)
  refine hmean.1.bind hmean.2 fun μ hμ => ?_
  have hμg := width_grid hμ
  have hμden : μ.den ≤ 2^u := hμ.2.le
  have hew : gridWidth (energyGrid D F μ.den) (energyMass M N (2^u) R) ≤ e :=
    energyWidth_le hDb hFb hμden hMb hNb le_rfl hRb (by omega)
  have he := (energyScan_bound d p μ active hd hp hμg hD hF μ.den_pos hlen).widen
    (hew.trans (by omega : e ≤ W))
  refine he.1.bind he.2 fun energy henergy => ?_
  obtain ⟨Q,neg⟩ := energy
  have hPos : 0 < energyGrid D F μ.den := by unfold energyGrid centerGrid; positivity
  have hQw := (gridWidth_of henergy.1 hPos).mono hew
  have hnw := (gridWidth_of henergy.2 hPos).mono hew
  refine (fixedLe (hQw.mono (show e ≤ W by omega)) hz le_rfl).1.bind
    (post := fun _ => True) (fun _ _ => trivial) fun zeroQ _ => ?_
  cases zeroQ
  · have hc := centerWidth_le hFb hμden hNb (le_rfl : (2^u:ℕ) ≤ 2^u) (by omega : k ≤ u)
    have hSq : 4*gridWidth (centerGrid F μ.den) (N+2^u)+1 ≤ W := by omega
    have hMass := gridWidth_le_bits hDb (bits_mul_le hRb hMb)
    exact thresholdPhase_trace d p active S Q neg μ 2 9 (9/4) hd hp hμg hD hF μ.den_pos
      hlen (hMass.trans (by omega)) hSq (hSw.mono (by omega : b ≤ e)) hQw hnw
      (h2.mono (by omega)) (h9.mono (by omega)) (h94.mono (by omega)) hz (by omega)
  · exact RatTrace.pure _

end BlockFlow.Impl.CMGSelector
