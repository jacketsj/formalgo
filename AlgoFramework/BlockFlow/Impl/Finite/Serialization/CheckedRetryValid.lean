import BlockFlow.Impl.Finite.Serialization.CheckedRetry

/-! The pre-execution retry guard is transparent to represented
finite systems. Its raw estimate only enlarges the existing
tape-independent work allowance by a fixed constant. -/

namespace BlockFlow.Impl.Finite.AttemptSpec
open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Driver BlockFlow.Impl
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.FixedGrid.Residual BlockFlow.Gen.NaturalSampler
open Formalgo.Lib.IR

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2^b))

/-- The exact represented header's row-length table satisfies the
uniform sparse-support cap before assembling any trial. -/
-- Sketch: Its row lengths are the represented sparse row counts.
theorem rowLengthsOK_valid (h : c.Sized) : rowLengthsOK c.header c.s=true := by
  unfold rowLengthsOK
  apply List.all_eq_true.mpr
  intro n hn
  apply decide_eq_true
  change n ∈ (List.ofFn (rowFields c.d c.n)).map List.length at hn
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  simp only [rowFields,List.length_ofFn]
  exact represented_row_bound h.rep (c.rows h) _

/-- The exact parameter power cap passes the raw fixed-record
width and coordinate-numerator check. -/
-- Sketch: The powerCap definition includes those three values.
theorem parameterOK_valid {W : ℕ} (hw : c.LocalBounds W) :
    parameterOK c.header (2^W)=true := by
  have he : c.powerCap≤2^c.arithmeticBits := by
    unfold arithmeticBits
    exact Nat.lt_log2_self.le
  have hh := he.trans (Nat.pow_le_pow_right (by decide) hw.arithmetic)
  unfold parameterOK powerCap at *
  simp only [max_le_iff] at hh
  exact decide_eq_true hh

private theorem rawTick_arith (W : ℕ) (hw : 1≤W) :
    W*(12*W+93+4*(W+1))+(W+1)*(12*W+31)+14*W+152+6*(W+1)+2*W+2*W≤400*W^2 := by
  cases W with
  | zero => omega
  | succ W => ring_nf; omega

-- Sketch: Bound the immutable trial controls and support by W,
-- and use the public arithmetic width in the same local fee.
theorem rawTrialFee_le {W : ℕ} (hw : c.LocalBounds W) :
    rawTrialFee c.header c.s W≤400*W^2 := by
  rw [rawTrialFee_eq]
  apply le_trans _ (rawTick_arith W hw.pos)
  simp only [trialFee,Begin.build,Begin.setup,Launch.build,Launch.frame,Launch.split,
    header,primitiveInput,launchInput,shapeFor,samplerParameters,parameters]
  have h1 := hw.top
  have h2 := hw.column
  have h3 := hw.depth
  have h4 := hw.support
  gcongr

-- Sketch: The raw length table has S.q entries, and the offset
-- vector has S.p entries. Each raw declared row has support ≤W.
theorem rawScanFee_le {W : ℕ} (hw : c.LocalBounds W) :
    rawScanFee c.header c.s W≤60*(S.p+S.q+1)*W := by
  simp only [rawScanFee,header,primitiveInput,Segments.countEncode,List.length_map,List.length_ofFn,offsets]
  change 2*(S.q*c.s)+S.p*(4*W+24)+S.q*(4*W+40)+9≤_
  have hh := hw.support
  have hp := hw.pos
  calc
    _ ≤ 2*(S.q*W)+S.p*(4*W+24)+S.q*(4*W+40)+9 := by gcongr
    _ ≤ _ := by
      cases W with
      | zero => omega
      | succ W => ring_nf; omega

-- Sketch: The owned raw retry estimate pays four unit fees per
-- retry (one pair for copying and one for the actual attempt).
private theorem retryRaw_arith (K N p q r W : ℕ) (hw : 1≤W) :
    4*r*(3*(K*2*W)+8+(1+(K*2*(1+(2*W+4)+5)+K*2+5+
      (200*(N+p+q+1)*W^2+(K*(400*W^2+4)+5)+60*(p+q+1)*W+3)))+3)+3 ≤
      2000*(r+1)*(K+N+p+q+1)*W^2 := by
  cases W with
  | zero => omega
  | succ W => ring_nf; omega

/-- A represented complete retry header passes the public
near-linear raw estimate with its uniform local width. -/
-- Sketch: Bound raw setup, iteration, and scan charges as in
-- allowance_le. Header copying is bounded by twice a unit fee.
theorem rawRetryFee_le (h : c.Sized) {W : ℕ} (hw : c.LocalBounds W) (r : ℕ) :
    rawRetryFee c.header r c.bitCount c.s W≤
      2000*(r+1)*(c.K+S.N+S.p+S.q+1)*W^2 := by
  let h0 := c.header
  let A := 3*c.bitCount+8+(1+(h0.2.1*(1+(2*h0.2.2.1+4)+5)+
    h0.2.1+5+rawAttemptFee h0 h0.2.1 c.s W))+3
  have hm := c.matched h
  have hc := Retry.headerClone_cost_le_unit h0 c.bitCount c.s W hm.keys hm.entries hm.blocks
  have hscan := scanBound_le_raw h0 c.s W (c.row_bound h)
  have hunit : Retry.unitWork h0 c.bitCount c.s W≤A := by
    unfold A Retry.unitWork Attempt.budget rawAttemptFee
    rw [rawTrialFee_eq]
    dsimp only
    omega
  have hca : Retry.headerCloneWork h0≤2*A := hc.trans (Nat.mul_le_mul_left _ hunit)
  have h1 : rawRetryFee h0 r c.bitCount c.s W≤4*r*A+3 := by
    change r*(Retry.headerCloneWork h0+2*A)+3≤_
    calc
      _ ≤ r*(2*A+2*A)+3 := Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.add_le_add_right hca _)) _
      _ = _ := by ring
  apply h1.trans
  apply le_trans _ (retryRaw_arith c.K S.N S.p S.q r W hw.pos)
  have hsetup := c.setup_le h hw
  have hscan := c.rawScanFee_le hw
  have htick := c.rawTrialFee_le hw
  have hd := hw.draw
  dsimp only [A,h0,rawAttemptFee]
  have he : c.header.2.1=c.K*2 := rfl
  have hb : c.header.2.2.1=b := rfl
  simp only [he,hb,bitCount,Nat.mul_div_cancel _ (by decide : 0<2)]
  gcongr

/-- Both immutable support and scalar caps and the raw estimate
check pass on any represented finite attempt within its bound. -/
-- Sketch: Apply the three independent valid-input guard lemmas.
theorem retryCheck_valid (h : c.Sized) {W : ℕ} (hw : c.LocalBounds W) (r budget : ℕ)
    (hb : 2000*(r+1)*(c.K+S.N+S.p+S.q+1)*W^2≤budget) :
    (retryCheck c.header r c.bitCount c.s W budget).value=true := by
  simp only [retryCheck,BlockFlow.MaxFlow.Input.powerTwoPlan_value,rowLengthsOK_valid c h,
    parameterOK_valid c hw,Bool.true_and,decide_eq_true_eq]
  exact (c.rawRetryFee_le h hw r).trans hb

end BlockFlow.Impl.Finite.AttemptSpec
