import BlockFlow.Impl.BuildRat.ResidualWidthTrace
import BlockFlow.Spec.RationalGatherPost

/-! The fixed-depth coefficient formulas retain canonical rational
widths linear in the input width. This bounds every actual query and
the three returned coefficients, including the reciprocal and the
integral load-group size. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m J L K P D W : Nat}
variable {x : IpmIn ℚ n m J L K} (h : SourceWidth x P D W)

include h in
private theorem one_width' : RatWidth W (1 : ℚ) := by
  have hp : 1 < 2^W := (show 1 ≤ x.tau.den from x.tau.den_pos).trans_lt h.tau_width.2
  simpa [RatWidth] using hp

private theorem wAdd {w : Nat} {a b : ℚ} (ha : RatWidth w a) (hb : RatWidth w b) :
    RatWidthTrace w (l3a_add a b) := RatTrace.ask ⟨ha,hb⟩ rfl
private theorem wSub {w : Nat} {a b : ℚ} (ha : RatWidth w a) (hb : RatWidth w b) :
    RatWidthTrace w (l3a_sub a b) := RatTrace.ask ⟨ha,hb⟩ rfl
private theorem wMul {w : Nat} {a b : ℚ} (ha : RatWidth w a) (hb : RatWidth w b) :
    RatWidthTrace w (l3a_mul a b) := RatTrace.ask ⟨ha,hb⟩ rfl
private theorem wDiv {w : Nat} {a b : ℚ} (ha : RatWidth w a) (hb : RatWidth w b) :
    RatWidthTrace w (l3a_div a b) := RatTrace.ask ⟨ha,hb⟩ rfl
private theorem wConst {w : Nat} {a : ℚ} (ha : RatWidth w a) :
    RatWidthTrace w (l3a_const a : Method (OpRet ℚ) ℚ) := RatTrace.ask ha rfl
private theorem wAbs {w : Nat} {a : ℚ} (ha : RatWidth w a) :
    RatWidthTrace w (l3a_abs a) := RatTrace.ask ha rfl

def tripleWidth (w : Nat) (a : ℚ × ℚ × ℚ) : Prop := RatWidth w a.1 ∧ RatWidth w a.2.1 ∧ RatWidth w a.2.2

def coefficientWidth (w : Nat) : Nat := 64*(w+1)

def coefficientVal (x : IpmIn ℚ n m J L K) (d : ℚ) (c : Fin (m+(m+J))) : ℚ×ℚ×ℚ :=
  match finSumFinEquiv.symm c with
  | .inl e => (x.flow e/d, x.cFlow e - (x.yBal (x.head e)-x.yBal (x.tail e)+x.yCap e-
      x.coeff e*x.yLoad (x.group e)), 1/x.flow e)
  | .inr r => match finSumFinEquiv.symm r with
    | .inl e => (x.slack e/d,x.cSlack e-x.yCap e,1/x.slack e)
    | .inr j => (x.load j/d,x.tau*x.w j+x.cLoad j-x.yLoad j,(x.groupSize j : ℚ)/x.load j)

theorem eval_coefficient (d : ℚ) (c : Fin (m+(m+J))) :
    evalRat (l3a_coefAt x 1 d c) = some (coefficientVal x d c) := by
  cases he : finSumFinEquiv.symm c with
  | inl e => simp [l3a_coefAt,coefficientVal,he,l3a_div,l3a_sub,l3a_add,l3a_mul,replyRat,BuildRat.eval_map]
  | inr r =>
    cases hr : finSumFinEquiv.symm r <;> simp [l3a_coefAt,coefficientVal,he,hr,
      l3a_div,l3a_sub,l3a_add,l3a_mul,l3a_const,replyRat,BuildRat.eval_map]

include h

theorem coefficient_trace (d : ℚ) (hd : RatWidth (4*W+1) d)
    (hgroup : ∀ j, x.groupSize j ≤ 2^W) (c : Fin (m+(m+J))) :
    RatWidthTrace (coefficientWidth W) (l3a_coefAt x 1 d c) ∧
      tripleWidth (coefficientWidth W) (coefficientVal x d c) := by
  let C := coefficientWidth W
  have widen {a : ℚ} {w : Nat} (ha : RatWidth w a) (hw : w ≤ C) : RatWidth C a := ha.mono hw
  have hW : W ≤ C := by unfold C coefficientWidth; omega
  have hdC := widen hd (by unfold C coefficientWidth; omega)
  have ho := (one_width' h).mono hW
  cases he : finSumFinEquiv.symm c with
  | inl e =>
    simp only [l3a_coefAt,coefficientVal,he]
    have hf := h.flow_width e
    have hyh := h.bal_width (x.head e)
    have hyt := h.bal_width (x.tail e)
    have hyc := h.cap_price_width e
    have hyl := h.load_price_width (x.group e)
    have hcoeff : RatWidth W (x.coeff e) := by rw [h.coeff_one]; exact one_width' h
    have hc := h.cFlow_width e
    have hhd := hyh.sub hyt
    have hhc := hhd.add hyc
    have hcl : RatWidth W (x.coeff e*x.yLoad (x.group e)) := by simpa [h.coeff_one] using hyl
    have hat := hhc.sub hcl
    have hB := hc.sub hat
    have hA := hf.div hd
    have hK := (one_width' h).div hf
    have hhd' : RatWidth C (x.yBal (x.head e)-x.yBal (x.tail e)) := widen hhd (by unfold C coefficientWidth; omega)
    have hhc' : RatWidth C (x.yBal (x.head e)-x.yBal (x.tail e)+x.yCap e) := widen hhc (by unfold C coefficientWidth; omega)
    have hat' : RatWidth C (x.yBal (x.head e)-x.yBal (x.tail e)+x.yCap e-x.coeff e*x.yLoad (x.group e)) := widen hat (by unfold C coefficientWidth; omega)
    refine ⟨?_, widen hA (by unfold C coefficientWidth; omega), widen hB (by unfold C coefficientWidth; omega), widen hK (by unfold C coefficientWidth; omega)⟩
    refine (wDiv (hf.mono hW) hdC).atValue rfl ?_
    refine (wSub (hyh.mono hW) (hyt.mono hW)).atValue rfl ?_
    refine (wAdd hhd' (hyc.mono hW)).atValue rfl ?_
    refine (wMul (hcoeff.mono hW) (hyl.mono hW)).atValue rfl ?_
    refine (wSub hhc' (hcl.mono hW)).atValue rfl ?_
    refine (wSub (hc.mono hW) hat').atValue rfl ?_
    exact (wDiv ho (hf.mono hW)).atValue rfl (RatTrace.pure _)
  | inr r =>
    cases hr : finSumFinEquiv.symm r with
    | inl e =>
      simp only [l3a_coefAt,coefficientVal,he,hr]
      have hs := h.slack_width e
      have hB := (h.cSlack_width e).sub (h.cap_price_width e)
      have hA := hs.div hd
      have hK := (one_width' h).div hs
      refine ⟨?_, widen hA (by unfold C coefficientWidth; omega), widen hB (by unfold C coefficientWidth; omega), widen hK (by unfold C coefficientWidth; omega)⟩
      refine (wDiv (hs.mono hW) hdC).atValue rfl ?_
      refine (wSub ((h.cSlack_width e).mono hW) ((h.cap_price_width e).mono hW)).atValue rfl ?_
      exact (wDiv ho (hs.mono hW)).atValue rfl (RatTrace.pure _)
    | inr j =>
      simp only [l3a_coefAt,coefficientVal,he,hr]
      have hl := h.load_width j
      have ht := h.tau_width.mul (h.weight_width j)
      have hc := ht.add (h.cLoad_width j)
      have hB := hc.sub (h.load_price_width j)
      have hA := hl.div hd
      have hgs := RatWidth.ofNat (hgroup j)
      have hK := hgs.div hl
      have ht' : RatWidth C (x.tau*x.w j) := widen ht (by unfold C coefficientWidth; omega)
      have hc' : RatWidth C (x.tau*x.w j+x.cLoad j) := widen hc (by unfold C coefficientWidth; omega)
      have hgs' : RatWidth C (x.groupSize j : ℚ) := widen hgs (by unfold C coefficientWidth; omega)
      refine ⟨?_, widen hA (by unfold C coefficientWidth; omega), widen hB (by unfold C coefficientWidth; omega), widen hK (by unfold C coefficientWidth; omega)⟩
      refine (wDiv (hl.mono hW) hdC).atValue rfl ?_
      refine (wMul (h.tau_width.mono hW) ((h.weight_width j).mono hW)).atValue rfl ?_
      refine (wAdd ht' ((h.cLoad_width j).mono hW)).atValue rfl ?_
      refine (wSub hc' ((h.load_price_width j).mono hW)).atValue rfl ?_
      refine (wConst hgs').atValue rfl ?_
      exact (wDiv hgs' (hl.mono hW)).atValue rfl (RatTrace.pure _)

theorem coefficientGather_trace (d : ℚ) (hd : RatWidth (4*W+1) d)
    (hgroup : ∀ j, x.groupSize j ≤ 2^W) : RatWidthTrace (coefficientWidth W)
    (Method.gatherWork (fun c => Method.localWork 12 (l3a_coefAt x 1 d c)) (0,0,0)) :=
  RatTrace.gatherWork (fun i => (coefficient_trace h d hd hgroup i).1.map _) _

theorem coefficientGather_post (d : ℚ) (hd : RatWidth (4*W+1) d)
    (hgroup : ∀ j, x.groupSize j ≤ 2^W) :
    RatPost (Method.gatherWork (fun c => Method.localWork 12 (l3a_coefAt x 1 d c)) (0,0,0))
      (fun z => ∀ c, tripleWidth (coefficientWidth W) (z.value c)) := by
  apply RatPost.gatherWork
  · intro i z hz
    have he : evalRat (l3a_coefAt x 1 d i) = some z.value := by
      have hm := congrArg (Option.map Charged.value) hz
      change (evalRat (Method.localWork 12 (l3a_coefAt x 1 d i))).map Charged.value = _ at hm
      rw [← BuildRat.eval_map,Method.localWork_erase] at hm
      exact hm
    have hh := Option.some.inj ((eval_coefficient (x := x) d i).symm.trans he)
    rw [← hh]
    exact (coefficient_trace h d hd hgroup i).2
  · intro i
    have hw : RatWidth (coefficientWidth W) (0 : ℚ) := by
      have h1 : 1 < 2^(coefficientWidth W) := by
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < coefficientWidth W by unfold coefficientWidth; omega)
        simpa using this
      simpa [RatWidth] using h1
    exact ⟨hw,hw,hw⟩

omit h in
theorem ratWidth_abs {w : Nat} {a : ℚ} (ha : RatWidth w a) : RatWidth w |a| := by
  by_cases hn : 0 ≤ a
  · simpa [abs_of_nonneg hn] using ha
  · rw [abs_of_neg (by linarith)]
    exact ha.neg

def f0Width (C : Nat) : Nat := 10*C+5

omit h in
theorem f0_trace {C : Nat} {a b k : ℚ} (ha : RatWidth C a) (hb : RatWidth C b) (hk : RatWidth C k) :
    RatWidthTrace (f0Width C) (l3a_f0Coord a b k) ∧
      RatWidth (f0Width C) |a*(b-k)| := by
  have hd := hb.sub hk
  have hm := ha.mul hd
  have hC : C ≤ f0Width C := by unfold f0Width; omega
  have hd' : RatWidth (f0Width C) (b-k) := hd.mono (by unfold f0Width; omega)
  have hm' : RatWidth (f0Width C) (a*(b-k)) := hm.mono (by unfold f0Width; omega)
  refine ⟨?_,ratWidth_abs hm'⟩
  unfold l3a_f0Coord
  refine (wSub (hb.mono hC) (hk.mono hC)).atValue rfl ?_
  refine (wMul (ha.mono hC) hd').atValue rfl ?_
  exact wAbs hm'

omit h in
theorem eval_f0 (a b k : ℚ) : evalRat (l3a_f0Coord a b k) = some |a*(b-k)| := by
  simp [l3a_f0Coord,l3a_sub,l3a_mul,l3a_abs,replyRat]

omit h in
theorem f0Gather_trace {N C : Nat} (coefs : Fin N → ℚ×ℚ×ℚ)
    (hc : ∀ i, tripleWidth C (coefs i)) : RatWidthTrace (f0Width C)
      (Method.gatherWork (fun i => Method.localWork 4 (l3a_f0Coord (coefs i).1
        (coefs i).2.1 (coefs i).2.2)) 0) :=
  RatTrace.gatherWork (fun i => (f0_trace (hc i).1 (hc i).2.1 (hc i).2.2).1.map _) _

end BlockFlow.Impl.BuildRat
