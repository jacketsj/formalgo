import BlockFlow.Impl.BuildRat.CutWidthTrace
import BlockFlow.Impl.Build.SweepsWork
import BlockFlow.Spec.RationalTraceMap

/-! Operand-width traces for the original crossing and load sweeps.
The first scan's bounded exact accumulators provide the normalization
operands. Each later crossing has only a division and an absolute
value. Repeated entries and arbitrary membership marks remain charged. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Gen BlockFlow.Spec

variable {n m J L K : Nat}
variable {x : IpmIn ℚ n m J L K}
variable {P D W V : Nat}

def sweepTraceWidth (W V : Nat) : Nat := 16*(CutWidth.traceWidth W V+1)

private theorem traceCond {A : Type} {C : Nat} {m : Method (OpRet ℚ) A}
    (b : Bool) (a : A) (h : RatWidthTrace C m) : RatWidthTrace C (l3a_cond b m a) := by
  cases b
  · exact RatTrace.pure _
  · exact h

private theorem traceNext {A B : Type} {C : Nat} {m : Method (OpRet ℚ) A}
    {f : A → Method (OpRet ℚ) B} (hm : RatWidthTrace C m) (hf : ∀ a, RatWidthTrace C (f a)) :
    RatWidthTrace C (m >>= f) := hm.bind (post := fun _ => True) (fun _ _ => trivial) (fun a _ => hf a)

private theorem cross_trace {C : Nat} {a d : ℚ} {s : Build.Entries ℚ m J L K}
    (ha : RatWidth C a) (hd : RatWidth C d) (i : Fin (m+(m+J))) (j : Fin (L+J)) (b : Fin (m+(m+K))) :
    RatWidthTrace (4*C+1) (do
      let v ← l3a_div a d
      let av ← l3a_abs v
      pure (s.push i j b v av)) := by
  have hq := ha.div hd
  refine (RatTrace.ask (P := OpWidth (4*C+1)) (q := .div a d)
    ⟨ha.mono (by omega),hd.mono (by omega)⟩ rfl).atValue rfl ?_
  exact (RatTrace.ask (P := OpWidth (4*C+1)) (q := .abs (a/d)) (hq.mono (by omega)) rfl).atValue rfl (RatTrace.pure _)

private theorem flowCross_trace {C : Nat} (h : SourceWidth x P D W) (hW : W ≤ C)
    (k : Fin L) (d : ℚ) (hd : RatWidth C d) (s : Build.Entries ℚ m J L K) (e : Fin m) :
    RatWidthTrace (4*C+1) (Build.crossFlow x k d s e) :=
  cross_trace ((h.flow_width e).mono hW) hd _ _ _

private theorem slackCross_trace {C : Nat} (h : SourceWidth x P D W) (hW : W ≤ C)
    (k : Fin L) (d : ℚ) (hd : RatWidth C d) (s : Build.Entries ℚ m J L K) (e : Fin m) :
    RatWidthTrace (4*C+1) (Build.crossSlack x k d s e) :=
  cross_trace ((h.slack_width e).mono hW) hd _ _ _

private theorem scatterInc_trace {C : Nat} (h : SourceWidth x P D W) (hW : W ≤ C)
    (k : Fin L) (mark : Fin (n+m)→Bool) (d : ℚ) (hd : RatWidth C d) (v : Fin n)
    (s : Build.Entries ℚ m J L K) (es : List (Fin m)) :
    RatWidthTrace (4*C+1) (Build.scatterInc x k mark d v s es) := by
  induction es generalizing s with
  | nil => exact RatTrace.pure _
  | cons e es ih =>
    rw [Build.scatterInc]
    refine traceNext (traceCond _ _ (flowCross_trace h hW k d hd s e)) ?_
    intro s'
    exact traceNext (traceCond _ _ (slackCross_trace h hW k d hd s' e)) ih

theorem scatter_trace {C : Nat} (h : SourceWidth x P D W) (hW : W ≤ C)
    (k : Fin L) (mark : Fin (n+m)→Bool) (w d : ℚ) (hw : RatWidth C w) (hd : RatWidth C d)
    (s : Build.Entries ℚ m J L K) (us : List (Fin (n+m))) :
    RatWidthTrace (4*C+1) (Build.scatter x k mark w d s us) := by
  induction us generalizing s with
  | nil => exact RatTrace.pure _
  | cons u us ih =>
    rw [Build.scatter]
    split
    · exact traceNext (scatterInc_trace h hW k mark d hd _ _ _) ih
    · refine traceNext (traceCond _ _ (flowCross_trace h hW k w hw s _)) ?_
      intro s'
      exact traceNext (traceCond _ _ (slackCross_trace h hW k w hw s' _)) ih

private theorem zero_width (C : Nat) (hC : 0 < C) : RatWidth C (0 : ℚ) := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hC
  simpa [RatWidth] using h

private theorem negOne_width (C : Nat) (hC : 0 < C) : RatWidth C (-1 : ℚ) := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hC
  have h1 : RatWidth C (1 : ℚ) := by simpa [RatWidth] using h
  exact h1.neg

/-- Every cut trace is width-bounded, regardless of the initial bucket
contents. The numeric denominator is computed by the first scan on
that same exact path. -/
theorem cut_trace (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (k : Fin L) (mark : Fin (n+m)→Bool)
    (s : Build.Entries ℚ m J L K) (hfee : CutWidth.fee x (x.cuts k) ≤ 2^V) :
    RatWidthTrace (sweepTraceWidth W V) (Build.cut x bal cap k 0 mark s) := by
  let C := CutWidth.traceWidth W V
  let T := sweepTraceWidth W V
  have hWT : W ≤ T := by unfold T sweepTraceWidth CutWidth.traceWidth; omega
  have hWC : W ≤ C := by unfold C CutWidth.traceWidth; omega
  have hCT : C ≤ T := by unfold T sweepTraceWidth; omega
  have h0 : CutWidth.Bound P D W 0 (0,0,false) :=
    ⟨Denom.zero _,Denom.zero _,by simp [CutWidth.Magnitude],by simp [CutWidth.Magnitude]⟩
  have hs := CutWidth.scan_checked h hr mark (x.cuts k) 0 (0,0,false) h0 (by simpa using hfee)
  unfold Build.cut
  apply (ratWidthTrace_mono hs.trace hCT).bind hs.result
  intro st hst
  have hw : RatWidth C st.1 := hst.widthWidth (CutWidth.Grids.of_source h) (by omega)
  have hn : RatWidth C st.2.1 := hst.numWidth (CutWidth.Grids.of_source h) (by omega)
  have hq := hn.div hw
  have hg : RatWidthTrace T (do let q ← l3a_div st.2.1 st.1; l3a_div q x.h) := by
    refine (RatTrace.ask (P := OpWidth T) (q := .div st.2.1 st.1) ⟨hn.mono hCT,hw.mono hCT⟩ rfl).atValue rfl ?_
    exact RatTrace.ask ⟨hq.mono (by unfold T sweepTraceWidth; omega),h.step_width.mono hWT⟩ rfl
  refine traceNext (traceCond _ _ hg) ?_
  intro _
  have hneg : RatChecked T (l3a_sub 0 st.1) (RatWidth C) := by
    have hz := zero_width C (by unfold C CutWidth.traceWidth; omega)
    have hneg := hw.neg
    exact RatChecked.ask ⟨hz.mono hCT,hw.mono hCT⟩ rfl (by simpa using hneg)
  have hneg' := CutWidth.checkedCond (!(x.cuts k).isEmpty) 0 hneg
    (zero_width C (by unfold C CutWidth.traceWidth; omega))
  refine hneg'.trace.bind hneg'.result ?_
  intro neg hnegw
  exact traceNext (traceCond _ _ (ratWidthTrace_mono (scatter_trace h hWC k mark st.1 neg hw hnegw s _)
    (by unfold T sweepTraceWidth; omega))) (fun a => RatTrace.pure _)

private theorem cutMemberFee_le (x : IpmIn ℚ n m J L K) (u : Fin (n+m)) :
    CutWidth.memberFee x u ≤ 3*((vinc x u).length+2) := by
  refine Fin.addCases (fun v => ?_) (fun e => ?_) u
  · simp [CutWidth.memberFee,vinc,finSumFinEquiv_symm_apply_castAdd]; omega
  · simp [CutWidth.memberFee,vinc,finSumFinEquiv_symm_apply_natAdd]

/-- The same all-reply structural capacity bounds each numeric
accumulator's number of possible additions and subtractions. -/
theorem cutFee_le_capacity (x : IpmIn ℚ n m J L K) (k : Fin L) :
    CutWidth.fee x (x.cuts k) ≤ Build.capacity x := by
  have aux (us : List (Fin (n+m))) : CutWidth.fee x us ≤ 3*((us.map fun u => (vinc x u).length+2).sum) := by
    induction us with
    | nil => simp [CutWidth.fee]
    | cons u us ih =>
      have hu := cutMemberFee_le x u
      simp only [CutWidth.fee,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have hvol : ((x.cuts k).map fun u => (vinc x u).length+2).sum ≤ Point.volume x := by
    unfold Point.volume
    exact Finset.single_le_sum (f := fun j : Fin L => ((x.cuts j).map fun u => (vinc x u).length+2).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold Build.capacity
  have hfee := aux (x.cuts k)
  omega

theorem cuts_trace (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (hcap : Build.capacity x ≤ 2^V)
    (ks : List (Fin L)) (scratch : Vector Bool (n+m)) (s : Build.State ℚ m J L K) :
    RatWidthTrace (sweepTraceWidth W V) (Build.cuts x bal cap 0 ks scratch s) := by
  induction ks generalizing scratch s with
  | nil => exact RatTrace.pure _
  | cons k ks ih =>
    rw [Build.cuts]
    try dsimp only
    exact traceNext (cut_trace h hr k _ _ ((cutFee_le_capacity x k).trans hcap)) (fun _ => ih _ _)

private theorem four_width : RatWidth 3 (4 : ℚ) := by norm_num [RatWidth]
private theorem quarter_width : RatWidth 3 ((1/4 : ℚ)) := by norm_num [RatWidth]

private theorem flowLoad_trace (h : SourceWidth x P D W) (s : Build.Entries ℚ m J L K) (e : Fin m) :
    RatWidthTrace (sweepTraceWidth W V) (Build.flowLoad x 0 4 s e) := by
  let T := sweepTraceWidth W V
  have hw : W ≤ T := by unfold T sweepTraceWidth CutWidth.traceWidth; omega
  have h4 : 3 ≤ T := by unfold T sweepTraceWidth CutWidth.traceWidth; omega
  have hz := zero_width T (by omega)
  have hf := h.flow_width e
  have hl := h.load_width (x.group e)
  have hc : RatWidth 3 (x.coeff e) := by rw [h.coeff_one]; unfold RatWidth; decide
  have hden := four_width.mul hl
  have hp : RatWidth W (x.flow e*x.coeff e) := by simpa [h.coeff_one] using hf
  have hq := hp.div hden
  have hq' : RatWidth T (x.flow e*x.coeff e/(4*x.load (x.group e))) := hq.mono (by
    unfold T sweepTraceWidth CutWidth.traceWidth; omega)
  have hv : RatWidth T (0 - x.flow e*x.coeff e/(4*x.load (x.group e))) := by simpa using hq'.neg
  unfold Build.flowLoad
  refine (RatTrace.ask (P := OpWidth T) (q := .mul 4 (x.load (x.group e)))
    ⟨four_width.mono h4,hl.mono hw⟩ rfl).atValue rfl ?_
  refine (RatTrace.ask (P := OpWidth T) (q := .mul (x.flow e) (x.coeff e))
    ⟨hf.mono hw,hc.mono h4⟩ rfl).atValue rfl ?_
  refine (RatTrace.ask (P := OpWidth T) (q := .div (x.flow e*x.coeff e) (4*x.load (x.group e)))
    ⟨hp.mono hw,hden.mono (by unfold T sweepTraceWidth CutWidth.traceWidth; omega)⟩ rfl).atValue rfl ?_
  refine (RatTrace.ask (P := OpWidth T) (q := .sub 0 (x.flow e*x.coeff e/(4*x.load (x.group e))))
    ⟨hz,hq'⟩ rfl).atValue rfl ?_
  exact (RatTrace.ask (P := OpWidth T) (q := .abs (0 - x.flow e*x.coeff e/(4*x.load (x.group e))))
    hv rfl).atValue rfl (RatTrace.pure _)

private theorem loadEntry_trace (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (s : Build.State ℚ m J L K) (j : Fin J) :
    RatWidthTrace (sweepTraceWidth W V) (Build.load x 4 (1/4) loads s j) := by
  let T := sweepTraceWidth W V
  have h4 : 3 ≤ T := by unfold T sweepTraceWidth CutWidth.traceWidth; omega
  have hw : W ≤ T := by unfold T sweepTraceWidth CutWidth.traceWidth; omega
  have hl := h.load_width j
  have hden := four_width.mul hl
  have hr' := (hr.load_den j).width h.grid_pos (hr.load_mag j) h.grid_le (by rfl : residualMagnitude W ≤ 2^(10*W+6))
  have hq := hr'.div hden
  unfold Build.load
  refine (RatTrace.ask (P := OpWidth T) (q := .abs (1/4)) (quarter_width.mono h4) rfl).atValue rfl ?_
  refine (RatTrace.ask (P := OpWidth T) (q := .mul 4 (x.load j)) ⟨four_width.mono h4,hl.mono hw⟩ rfl).atValue rfl ?_
  refine (RatTrace.ask (P := OpWidth T) (q := .div (loads j) (4*x.load j))
    ⟨hr'.mono (by unfold T sweepTraceWidth CutWidth.traceWidth; omega),
      hden.mono (by unfold T sweepTraceWidth CutWidth.traceWidth; omega)⟩ rfl).atValue rfl ?_
  exact (RatTrace.ask (P := OpWidth T) (q := .div (loads j/(4*x.load j)) x.h)
    ⟨hq.mono (by unfold T sweepTraceWidth CutWidth.traceWidth; omega),h.step_width.mono hw⟩ rfl).atValue rfl (RatTrace.pure _)

/-- All actual sparse-builder sweeps have bounded rational query
operands. This statement already includes the measured version used
by BuildRat.build. -/
theorem sweepsWork_trace (h : SourceWidth x P D W) {bal : Fin n→ℚ} {cap : Fin m→ℚ} {loads : Fin J→ℚ}
    (hr : ResidualCaps x P D W bal cap loads) (hcap : Build.capacity x ≤ 2^V) :
    RatWidthTrace (sweepTraceWidth W V) (Build.sweepsWork x 0 4 (1/4) bal cap loads) := by
  apply RatTrace.of_map Charged.value
  rw [Build.sweepsWork_erase,Build.sweeps]
  refine traceNext (cuts_trace h hr hcap _ _ _) ?_
  intro s
  have hf : RatWidthTrace (sweepTraceWidth W V)
      ((List.finRange m).foldlM (Build.flowLoad x 0 4) s.1) :=
    RatTrace.fold (inv := fun _ => True) (fun a e _ => flowLoad_trace h a e) (fun _ _ _ _ _ => trivial) trivial _
  refine traceNext hf ?_
  intro a
  exact RatTrace.fold (inv := fun _ => True) (fun s j _ => loadEntry_trace h hr s j)
    (fun _ _ _ _ _ => trivial) trivial _

end BlockFlow.Impl.BuildRat
