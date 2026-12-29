import BlockFlow.Impl.BuildRat.BuilderWidthTrace
import BlockFlow.Impl.BuildRat.PrefixColumnTrace

/-! The exact rational sparse builder has a bounded operand trace on
every input with bounded source fields and structural dimensions.
This proof supplies the continuation after the sweeps using their own
per-column common denominators, including malformed numeric states. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.BuildWords

/-- Linear width for every exact rational request, computed solely
from source width and sparse capacity. -/
def builderAllWidth (W V : Nat) : Nat :=
  max (prefixColumnWidth (sweepTraceWidth W V) V) (f0Width (coefficientWidth W))

private theorem const_trace {T : Nat} {a : ℚ} (ha : RatWidth T a) :
    RatWidthTrace T (l3a_const a : Method (OpRet ℚ) ℚ) := RatTrace.ask ha rfl

variable {n m J L K P D W V : Nat}
variable {x : IpmIn ℚ n m J L K}

/-- Width-check the original indexed builder directly from the source
fields and list lengths. No downstream acceptance or valid-system
hypothesis is needed, even when an exact denominator is zero. -/
theorem data_allTrace (h : SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length ≤ 2^W) (hj : ∀ j, (x.members j).length ≤ 2^W)
    (hg : ∀ j, x.groupSize j ≤ 2^W) (hblock : Function.Injective (l3a_blockOfCoord x))
    (hcap : Build.capacity x ≤ 2^V) :
    RatWidthTrace (builderAllWidth W V) (Build.data x) := by
  let T := builderAllWidth W V
  have hPT : prefixColumnWidth (sweepTraceWidth W V) V ≤ T := le_max_left _ _
  have hST : sweepTraceWidth W V ≤ T := (show sweepTraceWidth W V ≤
    prefixColumnWidth (sweepTraceWidth W V) V by unfold prefixColumnWidth; omega).trans hPT
  have hFT : f0Width (coefficientWidth W) ≤ T := le_max_right _ _
  have hW : W ≤ T := by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega
  have h3 : 3 ≤ T := by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega
  have hdenT : 4*W+1 ≤ T := by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega
  have hcoefT : coefficientWidth W ≤ T := by unfold f0Width at hFT; omega
  have hzero : RatWidth 3 (0 : ℚ) := by norm_num [RatWidth]
  have hone : RatWidth 3 (1 : ℚ) := by norm_num [RatWidth]
  have hneg : RatWidth 3 (-1 : ℚ) := by norm_num [RatWidth]
  have hfour : RatWidth 3 (4 : ℚ) := by norm_num [RatWidth]
  have hquarter : RatWidth 3 (1/4 : ℚ) := by norm_num [RatWidth]
  have hd := h.alpha_width.mul h.step_width
  let d := x.alpha*x.h
  have hd' : RatWidth (4*W+1) d := hd.mono (by omega)
  let b := BalanceBatch.exactResidual x
  let u := CapacityBatch.exactResidual x
  let l := LoadBatch.exactResidual x
  let f := coefficientVal x d
  let sums (c : Fin (m+(m+J))) := |(f c).1*((f c).2.1-(f c).2.2)|
  have hres := residualCaps h hi hj
  have hf (c : Fin (m+(m+J))) := coefficient_trace h d hd' hg c
  have hs (c : Fin (m+(m+J))) := f0_trace (hf c).2.1 (hf c).2.2.1 (hf c).2.2.2
  unfold Build.data
  refine (const_trace (hzero.mono h3)).atValue rfl ?_
  refine (const_trace (hone.mono h3)).atValue rfl ?_
  refine (const_trace (hneg.mono h3)).atValue rfl ?_
  refine (const_trace (hfour.mono h3)).atValue rfl ?_
  refine (const_trace (hquarter.mono h3)).atValue rfl ?_
  refine (RatTrace.ask (P := OpWidth T) (q := .mul x.alpha x.h)
    ⟨h.alpha_width.mono hW,h.step_width.mono hW⟩ rfl).atValue (show evalRat (l3a_mul x.alpha x.h) = some d from rfl) ?_
  have hbTrace : RatWidthTrace T (Build.gather (fun v => l3a_resBalVertex x 0 v) 0) :=
    RatTrace.gather (fun v => ratWidthTrace_mono (balance_trace h v (hi v)) (by omega))
  have hbEval : evalRat (Build.gather (fun v => l3a_resBalVertex x 0 v) 0) = some b :=
    evalRat_gather (BalanceBatch.eval_residual x)
  refine hbTrace.atValue hbEval ?_
  have huTrace : RatWidthTrace T (Build.gather (l3a_resCap x) 0) :=
    RatTrace.gather (fun e => ratWidthTrace_mono (capacity_trace h e) (by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega))
  have huEval : evalRat (Build.gather (l3a_resCap x) 0) = some u :=
    evalRat_gather (CapacityBatch.eval_residual x)
  refine huTrace.atValue huEval ?_
  have hlTrace : RatWidthTrace T (Build.gather (fun j => l3a_resLoadVertex x 0 j) 0) :=
    RatTrace.gather (fun j => ratWidthTrace_mono (load_trace h j (hj j)) (by omega))
  have hlEval : evalRat (Build.gather (fun j => l3a_resLoadVertex x 0 j) 0) = some l :=
    evalRat_gather (LoadBatch.eval_residual x h)
  refine hlTrace.atValue hlEval ?_
  have hfTrace : RatWidthTrace T (Build.gather (l3a_coefAt x 1 d) (0,0,0)) :=
    RatTrace.gather (fun c => ratWidthTrace_mono (hf c).1 hcoefT)
  have hfEval : evalRat (Build.gather (l3a_coefAt x 1 d) (0,0,0)) = some f :=
    evalRat_gather (eval_coefficient (x := x) d)
  refine hfTrace.atValue hfEval ?_
  have hsTrace : RatWidthTrace T (Build.gather (fun c => l3a_f0Coord (f c).1 (f c).2.1 (f c).2.2) 0) :=
    RatTrace.gather (fun c => ratWidthTrace_mono (hs c).1 hFT)
  have hsEval : evalRat (Build.gather (fun c => l3a_f0Coord (f c).1 (f c).2.1 (f c).2.2) 0) = some sums :=
    evalRat_gather (fun c => eval_f0 (f c).1 (f c).2.1 (f c).2.2)
  refine hsTrace.atValue hsEval ?_
  have hblockTrace := blocks_trace hblock (fun c => ((hs c).2).mono hFT) (hzero.mono h3)
  refine hblockTrace.bind (post := fun _ => True) (fun _ _ => trivial) ?_
  intro f0 _
  have hsweep : RatWidthTrace T (Build.sweeps x 0 4 (1/4) b u l) := by
    rw [← Build.sweepsWork_erase]
    exact (ratWidthTrace_mono (sweepsWork_trace h hres hcap) hST).map Charged.value
  have hpost : RatPost (Build.sweeps x 0 4 (1/4) b u l)
      (fun s => ColumnCaps s.1 (sweepTraceWidth W V) ∧ Build.payload s ≤ 2^V) := by
    intro s hs
    rw [← Build.sweepsWork_erase,BuildRat.eval_map] at hs
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hs
    exact sweepsWork_columns h hres hcap a ha
  refine hsweep.bind hpost ?_
  intro s hs
  have hpr : 3 ≤ prefixColumnWidth (sweepTraceWidth W V) V := by
    unfold prefixColumnWidth sweepTraceWidth CutWidth.traceWidth
    omega
  have hwpr : W ≤ prefixColumnWidth (sweepTraceWidth W V) V := by
    unfold prefixColumnWidth sweepTraceWidth CutWidth.traceWidth
    omega
  have ht := finishWork_columnTrace (x := x) (coefs := f) (f0 := f0) s hs.1 hs.2 (hneg.mono hpr) (h.step_width.mono hwpr)
  rw [← Build.finishWork_erase]
  exact (ratWidthTrace_mono ht hPT).map Charged.value

/-- Unconditional exact rational trace of the measured sparse builder
under structural bounds. -/
theorem build_allTrace (h : SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length ≤ 2^W) (hj : ∀ j, (x.members j).length ≤ 2^W)
    (hg : ∀ j, x.groupSize j ≤ 2^W) (hblock : Function.Injective (l3a_blockOfCoord x))
    (hcap : Build.capacity x ≤ 2^V) :
    RatWidthTrace (builderAllWidth W V) (Build.dataWork x) := by
  apply RatTrace.of_map Charged.value
  rw [Build.dataWork_erase]
  exact data_allTrace h hi hj hg hblock hcap

end BlockFlow.Impl.BuildRat
