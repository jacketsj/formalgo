import BlockFlow.Impl.Level.WordControllerCode
import BlockFlow.Impl.Level.WordVisitGrowth
import MachineKit.MobileGrowth

/-! The controller's work meters fit a polynomial magnitude bound by
composition of the compiled sparse visit and additive live invariant.
This gives a uniform TD-algorithm word bound without powering the
metric once per visited parent. -/
namespace BlockFlow.Impl.Level.WordController
open Engine MachineKit.Control WordArena BlockFlow.Impl.CMGGame

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

noncomputable def takeCode := compile_invariant_region(takeTree)
noncomputable def visitPrepareTree : InvariantProgram (Kernel.act visitPrepare) := .infer _
noncomputable def visitPrepareCode := compile_invariant_region(visitPrepareTree)
noncomputable def initCode := compile_invariant_region(initTree)

def takePrice (s : State) := 1+readWork (readPrepare s).1
theorem takes : takePlan.kernel.Solves (fun x y => y=readStage x) takePrice := takePlan.correct

instance : Growth (fun s : State => len (frame s)) := by
  let cap := capacity (A := State) (Loader.reserve (A := State))
  letI : Growth cap := by unfold cap capacity; infer_instance
  refine Growth.of_le (g := cap) ?_
  intro s
  have hm : 1<cap s := by unfold cap capacity; omega
  have hf := frame_fits hm (erase_initial (Loader.sizeOK s)).1
  exact (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hf).2).1).le
instance : Growth takePrice := by unfold takePrice readWork readPrepare; dsimp only; infer_instance

-- Sketch: Every noncallback local scan has length the current frame.
-- The checked parent call supplies the polynomial intermediate metric.
theorem price_growth {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) [Growth p.cost] : Growth (price p) := by
  letI : Growth (WordVisit.work p) := WordVisit.growth p
  letI : Growth (fun z : WordVisit.Work × VisitedSaved => WordVisit.work p z.1) := Growth.fst _
  have hp : (Kernel.act visitPrepare).Solves (fun x y => y=visitPrepare x) (fun _ => 1) := (Algorithm.act visitPrepare).correct
  letI : Growth (fun z : Readed => WordVisit.work p (visitPrepare z).1) := visitPrepareCode.nextGrowth hp (fun z => WordVisit.work p z.1)
  letI : Growth (fun s : State => WordVisit.work p (visitPrepare (readStage s)).1) := takeCode.nextGrowth takes (fun z : Readed => WordVisit.work p (visitPrepare z).1)
  letI : Growth (fun s : State => 7*len (frame s)) := Growth.mul
  letI : Growth (fun s : State => 7*len (frame s)+25) := Growth.add
  letI : Growth (fun s : State => 7*len (frame s)+25+WordVisit.work p (visitPrepare (readStage s)).1) := Growth.add
  refine Growth.of_le (g := fun s : State => 7*len (frame s)+25+WordVisit.work p (visitPrepare (readStage s)).1) ?_
  intro s
  unfold price
  dsimp only
  split
  · change 2*len (frame s)+5+3≤_
    omega
  · split <;> change 3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+_+4≤_
    · change 3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+(2*len (frame s)+5+3)+4≤_
      omega
    · change 3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+(4*len (frame s)+12+3)+4≤_
      omega

instance : Growth fuel := by unfold fuel; infer_instance
instance : Growth initWork := by unfold initWork graphN H LocalSetupWords.depth; infer_instance

-- Sketch: Apply the countdown's metered growth theorem with the
-- additive live invariant, then propagate its charge through init.
theorem growth {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (p : Algorithm node) [Growth p.cost] : Growth (work p) := by
  letI : Growth (price p) := price_growth p
  letI : Growth (runWork p) := Countdown.metered_growth fuel flag (step node) (price p) (bound hn p)
  letI : Growth (fun x : Input => runWork p (init x)) := initCode.nextGrowth init_solves (runWork p)
  unfold work
  infer_instance

end BlockFlow.Impl.Level.WordController
