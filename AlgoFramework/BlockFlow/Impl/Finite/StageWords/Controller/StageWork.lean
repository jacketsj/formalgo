import BlockFlow.Impl.Finite.StageWords.Controller.StageRegion
import BlockFlow.Impl.Finite.StageWords.Controller.SourceSpan
import BlockFlow.Impl.Finite.StageWords.Controller.ReachableCap
import MachineKit.VerifiedRegionWork

/-! Actual physical stage loop time on represented trajectories.
The retained rollback copy and completed metric scan have linear
word-volume charges. The large scalar reserve is never traversed. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.StageLoop
open Engine Engine.Library MachineKit.Control Formalgo.Lib.IR BlockFlow.Gen BinaryReplay
open BlockFlow.MaxFlow.Input BlockFlow.Gen.BinaryRounding BlockFlow.Impl.Settings

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

noncomputable def bodyRegion (call : ConfiguredRefine) (p : VerifiedRegion call) :
    VerifiedRegion (GuardedCountdown.next (step call)) :=
  GuardedCountdown.verifiedBody (step call) (stepRegion call p) copyRegion measureRegion chooseRegion
noncomputable def bodyPrice (call : ConfiguredRefine) (p : VerifiedRegion call) (x : Frame) :=
  (bodyRegion call p).plan.cost x

-- Sketch: The four regions are one owned copy, one projected
-- physical action, one metric scan and one fixed final action.
theorem bodyPrice_eq (call : ConfiguredRefine) (p : VerifiedRegion call) (x : Frame) :
    bodyPrice call p x=ClonePlan.work x.2+(Controller.region call p).plan.cost (x.2.1,x.2.2.1)+
      RawMetricPlan.work (step call x.2)+3 := by
  simp only [bodyPrice,bodyRegion,GuardedCountdown.verifiedBody,
    VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,copyRegion,stepRegion,
    measureRegion,chooseRegion,stepPrep,VerifiedRegion.action_cost,VerifiedRegion.ofBound_cost,
    VerifiedRegion.first_cost,copyFee]
  omega

-- Sketch: Once the terminal flag is set, only its final guard
-- test is executed, independently of unused countdown fuel.
private theorem charge_stopped (call : ConfiguredRefine) (p : VerifiedRegion call) (k : ℕ) (x : Frame)
    (h : GuardedCountdown.flag flag x≠0) :
    Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step call)) (bodyPrice call p) k x=1 := by
  cases k <;> simp [Countdown.charge,h]

variable (P : BlockFlow.MaxFlow.Input)
variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e,0<P.cap e)
variable (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
variable (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (cfg : Config)
variable (call : ConfiguredRefine) (p : VerifiedRegion call)
variable (hcall : RefineCall.RealizesPhysical P (fun y=>call (cfg,y)) F b S cfg.1 cfg.2.1)
variable (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ) (M : ℕ)
variable (hcfg : inputMetric cfg ≤ M) (hxs : inputMetric xs ≤ M)
variable (hgrid : NatFits S (cfg.2.1*b.ell)) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2)
variable (B : ℕ) (hstep : ∀ c, P.PhysicalCursor cfg.1 b.ell cfg.2.1 c → ∀ i, i ≤ xs.length →
    (Controller.region call p).plan.cost (cfg,sourceState P b S c xs i) ≤ B)

def pathFee (xs : List ℕ) (B : ℕ) := B+12*(stateSpan P xs+P.m+2)+5

include hF hcap ho hb hcall hmetric hcfg hxs hgrid hC hstep

/-- Actual metered stage loop. The local action allowance is
independent of the additional structural rollback and measure
cost, which depends on the exact retained word span. -/
-- Sketch: Induct over the ranked loop. The cap check accepts
-- each physically reached source action by stageFits. Continuing
-- replies retain their physical width and actual digit offset.
theorem charge_physical (k : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalCursor cfg.1 b.ell cfg.2.1 c)
    (i : ℕ) (htape : i+k*P.checkedProviderBitBill b.ell cfg.1 ≤ xs.length)
    (f : List ℕ) (hspan : span (cfg,sourceState P b S c xs i,0,f) ≤ stateSpan P xs+P.m+2) :
    Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step call))
      (bodyPrice call p) k ((k,stageCap D d (metricBase cfg M),0),cfg,sourceState P b S c xs i,0,f) ≤
      k*pathFee P xs B+1 := by
  induction k generalizing c i f with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    let C := stageCap D d (metricBase cfg M)
    let x : Frame := ((k+1,C,0),cfg,sourceState P b S c xs i,0,f)
    have hi : i ≤ xs.length := by omega
    have hf := stageFits P F hF hcap orig ho b hb S cfg call hcall hgrid hC D d hmetric xs M hcfg hxs (k+1) c hc i htape
    have hfit : GuardedCountdown.accepted (step call) x := hf.1
    let y := configuredStep call (cfg,sourceState P b S c xs i)
    have hcl := StructuralWordWork.Bounded.clone x.2
    have hcl' : ClonePlan.work x.2+1 ≤ 8*(stateSpan P xs+P.m+2) :=
      hcl.trans (Nat.mul_le_mul_left _ hspan)
    have hsc := stepMeasure P F orig ho b hb S cfg call hcall c hc xs i
    have hp : bodyPrice call p x+2 ≤ pathFee P xs B := by
      rw [bodyPrice_eq]
      have hs := hstep c hc i hi
      change ClonePlan.work x.2+(Controller.region call p).plan.cost (cfg,sourceState P b S c xs i)+RawMetricPlan.work y+3+2 ≤ _
      change RawMetricPlan.work y+1 ≤ 4*(stateSpan P xs+P.m+2) at hsc
      unfold pathFee
      omega
    change Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step call)) (bodyPrice call p) (k+1) x ≤ _
    rw [Countdown.charge,if_pos (show GuardedCountdown.flag flag x=0 from rfl)]
    have hnext : GuardedCountdown.next (step call) x=((k,C,0),y) := by
      unfold GuardedCountdown.next
      rw [if_pos hfit]
      rfl
    rw [hnext,Nat.succ_mul]
    by_cases hy : flag y=0
    · have hs := step_physicalSource P F orig ho b hb S (fun z=>call (cfg,z)) cfg.1 cfg.2.1 hcall c hc xs i
      rw [run_map] at hs
      have hn := P.physicalCursor_step orig b S cfg.1 cfg.2.1 F (P.checkedProvider cfg.1 cfg.2.1) c hc
      have hphysical := BinaryReplay.sound (hn.link drawRandom) ((xs.drop i).map digit)
      rw [←run_value,show (P.widthProvider cfg.1 cfg.2.1 (P.checkedProvider cfg.1 cfg.2.1))=P.physicalProvider cfg.1 cfg.2.1 from rfl] at hphysical
      have hcount := stepOffset P orig b S F cfg.1 cfg.2.1 c xs i
      generalize hrun : BinaryReplay.run xs ((P.finiteStep orig b S (P.physicalProvider cfg.1 cfg.2.1 F b S) c).link drawRandom) i=z at hs hphysical hcount
      rcases z with ⟨z,j⟩
      have hmove := hs.2
      change (match z.value with
      | .inl t=>y.2.1=sourceState P b S t xs j ∧ y.2.2.1=0
      | .inr none=>y.2.2.1=1
      | .inr (some none)=>y.2.2.1=2
      | .inr (some (some f))=>y.2.2.1=3 ∧ y.2.2.2=List.ofFn (fun e : Fin P.m=>f[e.val])) at hmove
      cases hv : z.value with
      | inl t =>
        rw [hv] at hmove
        have ht : P.PhysicalCursor cfg.1 b.ell cfg.2.1 t := by simpa [hv,continues] using hphysical
        have hj : j+k*P.checkedProviderBitBill b.ell cfg.1 ≤ xs.length := by rw [Nat.succ_mul] at htape; omega
        have hyspan := stepSpan P F orig ho b hb S cfg call hcall c hc xs i
        change span y ≤ _ at hyspan
        have hyeq : y=(cfg,sourceState P b S t xs j,0,y.2.2.2) := by
          exact Prod.ext rfl (Prod.ext hmove.1 (Prod.ext hy rfl))
        rw [hyeq] at hyspan
        have rest := ih t ht j hj y.2.2.2 hyspan
        change Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step call))
          (bodyPrice call p) k ((k,C,0),cfg,sourceState P b S t xs j,0,y.2.2.2) ≤ k*pathFee P xs B+1 at rest
        rw [hyeq]
        omega
      | inr r =>
        rcases r with (_|(_|v)) <;> rw [hv] at hmove <;> unfold flag at hy <;> omega
    · have hz : GuardedCountdown.flag flag ((k,C,0),y)≠0 := hy
      rw [charge_stopped call p _ _ hz]
      omega

/-- Complete physical stage work including the actual initial
empty witness allocation and terminal decision projection. -/
-- Sketch: The zero witness fits the source span. Combine the
-- ranked bound with its two fixed start/terminal regions.
theorem region_physical (k : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalCursor cfg.1 b.ell cfg.2.1 c)
    (i : ℕ) (htape : i+k*P.checkedProviderBitBill b.ell cfg.1 ≤ xs.length) :
    (region call p).plan.cost ((k,stageCap D d (metricBase cfg M)),cfg,sourceState P b S c xs i) ≤
      k*pathFee P xs B+8 := by
  have hz : span (cfg,sourceState P b S c xs i,0,([]:List ℕ)) ≤ stateSpan P xs+P.m+2 := by
    rw [replySpan,configuredSpan P]
    simp
  have h := charge_physical P F hF hcap orig ho b hb S cfg call p hcall D d hmetric xs M hcfg hxs hgrid hC B hstep k c hc i htape [] hz
  change 2+Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step call))
    (bodyPrice call p) k ((k,stageCap D d (metricBase cfg M),0),cfg,sourceState P b S c xs i,0,[])+5 ≤ _
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.StageLoop
