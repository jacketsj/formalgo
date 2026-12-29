import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdLoop
import Engine.MeteredBranch

/-! Ranked physical integral search. The shared public graph,
scalar controls and tape are explicitly retained. A successful
threshold stores its observed integral witness and a negative
threshold narrows the upper interval. Guard failures terminate. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.SearchLoop
open Engine Engine.Library MachineKit.Control Formalgo.Lib.IR

abbrev State := Search.Shared × Search.Cache × ℕ × ℕ × ℕ
abbrev ThresholdCall := ThresholdLoop.Input → Decision
abbrev Input := (ℕ × ℕ × ℕ) × Search.Shared × Search.Cache × ℕ
abbrev Frame := GuardedCountdown.Frame State

def shared (x : State) := x.1
def cache (x : State) := x.2.1
def index (x : State) := x.2.2.1
def tag (x : State) := x.2.2.2.1
def cap (x : State) := x.2.2.2.2

def active (x : State) : Prop := (cache x).1<(cache x).2.1
instance (x : State) : Decidable (active x) := by unfold active; infer_instance

def request (x : State) : ThresholdLoop.Input :=
  (shared x,index x,Search.mid (cache x),cap x)

def record (x : State) (z : Decision) : State :=
  let s := cache x
  let F := Search.mid s
  if z.1=2 then (shared x,(s.1,F-1,s.2.2),z.2.2,0,cap x)
  else if z.1=3 then (shared x,(F,s.2.1,z.2.1),z.2.2,0,cap x)
  else (shared x,s,z.2.2,2,cap x)
def done (x : State) : State := (shared x,cache x,index x,1,cap x)
def step (call : ThresholdCall) (x : State) : State := if active x then record x (call (request x)) else done x

/-- Retain the shared input through each actual threshold call
using the explicit charged ownership copy. The cached witness
is discarded only when replaced by the observed new witness. -/
def prepare : Algorithm (fun x : State => (request x,x)) :=
  ((ClonePlan.plan Search.Shared).first (Search.Cache × ℕ × ℕ × ℕ)).map
    (fun z => ((z.1.1,z.2.2.1,Search.mid z.2.1,z.2.2.2.2),z.1.2,z.2))
def trialPlan (call : ThresholdCall) (p : Algorithm call) : Algorithm (fun x : State => (call (request x),x)) :=
  prepare.thenDo (p.first State)
def stepPlan (call : ThresholdCall) (p : Algorithm call) : Algorithm (step call) :=
  Algorithm.branchMetered active ((trialPlan call p).map (fun z => record z.2 z.1)) (Algorithm.act done)

def start (x : Input) : Frame := ((x.1.1,x.1.2.2,0),x.2.1,x.2.2.1,x.2.2.2,0,x.1.2.1)
def startPlan : Algorithm start := Algorithm.act _
def run (call : ThresholdCall) (x : Input) : Frame := GuardedCountdown.output (step call) tag (start x)
def finish (z : Frame) : Search.Result :=
  if z.1.2.2=0 ∧ tag z.2=1 then (1,(cache z.2).1,(cache z.2).2.2,index z.2)
  else (0,0,[],index z.2)
def output (call : ThresholdCall) (x : Input) := finish (run call x)

def finishPlan : Algorithm finish :=
  Algorithm.branch (fun z : Frame => z.1.2.2=0 ∧ tag z.2=1)
    (Algorithm.act (fun z : Frame => (1,(cache z.2).1,(cache z.2).2.2,index z.2)))
    ((Algorithm.appendRowsNat (fun _ : Frame => 0) (fun _ => 0)).map (fun z => (0,0,z.2,index z.1.2)))
def loopPlan (call : ThresholdCall) (p : Algorithm call) : Algorithm (GuardedCountdown.output (step call) tag) :=
  ⟨GuardedCountdown.kernel (step call) (stepPlan call p) tag,
    GuardedCountdown.work (step call) (stepPlan call p) tag,
    GuardedCountdown.solves (step call) (stepPlan call p) tag⟩
def plan (call : ThresholdCall) (p : Algorithm call) : Algorithm (output call) :=
  (startPlan.thenDo (loopPlan call p)).thenDo finishPlan

/-- The checked controller's reachable threshold trajectory.
Each actual search query has the same threshold decision as
its source and the resulting live state passes its public cap. -/
def Fits (source : ConfiguredRefine) (call : ThresholdCall) (C : ℕ) : ℕ → State → Prop
  | 0,_ => True
  | k+1,x =>
    inputMetric (step call x) ≤ C ∧
      (active x → call (request x)=Search.threshold source (shared x) (index x) (Search.mid (cache x))) ∧
      (tag (step call x)=0 → Fits source call C k (step call x))

-- Sketch: Every stopped search state is retained independently
-- of the unused remainder of the public rank.
theorem stopped (call : ThresholdCall) (k : ℕ) (z : Frame)
    (h : GuardedCountdown.flag tag z≠0) :
    Countdown.run (GuardedCountdown.flag tag) (GuardedCountdown.next (step call)) k z=z := by
  cases k <;> simp [Countdown.run,h]

-- Sketch: On every accepted search transition use its exact
-- threshold answer. The two successful tags update the same
-- retained witness/interval as the original ranked search.
theorem run_eq (source : ConfiguredRefine) (call : ThresholdCall) (k C : ℕ) (x : State)
    (htag : tag x=0) (hf : Fits source call C k x) :
    finish (Countdown.run (GuardedCountdown.flag tag) (GuardedCountdown.next (step call)) k ((k,C,0),x))=
      Search.runSearch source (shared x) k (cache x) (index x) := by
  induction k generalizing x with
  | zero => simp [Countdown.run,Search.runSearch,finish,htag]
  | succ k ih =>
    have hb : GuardedCountdown.flag tag ((k+1,C,0),x)=0 := htag
    rw [Countdown.run,if_pos hb]
    have hcap : GuardedCountdown.accepted (step call) ((k+1,C,0),x) := hf.1
    unfold GuardedCountdown.next
    rw [if_pos hcap,Search.runSearch]
    by_cases ha : active x
    · have hthreshold := hf.2.1 ha
      have hs := hf.2.2
      unfold step
      rw [if_pos ha]
      change finish (Countdown.run (GuardedCountdown.flag tag) (GuardedCountdown.next (step call))
        k ((k,C,0),record x (call (request x))))=_
      rw [hthreshold,if_pos (show (cache x).1<(cache x).2.1 from ha)]
      let z := Search.threshold source (shared x) (index x) (Search.mid (cache x))
      change finish (Countdown.run (GuardedCountdown.flag tag) (GuardedCountdown.next (step call))
        k ((k,C,0),record x z))=(if z.1=2 then _ else if z.1=3 then _ else _)
      by_cases h₂ : z.1=2
      · rw [if_pos h₂]
        have htag' : tag (record x z)=0 := by simp [record,h₂,tag]
        have ht : Fits source call C k (record x z) := by
          rw [show record x z=step call x by simp [step,ha,hthreshold,z]]
          apply hs
          simpa [step,ha,hthreshold,z] using htag'
        rw [ih (record x z) htag' ht]
        simp [record,h₂,shared,cache,index] <;> rfl
      · rw [if_neg h₂]
        by_cases h₃ : z.1=3
        · rw [if_pos h₃]
          have htag' : tag (record x z)=0 := by simp [record,h₂,h₃,tag]
          have ht : Fits source call C k (record x z) := by
            rw [show record x z=step call x by simp [step,ha,hthreshold,z]]
            apply hs
            simpa [step,ha,hthreshold,z] using htag'
          rw [ih (record x z) htag' ht]
          simp [record,h₂,h₃,shared,cache,index] <;> rfl
        · rw [if_neg h₃]
          have hstop : GuardedCountdown.flag tag ((k,C,0),record x z)≠0 := by
            simp [GuardedCountdown.flag,GuardedCountdown.aborted,record,tag,h₂,h₃]
          rw [stopped call k _ hstop]
          simp [finish,record,h₂,h₃,tag,index] <;> rfl
    · unfold step
      rw [if_neg ha,if_neg (show ¬(cache x).1<(cache x).2.1 from ha)]
      change finish (Countdown.run (GuardedCountdown.flag tag) (GuardedCountdown.next (step call)) k ((k,C,0),done x))=_
      have hstop : GuardedCountdown.flag tag ((k,C,0),done x)≠0 := by
        simp [GuardedCountdown.flag,GuardedCountdown.aborted,done,tag]
      rw [stopped call k _ hstop]
      simp [finish,done,tag,cache,index]

/-- Complete source equality on the actual guarded trajectory. -/
theorem output_eq (source : ConfiguredRefine) (call : ThresholdCall) (x : Input)
    (h : Fits source call x.1.2.2 x.1.1 (start x).2) :
    output call x=Search.runSearch source x.2.1 x.1.1 x.2.2.1 x.2.2.2 :=
  run_eq source call _ _ _ rfl h

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.SearchLoop
