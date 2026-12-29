import BlockFlow.Impl.Finite.StageWords.Controller.Action
import BlockFlow.Impl.Finite.StageWords.Controller.Loop
import Engine.GuardedCountdown

/-! Complete guarded raw ranked stage loop. A physical action
consumes a single unit of the public stage fuel, and a live state
is accepted only if its actual measured layout fits the public
cap. The immutable configuration and original tape are retained. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.StageLoop
open Engine MachineKit.Control Formalgo.Lib.IR

abbrev Input := (ℕ × ℕ) × Configured
abbrev Frame := GuardedCountdown.Frame ConfiguredReply

def step (call : ConfiguredRefine) (z : ConfiguredReply) : ConfiguredReply :=
  configuredStep call (z.1,z.2.1)
def flag (z : ConfiguredReply) := z.2.2.1

def stepPlan (call : ConfiguredRefine) (p : Algorithm call) : Algorithm (step call) :=
  (Controller.stepPlan call p).prepare (fun z : ConfiguredReply => (z.1,z.2.1))

def start (x : Input) : Frame := ((x.1.1,x.1.2,0),x.2.1,x.2.2,0,[])
def startPlan : Algorithm start :=
  (Algorithm.appendRowsNat (fun _ : Input => 0) (fun _ => 0)).map
    (fun z => ((z.1.1.1,z.1.1.2,0),z.1.2.1,z.1.2.2,0,z.2))

def run (call : ConfiguredRefine) (x : Input) : Frame :=
  GuardedCountdown.output (step call) flag (start x)
def terminal (z : Frame) : Decision :=
  if z.1.2.2=0 ∧ flag z.2≠0 then decision z.2.2 else (1,[],z.2.2.1.2.2)
def output (call : ConfiguredRefine) (x : Input) : Decision := terminal (run call x)

def valueCode (z : Frame) : ℕ := if z.1.2.2=0 ∧ flag z.2≠0 then flag z.2 else 1

def terminalPrepare (z : Frame) : ℕ × List ℕ × ℕ :=
  (valueCode z,z.2.2.2.2,z.2.2.1.2.2)
def terminalPlan : Algorithm terminal :=
  ((Algorithm.act terminalPrepare).thenDo (Algorithm.branch (fun z : Decision => z.1=3)
    (Algorithm.act id) ((Algorithm.appendRowsNat (fun _ : Decision => 0) (fun _ => 0)).map
      (fun z => (z.1.1,z.2,z.1.2.2))))).congr (fun z => by
        unfold terminalPrepare terminal valueCode decision flag
        dsimp only
        split_ifs <;> simp_all)

/-- The guard loop's actual metered kernel followed by the
terminal decision projection, with its own stage rank. -/
def loopPlan (call : ConfiguredRefine) (p : Algorithm call) : Algorithm (GuardedCountdown.output (step call) flag) :=
  ⟨GuardedCountdown.kernel (step call) (stepPlan call p) flag,
    GuardedCountdown.work (step call) (stepPlan call p) flag,
    GuardedCountdown.solves (step call) (stepPlan call p) flag⟩
def plan (call : ConfiguredRefine) (p : Algorithm call) : Algorithm (output call) :=
  (startPlan.thenDo (loopPlan call p)).thenDo terminalPlan

/-- Pure run relation requiring that each actual continuing action
passes the physical cap guard. This describes the concrete
reachable trajectory, without quantifying over malformed states. -/
def Fits (call : ConfiguredRefine) (C : ℕ) : ℕ → Configured → Prop
  | 0,_ => True
  | k+1,x =>
    let z := configuredStep call x
    inputMetric z ≤ C ∧ (z.2.2.1=0 → Fits call C k (z.1,z.2.1))

-- Sketch: A terminal flag stops any remaining public fuel.
theorem stopped (call : ConfiguredRefine) (k : ℕ) (z : Frame)
    (h : GuardedCountdown.flag flag z ≠ 0) :
    Countdown.run (GuardedCountdown.flag flag) (GuardedCountdown.next (step call)) k z=z := by
  cases k <;> simp [Countdown.run,h]

-- Sketch: Induct on the exact remaining fuel. A live checked
-- action provides the original controller's next state, and a
-- terminal action returns its observed decision immediately.
theorem run_eq (call : ConfiguredRefine) (k C : ℕ) (x : ConfiguredReply)
    (hflag : flag x=0) (hf : Fits call C k (x.1,x.2.1)) :
    terminal (Countdown.run (GuardedCountdown.flag flag) (GuardedCountdown.next (step call))
      k ((k,C,0),x))=decision (runStages (fun y => call (x.1,y)) k x.2.1) := by
  induction k generalizing x with
  | zero =>
    simp [Countdown.run,runStages,terminal,hflag,decision]
  | succ k ih =>
    have hb : GuardedCountdown.flag flag ((k+1,C,0),x)=0 := hflag
    rw [Countdown.run,if_pos hb]
    have hfit : GuardedCountdown.accepted (step call) ((k+1,C,0),x) := hf.1
    unfold GuardedCountdown.next
    rw [if_pos hfit]
    let z := configuredStep call (x.1,x.2.1)
    change terminal (Countdown.run (GuardedCountdown.flag flag) (GuardedCountdown.next (step call))
      k ((k,C,0),z))=_
    rw [runStages]
    change _=decision (if flag z=0 then runStages (fun y => call (x.1,y)) k z.2.1 else z.2)
    by_cases hz : flag z=0
    · rw [if_pos hz]
      exact ih z hz (hf.2 hz)
    · rw [if_neg hz,stopped call k _ (show GuardedCountdown.flag flag ((k,C,0),z)≠0 from hz)]
      change (if 0=0 ∧ flag z≠0 then decision z.2 else _)=decision z.2
      rw [if_pos ⟨rfl,hz⟩]

/-- Source equality of the complete guarded raw loop follows
on its actual accepted trajectory. -/
theorem output_eq (call : ConfiguredRefine) (x : Input) (h : Fits call x.1.2 x.1.1 x.2) :
    output call x=decision (runStages (fun y => call (x.2.1,y)) x.1.1 x.2.2) :=
  run_eq call _ _ (x.2.1,x.2.2,0,[]) rfl h

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.StageLoop
