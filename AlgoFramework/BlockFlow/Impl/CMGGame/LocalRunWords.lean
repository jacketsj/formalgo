import Engine.MeteredBranch
import BlockFlow.Impl.CMGGame.LocalGuardLive
import BlockFlow.Impl.CMGGame.LocalSetupWords
import Engine.MeteredCountdown
import MachineKit.Retain

/-! # Bounded local game on the retained external sign tape

A local sign row is copied only when the current removed mass is
unbalanced. The caller's full sign reservation is retained and the
node's result determines whether repair is needed. Every successful
transition increments the bounded history prefix. -/
namespace BlockFlow.Impl.CMGGame.LocalRunWords
open Engine Engine.RationalWords MachineKit.Control
open LocalSetupWords

abbrev Seeded := LocalRoundWords.State × Nat × Control
abbrev State := Seeded × List Nat × Nat × Nat × Nat
/-- Seeded local game, global bit tape and reservation start. -/
abbrev Input := Seeded × List Nat × Nat

def state (x : State) := x.1.1
def total (x : State) := x.1.2.1
def controls (x : State) := x.1.2.2
def tape (x : State) := x.2.1
def base (x : State) := x.2.2.1
def fuel (x : State) := x.2.2.2.1
def flag (x : State) := x.2.2.2.2
def n (x : State) := LocalFlagsWords.n (LocalRoundWords.flags (state x))

def frame (x : Input) : State := (x.1,x.2.1,x.2.2,T x.1.2.2,0)

abbrev MassSaved := LocalRoundWords.Static × HistoryReplay.Env × Nat × Nat × Control × List Nat × Nat × Nat × Nat
abbrev Massed := (LocalFlagsWords.Input × Nat) × MassSaved

def massPrepare (x : State) : LocalFlagsWords.Input × MassSaved :=
  (LocalRoundWords.flags (state x), (state x).1,LocalRoundWords.hist (state x),LocalRoundWords.status (state x),total x,controls x,tape x,base x,fuel x,flag x)
def massCore : Algorithm (fun x : LocalFlagsWords.Input => (x,LocalFlagsWords.mass x)) := ⟨LocalFlagsWords.massPlan.kernel,LocalFlagsWords.massWork,LocalFlagsWords.mass_solves⟩
def massStage (x : State) : Massed := ((LocalRoundWords.flags (state x),LocalFlagsWords.mass (LocalRoundWords.flags (state x))),(massPrepare x).2)
def massPlan : Algorithm massStage := (massCore.first MassSaved).prepare massPrepare

def restore (z : Massed) : State :=
  (((z.2.1,z.2.2.1,z.1.1,z.2.2.2.1),z.2.2.2.2.1,z.2.2.2.2.2.1),z.2.2.2.2.2.2)
def complete (z : Massed) : Prop := LocalRoundWords.status (state (restore z))≠1 ∨
  LocalFlagsWords.balanced (T (controls (restore z))) (total (restore z)) z.1.2
instance (z : Massed) : Decidable (complete z) := inferInstanceAs (Decidable (_ ∨ _))

def stop (z : Massed) : State :=
  let x := restore z
  (x.1,tape x,base x,fuel x-1,1)

def signCell (z : Massed) (i : Nat) :=
  let x := restore z
  Coordinates.read (tape x) (base x+HistoryReplay.rounds (LocalRoundWords.hist (state x))*n x+i)%2
def signs (z : Massed) := (List.range (n (restore z))).map (signCell z)
def signPlan := Algorithm.fillRows (fun z : Massed => n (restore z)) signCell
abbrev RoundSaved := Nat × Control × List Nat × Nat × Nat

def roundPrepare (z : Massed × List Nat) : LocalGuardRound.Input × RoundSaved :=
  let x := restore z.1
  ((state x,z.2),total x,controls x,tape x,base x,fuel x)
def roundFinish (z : LocalGuardRound.Output × RoundSaved) : State :=
  ((z.1,z.2.1,z.2.2.1),z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2-1,if LocalRoundWords.status z.1=1 then 0 else 1)
def roundStep (z : Massed) : State :=
  let p := roundPrepare (z,signs z)
  roundFinish (LocalGuardRound.output p.1,p.2)
def roundCore : Algorithm LocalGuardRound.output := ⟨LocalGuardRound.plan.kernel,LocalGuardRound.work,LocalGuardRound.solves⟩
def roundPlan : Algorithm roundStep := ((signPlan.thenDo ((roundCore.first RoundSaved).prepare roundPrepare))).map roundFinish

def afterMass (z : Massed) := if complete z then stop z else roundStep z
def step (x : State) := afterMass (massStage x)
def stepPlan : Algorithm step := massPlan.thenDo (Algorithm.branchMetered complete (Algorithm.act stop) roundPlan)

def price (x : State) := LocalFlagsWords.massWork (LocalRoundWords.flags (state x))+3*n x+9+
  (if complete (massStage x) then 0 else LocalGuardRound.work (roundPrepare (massStage x,signs (massStage x))).1)

-- Sketch: Exact fees of balance, at most one sign row and actual
-- guarded round. The terminal branch only moves its retained frame.
theorem step_price (x : State) : stepPlan.cost x≤price x := by
  change (1+LocalFlagsWords.massWork (LocalRoundWords.flags (state x)))+
    (1+(if complete (massStage x) then 1 else n x+1+(2*n x+3)+(1+LocalGuardRound.work (roundPrepare (massStage x,signs (massStage x))).1)+1))≤_
  unfold price
  split <;> omega

theorem step_solves : stepPlan.kernel.Solves (fun x y => y=step x) price := stepPlan.correct.bound step_price

-- Sketch: Both branches consume one unit of bounded fuel.
theorem fuel_step (x : State) : fuel (step x)=fuel x-1 := by unfold step afterMass; split <;> rfl

def controller := Countdown.controller fuel flag step price
def output := Countdown.output fuel flag step
def work := Countdown.metered fuel flag step price

theorem solves : controller.Solves (fun x y => y=output x) work := Countdown.solves_metered fuel flag step price (fun x _ => fuel_step x)

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536
noncomputable def massTree : InvariantProgram massPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain LocalFlagsWords.massCode LocalFlagsWords.massTree MassSaved)
noncomputable def roundTree : InvariantProgram roundPlan.kernel := .thenDo (.thenDo (.infer _) (.thenDo (.infer _) (InvariantProgram.retain LocalGuardRound.code LocalGuardRound.tree RoundSaved))) (.infer _)
noncomputable def stepTree : InvariantProgram stepPlan.kernel := .thenDo massTree (.branch complete (.infer _) roundTree)
noncomputable def stepCode := compile_invariant_region(stepTree)

end BlockFlow.Impl.CMGGame.LocalRunWords
