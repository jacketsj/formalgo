import BlockFlow.Impl.CMGGame.LocalRunLive
import BlockFlow.Impl.CMGGame.LocalGuardGrowth
import MachineKit.MobileGrowth

/-! Compile the guarded local game countdown with its linear live
invariant. The actual round meter is propagated through the checked
balance and sign-row regions. -/
namespace BlockFlow.Impl.CMGGame.LocalRunWords
open Engine Engine.RationalWords MachineKit.Control
open LocalSetupWords
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
noncomputable def massCode := compile_invariant_region(massTree)
noncomputable def signsTree : InvariantProgram signPlan.kernel := .infer _
noncomputable def signsCode := compile_invariant_region(signsTree)
noncomputable def prepTree : InvariantProgram (Kernel.act roundPrepare) := .infer _
noncomputable def prepCode := compile_invariant_region(prepTree)

def massPrice (x : State) := 1+LocalFlagsWords.massWork (LocalRoundWords.flags (state x))
theorem masses : massPlan.kernel.Solves (fun x y => y=massStage x) massPrice := massPlan.correct
instance : Growth massPrice := by unfold massPrice LocalFlagsWords.massWork LocalFlagsWords.n LocalRoundWords.flags state; infer_instance

def signPrice (z : Massed) := 3*n (restore z)+4
theorem signCopies : signPlan.kernel.Solves (fun z y => y=(z,signs z)) signPrice := by
  apply signPlan.correct.bound; intro z; change n (restore z)+1+(2*n (restore z)+3)≤_; unfold signPrice; omega
instance : Growth signPrice := by unfold signPrice n LocalFlagsWords.n LocalRoundWords.flags state restore; dsimp only; infer_instance

instance : Growth price := by
  letI : Growth (fun z : LocalGuardRound.Input × RoundSaved => LocalGuardRound.work z.1) := Growth.fst _
  have hp : (Kernel.act roundPrepare).Solves (fun z y => y=roundPrepare z) (fun _ => 1) := (Algorithm.act roundPrepare).correct
  letI : Growth (fun z : Massed × List Nat => LocalGuardRound.work (roundPrepare z).1) := prepCode.nextGrowth hp (fun z => LocalGuardRound.work z.1)
  letI : Growth (fun z : Massed => LocalGuardRound.work (roundPrepare (z,signs z)).1) := signsCode.nextGrowth signCopies (fun z : Massed × List Nat => LocalGuardRound.work (roundPrepare z).1)
  letI : Growth (fun x : State => LocalGuardRound.work (roundPrepare (massStage x,signs (massStage x))).1) := massCode.nextGrowth masses (fun z : Massed => LocalGuardRound.work (roundPrepare (z,signs z)).1)
  letI : Growth n := by unfold n LocalFlagsWords.n LocalRoundWords.flags state; infer_instance
  letI : Growth (fun x : State => 3*n x) := Growth.mul
  letI : Growth (fun x : State => massPrice x+3*n x) := Growth.add
  letI : Growth (fun x : State => massPrice x+3*n x+9) := Growth.add
  letI : Growth (fun x : State => massPrice x+3*n x+9+LocalGuardRound.work (roundPrepare (massStage x,signs (massStage x))).1) := Growth.add
  refine Growth.of_le (g := fun x : State => massPrice x+3*n x+9+LocalGuardRound.work (roundPrepare (massStage x,signs (massStage x))).1) ?_
  intro x; unfold price massPrice; split <;> omega

instance : Growth work := by
  letI : Growth fuel := by unfold fuel; infer_instance
  exact Countdown.metered_growth fuel flag step price bound
noncomputable def tree : InvariantProgram controller :=
  .loop (Countdown.more fuel flag) bound (.expand (Countdown.expand stepPlan step_price) stepTree)
noncomputable def code := compile_invariant_region(tree)
build_word compiled from (Mobile.certificate code solves)
end BlockFlow.Impl.CMGGame.LocalRunWords
