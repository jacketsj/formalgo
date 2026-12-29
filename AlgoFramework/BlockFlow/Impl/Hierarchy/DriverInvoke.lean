import BlockFlow.Impl.Hierarchy.DriverWords
import BlockFlow.Impl.Level.ConstantsWords
import MachineKit.VerifiedMoving

/-! # Refresh the quality constants at each committed length

Each invocation reevaluates the fixed arithmetic for its
actual overlap L. The public controls are kept separately so
the loop does not feed fresh arithmetic into its own schedule.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine Engine.Library MachineKit.Control CMGGame.LocalSetupWords
open SuffixWords (Head)

abbrev State := Head × Nat × Context
abbrev Ready := MemberWords.Output × Nat × Context
abbrev Saved := Head × Nat × Control
abbrev Args := LevelInput × Saved
abbrev Result := LevelOutput × Saved

def fuel (s : State) := s.2.1

def changeConstants (u : Control) (v : Level.ConstantsWords.Output) : Control :=
  (u.1,T u,depth u,F u,cap u,v,u.2.2.2.2.2.2)

def refresh (u : Control) (L : Nat) :=
  changeConstants u (Level.ConstantsWords.output (T u,depth u,L))

def settings (z : Ready) : Level.ConstantsWords.Input × Ready :=
  ((T z.2.2.1,depth z.2.2.1,z.1.1.1),z)

def prepare (y : Level.ConstantsWords.Output × Ready) : Args :=
  let z := y.2
  (request (changeConstants z.2.2.1 y.1,z.2.2.2) z.1,z.1.1,z.2.1,z.2.2.1)

def invoke (s : State) : Args :=
  let z := settings (MemberWords.output s.1,s.2)
  prepare (Level.ConstantsWords.output z.1,z.2)

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def indexRegion : VerifiedRegion MemberWords.output :=
  ⟨⟨MemberWords.plan.kernel,MemberWords.work,MemberWords.solves⟩,
   (inferInstance : Growth MemberWords.work),_,MemberWords.code⟩

noncomputable def prepRegion : VerifiedRegion prepare := verified_moving_action(prepare)

noncomputable def settingsRegion : VerifiedRegion settings := verified_moving_action(settings)

noncomputable def constantsRegion : VerifiedRegion Level.ConstantsWords.output :=
  ⟨⟨Level.ConstantsWords.plan.kernel,Level.ConstantsWords.work,Level.ConstantsWords.solves⟩,
    (inferInstance : Growth Level.ConstantsWords.work),_,Level.ConstantsWords.code⟩

noncomputable def invokeRegion : VerifiedRegion invoke :=
  (((indexRegion.first (Nat × Context)).thenDo settingsRegion).thenDo
    (constantsRegion.first Ready)).thenDo prepRegion

end BlockFlow.Impl.Hierarchy.DriverWords
