import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderPlan
import BlockFlow.Impl.Settings.Words.Machine

/-! The concrete family dispatch runs the actual compiled
public settings and physical sparse builder, carrying each
success flag forward before starting the next region. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library MachineKit.Control
open BlockFlow.Impl.BuildWords BlockFlow.Impl.Settings

/-- Copy the actual frame for its builder-owned data. Its
independent retained point is used at the accepted readout. -/
def builderPrepare : Algorithm (fun x : SettingsFrame => (frameInput x,x)) :=
  (ClonePlan.plan SettingsFrame).map (fun z => (frameInput z.1,z.2))
def builderStage : Algorithm (fun x : SettingsFrame => (builderOutput x,x)) :=
  (builderPrepare.thenDo (Frame.plan.first SettingsFrame)).thenDo (BuilderFrame.plan.first SettingsFrame)

abbrev BuilderResult := (ℕ × BlockFlow.Impl.Finite.Serialization.PayloadWords.Raw) × SettingsFrame

def successfulBuilder : Algorithm (fun x : BuilderResult => runHeader (x.2,x.1.2)) :=
  runHeaderPlan.prepare (fun x : BuilderResult => (x.2,x.1.2))
attribute [local irreducible] BuilderFrame.output Frame.output runHeader

def runBuilderPlan : Algorithm runBuilder :=
  (builderStage.thenDo (Algorithm.branch (fun x : BuilderResult => x.1.1=1)
    successfulBuilder (Algorithm.act (fun x => failed x.2.1.1.2)))).congr
    (fun x => by unfold runBuilder; rfl)

def settingsStage : Algorithm (fun x : FamilyFrame => (x,u x)) :=
  ((Words.Execution.plan.first FamilyFrame).prepare (fun x : FamilyFrame => (settingInput x,x))).map Prod.swap
attribute [local irreducible] runBuilder u

def runSettingsPlan : Algorithm runSettings :=
  (settingsStage.thenDo (Algorithm.branch countOK runBuilderPlan
    (Algorithm.act (fun x : SettingsFrame => failed x.1.1.2)))).congr (fun _ => by unfold runSettings; rfl)

abbrev FamilyResult := Configured × GraphOutput
abbrev FamilyCheck := FamilyFrame × ℕ

def familyCheck (z : FamilyResult) : FamilyCheck :=
  (((z.1.1,atIndex z.1.2 z.2.2.2),z.2.2.1),z.2.1)
def familyAccepted (z : FamilyCheck) : Prop :=
  z.2=1 ∧ z.1.1.2.1.2.1.2.2 ≤ 169*ell z.1.1
instance (z : FamilyCheck) : Decidable (familyAccepted z) := by unfold familyAccepted; infer_instance

def afterGraphPlan : Algorithm (fun z : FamilyResult => afterGraph z.1 z.2) :=
  ((Algorithm.act familyCheck).thenDo (Algorithm.branch familyAccepted
    (runSettingsPlan.prepare Prod.fst) (Algorithm.act (fun z : FamilyCheck => failed z.1.1.2)))).congr
      (fun _ => rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
