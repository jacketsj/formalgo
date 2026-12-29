import BlockFlow.Impl.Finite.StageWords.Controller.RefineRetryRegion

/-! Physical sparse payload serialization after the complete
header-width guard. All three powers use actual checked loops,
including the dynamic public serializer width calculation. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def gridPowerPrep := verified_moving_action(fun x : HeaderFrame =>
    (((106*cutDegree (a x.1.1.1)+3286)*ell x.1.1.1,C x.1.1.1),x))
noncomputable def gridPowerRegion := gridPowerPrep.thenDo (powerRegion.first HeaderFrame)
noncomputable def alphabetPowerPrep := verified_moving_action(fun z : GridFrame =>
    ((bits z.2.1,C z.2.1.1.1),z))
noncomputable def alphabetPowerRegion := alphabetPowerPrep.thenDo (powerRegion.first GridFrame)
noncomputable def headerWidthPrep := verified_moving_action(fun z : AlphabetFrame =>
  ((a z.2.2.1.1.1,ell z.2.2.1.1.1,g z.2.2.1.1.1),z))
noncomputable def headerPowerPrep := verified_moving_action(fun z : ℕ × AlphabetFrame =>
  ((128*(16*(8*z.1+101*ell z.2.2.2.1.1.1+3+1)+1)+6,C z.2.2.2.1.1.1),z.2))
noncomputable def headerPowerRegion : VerifiedRegion (fun z : AlphabetFrame => (headerCap z.2.2.1,z)) :=
  (((headerWidthPrep.thenDo (widthRegion.first AlphabetFrame)).thenDo headerPowerPrep).thenDo
    (powerRegion.first AlphabetFrame)).congr (fun _=>rfl)
noncomputable def headerAssembleRegion := verified_moving_action(headerAssemble)
noncomputable def headerPrepareRegion : VerifiedRegion (fun x : HeaderFrame => ((headerInput x,headerCap x.1),x.1)) :=
  ((gridPowerRegion.thenDo alphabetPowerRegion).thenDo headerPowerRegion).thenDo headerAssembleRegion
noncomputable def headerCheckRegion := headerPrepareRegion.thenDo (headerGuardRegion.first SettingsFrame)
noncomputable def payloadRegion : VerifiedRegion PayloadHeader.build :=
  VerifiedRegion.ofBound PayloadHeader.plan PayloadHeader.code PayloadHeader.work PayloadHeader.cost_le
noncomputable def headerAcceptPrep := verified_moving_action(fun z : CheckedHeader => (z.1.1,z.2))
noncomputable def headerAcceptSwap := verified_moving_action(fun z : Retry.Header × SettingsFrame=>(z.2,z.1))
noncomputable def headerAcceptRegion (r : VerifiedRegion Retry.flagResult) :=
  (((headerAcceptPrep.thenDo (payloadRegion.first SettingsFrame)).thenDo headerAcceptSwap).thenDo (runRetryRegion r))
noncomputable def headerRejectRegion := verified_moving_action(fun z : CheckedHeader=>failed z.2.1.1.2)
noncomputable def headerProbe := compile_checked_probe(fun z : CheckedHeader=>z.1.2=1)
/-- Width-checked actual header serialization and numerical
retry. The branch charge does not execute the serializer on a
failed input. -/
noncomputable def runHeaderRegion (r : VerifiedRegion Retry.flagResult) : VerifiedRegion runHeader :=
  (headerCheckRegion.thenDo (VerifiedRegion.branch (fun z : CheckedHeader=>z.1.2=1) headerProbe (headerAcceptRegion r) headerRejectRegion)).congr
    (fun _=>rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
