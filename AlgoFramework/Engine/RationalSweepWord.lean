import Engine.RationalSweep

/-! A single word program for sorting and scanning signed vertex errors. -/

namespace Engine.RationalWords.Sweep

open MachineKit.Control

attribute [charge_atom] work
instance : Growth work := by
  haveI : Growth GridLift.work := by unfold GridLift.work; infer_instance
  haveI : Growth (fun x : Input => GridLift.work x.2) := Growth.snd _
  haveI : Growth (fun x : Input => Rank.Sort.work x.1) := Growth.fst _
  unfold work
  infer_instance

set_option maxHeartbeats 18000000 in
-- The generated proof includes both quotient loops and the radix traversal.
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.RationalWords.Sweep
