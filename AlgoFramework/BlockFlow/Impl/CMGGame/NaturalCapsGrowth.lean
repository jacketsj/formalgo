import BlockFlow.Impl.CMGGame.NaturalCapsRetain
import MachineKit.MobileGrowth

/-! Canonical common-grid reduction is one fixed frame arrangement
followed by the checked scaling batch. Its actual meter has a
polynomial input metric envelope through that arrangement. -/
namespace BlockFlow.Impl.CMGGame.NaturalCapsWords
open Engine Engine.RationalWords MachineKit.Control

def reduceFrame (x : Output) : ScaleBatch.Input := (x.2,1,x.1)
noncomputable def reduceFrameTree : InvariantProgram (Kernel.act reduceFrame) := .infer _
noncomputable def reduceFrameCode := compile_invariant_region(reduceFrameTree)
instance : Growth capWork := by
  have hs : (Kernel.act reduceFrame).Solves (fun x y => y=reduceFrame x) (fun _ => 1) := (Algorithm.act reduceFrame).correct
  letI : Growth (fun x : Output => ScaleBatch.work (reduceFrame x)) := reduceFrameCode.nextGrowth hs ScaleBatch.work
  change Growth (fun x : Output => ScaleBatch.work (reduceFrame x)+1)
  infer_instance
end BlockFlow.Impl.CMGGame.NaturalCapsWords
