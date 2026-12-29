import BlockFlow.Impl.BuildWords.BalanceView

/-! The actual indexed balance scan, including every guarded rational
addition and subtraction, has a checked word region. Its retained
version works over the same immutable graph arrays. -/

namespace BlockFlow.Impl.BuildWords.Balance
open Engine.RationalWords MachineKit.Control

set_option synthInstance.maxSize 1024 in
-- The work estimate projects the public cap and row length through the nested frame.
instance : Growth (IndexFold.work size) := by
  unfold IndexFold.work size Guard.work Guard.cap
  dsimp only
  infer_instance

instance : Growth work := inferInstanceAs (Growth (IndexFold.work size))
attribute [charge_atom] work

noncomputable def keepTree := IndexFold.keepTree size term
set_option maxHeartbeats 5000000 in
-- Lower the retained row frame through the checked loop invariant.
noncomputable def keepCode := compile_invariant_region(keepTree)
noncomputable def cachedKeepTree := InvariantProgram.cached keepCode keepTree

build_word keepCompiled from (Mobile.certificate keepCode (IndexFold.keepSolves size term))

/-- The outer result writer projects the accumulator, keeping the
shared arrays alive until that boundary. -/
theorem observeSolves : ((IndexFold.keepController size term).map Prod.snd).Solves
    (fun x y => y = inflow x) (fun x => work x + 1) := by
  intro x
  exact (IndexFold.keepSolves size term x).map Prod.snd (fun _ h => congrArg Prod.snd h)

build_word compiled from (Mobile.mapCertificate keepCode (Field.root Input _).snd.output observeSolves)

end BlockFlow.Impl.BuildWords.Balance
