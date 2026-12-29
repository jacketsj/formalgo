import BlockFlow.Impl.Hierarchy.ControlBounds

/-! Compose the exact source fields of the public control plan.
The three power magnitudes remain abstract during the structural
source proof. This keeps conversion independent of their size. -/
namespace BlockFlow.Impl.Hierarchy.ControlWords

open Engine Engine.Library MachineKit.Control BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Fair.PairWords

def withCaps (x : Input) (a : Counts.Output) (M P H : Nat) : Output :=
  let cs := (levelCountsPlan (n x) (m x) (B x) (r x)).value
  ((hierarchyStepsPlan (n x) (m x) (B x)).value,2^(25*ell x),
    (S x,cs.rounds,cs.depth,cmgGrid (B x) (r x) cs.rounds,H,
      ConstantsWords.encode (rationalConstants cs.rounds cs.depth 1),
      (a.1,a.2.1,a.2.2,M,P)))

/-- Exact source assembly from any supplied power magnitudes. -/
theorem output_of_caps {x : Input} (h : Adequate x) {a : Counts.Output} {M P R H : Nat}
    (hp : EnvelopeCaps.output (powersInput x)=(a,M,P,R,H)) :
    output x=withCaps x a M P H := by
  let p := EnvelopeCaps.output (powersInput x)
  change (StepsWords.output (stepsInput x),cappedPower (25*ell x) (C x),
    (S x,(count x).1,(count x).2,GridWords.output (gridInput x),p.2.2.2.2,
      ConstantsWords.output (constInput x),
      (p.1.1,p.1.2.1,p.1.2.2,p.2.1,p.2.2.1)))=_
  have hc := count_source h
  have hg := grid_source h
  change p=_ at hp
  unfold withCaps constInput stepsInput
  rw [StepsWords.output_source,cappedPower_of_le h.scale,hg,hc,
    ConstantsWords.output_source,hp]
  rfl

end BlockFlow.Impl.Hierarchy.ControlWords
