import BlockFlow.Impl.Hierarchy.ControlCompose
import BlockFlow.Impl.Level.EnvelopeCapsExact
import BlockFlow.Impl.Level.EnvelopeProjection

/-! Exact composition of the checked public control arithmetic.
The exponent projection equality is applied before forming
the dyadic magnitudes in the retained control tuple. -/
namespace BlockFlow.Impl.Hierarchy.ControlWords

open BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Fair.PairWords

theorem source_eq_withCaps (x : Input) :
    source x=withCaps x (Counts.encode (publicCounts (B x) (r x)))
      (2^(Trace.fairMassBits (fairInputBits (B x) (r x) (inputBits x)) (publicCounts (B x) (r x))))
      (2^(ScheduleFormula.fairWidth (fairInputBits (B x) (r x) (inputBits x)) (fairOverlap (B x)) (publicCounts (B x) (r x))))
      (2^(width x)) := rfl

/-- The physical preamble constructs the same public arithmetic
as the hierarchy's represented counts and initial constants. -/
theorem output_source {x : Input} (h : Adequate x) : output x=source x := by
  let z := EnvelopeWords.source (B x) (r x) (inputBits x)
  let a := publicCounts (B x) (r x)
  let l := fairInputBits (B x) (r x) (inputBits x)
  let H := width x
  let R := EnvelopeCaps.raw (z,C x)
  have hw : width x=hierarchyWidthPolynomial (B x) (r x) (inputBits x) := rfl
  have hC := (congrArg (fun e : Nat => 2^e ≤ C x) hw).mp h.cap
  have hs : EnvelopeWords.selected z =
      (Counts.encode a,Trace.fairMassBits l a,ScheduleFormula.fairWidth l (fairOverlap (B x)) a,H) :=
    EnvelopeWords.selected_source (B x) (r x) (inputBits x)
  have hp1 := congrArg (fun v : EnvelopeWords.Selected =>
    (v.1,2^v.2.1,2^v.2.2.1,R,2^v.2.2.2)) hs
  have hp0 := EnvelopeCaps.output_used (B x) (r x) (inputBits x) (C x) hC
  change EnvelopeCaps.output (powersInput x)=_ at hp0
  have hp : EnvelopeCaps.output (powersInput x)=
      (Counts.encode a,2^(Trace.fairMassBits l a),2^(ScheduleFormula.fairWidth l (fairOverlap (B x)) a),R,2^H) :=
    hp0.trans hp1
  exact (output_of_caps h hp).trans (source_eq_withCaps x).symm

end BlockFlow.Impl.Hierarchy.ControlWords
