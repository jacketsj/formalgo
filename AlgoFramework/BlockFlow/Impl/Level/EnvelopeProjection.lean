import BlockFlow.Impl.Level.EnvelopeWords

/-! Extract the exact consumed fields of the public exponent
table before constructing any of their dyadic powers. -/
namespace BlockFlow.Impl.Level.EnvelopeWords

open BlockFlow.Impl.Fair BlockFlow.Impl.Fair.PairWords

abbrev Selected := Counts.Output × Nat × Nat × Nat

def selected (z : Output) : Selected := (counts z,fairMass z,fairGuard z,hierarchy z)

private theorem selected_tuple (z : Base) (M W P E N H : Nat) :
    selected (z,M,W,P,E,N,H)=(z.1,M,P,H) := rfl

theorem selected_source (B r q : Nat) :
    selected (source B r q)=
      (Counts.encode (publicCounts B r),
        Trace.fairMassBits (fairInputBits B r q) (publicCounts B r),
        ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r),
        hierarchyWidthPolynomial B r q) := by
  unfold source
  apply selected_tuple

end BlockFlow.Impl.Level.EnvelopeWords
