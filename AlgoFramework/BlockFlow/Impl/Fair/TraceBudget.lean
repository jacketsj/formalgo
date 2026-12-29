import BlockFlow.Impl.Fair.TraceRoutes
import BlockFlow.Impl.Fair.GridWidth

/-!
# Uniform fair-call bit budgets

The logarithmic input envelope pays for the dimensions, both
directed counts and input coefficients. Each outer stage and
each correction level adds at most a linear number of bits in
this envelope. Row overlap affects only the internal query width.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

def fairMassBits (w : ℕ) (a : FairCounts) := 128 * (w+1)^2 * (a.outer+1)

def fairBits (w r : ℕ) (a : FairCounts) :=
  let B := fairMassBits w a
  4*B + 6 + routeBits B w B B r a.residual + routeBits B w B B r a.correction

end BlockFlow.Impl.Fair.Trace
