import BlockFlow.Gen.Piecewise.Gradient
import BlockFlow.Gen.Piecewise.Sum
import BlockFlow.Gen.Piecewise.Equivalence

/-! # Piecewise C² curvature calculus

Equation (2) on the smooth pieces, together with C¹ regularity
on the positive load orthant, gives the two derivative estimates
of Lemma 3.2 and the short-line cost estimate. The contract is
closed under finite sums. The original globally C² curvature
theory embeds without any change to its declarations.
-/
