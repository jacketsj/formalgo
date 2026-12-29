import BlockFlow.Impl.CMGGame.State
import BlockFlow.Spec.RationalData

/-!
# Rational interface of the fair provider

A fair response has identical materialized cut bits and pointwise
related signed edge flow. The capacity vector is related pointwise,
so an exact finite field implementation supplies the same graph
query as its real-valued counterpart.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec

variable {n m : ℕ}

/-- The actual fair reply's structural mask and represented flow. -/
structure FairData.RatRep (a : FairData ℚ n m) (b : FairData ℝ n m) : Prop where
  cut : a.cut = b.cut
  flow : VectorRep ScalarRep a.flow b.flow

-- Sketch: The clipped fair cut reads identical bit arrays.
theorem FairData.RatRep.blocked {a : FairData ℚ n m} {b : FairData ℝ n m} (h : FairData.RatRep a b)
    (parent : Fin n → Bool) : a.blocked parent = b.blocked parent := by
  funext v; simp [FairData.blocked, h.cut]

/-- Related fair methods on every pair of related capacity arrays. -/
def FairCall.RatRep (f : FairCall ℚ n m) (g : FairCall ℝ n m) : Prop :=
  ∀ a b, IndexedRep ScalarRep a b → RatLink (OptionRep FairData.RatRep) (f a) (g b)

end BlockFlow.Impl.CMGGame
