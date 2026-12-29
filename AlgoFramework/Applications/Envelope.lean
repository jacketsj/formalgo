import Engine.Estimates

/-! Analyze any process with a local progress inequality. The invariant can
include a feasibility certificate or a bound on the region where the
inequality holds. The numerical facts are independent of the output type. -/
namespace Envelope
open Engine
variable {R S O : Type*}
    {a : Dynamics S O} {valid : S → S → Prop} {q err slack : R}

/-- The algebraic part of an inexact iteration. -/
theorem progress [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (safe : a.Tracks id (fun i _ s => valid i s))
    (gap seed : S → R) (nonneg : 0 ≤ q) (margin : q * slack + err ≤ slack)
    (start : ∀ i, gap i ≤ seed i + slack)
    (improve : ∀ i s t, valid i s → a.step s t → gap t ≤ q * gap s + err) :
    a.Tracks id (fun i n s => gap s ≤ q ^ n * seed i + slack) :=
  safe.affine gap seed nonneg margin start (fun i _ => improve i)

/-- The stopping rule uses just the certified estimate, however obtained. -/
theorem duration [Mul R] [Pow R Nat] [Add R] [Preorder R]
    {gap seed : S → R} {cap : S → Nat}
    (safe : a.Tracks id (fun i _ s => valid i s))
    (bound : a.Tracks id (fun i n s => gap s ≤ q ^ n * seed i + slack))
    (tolerance : S → R) (enough : ∀ i, q ^ cap i * seed i + slack ≤ tolerance i)
    (active : ∀ i s t, valid i s → a.step s t → tolerance i < gap s) : a.Duration cap :=
  (safe.and bound).deadline fun i s t h move =>
    (not_lt_of_ge (h.2.trans (enough i))) (active i s t h.1 move)

/-- Independent bounds survive replacing any step by a more restricted one. -/
theorem result [LE R] {b : Dynamics S O} (sub : b.Refines a)
    (safe : a.Tracks id (fun i _ s => valid i s))
    {value : S → R} {cap : S → Nat → R}
    (range : b.Tracks id (fun i n s => value s ≤ cap i n))
    {goal : S → O → Prop}
    (finish : ∀ i n s o, valid i s → value s ≤ cap i n → b.returns s o → goal i o) :
    b.Correct goal :=
  ((safe.refine sub).and range).correct fun i n s o h => finish i n s o h.1 h.2

end Envelope
