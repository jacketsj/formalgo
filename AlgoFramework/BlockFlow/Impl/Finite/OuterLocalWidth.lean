import BlockFlow.Impl.Finite.OuterPriceBudget
import BlockFlow.Impl.Finite.OuterTrim
import BlockFlow.Impl.Finite.OuterInitial

/-! Intermediate integer width in the finite outer update. Each
product is bounded before division, and partial sparse sums fit
an explicit row-length envelope. The persistent primal words
also inherit a public bound from their decoded coordinate range. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket Engine.Library
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop

/-- For a primal quotient, all products and the two pre-normalized
factor parts fit the stated common width. -/
-- Sketch: The exact factor's nonnegative input terms fit twice
-- the input width; their sum needs one more bit. Multiplying
-- by the old primal numerator adds one further width.
theorem primalIndex_width {N x W : ℕ} {h : Fraction} {r : Parts}
    (hN : NatFits N W) (hx : NatFits x W) (hh : h.Fits W) (hr : NatFits (magnitude r) W) :
    NatFits (h.den*N) (3*W+1) ∧
    NatFits (magnitude (scale h.num r)) (3*W+1) ∧
    NatFits (h.den*N+magnitude (scale h.num r)) (3*W+1) ∧
    NatFits (magnitude (factorNum N h r)) (3*W+1) ∧
    NatFits (x*(factorNum N h r).1) (3*W+1) ∧
    NatFits (primalIndex N h x r) (3*W+1) := by
  have hd := hh.den.mul hN
  have hs : NatFits (magnitude (scale h.num r)) (2*W) := by
    rw [scale_magnitude]
    exact (hh.num.mul hr).mono (by omega)
  have ht := (hd.add hs).mono (show max (W+W) (2*W)+1 ≤ 2*W+1 by omega)
  have hf : NatFits (magnitude (factorNum N h r)) (2*W+1) := by
    unfold factorNum
    have he := add_magnitude (h.den*N,0) (scale h.num r)
    simp only [magnitude,Nat.add_zero] at he
    exact ht.of_le he
  have hp := (hx.mul (hf.of_le (part_le_magnitude _).1)).mono (show W+(2*W+1) ≤ 3*W+1 by omega)
  refine ⟨hd.mono (by omega),hs.mono (by omega),ht.mono (by omega),hf.mono (by omega),hp,?_⟩
  simp only [primalIndex]
  split
  · exact hp.of_le (Nat.div_le_self _ _)
  · exact hx.mono (by omega)

/-- The price quotient has a single width bound including both
numerator scalings, normalization and the full denominator. -/
-- Sketch: Bound all products before division and use that
-- normalization and truncation can only reduce total magnitude.
theorem priceIndex_width {S N w W : ℕ} {ah : Fraction} {v : Parts}
    (hS : NatFits S W) (hN : NatFits N W) (hw : NatFits w W)
    (ha : ah.Fits (2*W)) (hv : NatFits (magnitude v) W) :
    NatFits (ah.num*S) (5*W) ∧
    NatFits (magnitude (scale (ah.num*S) v)) (5*W) ∧
    NatFits (magnitude (scale S (FixedGrid.normalize (scale (ah.num*S) v)))) (5*W) ∧
    NatFits (ah.den*N*w) (5*W) ∧
    NatFits (magnitude (priceIndex S N ah v w)) (5*W) := by
  have hn := ha.num.mul hS
  have hs : NatFits (magnitude (scale (ah.num*S) v)) (4*W) := by
    rw [scale_magnitude]
    exact (hn.mul hv).mono (by omega)
  have he : NatFits (magnitude (scale S (FixedGrid.normalize (scale (ah.num*S) v)))) (5*W) := by
    rw [scale_magnitude]
    exact (hS.mul (hs.of_le (normalize_magnitude _))).mono (by omega)
  exact ⟨hn.mono (by omega),hs.mono (by omega),he,((ha.den.mul hN).mul hw).mono (by omega),
    he.of_le (trunc_magnitude ..)⟩

/-- Every partial signed sum, including its unnormalized next
addition, has magnitude bounded by the row length times the
largest summand magnitude. -/
-- Sketch: A partial sum is bounded by its actual suffix length,
-- and one additional summand accounts for the unnormalized addition.
theorem sumSignedPlan_next_width {A : Type} (q : A → Parts) (a : A) (xs : List A)
    {M W : ℕ} (hm : NatFits M W) (hl : NatFits (xs.length+1) W)
    (ha : magnitude (q a) ≤ M) (hxs : ∀ j ∈ xs, magnitude (q j) ≤ M) :
    NatFits (magnitude (q a)+magnitude (sumSignedPlan q xs).value) (2*W) := by
  have hs := sumSignedPlan_magnitude q xs M hxs
  have hsum : magnitude (q a)+magnitude (sumSignedPlan q xs).value  ≤  (xs.length+1)*M := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact ((hl.mul hm).mono (by omega)).of_le hsum

/-- The actual nonnegative boundary sum is bounded by its visited
length times the largest half-edge numerator. -/
-- Sketch: Induct over the actual sparse event list.
theorem boundarySumPlan_bound {n m J : ℕ} (p : PointData n m J) (es : List (Fin (m+m)))
    (M : ℕ) (hM : ∀ e ∈ es, p.splitNum e ≤ M) :
    (boundarySumPlan p es).value  ≤  es.length*M := by
  induction es with
  | nil => simp [boundarySumPlan,Charged.free]
  | cons e es ih =>
    simp only [boundarySumPlan,Charged.thenDo_value,Charged.pay_value,List.length_cons,Nat.succ_mul]
    have hh := hM e (by simp)
    have he := ih (fun e he => hM e (by simp [he]))
    omega

/-- Each actual cut boundary contains at most twice the original
edge count. Hence its integer boundary sum fits two widths
whenever that count and the primal numerators do. -/
-- Sketch: The ordered event scan is a filtered finite enumeration;
-- each event is read once and contributes a nonnegative numerator.
theorem boundariesPlan_width {V : Type} {n m J L K W : ℕ}
    (p : PointData n m J) (x : IpmIn V n m J L K)
    (hm : NatFits (m+m) W) (hM : ∀ e, NatFits (p.splitNum e) W) (k : Fin L) :
    NatFits (boundariesPlan x p).value[k.val] (2*W) := by
  simp only [boundariesPlan,Charged.thenDo_value,Point.eventsPlan_value,tabulatePlan_value,
    Vector.getElem_ofFn]
  have hl : (Buckets.row (Point.events x) k).length  ≤  m+m := by
    rw [Point.row_events,Point.reference]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  have he := boundarySumPlan_bound p (Buckets.row (Point.events x) k) (2^W) (fun e _ => hM e)
  exact (((hm.of_le hl).mul (show NatFits (2^W) W from le_rfl)).mono (by omega)).of_le he

/-- Natural stored primal words are bounded directly from the
decoded upper coordinate envelope and the common outer scale. -/
-- Sketch: Clear the positive grid denominator and cast the
-- resulting product bound back to natural integers.
theorem primalNum_width {I : BlockInstance} (p : PointData I.n I.m I.J) (S : ℕ) (hS : 0 < S)
    {W : ℕ} (hs : NatFits S W) (hX : ∀ i, p.primal S i ≤ (2:ℝ)^W) (i : I.Coord) :
    NatFits (p.primalNum i) (2*W) := by
  have hh := hX i
  change (p.primalNum i:ℝ)/S ≤ _ at hh
  have hS' : 0 < (S:ℝ) := by exact_mod_cast hS
  have hu := (div_le_iff₀ hS').mp hh
  have hcap : p.primalNum i ≤ 2^W*S := by exact_mod_cast hu
  exact (((show NatFits (2^W) W from le_rfl).mul hs).mono (by omega)).of_le hcap

/-- Valid trim loading retains the entire stored price bound. -/
-- Sketch: The checked result only replaces primal fields.
theorem loadTrim_priceBound {n m J Y : ℕ} (p : PointData n m J)
    (out : FixedGridTrim.LowerComplete.Output) (hp : p.PriceBound Y)
    (hf : out.2.1.length=m) (hs : out.2.2.1.length=m) (hz : out.2.2.2.length=J)
    {q : PointData n m J} (hq : (p.loadTrimPlan out).value=some q) : q.PriceBound Y := by
  rw [p.loadTrimPlan_value out hf hs hz] at hq
  rw [←Option.some.inj hq]
  intro i
  rcases i with u | (e | j)
  · exact hp (.inl u)
  · exact hp (.inr (.inl e))
  · exact hp (.inr (.inr j))

/-- The two allocated initial price arrays have zero numerator. -/
-- Sketch: Both arrays contain canonical zero parts.
theorem initialPlan_priceBound (n m H : ℕ) (f U : Vector ℤ m) :
    (initialPlan n m H f U).value.PriceBound 0 := by
  rw [initialPlan_value]
  intro i
  rcases i with u | (e | j) <;> simp [PointData.priceNum,magnitude]

end BlockFlow.Impl.Finite.Outer
