import Engine.OrderedBatch

/-! A sequence may maintain order under a relation that changes as the
sequence is processed. Equal-key batches are ordered under any relation
reflexive at their common key. -/
namespace Engine

universe u v w

/-- Pairwise order on the keys of sequence elements. -/
def OrderedBy {A : Type u} {K : Type v} (key : A → K) (R : K → K → Prop)
    (xs : List A) : Prop := xs.Pairwise (fun a b => R (key a) (key b))

namespace OrderedBy

variable {A : Type u} {K : Type v} {B : Type w} {key : A → K} {R T : K → K → Prop}
    {xs ys : List A} {a : A}

theorem empty (key : A → K) (R : K → K → Prop) : OrderedBy key R [] := .nil

theorem single (key : A → K) (R : K → K → Prop) (a : A) : OrderedBy key R [a] :=
  List.pairwise_singleton _ _

theorem tail (h : OrderedBy key R (a :: xs)) : OrderedBy key R xs :=
  (List.pairwise_cons.mp h).2

theorem first (h : OrderedBy key R (a :: xs)) (refl : ∀ k, R k k)
    {y : A} (hy : y ∈ a :: xs) : R (key a) (key y) := by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact refl _
  · exact (List.pairwise_cons.mp h).1 _ hy

theorem mono (h : OrderedBy key R xs) (imply : ∀ ⦃x y⦄, R x y → T x y) :
    OrderedBy key T xs := List.Pairwise.imp (fun hxy => imply hxy) h

/-- Two sequences ordered by the same relation can be concatenated using
just their cross-boundary comparisons. -/
theorem append (h : OrderedBy key R xs) (next : OrderedBy key R ys)
    (cross : ∀ a ∈ xs, ∀ b ∈ ys, R (key a) (key b)) : OrderedBy key R (xs ++ ys) :=
  List.pairwise_append.mpr ⟨h, next, cross⟩

/-- A sequence of equal keys satisfies any relation reflexive at that key. -/
theorem sameKey (key : A → K) (R : K → K → Prop) (xs : List A) (c : K)
    (same : ∀ a ∈ xs, key a = c) (refl : R c c) : OrderedBy key R xs := by
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  rw [same a ha, same b hb]
  exact refl

/-- Remove the first item and prepend a mapped batch, allowing the order
relation to change on the retained sequence and across the new boundary. -/
theorem prependMap (h : OrderedBy key R (a :: xs)) (items : List B) (f : B → A) (c : K)
    (same : ∀ i ∈ items, key (f i) = c) (refl : T c c)
    (old : ∀ ⦃x y⦄, R x y → T x y) (before : ∀ ⦃k⦄, R (key a) k → T c k) :
    OrderedBy key T (items.map f ++ xs) := by
  have hm : ∀ b ∈ items.map f, key b = c := List.forall_mem_map.mpr same
  refine append (sameKey key T _ c hm refl) (h.tail.mono old) ?_
  intro b hb y hy
  rw [hm b hb]
  exact before ((List.pairwise_cons.mp h).1 y hy)

theorem prependRev (h : OrderedBy key R (a :: xs)) (items : List B) (f : B → A) (c : K)
    (same : ∀ i ∈ items, key (f i) = c) (refl : T c c)
    (old : ∀ ⦃x y⦄, R x y → T x y) (before : ∀ ⦃k⦄, R (key a) k → T c k) :
    OrderedBy key T ((items.map f).reverse ++ xs) := by
  rw [← List.map_reverse]
  exact h.prependMap items.reverse f c (fun i hi => same i (List.mem_reverse.mp hi)) refl old before

/-- The dual rule appends the new equal-key batch after the retained suffix. -/
theorem appendMap (h : OrderedBy key R (a :: xs)) (items : List B) (f : B → A) (c : K)
    (same : ∀ i ∈ items, key (f i) = c) (refl : T c c)
    (old : ∀ ⦃x y⦄, R x y → T x y) (before : ∀ ⦃k⦄, R (key a) k → T k c) :
    OrderedBy key T (xs ++ items.map f) := by
  have hm : ∀ b ∈ items.map f, key b = c := List.forall_mem_map.mpr same
  refine append (h.tail.mono old) (sameKey key T _ c hm refl) ?_
  intro y hy b hb
  rw [hm b hb]
  exact before ((List.pairwise_cons.mp h).1 y hy)

theorem appendRev (h : OrderedBy key R (a :: xs)) (items : List B) (f : B → A) (c : K)
    (same : ∀ i ∈ items, key (f i) = c) (refl : T c c)
    (old : ∀ ⦃x y⦄, R x y → T x y) (before : ∀ ⦃k⦄, R (key a) k → T k c) :
    OrderedBy key T (xs ++ (items.map f).reverse) := by
  rw [← List.map_reverse]
  exact h.appendMap items.reverse f c (fun i hi => same i (List.mem_reverse.mp hi)) refl old before

end OrderedBy

/-- The head of a band is a lower bound for the keys of its remaining items. -/
theorem Band.first {A : Type u} {k : A → Nat} {width : Nat} {x : A} {xs : List A}
    (h : Band k width (x :: xs)) : ∀ y ∈ xs, k x ≤ k y :=
  fun _ hy => (Band.bounds h (List.mem_cons_of_mem x hy)).1

end Engine
