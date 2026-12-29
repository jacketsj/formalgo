import Engine.PartialMap
import Mathlib.Logic.Relation

/-! Inserting a fresh parent link preserves old ancestry paths.
A local comparison with the new node's parent suffices to extend a
comparability invariant to the new node. -/
namespace Engine.PartialMap

variable {K V : Type*}

structure Insert (m n : K → Option V) (k : K) (v : V) : Prop where
  before : m k = none
  after : n k = some v
  other : ∀ i, i ≠ k → n i = m i

namespace Insert

variable {m n : K → Option V} {k : K} {v : V}

theorem extendsMap (h : Insert m n k v) : Extends m n := by
  intro j w hw
  by_cases he : j = k
  · subst j
    rw [h.before] at hw
    cases hw
  · rwa [h.other j he]

theorem casesOf (h : Insert m n k v) {j : K} {w : V} (hw : n j = some w) :
    (j = k ∧ w = v) ∨ m j = some w := by
  by_cases he : j = k
  · subst j
    exact Or.inl ⟨rfl, Option.some.inj (hw.symm.trans h.after)⟩
  · exact Or.inr ((h.other j he).symm.trans hw)

theorem kept (h : Insert m n k v) {j : K} (old : m j ≠ none) : n j ≠ none :=
  h.extendsMap.retains old

end Insert

theorem cells_insert (xs : List (Option V)) (i : Nat) (v : V) (hi : i < xs.length)
    (fresh : cells xs i = none) : Insert (cells xs) (cells (xs.set i (some v))) i v :=
  ⟨fresh, cells_set_self xs _ hi, fun _ hj => cells_set_ne xs _ hj.symm⟩

/-- Follow parent links from an ancestor down to a descendant, allowing
zero links when they are the same node. -/
def Above (m : K → Option K) (a b : K) : Prop :=
  Relation.ReflTransGen (fun u v => m v = some u) a b

namespace Above

variable {m n : K → Option K} {a b c : K}

theorem refl (m : K → Option K) (a : K) : Above m a a :=
  Relation.ReflTransGen.refl

theorem trans (h : Above m a b) (next : Above m b c) : Above m a c :=
  Relation.ReflTransGen.trans h next

theorem mono (h : Above m a b) (ext : Extends m n) : Above n a b := by
  induction h with
  | refl => exact Above.refl n _
  | tail _ move ih => exact Relation.ReflTransGen.tail ih (ext move)

end Above

namespace Insert

variable {m n : K → Option K} {k v a : K}

/-- A newly inserted link gives one ancestry edge. -/
theorem above (h : Insert m n k v) : Above n v k :=
  Relation.ReflTransGen.single h.after

/-- Every old ancestor of the parent is also an ancestor of the new
node in the extended map. -/
theorem lift (h : Insert m n k v) (old : Above m a v) : Above n a k :=
  (old.mono h.extendsMap).trans h.above

end Insert

/-- Related present nodes are comparable by ancestry. -/
def ComparableOn (R : K → K → Prop) (m : K → Option K) : Prop :=
  ∀ a b, m a ≠ none → m b ≠ none → R a b → Above m a b ∨ Above m b a

namespace ComparableOn

variable {R : K → K → Prop} {m n : K → Option K} {k v : K}

theorem empty (R : K → K → Prop) : ComparableOn R (fun _ => none) :=
  fun _ _ ha _ _ => (ha rfl).elim

theorem blank (R : Nat → Nat → Prop) (n : Nat) :
    ComparableOn R (cells (List.replicate n (none : Option Nat))) := by
  intro a b ha _ _
  exact (ha (cells_replicate_none n a)).elim

/-- To attach one fresh node, every related old node must be an ancestor
of its parent. Symmetry lets the same local law account for both
directions of the relation. -/
theorem attach (h : ComparableOn R m) (sym : ∀ ⦃a b⦄, R a b → R b a)
    (ins : Insert m n k v)
    (neighbors : ∀ a, m a ≠ none → R a k → Above m a v) : ComparableOn R n := by
  intro a b ha hb hr
  by_cases hea : a = k
  · subst a
    by_cases heb : b = k
    · subst b
      exact Or.inl (Above.refl n k)
    · have hold : m b ≠ none := by rwa [ins.other b heb] at hb
      exact Or.inr (ins.lift (neighbors b hold (sym hr)))
  · have hleft : m a ≠ none := by rwa [ins.other a hea] at ha
    by_cases heb : b = k
    · subst b
      exact Or.inl (ins.lift (neighbors a hleft hr))
    · have hright : m b ≠ none := by rwa [ins.other b heb] at hb
      exact (h a b hleft hright hr).imp
        (fun path => path.mono ins.extendsMap) (fun path => path.mono ins.extendsMap)

/-- For symmetry given by a pointwise law, the two endpoint arguments
can be supplied directly by the relation's specification. -/
theorem insert (h : ComparableOn R m) (ins : Insert m n k v)
    (symmetric : ∀ a b, R a b → R b a)
    (prior : ∀ a, m a ≠ none → R a k → Above m a v) : ComparableOn R n :=
  h.attach (fun ⦃a b⦄ => symmetric a b) ins prior

end ComparableOn
end Engine.PartialMap
