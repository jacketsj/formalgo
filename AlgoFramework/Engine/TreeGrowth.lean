import Engine.TreeCount
import Mathlib.Data.Finset.Card
import Engine.OperationLaw

/-! Bound the growth of separated trees using only changes in their
abstract sets. -/

namespace Engine.Tree

namespace Model

variable {α : Type*} {L R : α → α → Prop} {t : BinaryTree α} {S T : Set α}

/-- Pointwise membership equivalence suffices to change an abstract model. -/
theorem cast_mem (m : Model L R t S) (agree : ∀ x, x ∈ S ↔ x ∈ T) :
    Model L R t T :=
  m.cast (Set.ext agree)

/-- Equivalent predicates define the same selected abstract set. -/
theorem filter_congr {P Q : α → Prop} (m : Model L R t {x ∈ S | P x})
    (agree : ∀ x, P x ↔ Q x) :
    Model L R t {x ∈ S | Q x} :=
  m.cast_mem (fun x => and_congr_right (fun _ => agree x))

end Model

namespace Separated

variable {α I O : Type} {L R : α → α → Prop} {update : Set α × I → Set α × O} {k : Nat}

/-- If an abstract update introduces at most a bounded finite set of new
values, separated representations grow by at most that bound. -/
theorem growth (sep : Separated L R)
    (bound : ∀ i S, ∃ added : Finset α,
      added.card ≤ k ∧ (update (S, i)).1 ⊆ S ∪ ↑added) :
    Growth (Model L R) update BinaryTree.numNodes k := by
  intro i s S t hs ht
  obtain ⟨added, hcard, hsub⟩ := bound i S
  have sub : ∀ a ∈ (update (S,i)).1, a ∈ labels s ++ added.toList := by
    intro a ha
    apply List.mem_append.mpr
    rcases hsub ha with prev | extra
    · exact Or.inl (mem_labels.mpr (hs.mem.mpr prev))
    · exact Or.inr (Finset.mem_toList.mpr extra)
  have h := ht.nodes_le_list sep _ sub
  rw [List.length_append, labels_length, Finset.length_toList] at h
  exact h.trans (Nat.add_le_add_left hcard _)

/-- A single possible new value bounds the growth by one node. -/
theorem growth_one (sep : Separated L R)
    (bound : ∀ i S, ∃ x, (update (S, i)).1 ⊆ insert x S) :
    Growth (Model L R) update BinaryTree.numNodes 1 := by
  intro i s S t hs ht
  obtain ⟨x, hsub⟩ := bound i S
  exact ht.nodes_le_insert hs sep hsub

end Separated
end Engine.Tree

