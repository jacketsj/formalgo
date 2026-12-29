import Engine.Library.FrontierPending
import Engine.Library.FrontierCost
import Engine.Library.ParentChain

/-! The bounded exploration builds a forest closed under every enabled edge
from a marked vertex. -/

namespace Engine.Library.Frontier

open PartialMap

variable {A : Type}

private structure TraversalInvariant (r : Rows A) (dest : A → Nat)
    (use : A → Bool) (s : Nat) (z : State A) : Prop where
  length_eq : z.1.length = r.length
  forest : Forest (edge r dest use) s z.1
  active : ∀ f ∈ z.2, marked z.1 f.1
  pending : Pending r dest use z.1 z.2

private theorem marked_lt {m : Table A} {v : Nat} (hv : marked m v) : v < m.length := by
  by_contra h
  exact hv (by simp [cells, List.getElem?_eq_none (Nat.le_of_not_gt h)])

variable [Inhabited A]

private theorem invariant_start (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (s : Nat) (hs : s < r.length) :
    TraversalInvariant r dest use s (start r s) := by
  have root : marked (start r s).1 s := by
    simp [start, marked, hs]
  refine ⟨by simp [start], ⟨root, ?_⟩, ?_, pending_start r dest use s hs⟩
  · intro v hv
    have eq : v = s := by
      by_contra hne
      apply hv
      simp [start, cells_set_ne _ _ (Ne.symm hne)]
    subst v
    exact ⟨[s], [], Chain.root root⟩
  · intro f hf
    have eq : f = (s, 0) := by simpa [start] using hf
    subst f
    exact root

private theorem invariant_step {r : Rows A} {dest : A → Nat} {use : A → Bool}
    {s : Nat} {z : State A} (hb : Bounded r dest)
    (h : TraversalInvariant r dest use s z) :
    TraversalInvariant r dest use s (advance r dest use z) := by
  have within : ∀ f ∈ z.2, f.1 < r.length := by
    intro f hf
    rw [← h.length_eq]
    exact marked_lt (h.active f hf)
  have pending := h.pending.advance_step hb h.length_eq within
  rcases z with ⟨m, q⟩
  cases q with
  | nil => simpa [advance] using h
  | cons top rest =>
    rcases top with ⟨u, j⟩
    change TraversalInvariant r dest use s (visit r dest use m u j rest)
    have old : marked m u := h.active (u, j) List.mem_cons_self
    have rest_marked : ∀ f ∈ rest, marked m f.1 :=
      fun f hf => h.active f (List.mem_cons_of_mem _ hf)
    by_cases hj : j < (row r u).length
    · simp only [visit, hj, ↓reduceIte, List.getElem?_eq_getElem hj, Option.getD_some]
      let a := (row r u)[j]
      let v := dest a
      change TraversalInvariant r dest use s
        (if use a && (cells m v).isNone then
          (m.set v (some (u, a)), (v, 0) :: (u, j + 1) :: rest)
         else (m, (u, j + 1) :: rest))
      have more_marked : ∀ f ∈ (u, j + 1) :: rest, marked m f.1 := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact old
        · exact rest_marked f hf
      by_cases hfresh : (use a && (cells m v).isNone) = true
      · simp only [hfresh, ↓reduceIte]
        have enabled := (Bool.and_eq_true _ _ |>.mp hfresh).1
        have absent := Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp hfresh).2
        have ha : a ∈ row r u := List.getElem_mem hj
        have hv : v < m.length := by
          rw [h.length_eq]
          exact hb u (within (u, j) List.mem_cons_self) a ha
        have put := cells_insert m v (u, a) hv absent
        have live : edge r dest use u a v := ⟨ha, enabled, rfl⟩
        refine ⟨by simpa using h.length_eq, h.forest.insert old live put, ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · simp [marked, put.after]
          · exact put.kept (more_marked f hf)
        · simpa [advance, visit, hj, List.getElem?_eq_getElem hj, a, v, hfresh] using pending
      · simp only [hfresh]
        refine ⟨h.length_eq, h.forest, more_marked, ?_⟩
        simpa [advance, visit, hj, List.getElem?_eq_getElem hj, a, v, hfresh] using pending
    · simp only [visit, hj, ↓reduceIte]
      refine ⟨h.length_eq, h.forest, rest_marked, ?_⟩
      simpa [advance, visit, hj] using pending

theorem explore_spec (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (s : Nat) (hs : s < r.length) (hb : Bounded r dest) :
    (explore r dest use s).length = r.length ∧
      Complete (edge r dest use) s (explore r dest use s) := by
  have invariant : ∀ n, TraversalInvariant r dest use s
      (History.atStep (advance r dest use) (start r s) n) := by
    intro n
    induction n with
    | zero => exact invariant_start r dest use s hs
    | succ n ih =>
      rw [History.atStep_succ]
      exact invariant_step hb ih
  have h := invariant (time r)
  have done := exhausted r dest use s hs hb
  refine ⟨h.length_eq, ⟨h.forest, ?_⟩⟩
  exact (done ▸ h.pending).closed

end Engine.Library.Frontier
