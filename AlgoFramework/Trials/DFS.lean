import CompilerLab.Work
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

open CompilerLab

namespace DFSTrial

variable {V : Type} [DecidableEq V]

structure State (V : Type) where
  stack : List V
  unseen : Finset V
  path : V → List V

def push (s : State V) (v : V) : State V :=
  ⟨v :: s.stack, s.unseen.erase v, fun x => if x = v then v :: s.stack else s.path x⟩

def active (s : State V) : Bool := !s.stack.isEmpty

def step (adj : V → List V) (s : State V) : Job (State V) :=
  match s.stack with
  | [] => ⟨s, 0⟩
  | u :: tail =>
    match (adj u).find? (fun v => decide (v ∈ s.unseen)) with
    | none => ⟨{s with stack := tail}, 1⟩
    | some v => ⟨push s v, 1⟩

def rank (s : State V) : ℕ := 2 * s.unseen.card + s.stack.length

def Initial [Fintype V] (r : V) : State V :=
  ⟨[r], Finset.univ.erase r, fun _ => [r]⟩

def Invariant (adj : V → List V) (r : V) (s : State V) : Prop :=
  (∀ a x b, s.stack = a ++ x :: b → x ∉ s.unseen ∧ s.path x = x :: b) ∧
  (∀ x, x ∉ s.unseen → x ∉ s.stack → ∀ y ∈ adj x, y ∉ s.unseen) ∧
  (∀ x y, x ∉ s.unseen → y ∉ s.unseen → y ∈ adj x →
    s.path x <:+ s.path y ∨ s.path y <:+ s.path x) ∧
  (r ∉ s.unseen ∧ s.path r = [r]) ∧
  (∀ x, x ∉ s.unseen → x ≠ r →
    ∃ p, p ∉ s.unseen ∧ x ∈ adj p ∧ s.path x = x :: s.path p)

theorem initial_inv [Fintype V] (adj : V → List V) (r : V) :
    Invariant adj r (Initial r) := by
  unfold Invariant Initial
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro a x b h
    cases a with
    | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | cons z a => simp at h
  · intro x hx hs
    subst x
    simp at hs
  · intro x y hx hy _
    exact Or.inl (List.suffix_rfl)
  · intro x hx hn
    exact (hn hx).elim

theorem advance (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) (s : State V)
    (hs : Invariant adj r s) (ha : active s = true) :
    Invariant adj r (step adj s).result ∧ rank (step adj s).result < rank s ∧
    1 + (step adj s).work + 2 * rank (step adj s).result ≤ 2 * rank s := by
  obtain ⟨stack, unseen, path⟩ := s
  cases stack with
  | nil => simp [active] at ha
  | cons u tail =>
    obtain ⟨haPath, closed, comparable, ⟨rootSeen, rootPath⟩, parent⟩ := hs
    dsimp only at haPath closed comparable rootSeen rootPath parent
    have hu := haPath [] u tail rfl
    cases hf : (adj u).find? (fun v => decide (v ∈ unseen)) with
    | none =>
      simp only [step, hf]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro a x b h
        exact haPath (u :: a) x b (congrArg (List.cons u) h)
      · intro x hx htail y hy
        by_cases hxu : x = u
        · subst x
          simpa using List.find?_eq_none.mp hf y hy
        · exact closed x hx (by simpa [hxu] using htail) y hy
      · exact comparable
      · exact ⟨rootSeen, rootPath⟩
      · exact parent
      · simp [rank]; omega
    | some v =>
      have hv : v ∈ unseen := of_decide_eq_true (List.find?_some (p := fun v => decide (v ∈ unseen)) hf)
      have huv : v ∈ adj u := List.mem_of_find?_eq_some hf
      have old : ∀ x, x ∉ unseen → x ∉ unseen.erase v := by
        intro x hx h
        exact hx (Finset.mem_of_mem_erase h)
      have eq_or_old : ∀ x, x ∉ unseen.erase v → x = v ∨ x ∉ unseen := by
        intro x hx
        by_cases he : x = v
        · exact Or.inl he
        · exact Or.inr fun hm => hx (Finset.mem_erase.mpr ⟨he, hm⟩)
      have suffix : ∀ x, x ∉ unseen → x ∈ adj v → path x <:+ v :: u :: tail := by
        intro x hx he
        have hm : x ∈ u :: tail := by
          by_contra hn
          exact closed x hx hn v (symm v x he) hv
        obtain ⟨a, b, h⟩ := List.append_of_mem hm
        have hpath := (haPath a x b h).2
        exact ⟨v :: a, by simpa [hpath] using congrArg (List.cons v) h.symm⟩
      have card : (unseen.erase v).card < unseen.card := Finset.card_erase_lt_of_mem hv
      have hrv : r ≠ v := fun he => rootSeen (he.symm ▸ hv)
      have huv' : u ≠ v := fun he => hu.1 (he.symm ▸ hv)
      simp only [step, hf, push]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro a x b h
        cases a with
        | nil =>
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          simp
        | cons z a =>
          simp at h
          have hh := haPath a x b h.2
          have hne : x ≠ v := fun he => hh.1 (he.symm ▸ hv)
          simpa [hne] using And.intro (old x hh.1) hh.2
      · intro x hx hstack y hy
        have hn : x ≠ v ∧ x ∉ u :: tail := by simpa using hstack
        exact old y (closed x ((eq_or_old x hx).resolve_left hn.1) hn.2 y hy)
      · intro x y hx hy he
        rcases eq_or_old x hx with rfl | hx
        · rcases eq_or_old y hy with rfl | hy
          · exact Or.inl List.suffix_rfl
          · have hn : y ≠ x := fun h => hy (h.symm ▸ hv)
            exact Or.inr (by simpa [hn] using suffix y hy he)
        · have hnx : x ≠ v := fun h => hx (h.symm ▸ hv)
          have hseen : x ∉ unseen := hx
          rcases eq_or_old y hy with rfl | hy
          · exact Or.inl (by simpa [hnx] using suffix x hseen (symm x y he))
          · have hny : y ≠ v := fun h => hy (h.symm ▸ hv)
            simpa [hnx, hny] using comparable x y hx hy he
      · exact ⟨old r rootSeen, by simpa [hrv] using rootPath⟩
      · intro x hx hxr
        rcases eq_or_old x hx with rfl | hx
        · exact ⟨u, old u hu.1, huv, by simp [huv', hu.2]⟩
        · obtain ⟨p, hp, hedge, hpath⟩ := parent x hx hxr
          have hnx : x ≠ v := fun h => hx (h.symm ▸ hv)
          have hnp : p ≠ v := fun h => hp (h.symm ▸ hv)
          exact ⟨p, old p hp, hedge, by simpa [hnx, hnp] using hpath⟩
      · simp [rank]; omega

def run [Fintype V] (adj : V → List V) (r : V) : Job (State V) :=
  Job.loop active (step adj) (rank (Initial r)) (Initial r)

/-- A reached vertex other than the root has an adjacent parent whose path
is its own path with its first vertex removed. The paths of adjacent reached
vertices are comparable by suffix, i.e. by the ancestor relation.
Work counts loop tests and whole adjacency searches as abstract operations. -/
theorem tremaux [Fintype V] (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) :
    (run adj r).Meets (fun s =>
      (r ∉ s.unseen ∧ s.path r = [r]) ∧
      (∀ x, x ∉ s.unseen → ∀ y ∈ adj x, y ∉ s.unseen) ∧
      (∀ x y, x ∉ s.unseen → y ∉ s.unseen → y ∈ adj x →
        s.path x <:+ s.path y ∨ s.path y <:+ s.path x) ∧
      (∀ x, x ∉ s.unseen → x ≠ r →
        ∃ p, p ∉ s.unseen ∧ x ∈ adj p ∧ s.path x = x :: s.path p))
      (2 * rank (Initial r) + 1) := by
  have h := Job.loop_spec active (step adj) (Invariant adj r) rank
    (fun s => 2 * rank s) (advance adj r symm) _ _ (initial_inv adj r) (Nat.le_refl _)
  obtain ⟨⟨⟨_, closed, comparable, root, parent⟩, inactive⟩, work⟩ := h
  change active (run adj r).result = false at inactive
  have empty : (run adj r).result.stack = [] := by
    cases hs : (run adj r).result.stack with
    | nil => rfl
    | cons x xs => simp [active, hs] at inactive
  have noStack : ∀ x, x ∉ (run adj r).result.stack := by simp [empty]
  exact ⟨⟨root, fun x hx => closed x hx (noStack x), comparable, parent⟩, work⟩

end DFSTrial
