import Engine.Events
import Mathlib.Logic.Function.Basic

/-! Pure invariants for pending generated facts and their partial map. -/
namespace Engine.Events

variable {K A : Type} (p : Events K A)

/-- The map assigns generated facts to their slots. Pending facts are
generated, have rank at least that of every stored fact, and account for every
seed or consequence the map does not yet cover. -/
structure Pending (rank : A → Nat) (m : View K A) (q : List A) : Prop where
  sound : ∀ {k x}, m k = some x → p.slot x = k ∧ p.Generated x
  generated : ∀ {x}, x ∈ q → p.Generated x
  ranks : ∀ {k x y}, m k = some x → y ∈ q → rank x ≤ rank y
  start : ∀ {x}, x ∈ p.seeds → p.Covers rank m x ∨ x ∈ q
  step : ∀ {k x y}, m k = some x → y ∈ p.issue x → p.Covers rank m y ∨ y ∈ q

theorem Pending.memCongr {p : Events K A} {rank : A → Nat} {m : View K A}
    {xs ys : List A} (h : p.Pending rank m xs) (mem : ∀ y, y ∈ xs ↔ y ∈ ys) :
    p.Pending rank m ys where
  sound := h.sound
  generated := fun hy => h.generated ((mem _).mpr hy)
  ranks := fun hx hy => h.ranks hx ((mem _).mpr hy)
  start := fun hx => (h.start hx).imp_right (mem _).mp
  step := fun hx hy => (h.step hx hy).imp_right (mem _).mp

theorem pending_perm (rank : A → Nat) (m : View K A) {xs ys : List A}
    (perm : xs.Perm ys) (h : p.Pending rank m xs) : p.Pending rank m ys :=
  h.memCongr fun _ => perm.mem_iff

theorem pending_finish (rank : A → Nat) {m : View K A}
    (h : p.Pending rank m []) : p.Closed rank m where
  sound := h.sound
  start := fun hx => by simpa using h.start hx
  step := fun hx hy => by simpa using h.step hx hy

namespace Pending

/-- The seeds account for every obligation before any fact is admitted. -/
theorem empty (p : Events K A) (rank : A → Nat) :
    p.Pending rank (fun _ => none) p.seeds where
  sound := by simp
  generated := Generated.seed
  ranks := by simp
  start := Or.inr
  step := by simp

variable {p} {rank : A → Nat} {m : View K A} {x : A} {rest : List A}

/-- A pending fact whose slot is occupied is already covered at its rank. -/
theorem discard (h : p.Pending rank m (x :: rest)) (found : m (p.slot x) ≠ none) :
    p.Pending rank m rest := by
  have covered : p.Covers rank m x := by
    cases existing : m (p.slot x) with
    | none => exact (found existing).elim
    | some stored => exact ⟨stored, existing, h.ranks existing List.mem_cons_self⟩
  have removeHead {y : A} (hy : p.Covers rank m y ∨ y ∈ x :: rest) :
      p.Covers rank m y ∨ y ∈ rest := by
    rcases hy with hy | hy
    · exact Or.inl hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl covered
      · exact Or.inr hy
  exact ⟨h.sound, fun hy => h.generated (List.mem_cons_of_mem x hy),
    fun hy hz => h.ranks hy (List.mem_cons_of_mem x hz), fun hy => removeHead (h.start hy),
    fun hy hz => removeHead (h.step hy hz)⟩

/-- A least-ranked pending fact at an absent slot can be admitted and its
consequences added, provided those consequences have no smaller rank. -/
theorem admitFact [DecidableEq K] (h : p.Pending rank m (x :: rest))
    (absent : m (p.slot x) = none) (lowest : ∀ y ∈ rest, rank x ≤ rank y)
    (increase : ∀ y ∈ p.issue x, rank x ≤ rank y) :
    p.Pending rank (Function.update m (p.slot x) (some x)) (p.issue x ++ rest) := by
  let next := Function.update m (p.slot x) (some x)
  change p.Pending rank next (p.issue x ++ rest)
  have headMem : x ∈ x :: rest := List.mem_cons_self
  have tailMem {y : A} (hy : y ∈ rest) : y ∈ x :: rest := List.mem_cons_of_mem x hy
  have oldLookup {k : K} {y : A} (hy : m k = some y) : next k = some y := by
    have different : k ≠ p.slot x := by
      intro eq
      rw [eq, absent] at hy
      contradiction
    simpa only [next, Function.update_of_ne different] using hy
  have newLookup : next (p.slot x) = some x := Function.update_self _ _ _
  have splitLookup {k : K} {y : A} (hy : next k = some y) :
      (p.slot x = k ∧ x = y) ∨ m k = some y := by
    by_cases eq : k = p.slot x
    · subst k
      exact Or.inl ⟨rfl, Option.some.inj (newLookup.symm.trans hy)⟩
    · exact Or.inr (by simpa only [next, Function.update_of_ne eq] using hy)
  have removeHead {y : A} (hy : p.Covers rank m y ∨ y ∈ x :: rest) :
      p.Covers rank next y ∨ y ∈ p.issue x ++ rest := by
    rcases hy with ⟨stored, found, le⟩ | hy
    · exact Or.inl ⟨stored, oldLookup found, le⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl ⟨_, newLookup, Nat.le_refl _⟩
      · exact Or.inr (List.mem_append.mpr (Or.inr hy))
  refine ⟨?_, ?_, ?_, fun hy => removeHead (h.start hy), ?_⟩
  · intro k y hy
    rcases splitLookup hy with ⟨eq, rfl⟩ | hy
    · exact ⟨eq, h.generated headMem⟩
    · exact h.sound hy
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact .next (h.generated headMem) hy
    · exact h.generated (tailMem hy)
  · intro k y z hy hz
    rcases splitLookup hy with ⟨_, rfl⟩ | hy
    · exact (List.mem_append.mp hz).elim (increase z) (lowest z)
    · rcases List.mem_append.mp hz with hz | hz
      · exact Nat.le_trans (h.ranks hy headMem) (increase z hz)
      · exact h.ranks hy (tailMem hz)
  · intro k y z hy hz
    rcases splitLookup hy with ⟨_, rfl⟩ | hy
    · exact Or.inr (List.mem_append.mpr (Or.inl hz))
    · exact removeHead (h.step hy hz)

end Pending
end Engine.Events
