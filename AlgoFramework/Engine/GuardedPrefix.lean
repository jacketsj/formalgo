import Engine.PrefixBoundary
import Engine.PrefixChain
import Engine.PrefixAccounting
import Engine.PrefixBalance

/-! Prefix edits governed by an element-level predicate. -/
namespace Engine

/-- Continue while the original element is active. Each continuing edit
changes the element independently of the accumulator, and collects from
the original element. -/
structure GuardedPrefix (A S : Type) where
  active : A → Prop
  test : DecidablePred active
  change : A → A
  collect : S → A → S

namespace GuardedPrefix

variable {A S : Type} (p : GuardedPrefix A S)

def visit (s : S) (a : A) : A × S × Bool :=
  @ite _ (p.active a) (p.test a) (p.change a, p.collect s a, true) (a, s, false)

def run (seed : S) (xs : List A) := editPrefix p.visit seed xs

theorem visit_active (s : S) {a : A} (h : p.active a) :
    p.visit s a = (p.change a, p.collect s a, true) := by
  simp [visit, h]

theorem visit_inactive (s : S) {a : A} (h : ¬ p.active a) :
    p.visit s a = (a, s, false) := by
  simp [visit, h]

/-- The active prefix is changed, followed by the untouched suffix. -/
theorem boundary (seed : S) (xs : List A) :
    ∃ front rest, xs = front ++ rest ∧ (∀ a ∈ front, p.active a) ∧
      (∀ a ∈ rest.head?, ¬ p.active a) ∧
      (p.run seed xs).value.1 = front.map p.change ++ rest ∧
      (p.run seed xs).cost = front.length + (if rest.isEmpty then 0 else 1) :=
  editPrefix.boundary p.visit p.active p.change
    (fun s a h => by simp [p.visit_active s h])
    (fun s a h => by simp [p.visit_inactive s h]) seed xs

theorem isChain {R : A → A → Prop}
    (both : ∀ a b, R a b → p.active a → p.active b → R (p.change a) (p.change b))
    (last : ∀ a b, R a b → p.active a → ¬ p.active b → R (p.change a) b)
    (seed : S) {xs : List A} (chain : xs.IsChain R) :
    (p.run seed xs).value.1.IsChain R := by
  apply editPrefix.isChain p.visit _ seed chain
  intro s a b hab
  by_cases ha : p.active a
  · rw [p.visit_active s ha]
    by_cases hb : p.active b
    · simpa [p.visit_active (p.collect s a) hb] using both a b hab ha hb
    · simpa [p.visit_inactive (p.collect s a) hb] using last a b hab ha hb
  · simpa [p.visit_inactive s ha] using hab

theorem atHead {P : A → Prop}
    (yes : ∀ a, p.active a → P (p.change a))
    (no : ∀ a, ¬ p.active a → P a) (seed : S) (xs : List A) :
    ∀ a ∈ (p.run seed xs).value.1.head?, P a := by
  rw [run, editPrefix.head]
  cases xs with
  | nil => simp
  | cons a xs =>
    by_cases h : p.active a
    · simpa [p.visit_active seed h] using yes a h
    · simpa [p.visit_inactive seed h] using no a h

theorem maintain (P : A → Prop) (keep : ∀ a, p.active a → P a → P (p.change a))
    (seed : S) {xs : List A} (before : ∀ a ∈ xs, P a) :
    ∀ a ∈ (p.run seed xs).value.1, P a := by
  apply editPrefix.maintain p.visit P _ seed before
  intro s a ha
  by_cases h : p.active a
  · simpa [p.visit_active s h] using keep a h ha
  · simpa [p.visit_inactive s h] using ha

theorem map_eq {B : Type*} (f : A → B) (keep : ∀ a, p.active a → f (p.change a) = f a)
    (seed : S) (xs : List A) :
    (p.run seed xs).value.1.map f = xs.map f := by
  apply editPrefix.map_eq p.visit f _ seed xs
  intro s a
  by_cases h : p.active a
  · simpa [p.visit_active s h] using keep a h
  · simp [p.visit_inactive s h]

theorem balance {R : Type*} [AddCommMonoid R] (weight : A → R) (meter : S → R)
    (pay : ∀ s a, p.active a → weight (p.change a) + meter s = weight a + meter (p.collect s a))
    (seed : S) (xs : List A) :
    ((p.run seed xs).value.1.map weight).sum + meter seed =
      (xs.map weight).sum + meter (p.run seed xs).value.2 := by
  apply editPrefix.balance p.visit weight meter _ seed xs
  intro s a
  by_cases h : p.active a
  · simpa [p.visit_active s h] using pay s a h
  · simp [p.visit_inactive s h]

theorem progress (mark : A → Nat) (gain : ∀ a, p.active a → mark a + 1 ≤ mark (p.change a))
    (seed : S) (xs : List A) :
    (xs.map mark).sum + (p.run seed xs).cost ≤ ((p.run seed xs).value.1.map mark).sum + 1 := by
  apply editPrefix.cost_le_progress p.visit mark _ seed xs
  intro s a
  by_cases h : p.active a
  · simpa [p.visit_active s h] using gain a h
  · simp [p.visit_inactive s h]

/-- Accumulate a contribution from each modified entry starting at zero. -/
abbrev sum {R : Type} [AddCommMonoid R] (active : A → Prop) [test : DecidablePred active]
    (change : A → A) (amount : A → R) : GuardedPrefix A R where
  active := active
  test := test
  change := change
  collect s a := s + amount a

/-- A balance stated as one additive difference per active entry. -/
theorem sum_change {R : Type} [AddCommMonoid R] {p : GuardedPrefix A R}
    (w : A → R) (pay : ∀ a, p.active a → ∀ s, w (p.change a) + s = w a + p.collect s a)
    (xs : List A) :
    ((p.run 0 xs).value.1.map w).sum =
      (xs.map w).sum + (p.run 0 xs).value.2 := by
  simpa using p.balance w id (fun s a ha => pay a ha s) 0 xs

/-- When a scan return is a sum, compare just the old and new item weights. -/
theorem sum_eq {R : Type} [AddCommMonoid R] (active : A → Prop) [DecidablePred active]
    (change : A → A) (amount w : A → R) (pay : ∀ a, active a → w (change a) = w a + amount a)
    (xs : List A) :
    (((sum active change amount).run 0 xs).value.1.map w).sum =
      (xs.map w).sum + ((sum active change amount).run 0 xs).value.2 := by
  apply sum_change
  intro a h s
  change w (change a) + s = w a + (s + amount a)
  rw [pay a h, add_assoc, add_comm (amount a) s]

end GuardedPrefix
end Engine

