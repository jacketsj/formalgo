import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation

/-! Finite terminating walks through a partial successor function. -/
namespace Engine

universe u

/-- The list of vertices visited from a start, including the vertex with no successor. -/
inductive Chain {α : Type u} (next : α → Option α) : α → List α → Prop
  | stop {x} : next x = none → Chain next x [x]
  | step {x y xs} : next x = some y → Chain next y xs → Chain next x (x :: xs)

namespace Chain

variable {α : Type u} {next other : α → Option α} {x y z : α} {xs ys : List α}

@[simp] theorem nil : ¬ Chain next x [] := by
  intro h
  cases h

theorem head_eq (h : Chain next x xs) : xs.head? = some x := by
  cases h <;> rfl

theorem mem_start (h : Chain next x xs) : x ∈ xs := by
  cases h <;> simp

@[simp] theorem singleton : Chain next x [y] ↔ x = y ∧ next x = none := by
  constructor
  · intro h
    cases h with
    | stop hx => exact ⟨rfl, hx⟩
    | step _ htail => exact (nil htail).elim
  · rintro ⟨rfl, hx⟩
    exact .stop hx

@[simp] theorem cons_cons :
    Chain next x (y :: z :: xs) ↔ x = y ∧ next x = some z ∧ Chain next z (z :: xs) := by
  constructor
  · intro h
    cases h with
    | step hnext htail =>
      have hz : _ = z := Option.some.inj (head_eq htail).symm
      subst z
      exact ⟨rfl, hnext, htail⟩
  · rintro ⟨rfl, hnext, htail⟩
    exact .step hnext htail

/-- Determinism of the successor function gives a unique terminating walk. -/
theorem unique (h : Chain next x xs) (h' : Chain next x ys) : xs = ys := by
  induction h generalizing ys with
  | stop hnext =>
    cases h' with
    | stop => rfl
    | step hnext' _ => simp [hnext] at hnext'
  | step hnext htail ih =>
    cases h' with
    | stop hnext' => simp [hnext] at hnext'
    | step hnext' htail' =>
      have he := Option.some.inj (hnext.symm.trans hnext')
      subst he
      rw [ih htail']

/-- Every visited vertex starts a terminating chain that is a suffix of the original. -/
theorem suffix_of_mem (h : Chain next x xs) (hy : y ∈ xs) :
    ∃ zs, zs <:+ xs ∧ Chain next y zs := by
  induction h with
  | stop hnext =>
    have he : y = _ := List.mem_singleton.mp hy
    subst y
    exact ⟨_, List.suffix_rfl, .stop hnext⟩
  | step hnext htail ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.suffix_rfl, .step hnext htail⟩
    · obtain ⟨zs, hs, hz⟩ := ih hy
      exact ⟨zs, hs.trans (List.suffix_cons _ _), hz⟩

/-- Termination of a deterministic walk rules out repeated vertices on that walk. -/
theorem nodup (h : Chain next x xs) : xs.Nodup := by
  induction h with
  | stop _ => simp
  | step hnext htail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hx
    obtain ⟨zs, hs, hc⟩ := htail.suffix_of_mem hx
    have he := hc.unique (.step hnext htail)
    have hl := hs.length_le
    rw [he, List.length_cons] at hl
    exact Nat.not_succ_le_self _ hl

/-- The chain depends only on successor values of its visited vertices. -/
theorem frame (h : Chain next x xs) (agree : ∀ z ∈ xs, other z = next z) :
    Chain other x xs := by
  induction h with
  | stop hnext => exact .stop ((agree _ (by simp)).trans hnext)
  | step hnext _ ih =>
    exact .step ((agree _ (by simp)).trans hnext)
      (ih (fun z hz => agree z (List.mem_cons_of_mem _ hz)))

/-- If each followed link respects a relation, every visited vertex is reachable
from the start along that relation. -/
theorem reachable (h : Chain next x xs) {r : α → α → Prop}
    (links : ∀ {a b}, a ∈ xs → next a = some b → r a b) (hy : y ∈ xs) :
    Relation.ReflTransGen r x y := by
  induction h with
  | stop _ =>
    have he := List.mem_singleton.mp hy
    subst y
    exact .refl
  | step hnext _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .refl
    · exact Relation.ReflTransGen.head (links (by simp) hnext)
        (ih (fun ha hab => links (List.mem_cons_of_mem _ ha) hab) hy)


/-- A chain terminating at a designated root, staying in a domain and following
a relation directed outward from the root (opposite to the successor function). -/
structure Rooted (next : α → Option α) (domain : α → Prop) (r : α → α → Prop)
    (root x : α) (xs : List α) : Prop where
  chain : Chain next x xs
  ends_at_root : xs.getLast? = some root
  mem_domain : ∀ a ∈ xs, domain a
  links : ∀ {a b}, a ∈ xs → next a = some b → r b a

namespace Rooted

variable {domain domain' : α → Prop} {r r' : α → α → Prop} {root : α}

theorem singleton (hd : domain root) (hn : next root = none) :
    Rooted next domain r root root [root] :=
  ⟨.stop hn, rfl, by simpa, by
    intro a b ha hnext
    rw [List.mem_singleton.mp ha, hn] at hnext
    contradiction⟩

theorem prepend (h : Rooted next domain r root y ys)
    (hd : domain x) (hn : next x = some y) (hr : r y x) :
    Rooted next domain r root x (x :: ys) := by
  refine ⟨.step hn h.chain, ?_, ?_, ?_⟩
  · rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem h.chain.mem_start), h.ends_at_root]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hd
    · exact h.mem_domain a ha
  · intro a b ha hab
    rcases List.mem_cons.mp ha with rfl | ha
    · have e := Option.some.inj (hn.symm.trans hab)
      rwa [← e]
    · exact h.links ha hab

theorem mem_start (h : Rooted next domain r root x xs) : domain x :=
  h.mem_domain x h.chain.mem_start

theorem reachable (h : Rooted next domain r root x xs) : Relation.ReflTransGen r root x :=
  (h.chain.reachable (r := Function.swap r) h.links (List.mem_of_getLast? h.ends_at_root)).swap

/-- Change the domain and successor function by checking only visited vertices. -/
theorem frame (h : Rooted next domain r root x xs)
    (valid : ∀ a ∈ xs, domain' a) (agree : ∀ a ∈ xs, other a = next a) :
    Rooted other domain' r root x xs :=
  ⟨h.chain.frame agree, h.ends_at_root, valid,
    fun ha hab => h.links ha ((agree _ ha).symm.trans hab)⟩

/-- Enlarging the domain and the edge relation preserves the contract. -/
theorem mono (h : Rooted next domain r root x xs)
    (hd : ∀ ⦃a⦄, domain a → domain' a) (hr : ∀ ⦃a b⦄, r a b → r' a b) :
    Rooted next domain' r' root x xs :=
  ⟨h.chain, h.ends_at_root, fun a ha => hd (h.mem_domain a ha),
    fun ha hab => hr (h.links ha hab)⟩

theorem suffix (h : Rooted next domain r root x xs)
    (hs : ys <:+ xs) (hc : Chain next y ys) : Rooted next domain r root y ys := by
  refine ⟨hc, ?_, fun a ha => h.mem_domain a (hs.subset ha),
    fun ha hab => h.links (hs.subset ha) hab⟩
  obtain ⟨front, hfront⟩ := hs
  rw [← List.getLast?_append_of_ne_nil front (List.ne_nil_of_mem hc.mem_start), hfront]
  exact h.ends_at_root

theorem suffix_of_mem (h : Rooted next domain r root x xs) (hy : y ∈ xs) :
    ∃ ys, ys <:+ xs ∧ Rooted next domain r root y ys := by
  obtain ⟨ys, hs, hc⟩ := h.chain.suffix_of_mem hy
  exact ⟨ys, hs, h.suffix hs hc⟩

theorem tail (h : Rooted next domain r root x (x :: y :: ys)) :
    Rooted next domain r root y (y :: ys) :=
  h.suffix (List.suffix_cons _ _) (Chain.cons_cons.mp h.chain).2.2

end Rooted

end Chain
end Engine
