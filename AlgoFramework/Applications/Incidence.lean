import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! Sparse directed incidence with signed inflow minus outflow. -/
namespace Applications.Incidence

variable {V G : Type*} [DecidableEq V] [AddCommGroup G]

structure Arc (V : Type*) where
  tail : V
  head : V

abbrev Entry (V G : Type*) := Arc V × G

/-- Each occurrence contributes its flow at the head and its negation at the tail. -/
def contribution (arc : Arc V) (x : G) (v : V) : G :=
  (if v = arc.head then x else 0) - (if v = arc.tail then x else 0)

def product (entries : List (Entry V G)) (v : V) : G :=
  (entries.map fun (arc, x) => contribution arc x v).sum

/-- Read the tail cell, subtract there, then read and add at the head.
Reading the head after the first update makes self-loop contributions cancel. -/
def scatter (cache : V → G) (arc : Arc V) (x : G) : V → G :=
  let out := Function.update cache arc.tail (cache arc.tail - x)
  Function.update out arc.head (out arc.head + x)

theorem scatter_spec (cache : V → G) (arc : Arc V) (x : G) (v : V) :
    scatter cache arc x v = cache v + contribution arc x v := by
  by_cases hh : v = arc.head <;> by_cases ht : v = arc.tail
  · have eq : arc.head = arc.tail := hh.symm.trans ht
    simp [scatter, contribution, hh, eq]
  · subst v
    simp [scatter, contribution, ht]
  · have ne : arc.tail ≠ arc.head := fun e => hh (ht.trans e)
    simp [scatter, contribution, ht, ne, sub_eq_add_neg]
  · simp [scatter, contribution, hh, ht]

theorem scatter_other (cache : V → G) (arc : Arc V) (x : G) {v : V}
    (hh : v ≠ arc.head) (ht : v ≠ arc.tail) : scatter cache arc x v = cache v := by
  simp [scatter_spec, contribution, hh, ht]

theorem scatter_loop (cache : V → G) (arc : Arc V) (x : G)
    (loop : arc.head = arc.tail) : scatter cache arc x = cache := by
  funext v
  simp [scatter_spec, contribution, loop]

structure Run (V G : Type*) where
  cache : V → G
  reads : ℕ
  writes : ℕ

/-- This model counts logical vertex-cell reads and writes. Each scatter has
two of each, including when its endpoints coincide or its coefficient is zero. -/
def scatterRun (cache : V → G) (arc : Arc V) (x : G) : Run V G :=
  ⟨scatter cache arc x, 2, 2⟩

def accumulate (entries : List (Entry V G)) (cache : V → G) : Run V G :=
  match entries with
  | [] => ⟨cache, 0, 0⟩
  | (arc, x) :: entries =>
    let head := scatterRun cache arc x
    let rest := accumulate entries head.cache
    ⟨rest.cache, head.reads + rest.reads, head.writes + rest.writes⟩

theorem accumulate_spec (entries : List (Entry V G)) (cache : V → G) :
    (∀ v, (accumulate entries cache).cache v = cache v + product entries v) ∧
    (accumulate entries cache).reads = 2 * entries.length ∧
    (accumulate entries cache).writes = 2 * entries.length := by
  induction entries generalizing cache with
  | nil => simp [accumulate, product]
  | cons entry entries ih =>
    obtain ⟨arc, x⟩ := entry
    obtain ⟨hc, hr, hw⟩ := ih (scatter cache arc x)
    simp only [accumulate, scatterRun, hr, hw, List.length_cons]
    exact ⟨fun v => by
      rw [hc, scatter_spec]
      simp [product, add_assoc], by omega, by omega⟩

def run (entries : List (Entry V G)) : Run V G :=
  accumulate entries (fun _ => 0)

theorem run_spec (entries : List (Entry V G)) :
    (run entries).cache = product entries ∧
    (run entries).reads = 2 * entries.length ∧
    (run entries).writes = 2 * entries.length := by
  obtain ⟨hc, hr, hw⟩ := accumulate_spec entries (fun _ => 0)
  exact ⟨funext fun v => by simpa [run] using hc v, hr, hw⟩

private theorem contribution_change (arc : Arc V) (old new : G) (v : V) :
    contribution arc old v + contribution arc (new - old) v = contribution arc new v := by
  by_cases hh : v = arc.head <;> by_cases ht : v = arc.tail
  · simp only [contribution, if_pos hh, if_pos ht, sub_self, add_zero]
  · simp only [contribution, if_pos hh, if_neg ht, sub_zero]
    abel
  · simp only [contribution, if_neg hh, if_pos ht, zero_sub]
    abel
  · simp only [contribution, if_neg hh, if_neg ht, sub_self, add_zero]

/-- Replace the coefficient of one occurrence, identified by its position.
Parallel arcs keep their own coefficients. -/
def change (cache : V → G) (arc : Arc V) (old new : G) : Run V G :=
  scatterRun cache arc (new - old)

theorem change_spec (before after : List (Entry V G)) (arc : Arc V) (old new : G)
    {cache : V → G} (cached : cache = product (before ++ (arc, old) :: after)) :
    (change cache arc old new).cache = product (before ++ (arc, new) :: after) ∧
    (change cache arc old new).reads = 2 ∧ (change cache arc old new).writes = 2 := by
  refine ⟨funext fun v => ?_, rfl, rfl⟩
  change scatter cache arc (new - old) v = _
  rw [scatter_spec, cached]
  simp only [product, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have h := contribution_change arc old new v
  rw [← h]
  abel

theorem change_other (cache : V → G) (arc : Arc V) (old new : G) {v : V}
    (hh : v ≠ arc.head) (ht : v ≠ arc.tail) :
    (change cache arc old new).cache v = cache v :=
  scatter_other cache arc (new - old) hh ht

/-- Each edit certificate identifies one occurrence in the current list. -/
inductive Edits : List (Entry V G) → List (Arc V × G × G) → List (Entry V G) → Prop
  | done (entries) : Edits entries [] entries
  | step {before after arc old new edits final} :
      Edits (before ++ (arc, new) :: after) edits final →
      Edits (before ++ (arc, old) :: after) ((arc, old, new) :: edits) final

def applyEdits (edits : List (Arc V × G × G)) (cache : V → G) : Run V G :=
  match edits with
  | [] => ⟨cache, 0, 0⟩
  | (arc, old, new) :: rest =>
    let current := change cache arc old new
    let final := applyEdits rest current.cache
    ⟨final.cache, current.reads + final.reads, current.writes + final.writes⟩

theorem applyEdits_spec {entries edits final} (valid : Edits (V := V) (G := G) entries edits final)
    {cache : V → G} (cached : cache = product entries) :
    (applyEdits edits cache).cache = product final ∧
    (applyEdits edits cache).reads = 2 * edits.length ∧
    (applyEdits edits cache).writes = 2 * edits.length := by
  induction valid generalizing cache with
  | done entries => exact ⟨cached, rfl, rfl⟩
  | @step before after arc old new edits final _ ih =>
    obtain ⟨updated, reads, writes⟩ := change_spec before after arc old new cached
    obtain ⟨hc, hr, hw⟩ := ih updated
    simp only [applyEdits, hc, hr, hw, reads, writes, List.length_cons, true_and]
    omega

end Applications.Incidence
