import CompilerLab.Work
import Init.Data.List.FinRange
import Init.Data.Vector.OfFn

namespace BFSTrial

open CompilerLab

variable {n : ℕ}

/-- Walks are indexed by hop count. Allowing repeated vertices does not change
the minimum number of hops needed to reach a vertex. -/
inductive Walk (edge : Fin n → Fin n → Bool) (root : Fin n) : ℕ → Fin n → Prop
  | zero : Walk edge root 0 root
  | hop {k u v} : Walk edge root k u → edge u v = true → Walk edge root (k+1) v

def DistanceSpec (edge : Fin n → Fin n → Bool) (root : Fin n)
    (depth : ℕ) (v : Fin n) (answer : Option ℕ) : Prop :=
  match answer with
  | none => ∀ k ≤ depth, ¬ Walk edge root k v
  | some d => d ≤ depth ∧ Walk edge root d v ∧ ∀ k, Walk edge root k v → d ≤ k

abbrev State (n : ℕ) := ℕ × Vector (Option ℕ) n

def Invariant (edge : Fin n → Fin n → Bool) (root : Fin n)
    (depth : ℕ) (s : State n) : Prop :=
  s.1 = depth ∧ ∀ v : Fin n, DistanceSpec edge root depth v s.2[v.val]

private theorem seen_iff {edge : Fin n → Fin n → Bool} {root v : Fin n}
    {depth : ℕ} {answer : Option ℕ}
    (h : DistanceSpec edge root depth v answer) :
    answer.isSome = true ↔ ∃ k ≤ depth, Walk edge root k v := by
  cases answer with
  | none =>
    constructor
    · simp
    · rintro ⟨k, hk, hw⟩
      exact (h k hk hw).elim
  | some d =>
    exact ⟨fun _ => ⟨d, h.1, h.2.1⟩, fun _ => rfl⟩

def hasPredecessor (edge : Fin n → Fin n → Bool)
    (candidates : List (Fin n)) (table : Vector (Option ℕ) n) (v : Fin n) : Bool :=
  candidates.any fun u => table[u.val].isSome && edge u v

private theorem predecessor_iff {edge : Fin n → Fin n → Bool} {root : Fin n}
    {depth : ℕ} {s : State n} (h : Invariant edge root depth s) (v : Fin n) :
    hasPredecessor edge (List.finRange n) s.2 v = true ↔
      ∃ u : Fin n, (∃ k ≤ depth, Walk edge root k u) ∧ edge u v = true := by
  have seen (u : Fin n) := seen_iff (h.2 u)
  simp only [hasPredecessor, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true_iff, seen]

def initial (root : Fin n) : Job (State n) :=
  ⟨(0, Vector.ofFn fun v => if v = root then some 0 else none), 1 + n⟩

def layerCost (n : ℕ) : ℕ := 1 + n + n + n*n

/-- One synchronous layer preserves old distances and discovers vertices
with an incoming edge from the previous table. The abstract charge counts
one layer-counter update, up to n enumeration cells, n table-cell updates,
and at most n² predecessor probes. A probe includes the old-table lookup
and Boolean adjacency test. Initialization counts one counter write and n
table cells. -/
def step (edge : Fin n → Fin n → Bool) (s : State n) : Job (State n) :=
  let candidates := List.finRange n
  ⟨(s.1+1, Vector.ofFn fun v =>
    match s.2[v.val] with
    | some d => some d
    | none => if hasPredecessor edge candidates s.2 v then some (s.1+1) else none),
    layerCost n⟩

private theorem initial_spec (edge : Fin n → Fin n → Bool) (root : Fin n) :
    (initial root).Meets (Invariant edge root 0) (1+n) := by
  refine ⟨⟨rfl, ?_⟩, (Nat.le_refl _)⟩
  intro v
  simp only [initial, Vector.getElem_ofFn]
  by_cases h : v = root
  · subst v
    simp only [Fin.eta, if_true]
    exact ⟨(Nat.le_refl _), Walk.zero, fun _ _ => Nat.zero_le _⟩
  · simp only [if_neg h]
    intro k hk hw
    have hz : k = 0 := by omega
    subst k
    cases hw
    exact h rfl

private theorem step_spec (edge : Fin n → Fin n → Bool) (root : Fin n)
    (i : ℕ) (s : State n) (h : Invariant edge root i s) :
    (step edge s).Meets (Invariant edge root (i+1)) (layerCost n) := by
  refine ⟨⟨?_, ?_⟩, (Nat.le_refl _)⟩
  · exact congrArg (· + 1) h.1
  · intro v
    have old := h.2 v
    simp only [step, Vector.getElem_ofFn, h.1]
    cases hold : s.2[v.val] with
    | some d =>
      simp only [hold] at old
      exact ⟨Nat.le_trans old.1 (Nat.le_succ i), old.2.1, old.2.2⟩
    | none =>
      simp only [hold] at old
      change ∀ k ≤ i, ¬ Walk edge root k v at old
      by_cases hp : hasPredecessor edge (List.finRange n) s.2 v = true
      · rw [if_pos hp]
        obtain ⟨u, ⟨k, hk, hw⟩, he⟩ := (predecessor_iff h v).1 hp
        have heq : k+1 = i+1 := by
          by_contra hn
          exact old (k+1) (by omega) (.hop hw he)
        refine ⟨(Nat.le_refl _), heq ▸ Walk.hop hw he, ?_⟩
        intro j hj
        by_contra hn
        exact old j (by omega) hj
      · rw [if_neg hp]
        intro k hk hw
        cases hw with
        | zero => exact old 0 (Nat.zero_le _) Walk.zero
        | hop hw he =>
          exact hp ((predecessor_iff h v).2 ⟨_, ⟨_, by omega, hw⟩, he⟩)

def bfs (edge : Fin n → Fin n → Bool) (root : Fin n) (depth : ℕ) : Job (State n) :=
  (initial root).thenDo (Job.iterate (step edge) depth)

/-- At the requested depth, every discovered vertex has its globally shortest
hop count. An empty entry has no walk of at most that many hops. -/
theorem bfs_spec (edge : Fin n → Fin n → Bool) (root : Fin n) (depth : ℕ) :
    (bfs edge root depth).Meets (Invariant edge root depth) (1+n + depth * layerCost n) := by
  apply Job.seq (initial_spec edge root)
  intro s hs
  exact Job.iterate_spec (step edge) (Invariant edge root) (layerCost n) depth
    (fun i _ t ht => step_spec edge root i t ht) s hs

end BFSTrial
