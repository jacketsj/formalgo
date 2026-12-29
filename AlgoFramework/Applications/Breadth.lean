import Bench.Breadth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BreadthApplication

open BFSTrial CompilerLab
open scoped BigOperators

variable {n : ℕ}

def graph (adj : Fin n → List (Fin n)) (u v : Fin n) : Bool :=
  decide (v ∈ adj u)

/-- Keep only the first occurrence of each new vertex, in scan order. -/
def discover (seen : Finset (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: vs =>
    if v ∈ seen then discover seen vs
    else v :: discover (insert v seen) vs

theorem discover_mem (seen : Finset (Fin n)) (vs : List (Fin n)) (x : Fin n) :
    x ∈ discover seen vs ↔ x ∈ vs ∧ x ∉ seen := by
  induction vs generalizing seen with
  | nil => simp [discover]
  | cons v vs ih =>
    by_cases h : v ∈ seen
    · simp only [discover, if_pos h, ih, List.mem_cons]
      constructor
      · exact fun ⟨hm, hn⟩ => ⟨Or.inr hm, hn⟩
      · rintro ⟨rfl | hm, hn⟩
        · exact (hn h).elim
        · exact ⟨hm, hn⟩
    · by_cases he : x = v
      · subst x
        simp [discover, h]
      · simp [discover, h, he, ih]

theorem discover_nodup (seen : Finset (Fin n)) (vs : List (Fin n)) :
    (discover seen vs).Nodup := by
  induction vs generalizing seen with
  | nil => simp [discover]
  | cons v vs ih =>
    by_cases h : v ∈ seen
    · simpa [discover, h] using ih seen
    · simp [discover, h, discover_mem, ih]

structure Layer (n : ℕ) where
  frontier : List (Fin n)
  seen : Finset (Fin n)
  distance : Fin n → Option ℕ
  scanned : List (Fin n)

def start (root : Fin n) : Layer n :=
  ⟨[root], {root}, fun v => if v = root then some 0 else none, []⟩

def step (adj : Fin n → List (Fin n)) (depth : ℕ) (s : Layer n) : Job (Layer n) :=
  let candidates := s.frontier.flatMap adj
  let next := discover s.seen candidates
  ⟨⟨next, next.toFinset ∪ s.seen,
      fun v => if v ∈ next.toFinset then some (depth+1) else s.distance v,
      s.frontier ++ s.scanned⟩, s.frontier.length + candidates.length⟩

def run (adj : Fin n → List (Fin n)) (root : Fin n) : ℕ → Job (Layer n)
  | 0 => ⟨start root, 0⟩
  | d + 1 => (run adj root d).thenDo (step adj d)

def Valid (adj : Fin n → List (Fin n)) (root : Fin n) (d : ℕ) (s : Layer n) : Prop :=
  (∀ v, DistanceSpec (graph adj) root d v (s.distance v)) ∧
  (∀ v, v ∈ s.seen ↔ (s.distance v).isSome = true) ∧
  (∀ v, v ∈ s.frontier ↔ s.distance v = some d) ∧
  (s.frontier ++ s.scanned).Nodup ∧
  (∀ v, v ∈ s.frontier ++ s.scanned ↔ v ∈ s.seen)

private theorem valid_start (adj : Fin n → List (Fin n)) (root : Fin n) :
    Valid adj root 0 (start root) := by
  refine ⟨?_, ?_, ?_, by simp [start], by simp [start]⟩
  · intro v
    by_cases h : v = root
    · subst v
      simp only [start, if_true]
      exact ⟨le_rfl, .zero, fun _ _ => Nat.zero_le _⟩
    · simp only [start, if_neg h]
      intro k hk hw
      have : k = 0 := by omega
      subst k
      cases hw
      exact h rfl
  · intro v
    by_cases h : v = root <;> simp [start, h]
  · intro v
    by_cases h : v = root <;> simp [start, h]

private theorem valid_step (adj : Fin n → List (Fin n)) (root : Fin n) (d : ℕ)
    (s : Layer n) (h : Valid adj root d s) : Valid adj root (d+1) (step adj d s).result := by
  obtain ⟨hspec, hseen, hfront, hnd, hhist⟩ := h
  let next := discover s.seen (s.frontier.flatMap adj)
  have hnext (v : Fin n) :
      v ∈ next ↔ (∃ u ∈ s.frontier, v ∈ adj u) ∧ v ∉ s.seen := by
    simp [next, discover_mem, List.mem_flatMap]
  have hfresh (v : Fin n) (hv : v ∈ next) : s.distance v = none := by
    have hn := (hnext v).1 hv |>.2
    cases he : s.distance v with
    | none => rfl
    | some k => exact (hn ((hseen v).2 (by simp [he]))).elim
  change Valid adj root (d+1)
    ⟨next, next.toFinset ∪ s.seen,
     fun v => if v ∈ next.toFinset then some (d+1) else s.distance v,
     s.frontier ++ s.scanned⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have old := hspec v
    simp only [List.mem_toFinset]
    by_cases hv : v ∈ next
    · rw [if_pos hv]
      obtain ⟨⟨u, hu, he⟩, _⟩ := (hnext v).1 hv
      have hdu := hspec u
      rw [(hfront u).1 hu] at hdu
      rw [hfresh v hv] at old
      exact ⟨le_rfl, .hop hdu.2.1 (by simpa [graph] using he), fun k hk => by
        by_contra hn
        exact old k (by omega) hk⟩
    · rw [if_neg hv]
      cases hd : s.distance v with
      | some k =>
        rw [hd] at old
        exact ⟨Nat.le.step old.1, old.2⟩
      | none =>
        rw [hd] at old
        intro k hk hw
        by_cases hkd : k ≤ d
        · exact old k hkd hw
        · cases hw with
          | zero => omega
          | @hop j u v hw he =>
            have hj : j = d := by omega
            subst j
            have hdu := hspec u
            cases hs : s.distance u with
            | none =>
              rw [hs] at hdu
              exact hdu d le_rfl hw
            | some a =>
              rw [hs] at hdu
              have had : a = d := by
                by_contra hh
                exact old (a+1) (by have := hdu.1; omega) (.hop hdu.2.1 he)
              apply hv
              exact (hnext v).2 ⟨⟨u, (hfront u).2 (had ▸ hs), by simpa [graph] using he⟩,
                fun hm => by simpa [hd] using (hseen v).1 hm⟩
  · intro v
    by_cases hv : v ∈ next <;> simp [hv, hseen]
  · intro v
    by_cases hv : v ∈ next
    · simp [hv]
    · simp only [List.mem_toFinset, hv, if_false, false_iff]
      intro he
      have hh := hspec v
      rw [he] at hh
      have := hh.1
      omega
  · apply List.nodup_append.mpr
    exact ⟨discover_nodup _ _, hnd, fun x hx y hy he =>
      ((hnext x).1 hx).2 ((hhist x).1 (he.symm ▸ hy))⟩
  · intro v
    simp only [List.mem_append, Finset.mem_union, List.mem_toFinset]
    rw [← hhist v]
    simp only [List.mem_append]

theorem run_valid (adj : Fin n → List (Fin n)) (root : Fin n) (d : ℕ) :
    Valid adj root d (run adj root d).result := by
  induction d with
  | zero => exact valid_start adj root
  | succ d ih => exact valid_step adj root d _ ih

def weight (adj : Fin n → List (Fin n)) (v : Fin n) : ℕ := 1 + (adj v).length

private theorem weight_sum (adj : Fin n → List (Fin n)) (vs : List (Fin n)) :
    (vs.map (weight adj)).sum = vs.length + (vs.flatMap adj).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons,
      List.flatMap_cons, List.length_append, weight]
    omega

/-- The charged work is exactly one visit per scanned vertex and one
inspection per outgoing list entry, counting parallel entries separately. -/
theorem work_eq (adj : Fin n → List (Fin n)) (root : Fin n) (d : ℕ) :
    (run adj root d).work = ((run adj root d).result.scanned.map (weight adj)).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [run, Job.thenDo, step, List.map_append, List.sum_append, weight_sum]
    rw [ih, weight_sum]
    omega

private theorem sum_toFinset (w : Fin n → ℕ) (vs : List (Fin n)) (h : vs.Nodup) :
    (vs.map w).sum = ∑ v ∈ vs.toFinset, w v := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp h
    simp [ih hvs, Finset.sum_insert, hv]

/-- Edge inspections and vertex visits are linear in the supplied graph.
The accounting treats access to the vertex table and seen set as abstract. -/
theorem work_le (adj : Fin n → List (Fin n)) (root : Fin n) (d : ℕ) :
    (run adj root d).work ≤ n + ∑ v, (adj v).length := by
  have hnd := (run_valid adj root d).2.2.2.1
  have hsc := (List.nodup_append.mp hnd).2.1
  rw [work_eq, sum_toFinset _ _ hsc]
  calc
    _ ≤ ∑ v : Fin n, weight adj v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by simp [weight, Finset.sum_add_distrib]

/-- The two-frontier traversal agrees entrywise with the synchronous
reference traversal, including at depths smaller than the graph size. -/
theorem agrees (adj : Fin n → List (Fin n)) (root : Fin n) (d : ℕ) (v : Fin n) :
    (run adj root d).result.distance v = (bfs (graph adj) root d).result.2[v.val] := by
  have a := (run_valid adj root d).1 v
  have b := (bfs_spec (graph adj) root d).1.2 v
  cases ha : (run adj root d).result.distance v <;>
    cases hb : (bfs (graph adj) root d).result.2[v.val]
  · rfl
  · rw [ha] at a
    rw [hb] at b
    exact (a _ b.1 b.2.1).elim
  · rw [ha] at a
    rw [hb] at b
    exact (b _ a.1 a.2.1).elim
  · rw [ha] at a
    rw [hb] at b
    congr 1
    exact Nat.le_antisymm (a.2.2 _ b.2.1) (b.2.2 _ a.2.1)

/-- Run enough layers to exhaust every reachable vertex in the directed graph. -/
def bfsLists (adj : Fin n → List (Fin n)) (root : Fin n) : Job (Layer n) :=
  run adj root n

theorem complete (adj : Fin n → List (Fin n)) (root v : Fin n) :
    match (bfsLists adj root).result.distance v with
    | none => ∀ k, ¬ Walk (graph adj) root k v
    | some d => Walk (graph adj) root d v ∧ ∀ k, Walk (graph adj) root k v → d ≤ k := by
  change match (run adj root n).result.distance v with
    | none => _
    | some d => _
  rw [agrees]
  exact bfs_complete (graph adj) root v

theorem exhausted (adj : Fin n → List (Fin n)) (root : Fin n) :
    (bfsLists adj root).result.frontier = [] := by
  have h := run_valid adj root n
  change (run adj root n).result.frontier = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  have hd := (h.2.2.1 v).1 hv
  have hs := h.1 v
  rw [hd] at hs
  exact (Nat.lt_irrefl n) (shortest_lt_card hs.2.1 hs.2.2)

/-- The scan history consists of exactly the reachable vertices. It is
duplicate-free by `run_valid`, so each reachable outgoing list is read once. -/
theorem scanned_iff (adj : Fin n → List (Fin n)) (root v : Fin n) :
    v ∈ (bfsLists adj root).result.scanned ↔ ∃ k, Walk (graph adj) root k v := by
  let s := (bfsLists adj root).result
  have h : Valid adj root n s := run_valid adj root n
  have hc := complete adj root v
  have hfront : s.frontier = [] := exhausted adj root
  change v ∈ s.scanned ↔ _
  have hhist := h.2.2.2.2 v
  rw [hfront, List.nil_append, h.2.1 v] at hhist
  rw [hhist]
  change (match s.distance v with
    | none => ∀ k, ¬ Walk (graph adj) root k v
    | some d => Walk (graph adj) root d v ∧ ∀ k, Walk (graph adj) root k v → d ≤ k) at hc
  cases hd : s.distance v with
  | none =>
    rw [hd] at hc
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨k, hk⟩
    exact hc k hk
  | some d =>
    rw [hd] at hc
    simp only [Option.isSome_some, true_iff]
    exact ⟨d, hc.1⟩

end BreadthApplication
