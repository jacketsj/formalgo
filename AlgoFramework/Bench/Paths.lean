import Trials.Dijkstra

namespace Paths

open CompilerLab DijkstraTrial

variable {n : ℕ}

def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)

theorem pairs_length (n : ℕ) : (pairs n).length = n * n := by
  simp [pairs, List.length_flatMap]

def candidate (g : Graph n) (s : State n) (p : Fin n × Fin n) :
    Option (Fin n × ℕ) :=
  if p.1 ∈ s.unseen ∨ p.2 ∉ s.unseen then none
  else (g p.1 p.2).map fun w => (p.2, s.dist p.1 + w)

def candidates (g : Graph n) (s : State n) : List (Fin n × ℕ) :=
  (pairs n).filterMap (candidate g s)

theorem mem_candidates {g : Graph n} {s : State n} {v : Fin n} {d : ℕ} :
    (v, d) ∈ candidates g s ↔ Cross g s d v := by
  simp only [candidates, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, x⟩, _, h⟩
    by_cases hu : u ∈ s.unseen
    · simp [candidate, hu] at h
    by_cases hx : x ∈ s.unseen
    · cases he : g u x with
      | none => simp [candidate, hu, hx, he] at h
      | some w =>
        simp [candidate, hu, hx, he] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hx, u, w, hu, he, rfl⟩
    · simp [candidate, hu, hx] at h
  · rintro ⟨hv, u, w, hu, he, rfl⟩
    exact ⟨(u, v), by simp [pairs], by simp [candidate, hu, hv, he]⟩

def minimum : List (Fin n × ℕ) → Option (Fin n × ℕ)
  | [] => none
  | p :: rest =>
    match minimum rest with
    | none => some p
    | some q => some (if p.2 ≤ q.2 then p else q)

theorem minimum_spec (xs : List (Fin n × ℕ)) :
    match minimum xs with
    | none => xs = []
    | some p => p ∈ xs ∧ ∀ q ∈ xs, p.2 ≤ q.2 := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    cases h : minimum rest with
    | none =>
      simp only [h] at ih
      subst rest
      simp [minimum]
    | some q =>
      simp only [h] at ih
      simp only [minimum, h]
      split
      · rename_i hpq
        refine ⟨by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hpq.trans (ih.2 x hx)
      · rename_i hpq
        refine ⟨List.mem_cons_of_mem _ ih.1, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact ih.2 x hx

def select (g : Graph n) (s : State n) : Option (Fin n × ℕ) :=
  minimum (candidates g s)

theorem select_none {g : Graph n} {s : State n} (h : select g s = none) :
    ¬ ∃ d, Candidate g s d := by
  have hs := minimum_spec (candidates g s)
  change minimum (candidates g s) = none at h
  rw [h] at hs
  rintro ⟨d, v, cross⟩
  have hm := mem_candidates.mpr cross
  rw [hs] at hm
  exact List.not_mem_nil hm

theorem select_some {g : Graph n} {s : State n} {v : Fin n} {d : ℕ}
    (h : select g s = some (v, d)) :
    Cross g s d v ∧ ∀ k, Candidate g s k → d ≤ k := by
  have hs := minimum_spec (candidates g s)
  change minimum (candidates g s) = some (v, d) at h
  rw [h] at hs
  exact ⟨mem_candidates.mp hs.1, fun k ⟨u, hu⟩ => hs.2 (u, k) (mem_candidates.mpr hu)⟩

/-- Work charges one inspection for each ordered vertex pair in each frontier scan.
It excludes bookkeeping, enumeration, and the cost of natural-number arithmetic. -/
def search (g : Graph n) : ℕ → State n → Job (State n)
  | 0, s => ⟨s, 0⟩
  | fuel + 1, s =>
    match select g s with
    | none => ⟨s, (pairs n).length⟩
    | some (v, d) => (⟨settle s v d, (pairs n).length⟩ : Job (State n)).thenDo (search g fuel)

theorem search_spec (g : Graph n) (source : Fin n) (fuel : ℕ) (s : State n)
    (hv : Valid g source s) (hr : rank s ≤ fuel) :
    (search g fuel s).Meets (fun t => Valid g source t ∧ ¬ ∃ d, Candidate g t d)
      (fuel * (pairs n).length) := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨⟨hv, ?_⟩, by simp [search]⟩
    rintro ⟨d, v, cross⟩
    change Cross g s d v at cross
    have hp := Finset.card_pos.mpr ⟨v, cross.1⟩
    unfold rank at hr
    omega
  | succ fuel ih =>
    unfold search
    split
    · rename_i h
      exact ⟨⟨hv, select_none h⟩, by
        rw [Nat.succ_mul]
        exact Nat.le_add_left _ _⟩
    · rename_i v d h
      obtain ⟨cross, least⟩ := select_some h
      have decrease : rank (settle s v d) < rank s :=
        Finset.card_erase_lt_of_mem cross.1
      rw [Nat.succ_mul, Nat.add_comm (fuel * (pairs n).length)]
      exact Job.seq
        (P := fun t => Valid g source t ∧ rank t ≤ fuel)
        ⟨⟨settle_valid hv cross least, by
          change rank (settle s v d) ≤ fuel
          omega⟩, le_rfl⟩
        (fun t ht => ih t ht.1 ht.2)

def run (g : Graph n) (source : Fin n) : Job (Fin n → Option ℕ) :=
  (search g (rank (initial source)) (initial source)).thenDo fun s => ⟨answer s, 0⟩

theorem run_spec (g : Graph n) (source : Fin n) :
    (run g source).Meets (fun a => ∀ v, Distance g source v (a v))
      (rank (initial source) * (n * n)) := by
  obtain ⟨⟨valid, exhausted⟩, work⟩ :=
    search_spec g source _ _ (initial_valid g source) le_rfl
  refine ⟨?_, by simpa [run, Job.thenDo, pairs_length] using work⟩
  intro v
  let s := (search g (rank (initial source)) (initial source)).result
  change Distance g source v (answer s v)
  by_cases hv : v ∈ s.unseen
  · simp only [answer, if_pos hv, Distance]
    intro k walk
    obtain ⟨d, hd, _⟩ := cross_le valid walk hv
    exact exhausted ⟨d, hd⟩
  · simp only [answer, if_neg hv, Distance]
    exact valid.2 v hv

end Paths
