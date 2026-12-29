import Trials.Dijkstra
import Engine.Priority
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Applications.Lazy

open DijkstraTrial Engine.Priority
open scoped BigOperators

variable {n : ℕ}

abbrev Arc (n : ℕ) := Fin n × ℕ
abbrev Adj (n : ℕ) := Fin n → List (Arc n)

/-- The adjacency list may repeat any arc and does not impose an order. -/
def Represents (adj : Adj n) (g : Graph n) : Prop :=
  ∀ u v w, (v, w) ∈ adj u ↔ g u v = some w

def outgoing (adj : Adj n) (v : Fin n) (d : ℕ) : List (Arc n) :=
  (adj v).map fun (u, w) => (u, d + w)

def remaining (adj : Adj n) (s : State n) : ℕ :=
  ∑ u ∈ s.unseen, (adj u).length

def Frontier (g : Graph n) (s : State n) (q : List (Arc n)) : Prop :=
  ∀ v d, v ∈ s.unseen → ((v, d) ∈ q ↔ Cross g s d v)

private theorem initial_frontier {adj : Adj n} {g : Graph n} (rep : Represents adj g)
    (source : Fin n) : Frontier g (initial source) (outgoing adj source 0) := by
  intro v d hv
  simp only [outgoing, Nat.zero_add, Prod.mk.eta, List.map_id']
  constructor
  · intro hm
    exact ⟨hv, source, d, (initial_valid g source).1, (rep _ _ _).mp hm, by simp [initial]⟩
  · rintro ⟨_, u, w, hu, edge, rfl⟩
    have e : u = source := by
      by_contra hn
      exact hu (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩)
    subst u
    simpa [initial] using (rep _ _ _).mpr edge

private theorem pop_mem {q rest : List (Arc n)} {p x : Arc n}
    (perm : q.Perm (p :: rest)) (ne : x ≠ p) : x ∈ rest ↔ x ∈ q := by
  rw [perm.mem_iff, List.mem_cons]
  simp [ne]

private theorem erase_frontier {g : Graph n} {s : State n} {q rest : List (Arc n)}
    (front : Frontier g s q) {v : Fin n} {d : ℕ} (stale : v ∉ s.unseen)
    (perm : q.Perm ((v, d) :: rest)) : Frontier g s rest := by
  intro u w hu
  rw [pop_mem perm (show (u, w) ≠ (v, d) from fun h =>
    stale ((show u = v from congrArg Prod.fst h) ▸ hu))]
  exact front u w hu

private theorem settle_frontier {adj : Adj n} {g : Graph n} (rep : Represents adj g)
    {s : State n} {q rest : List (Arc n)} (front : Frontier g s q) {v : Fin n} {d : ℕ}
    (hv : v ∈ s.unseen) (perm : q.Perm ((v, d) :: rest)) :
    Frontier g (settle s v d) (outgoing adj v d ++ rest) := by
  intro u k hu
  obtain ⟨une, unseen⟩ := Finset.mem_erase.mp hu
  rw [List.mem_append, pop_mem perm (show (u, k) ≠ (v, d) from
    fun h => une (congrArg Prod.fst h)), front u k unseen]
  constructor
  · rintro (hm | ⟨_, a, w, ha, edge, rfl⟩)
    · obtain ⟨⟨a, w⟩, inList, h⟩ := List.mem_map.mp (show (u, k) ∈ (adj v).map
          (fun p => (p.1, d + p.2)) from hm)
      change (a, d + w) = (u, k) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hu, v, w, by simp [settle], (rep _ _ _).mp inList, by simp [settle]⟩
    · refine ⟨hu, a, w, fun h => ha (Finset.mem_of_mem_erase h), edge, ?_⟩
      by_cases e : a = v
      · subst a
        exact (ha hv).elim
      · simp [settle, e]
  · rintro ⟨_, a, w, ha, edge, rfl⟩
    by_cases e : a = v
    · subst a
      left
      exact List.mem_map.mpr ⟨(u, w), (rep _ _ _).mpr edge, by simp [settle]⟩
    · right
      exact ⟨unseen, a, w, fun h => ha (Finset.mem_erase.mpr ⟨e, h⟩),
        edge, by simp [settle, e]⟩

structure Run (n : ℕ) where
  state : State n
  pushes : ℕ
  pops : ℕ

def drain (Q : Queue (Arc n) Prod.snd) (adj : Adj n) : ℕ → State n → Q.Rep → Run n
  | 0, s, _ => ⟨s, 0, 0⟩
  | fuel + 1, s, q =>
    match Q.pop q with
    | none => ⟨s, 0, 0⟩
    | some ((v, d), rest) =>
      if v ∈ s.unseen then
        let arcs := outgoing adj v d
        let next := drain Q adj fuel (settle s v d) (Q.pushAll arcs rest)
        ⟨next.state, arcs.length + next.pushes, 1 + next.pops⟩
      else
        let next := drain Q adj fuel s rest
        ⟨next.state, next.pushes, 1 + next.pops⟩

private theorem remaining_settle (adj : Adj n) {s : State n} {v : Fin n} (d : ℕ)
    (hv : v ∈ s.unseen) :
    remaining adj (settle s v d) + (adj v).length = remaining adj s :=
  Finset.sum_erase_add _ _ hv

private theorem noCandidate {g : Graph n} {s : State n} {q : List (Arc n)}
    (hq : Frontier g s q) (empty : q = []) : ¬ ∃ d, Candidate g s d := by
  rintro ⟨d, v, cross⟩
  have hm := (hq v d cross.1).mpr cross
  simp [empty] at hm

private theorem drain_spec (Q : Queue (Arc n) Prod.snd)
    {adj : Adj n} {g : Graph n} (rep : Represents adj g)
    {source : Fin n} (fuel : ℕ) (s : State n) (q : Q.Rep)
    (hs : Valid g source s) (hvq : Q.Valid q) (hq : Frontier g s (Q.contents q))
    (hf : (Q.contents q).length + remaining adj s ≤ fuel) :
    let out := drain Q adj fuel s q
    Valid g source out.state ∧ (¬ ∃ d, Candidate g out.state d) ∧
    out.pushes ≤ remaining adj s ∧ out.pops ≤ (Q.contents q).length + remaining adj s := by
  induction fuel generalizing s q with
  | zero =>
    have empty : Q.contents q = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨hs, noCandidate hq empty, Nat.zero_le _, Nat.zero_le _⟩
  | succ fuel ih =>
    cases hm : Q.pop q with
    | none =>
      simp only [drain, hm]
      exact ⟨hs, noCandidate hq (Q.pop_none hvq hm), Nat.zero_le _, Nat.zero_le _⟩
    | some p =>
      obtain ⟨⟨v, d⟩, rest⟩ := p
      obtain ⟨vr, perm, hmin⟩ := Q.pop_some hvq hm
      have inQueue := perm.mem_iff.mpr (List.mem_cons_self (l := Q.contents rest) (a := (v, d)))
      have popLen := perm.length_eq
      simp only [List.length_cons] at popLen
      by_cases hv : v ∈ s.unseen
      · simp only [drain, hm, if_pos hv]
        have cross := (hq v d hv).mp inQueue
        have valid := settle_valid hs cross (by
          rintro k ⟨u, hu⟩
          exact hmin (u, k) ((hq u k hu.1).mpr hu))
        have rem := remaining_settle adj d hv
        have len : (outgoing adj v d).length = (adj v).length := List.length_map _
        obtain ⟨batchValid, batchPerm⟩ := Q.pushAll_spec (outgoing adj v d) vr
        have contentLen := Q.length_pushAll (outgoing adj v d) vr
        have front : Frontier g (settle s v d)
            (Q.contents (Q.pushAll (outgoing adj v d) rest)) := by
          intro u k hu
          rw [batchPerm.mem_iff]
          exact settle_frontier rep hq hv perm u k hu
        obtain ⟨ok, no, pushes, pops⟩ := ih _ _ valid batchValid front (by omega)
        exact ⟨ok, no, by omega, by omega⟩
      · simp only [drain, hm, if_neg hv]
        obtain ⟨ok, no, pushes, pops⟩ := ih s rest hs vr (erase_frontier hq hv perm) (by omega)
        exact ⟨ok, no, pushes, by omega⟩

/-- The first pop is the singleton source entry. Settle it at distance zero
and enqueue its adjacency list before starting the general loop. -/
def runWith (Q : Queue (Arc n) Prod.snd) (adj : Adj n) (source : Fin n) : Run n :=
  let arcs := outgoing adj source 0
  let s := initial source
  let out := drain Q adj (arcs.length + remaining adj s) s (Q.pushAll arcs Q.empty)
  ⟨out.state, 1 + arcs.length + out.pushes, 1 + out.pops⟩

/-- Distance correctness and separate bounds on queue insertions and pops.
The counters count calls to queue operations. Their individual costs depend on the representation. -/
theorem runWith_spec (Q : Queue (Arc n) Prod.snd) {adj : Adj n} {g : Graph n} (rep : Represents adj g) (source : Fin n) :
    (∀ v, Distance g source v (answer (runWith Q adj source).state v)) ∧
    (runWith Q adj source).pushes ≤ 1 + ∑ u, (adj u).length ∧
    (runWith Q adj source).pops ≤ 1 + ∑ u, (adj u).length := by
  let arcs := outgoing adj source 0
  obtain ⟨vq, perm⟩ := Q.pushAll_spec arcs Q.empty_valid
  rw [Q.empty_contents, List.append_nil] at perm
  have contentLen := perm.length_eq
  have front : Frontier g (initial source) (Q.contents (Q.pushAll arcs Q.empty)) := by
    intro v d hv
    rw [perm.mem_iff]
    exact initial_frontier rep source v d hv
  obtain ⟨ok, no, pushes, pops⟩ := drain_spec Q rep
    (arcs.length + remaining adj (initial source)) _ _ (initial_valid g source) vq front
    (by rw [contentLen])
  dsimp [arcs] at contentLen pushes pops
  have total : remaining adj (initial source) + (adj source).length = ∑ u, (adj u).length :=
    Finset.sum_erase_add _ _ (Finset.mem_univ source)
  have len : (outgoing adj source 0).length = (adj source).length := List.length_map _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    let s := (runWith Q adj source).state
    change Distance g source v (answer s v)
    by_cases hv : v ∈ s.unseen
    · simp only [answer, if_pos hv, Distance]
      intro k walk
      obtain ⟨d, hd, _⟩ := cross_le ok walk hv
      exact no ⟨d, hd⟩
    · simp only [answer, if_neg hv, Distance]
      exact ok.2 v hv
  · dsimp only [runWith]
    omega
  · dsimp only [runWith]
    omega

def run (adj : Adj n) (source : Fin n) : Run n :=
  runWith (Queue.list Prod.snd) adj source

theorem run_spec {adj : Adj n} {g : Graph n} (rep : Represents adj g) (source : Fin n) :
    (∀ v, Distance g source v (answer (run adj source).state v)) ∧
    (run adj source).pushes ≤ 1 + ∑ u, (adj u).length ∧
    (run adj source).pops ≤ 1 + ∑ u, (adj u).length :=
  runWith_spec (Queue.list Prod.snd) rep source

end Applications.Lazy
