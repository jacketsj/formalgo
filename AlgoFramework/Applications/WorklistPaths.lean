import Applications.Lazy
import Engine.HeapWork

/-! A single execution produces distances, operation counts and the cost of
the selected queue implementation. -/
namespace Applications.WorklistPaths
open Engine.Priority DijkstraTrial
open scoped BigOperators

variable {n : ℕ} {Q : Queue (Lazy.Arc n) Prod.snd}

/-- Ignore stale entries and enqueue outgoing arcs at first settlement. -/
def expand (adj : Lazy.Adj n) (s : State n) (x : Lazy.Arc n) : State n × List (Lazy.Arc n) :=
  if x.1 ∈ s.unseen then (settle s x.1 x.2, Lazy.outgoing adj x.1 x.2) else (s, [])

theorem pays (adj : Lazy.Adj n) (s : State n) (x : Lazy.Arc n) :
    (expand adj s x).2.length + Lazy.remaining adj (expand adj s x).1 ≤ Lazy.remaining adj s := by
  unfold expand
  split
  · rename_i hv
    simp only [Lazy.outgoing, List.length_map, Lazy.remaining, settle]
    rw [Nat.add_comm, Finset.sum_erase_add _ _ hv]
  · simp

def execute (M : Worklist.Meter Q) (adj : Lazy.Adj n) (source : Fin n) :=
  let seed := Lazy.outgoing adj source 0
  let s := initial source
  Worklist.run M (expand adj) (seed.length + Lazy.remaining adj s) s seed

private def erase (r : Worklist.Run (State n)) : Lazy.Run n :=
  ⟨r.state, r.pushes, r.pops⟩

private theorem drain_eq (M : Worklist.Meter Q) (adj : Lazy.Adj n)
    (k : ℕ) (s : State n) (q : Q.Rep) :
    erase (Worklist.drain M (expand adj) k s q) = Lazy.drain Q adj k s q := by
  induction k generalizing s q with
  | zero => rfl
  | succ k ih =>
    rw [Lazy.drain, Worklist.drain, ← M.pop_eq]
    cases h : M.pop q with
    | none => rfl
    | some p =>
      obtain ⟨⟨v, d⟩, rest, cost⟩ := p
      by_cases hv : v ∈ s.unseen <;>
        simp only [Option.map_some, expand, hv, if_true, if_false, ← ih,
          Q.pushAllMeasured_eq M.push M.push_eq, Queue.pushAll, List.length_nil, Nat.zero_add, erase]

/-- The lazy algorithm counts the source as one conceptual insertion and extraction. -/
theorem projection (M : Worklist.Meter Q) (adj : Lazy.Adj n) (source : Fin n) :
    let r := execute M adj source
    Lazy.runWith Q adj source = ⟨r.state, 1 + r.pushes, 1 + r.pops⟩ := by
  simp only [Lazy.runWith, execute, Worklist.run, Q.pushAllMeasured_eq M.push M.push_eq,
    ← drain_eq M, erase, Nat.add_assoc]

theorem distances (M : Worklist.Meter Q) {adj : Lazy.Adj n} {g : Graph n}
    (rep : Lazy.Represents adj g) (source : Fin n) (v : Fin n) :
    Distance g source v (answer (execute M adj source).state v) := by
  have h := (Lazy.runWith_spec Q rep source).1 v
  rw [projection M] at h
  exact h

def heap (adj : Lazy.Adj n) (source : Fin n) :=
  execute (Leftist.meter Prod.snd) adj source

theorem heap_spec {adj : Lazy.Adj n} {g : Graph n} (rep : Lazy.Represents adj g)
    (source : Fin n) :
    let out := heap adj source
    let m := ∑ u, (adj u).length
    (∀ v, Distance g source v (answer out.state v)) ∧
    out.pushes ≤ m ∧ out.pops ≤ m ∧ out.charge ≤ (1 + 3 * Nat.log 2 (m+1)) * m := by
  refine ⟨distances _ rep source, ?_⟩
  have total : (Lazy.outgoing adj source 0).length + Lazy.remaining adj (initial source) =
      ∑ u, (adj u).length := by
    rw [Lazy.outgoing, List.length_map, Nat.add_comm]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ source)
  rw [← total]
  exact Leftist.worklist Prod.snd (expand adj) _ (pays adj) _ _ _

private def demo (v : Fin 4) : List (Lazy.Arc 4) :=
  if v = 0 then [(1, 0), (1, 0), (2, 7)] else if v = 1 then [(2, 2)] else []

#guard
  let out := heap demo 0
  ([0, 1, 2, 3].map (fun v => answer out.state v)) == [some 0, some 0, some 2, none] &&
    out.pushes == 4 && out.pops == 4 && out.charge > 0

end Applications.WorklistPaths
