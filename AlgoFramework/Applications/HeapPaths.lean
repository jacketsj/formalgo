import Applications.Lazy
import Engine.Leftist
import Engine.QueueCost
import Mathlib.Data.Nat.Log

namespace Applications.HeapPaths

open DijkstraTrial Engine.Priority
open scoped BigOperators

variable {n : ℕ}

/-- Lazy Dijkstra with a leftist heap ordered by tentative distance. -/
def run (adj : Lazy.Adj n) (source : Fin n) : Lazy.Run n :=
  Lazy.runWith (Leftist.queue Prod.snd) adj source

theorem run_spec {adj : Lazy.Adj n} {g : Graph n}
    (rep : Lazy.Represents adj g) (source : Fin n) :
    (∀ v, Distance g source v (answer (run adj source).state v)) ∧
    (run adj source).pushes ≤ 1 + ∑ u, (adj u).length ∧
    (run adj source).pops ≤ 1 + ∑ u, (adj u).length :=
  Lazy.runWith_spec (Leftist.queue Prod.snd) rep source

private abbrev heap (n : ℕ) : Queue (Lazy.Arc n) Prod.snd := Leftist.queue Prod.snd

private def pushCharge (x : Lazy.Arc n) (q : (heap n).Rep) : ℕ :=
  (Leftist.pushCount Prod.snd x q).2

private def popCharge (q : (heap n).Rep) : ℕ :=
  ((Leftist.popCount Prod.snd q).map fun (_, _, c) => c).getD 0

/-- The measured leftist insertion batch produces the queue used by the
generic algorithm and the accumulated comparison count. -/
theorem measured_insertions (xs : List (Lazy.Arc n)) (q : Leftist.Heap (Lazy.Arc n)) :
    (heap n).pushAllMeasured (Leftist.pushCount Prod.snd) xs q =
      ((heap n).pushAll xs q, (heap n).pushAllCost pushCharge xs q) :=
  (heap n).pushAllMeasured_eq _ (fun _ _ => rfl) xs q

/-- Dropping the comparison counter from a measured extraction yields the
exact extraction used by the generic algorithm. -/
theorem measured_extraction (q : Leftist.Heap (Lazy.Arc n)) :
    (Leftist.popCount Prod.snd q).map (fun (x, next, _) => (x, next)) = (heap n).pop q := rfl

/-- The comparisons made by the heap operations of `Lazy.drain`. The
same pop and batch insertion results determine the next state and heap. -/
private def drainComparisons (adj : Lazy.Adj n) : ℕ → State n → (heap n).Rep → ℕ
  | 0, _, _ => 0
  | fuel+1, s, q =>
    popCharge q + match (heap n).pop q with
    | none => 0
    | some ((v, d), rest) =>
      if v ∈ s.unseen then
        let arcs := Lazy.outgoing adj v d
        (heap n).pushAllCost pushCharge arcs rest +
          drainComparisons adj fuel (settle s v d) ((heap n).pushAll arcs rest)
      else drainComparisons adj fuel s rest

/-- Key comparisons in the leftist-heap implementation. The source entry is
settled directly by `Lazy.runWith` and contributes no heap comparisons. -/
def comparisons (adj : Lazy.Adj n) (source : Fin n) : ℕ :=
  let arcs := Lazy.outgoing adj source 0
  let s := initial source
  (heap n).pushAllCost pushCharge arcs (heap n).empty +
    drainComparisons adj (arcs.length + Lazy.remaining adj s) s ((heap n).pushAll arcs (heap n).empty)

private def unitCost (m : ℕ) := 1 + (m+1).log2

private theorem pushCharge_le (m : ℕ) (x : Lazy.Arc n) (q : (heap n).Rep)
    (hq : (heap n).Valid q) (hlen : ((heap n).contents q).length ≤ m) :
    pushCharge x q ≤ unitCost m :=
  Nat.le_trans (Leftist.push_comparisons Prod.snd x q hq)
    (Nat.add_le_add_left (Queue.log2_succ_le hlen) 1)

private theorem popCharge_none {q : (heap n).Rep} (h : (heap n).pop q = none) :
    popCharge q = 0 := by
  cases q with
  | empty => rfl
  | node k x l r =>
    have : ((Leftist.popCount Prod.snd (.node k x l r)).map fun (x, r, _) => (x, r)) = none := h
    simp [Leftist.popCount] at this

private theorem popCharge_le (m : ℕ) (q : (heap n).Rep) (hq : (heap n).Valid q)
    (hlen : ((heap n).contents q).length ≤ m) : popCharge q ≤ 2 * unitCost m := by
  have hmono := Queue.log2_succ_le hlen
  cases hp : Leftist.popCount Prod.snd q with
  | none => simp [popCharge, hp]
  | some entry =>
    obtain ⟨x, tail, c⟩ := entry
    have hc := Leftist.pop_comparisons Prod.snd hq hp
    change c ≤ 2 * ((heap n).contents q).length.succ.log2 at hc
    change ((heap n).contents q).length.succ.log2 ≤ (m+1).log2 at hmono
    simp only [popCharge, hp, Option.map_some, Option.getD_some, unitCost]
    omega

private theorem drainComparisons_le (adj : Lazy.Adj n) (m fuel : ℕ)
    (s : State n) (q : (heap n).Rep) (hq : (heap n).Valid q)
    (hcap : ((heap n).contents q).length + Lazy.remaining adj s ≤ m) :
    drainComparisons adj fuel s q ≤ unitCost m * (Lazy.remaining adj s + 2 * fuel) := by
  induction fuel generalizing s q with
  | zero => simp [drainComparisons]
  | succ fuel ih =>
    cases hp : (heap n).pop q with
    | none => simp [drainComparisons, hp, popCharge_none hp]
    | some item =>
      obtain ⟨⟨v, d⟩, rest⟩ := item
      obtain ⟨hrest, perm, _⟩ := (heap n).pop_some hq hp
      have hlen := perm.length_eq
      simp only [List.length_cons] at hlen
      have hpop := popCharge_le m q hq (by omega)
      by_cases hv : v ∈ s.unseen
      · let arcs := Lazy.outgoing adj v d
        have harcs : arcs.length = (adj v).length := List.length_map _
        have hrem : Lazy.remaining adj (settle s v d) + (adj v).length = Lazy.remaining adj s :=
          Finset.sum_erase_add _ _ hv
        have hbatchCap : arcs.length + ((heap n).contents rest).length ≤ m := by omega
        have hbatch := (heap n).pushAllCost_le pushCharge (pushCharge_le m) arcs hrest hbatchCap
        have hnext := ih (settle s v d) ((heap n).pushAll arcs rest)
          ((heap n).pushAll_spec arcs hrest).1 (by rw [(heap n).length_pushAll arcs hrest]; omega)
        simp only [drainComparisons, hp, if_pos hv]
        change popCharge q + ((heap n).pushAllCost pushCharge arcs rest +
          drainComparisons adj fuel (settle s v d) ((heap n).pushAll arcs rest)) ≤ _
        have he : Lazy.remaining adj s + 2 * (fuel + 1) =
            arcs.length + (Lazy.remaining adj (settle s v d) + 2 * fuel) + 2 := by omega
        rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_comm (unitCost m) 2]
        omega
      · have hnext := ih s rest hrest (by omega)
        simp only [drainComparisons, hp, if_neg hv]
        have he : Lazy.remaining adj s + 2 * (fuel + 1) =
            Lazy.remaining adj s + 2 * fuel + 2 := by omega
        rw [he, Nat.mul_add, Nat.mul_comm (unitCost m) 2]
        omega

theorem comparisons_le (adj : Lazy.Adj n) (source : Fin n) :
    let m := ∑ v, (adj v).length
    comparisons adj source ≤ 3 * (m+1) * (1 + Nat.log 2 (m+1)) := by
  let m := ∑ v, (adj v).length
  let arcs := Lazy.outgoing adj source 0
  let s := initial source
  have hs : Lazy.remaining adj s + (adj source).length = m :=
    Finset.sum_erase_add _ _ (Finset.mem_univ source)
  have hlen : arcs.length = (adj source).length := List.length_map _
  have emptyLen : ((heap n).contents (heap n).empty).length = 0 := rfl
  have hbatch := (heap n).pushAllCost_le pushCharge (pushCharge_le m) arcs (heap n).empty_valid (by omega)
  have hbudget := drainComparisons_le adj m (arcs.length + Lazy.remaining adj s) s
    ((heap n).pushAll arcs (heap n).empty) ((heap n).pushAll_spec arcs (heap n).empty_valid).1
    (by rw [(heap n).length_pushAll arcs (heap n).empty_valid]; omega)
  have hsum : arcs.length + Lazy.remaining adj s = m := by omega
  calc
    comparisons adj source ≤
        unitCost m * (arcs.length + (Lazy.remaining adj s + 2 * (arcs.length + Lazy.remaining adj s))) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add hbatch hbudget
    _ ≤ unitCost m * (3 * (m+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (m+1) * (1 + Nat.log 2 (m+1)) := by rw [Nat.mul_comm, unitCost, Nat.log2_eq_log_two]

end Applications.HeapPaths
