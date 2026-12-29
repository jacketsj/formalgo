import BlockFlow.Gen.Shortcut.Degree
import BlockFlow.Gen.Shortcut.Routing
import Engine.Duration

/-!
# The local elimination dynamics

A local move is specified by two positive nonloop incidences and the
other arc occurrences. Their order is irrelevant. The move preserves
all net balances and routing witnesses, while decreasing the incident
count of the vertex being eliminated. The mathematical model counts
pairing operations; the list permutation is a representation relation,
not a claim that searching or rebuilding a list has unit cost.
-/

namespace BlockFlow.Gen.Shortcut

open Engine

variable {V : Type*} [DecidableEq V]

/-- Contract of selecting one live incoming and one live outgoing incidence.
The `rest` is the specification of every unselected occurrence. -/
structure LocalPair (v : V) (es : List (Arc V)) where
  incoming : Arc V
  outgoing : Arc V
  rest : List (Arc V)
  order : es.Perm (incoming :: outgoing :: rest)
  in_head : incoming.head = v
  out_tail : outgoing.tail = v
  in_valid : incoming.Valid
  out_valid : outgoing.Valid

namespace LocalPair

variable {v : V} {es : List (Arc V)} (p : LocalPair v es)

/-- Arc list after a shortcut pairing. -/
noncomputable def next : List (Arc V) := p.incoming.splice p.outgoing ++ p.rest

-- Sketch: Each input arc contributes one incidence at the eliminated vertex,
-- and at most one of their remainders contributes there after the splice.
theorem next_degree_lt : degree p.next v < degree es v := by
  have hin : p.incoming.incidence v = 1 := by
    have hnot : p.incoming.tail ≠ v := fun h => p.in_valid.2 (h.trans p.in_head.symm)
    simp [Arc.incidence, p.in_head, hnot]
  have hout : p.outgoing.incidence v = 1 := by
    have hnot : p.outgoing.head ≠ v := fun h => p.out_valid.2 (p.out_tail.trans h.symm)
    simp [Arc.incidence, p.out_tail, hnot]
  unfold next
  rw [degree_append, degree_perm p.order]
  have h := degree_splice_le_one p.in_valid p.out_valid p.in_head p.out_tail
  change _ < p.incoming.incidence v + (p.outgoing.incidence v + degree p.rest v)
  rw [hin, hout]
  omega

-- Sketch: Two old records are replaced by at most two records.
theorem next_length_le : p.next.length ≤ es.length := by
  have he := p.order.length_eq
  have h := Arc.splice_length p.incoming p.outgoing
  simp only [next, List.length_append, List.length_cons] at he ⊢
  omega

-- Sketch: Splicing preserves the two arcs' total net contribution. All other
-- arcs are retained, so the net balance is unchanged at every vertex.
theorem next_balance (w : V) : balance p.next w = balance es w := by
  unfold next
  rw [balance_append, balance_splice (p.in_head.trans p.out_tail.symm), balance_perm p.order]
  simp [balance, add_assoc]

-- Sketch: All replacement records are valid and all unselected records were
-- already valid by the input invariant.
theorem next_valid (h : ∀ a ∈ es, a.Valid) : ∀ a ∈ p.next, a.Valid := by
  intro a ha
  rcases List.mem_append.mp ha with hsp | hr
  · exact Arc.splice_valid p.in_valid p.out_valid a hsp
  · exact h a (p.order.mem_iff.mpr (by simp [hr]))

-- Sketch: A splice never introduces endpoints except from its two input arcs.
-- Thus separate allowed-tail and allowed-head predicates remain valid.
theorem next_endpoints {P Q : V → Prop} (h : ∀ a ∈ es, P a.tail ∧ Q a.head) :
    ∀ a ∈ p.next, P a.tail ∧ Q a.head := by
  intro a ha
  rcases List.mem_append.mp ha with hsp | hr
  · exact Arc.splice_endpoints (h _ (p.order.mem_iff.mpr (by simp)))
      (h _ (p.order.mem_iff.mpr (by simp))) a hsp
  · exact h a (p.order.mem_iff.mpr (by simp [hr]))

-- Sketch: First reorder the witnesses with the selected pair at the front,
-- then replace their routed portions. The resulting list has no extra load.
theorem next_routed {n m : ℕ} (G : Digraph n m) (loc : V → Fin n) {cap : Fin m → ℝ}
    (h : Routed G loc cap es) : Routed G loc cap p.next :=
  Routed.splice G loc (Routed.perm G loc h p.order) p.in_valid p.out_valid
    (p.in_head.trans p.out_tail.symm)

-- Sketch: Balance and positive degree supply both directions. The two selected
-- records differ since neither is a loop. Remove their occurrences using list
-- permutations, obtaining the exact remainder specification.
theorem exists_of_balanced (hvalid : ∀ a ∈ es, a.Valid) (hbal : balance es v = 0)
    (hdeg : 0 < degree es v) : Nonempty (LocalPair v es) := by
  classical
  obtain ⟨⟨a, ha, hhead⟩, b, hb, htail⟩ := balanced_pair hvalid hbal hdeg
  have hne : b ≠ a := by
    intro he
    subst b
    exact (hvalid a ha).2 (htail.trans hhead.symm)
  have hb' : b ∈ es.erase a := (List.mem_erase_of_ne hne).mpr hb
  exact ⟨⟨a, b, (es.erase a).erase b,
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a), hhead, htail,
    hvalid a ha, hvalid b hb⟩⟩

end LocalPair

/-- The local pairing model returns an isolated vertex and its resulting arc list. -/
def localModel (v : V) : Dynamics (List (Arc V)) (List (Arc V)) where
  step es fs := ∃ p : LocalPair v es, fs = p.next
  returns es fs := degree es v = 0 ∧ fs = es

-- Sketch: Each legal pairing strictly decreases the incidence rank.
theorem local_duration (v : V) : (localModel v).Duration (fun es => degree es v) := by
  apply Dynamics.byRank
  rintro es fs ⟨p, rfl⟩
  exact p.next_degree_lt

-- Sketch: Any predicate preserved by the local pairing operation holds along
-- the whole finite path, allowing balance, length, and routing properties to
-- be proved once for the elementary operation.
theorem local_invariant {v : V} {es fs : List (Arc V)} {k : ℕ}
    (path : (localModel v).Steps es fs k) (P : List (Arc V) → Prop)
    (hstart : P es) (hstep : ∀ es, P es → ∀ p : LocalPair v es, P p.next) : P fs := by
  induction path with
  | nil => exact hstart
  | cons h _ ih =>
    obtain ⟨p, rfl⟩ := h
    exact ih (hstep _ hstart p)

-- Sketch: A balanced positive-degree vertex has a legal pair. One pairing
-- preserves validity and balance and strictly decreases its degree, so
-- well-founded induction supplies a complete local path.
theorem local_finish_exists (v : V) (es : List (Arc V))
    (hvalid : ∀ a ∈ es, a.Valid) (hbal : balance es v = 0) :
    ∃ fs k, (localModel v).Steps es fs k ∧ degree fs v = 0 := by
  by_cases hz : degree es v = 0
  · exact ⟨es, 0, .nil _, hz⟩
  · obtain ⟨p⟩ := LocalPair.exists_of_balanced hvalid hbal (Nat.pos_of_ne_zero hz)
    obtain ⟨fs, k, hp, hzero⟩ := local_finish_exists v p.next (p.next_valid hvalid)
      ((p.next_balance v).trans hbal)
    exact ⟨fs, 1 + k, .cons ⟨p, rfl⟩ hp, hzero⟩
termination_by degree es v
decreasing_by exact p.next_degree_lt

end BlockFlow.Gen.Shortcut
