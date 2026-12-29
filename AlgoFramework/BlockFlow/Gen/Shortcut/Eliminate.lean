import BlockFlow.Gen.Shortcut.LocalContract
import BlockFlow.Gen.Shortcut.Budget

/-!
# Global minimum-incidence elimination dynamics

Eliminate one minimum-incidence vertex at a time using the completed
local pairing model. Net balance and endpoint exclusions persist, the
live list length never increases, and the sum of local pairing counts
is paid by the natural harmonic budget. This bounds arc surgeries at
the abstract service boundary, without charging any implicit searches
of the reference arc lists as constant work.
-/

namespace BlockFlow.Gen.Shortcut

open Finset Engine

variable {V : Type*} [DecidableEq V]

/-- Remaining elimination vertices, current live records, and pairing count. -/
structure State (V : Type*) where
  remaining : Finset V
  arcs : List (Arc V)
  work : ℕ

/-- Initial state before any elimination. -/
def State.start (U : Finset V) (es : List (Arc V)) : State V := ⟨U, es, 0⟩

/-- A legal global step eliminates a minimum-incidence remaining vertex using
one complete local path and charges precisely that path's pairing count. -/
def GlobalStep (a b : State V) : Prop :=
  ∃ v ∈ a.remaining, (∀ w ∈ a.remaining, degree a.arcs v ≤ degree a.arcs w) ∧
    ∃ k, LocalElimination v a.arcs b.arcs k ∧ b.remaining = a.remaining.erase v ∧ b.work = a.work + k

/-- The global model returns when every designated vertex has been eliminated. -/
def globalModel : Dynamics (State V) (State V) where
  step := GlobalStep
  returns a b := a.remaining = ∅ ∧ b = a

-- Sketch: Erasing one member of the remaining set reduces its cardinality by one.
theorem GlobalStep.remaining_succ {a b : State V} (h : GlobalStep a b) :
    b.remaining.card + 1 = a.remaining.card := by
  obtain ⟨v, hv, _, k, _, he, _⟩ := h
  rw [he, card_erase_of_mem hv]
  have := card_pos.mpr ⟨v, hv⟩
  omega

-- Sketch: The number of remaining vertices is a strict rank for global steps.
theorem global_duration : (globalModel (V := V)).Duration (fun a => a.remaining.card) := by
  apply Dynamics.byRank
  intro a b h
  have hs := GlobalStep.remaining_succ h
  omega

/-- Prefix invariant relative to the starting elimination state. -/
structure GlobalInv (start a : State V) : Prop where
  remaining_sub : a.remaining ⊆ start.remaining
  valid : (∀ e ∈ start.arcs, e.Valid) → ∀ e ∈ a.arcs, e.Valid
  balance : ∀ v, Shortcut.balance a.arcs v = Shortcut.balance start.arcs v
  length_le : a.arcs.length ≤ start.arcs.length
  eliminated : ∀ v ∈ start.remaining, v ∉ a.remaining → degree a.arcs v = 0
  budget : a.work + harmonicCharge (2 * start.arcs.length) a.remaining.card ≤
    start.work + harmonicCharge (2 * start.arcs.length) start.remaining.card

namespace GlobalInv

-- Sketch: The initial state has not eliminated any vertex or consumed any
-- pairing work; all other invariant clauses are reflexive.
theorem initial (a : State V) : GlobalInv a a :=
  ⟨Subset.rfl, id, fun _ => rfl, le_rfl, fun _ hv hn => (hn hv).elim, le_rfl⟩

-- Sketch: The local contract preserves balance, validity, and live length.
-- Previously eliminated vertices stay isolated. The least degree bounds the
-- new pairing count by floor(2M/k), which is exactly the decrease of the
-- harmonic budget upon erasing one vertex.
theorem advance {start a b : State V} (ha : GlobalInv start a) (h : GlobalStep a b) : GlobalInv start b := by
  have hc := h.remaining_succ
  obtain ⟨v, hv, hmin, k, hlocal, hrem, hwork⟩ := h
  have hdeg : degree a.arcs v ≤ (2 * start.arcs.length) / a.remaining.card :=
    (min_degree_le a.arcs hv hmin).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ ha.length_le))
  have hcost := hlocal.work_le.trans hdeg
  have hcredit : harmonicCharge (2 * start.arcs.length) a.remaining.card =
      harmonicCharge (2 * start.arcs.length) b.remaining.card + (2 * start.arcs.length) / a.remaining.card := by
    nth_rewrite 1 [← hc]
    rw [harmonicCharge_succ, hc]
  refine ⟨?_, fun hv => hlocal.valid (ha.valid hv), fun w => (hlocal.balance w).trans (ha.balance w),
    hlocal.length_le.trans ha.length_le, ?_, ?_⟩
  · rw [hrem]
    exact (erase_subset _ _).trans ha.remaining_sub
  · intro w hw hnot
    by_cases he : w = v
    · exact he ▸ hlocal.isolated
    · have hn : w ∉ a.remaining := fun hwa => hnot (hrem.symm ▸ mem_erase.mpr ⟨he, hwa⟩)
      exact hlocal.keeps_isolated w (ha.eliminated w hw hn)
  · rw [hwork]
    have hbudget := ha.budget
    omega

end GlobalInv

/-- Terminal guarantees of the global model including the dyadic surgery bound. -/
structure EliminationResult (start out : State V) : Prop where
  remaining_empty : out.remaining = ∅
  valid : (∀ e ∈ start.arcs, e.Valid) → ∀ e ∈ out.arcs, e.Valid
  balance : ∀ v, Shortcut.balance out.arcs v = Shortcut.balance start.arcs v
  length_le : out.arcs.length ≤ start.arcs.length
  eliminated : ∀ v ∈ start.remaining, degree out.arcs v = 0
  work_le : out.work ≤ start.work + 2 * start.arcs.length * (Nat.clog 2 start.remaining.card + 1)

-- Sketch: The invariant is transported along the whole global Dynamics path.
-- At a return all vertices have been eliminated; the harmonic envelope bounds
-- the aggregate number of pairing operations.
theorem global_correct : (globalModel (V := V)).Correct EliminationResult := by
  apply (globalModel (V := V)).byInvariant EliminationResult GlobalInv GlobalInv.initial
  · intro i a b ha hstep
    exact ha.advance hstep
  · rintro i a b ha ⟨he, rfl⟩
    refine ⟨he, ha.valid, ha.balance, ha.length_le, ?_, ?_⟩
    · intro v hv
      exact ha.eliminated v hv (by rw [he]; simp)
    · have h := ha.budget.trans (Nat.add_le_add_left (harmonicCharge_le _ _) _)
      omega

-- Sketch: If at least one vertex remains, select one of minimum incidence count.
-- Its balanced positive arc list has a complete local elimination. The new
-- state is valid and balanced at all remaining vertices, and the active set is
-- strictly smaller, so recurse. This gives a genuine path and terminal state.
theorem global_finish_exists (a : State V) (hvalid : ∀ e ∈ a.arcs, e.Valid)
    (hbal : ∀ v ∈ a.remaining, balance a.arcs v = 0) :
    ∃ b k, (globalModel (V := V)).Steps a b k ∧ b.remaining = ∅ := by
  classical
  by_cases hne : a.remaining.Nonempty
  · obtain ⟨v, hv, hmin⟩ := exists_min_image a.remaining (degree a.arcs) hne
    obtain ⟨fs, k, he⟩ := LocalElimination.exists_of_balanced v a.arcs hvalid (hbal v hv)
    let next : State V := ⟨a.remaining.erase v, fs, a.work + k⟩
    have hstep : GlobalStep a next := ⟨v, hv, hmin, k, he, rfl, rfl⟩
    have hnext (w : V) (hw : w ∈ next.remaining) : balance next.arcs w = 0 :=
      (he.balance w).trans (hbal w (mem_erase.mp hw).2)
    obtain ⟨out, l, hp, hdone⟩ := global_finish_exists next (he.valid hvalid) hnext
    exact ⟨out, 1 + l, .cons hstep hp, hdone⟩
  · exact ⟨a, 0, .nil _, not_nonempty_iff_eq_empty.mp hne⟩
termination_by a.remaining.card
decreasing_by
  have h := hstep.remaining_succ
  change (a.remaining.erase v).card + 1 = a.remaining.card at h
  omega

-- Sketch: Transport a routing witness through each local path in the global
-- elimination. The total edge load is bounded by the same initial vector.
theorem global_routed {n m : ℕ} (G : Digraph n m) (loc : V → Fin n) {cap : Fin m → ℝ}
    {a b : State V} (path : (globalModel (V := V)).Reach a b) (h : Routed G loc cap a.arcs) :
    Routed G loc cap b.arcs := by
  induction path with
  | refl => exact h
  | tail _ hstep ih =>
    obtain ⟨_, _, _, _, hp, _, _⟩ := hstep
    exact hp.routed G loc ih

-- Sketch: Every step's endpoint predicates are maintained by the local path.
-- Compose these restrictions through the global elimination path.
theorem global_endpoints {P Q : V → Prop} {a b : State V} (path : (globalModel (V := V)).Reach a b)
    (h : ∀ e ∈ a.arcs, P e.tail ∧ Q e.head) : ∀ e ∈ b.arcs, P e.tail ∧ Q e.head := by
  induction path with
  | refl => exact h
  | tail _ hstep ih =>
    obtain ⟨_, _, _, _, hp, _, _⟩ := hstep
    exact hp.endpoints ih

end BlockFlow.Gen.Shortcut
