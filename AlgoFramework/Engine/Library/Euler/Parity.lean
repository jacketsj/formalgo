import Engine.Library.Euler.Invariant
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Euler orientation: parity closes the open trail

If the row of the current endpoint is exhausted, every enabled
edge incident there is marked. The signed mark on such an edge
has the same parity as its enabled indicator. Thus the signed
net at that endpoint is even. The root-to-endpoint invariant
forces the endpoint to equal the root, permitting the next
root advance. This handles loops and parallel edges.
-/

namespace Engine.Library.Euler

open Engine Finset

variable {n m : ℕ}

/-- At an exhausted row every enabled incident edge has been marked. -/
-- Sketch: Apply the consumed-incidence invariant to the forward or
-- reverse record, according to the endpoint that lies at this row.
theorem Valid.marked_at_empty {x : Input n m} {z : State n m} (hz : Valid x z)
    {v : Fin n} (hrow : Buckets.row z.remaining v = []) (e : Fin m)
    (hinc : x.graph.src e = v ∨ x.graph.dst e = v) (hen : x.use e = true) :
    z.marks[e.val] ≠ none := by
  rcases hinc with hs | hd
  · apply hz.consumed (e, true) _ hen
    simp [Incidence.tail, hs, hrow]
  · apply hz.consumed (e, false) _ hen
    simp [Incidence.tail, hd, hrow]

/-- At a row with no remaining records the difference between
enabled and marked net is even. -/
-- Sketch: An enabled incident edge has mark ±1, so its difference
-- from indicator 1 is 0 or 2. Disabled and nonincident edges give zero.
theorem Valid.even_difference_at_empty {x : Input n m} {z : State n m}
    (hz : Valid x z) {v : Fin n} (hrow : Buckets.row z.remaining v = []) :
    Even (x.graph.net (fun e => x.indicator e - signed z.marks e) v) := by
  unfold Incidence.net
  apply even_sum
  intro e _
  cases hu : x.use e with
  | false =>
    have hnone : z.marks[e.val] = none := by
      by_contra hn
      have hh := hz.marked_enabled e hn
      rw [hu] at hh
      contradiction
    simp [Input.indicator, signed, hu, hnone, markSign]
  | true =>
    by_cases hi : x.graph.src e = v ∨ x.graph.dst e = v
    · have hm := hz.marked_at_empty hrow e hi hu
      cases he : z.marks[e.val] with
      | none => exact False.elim (hm he)
      | some dir =>
        cases dir <;>
          by_cases hs : x.graph.src e = v <;> by_cases hd : x.graph.dst e = v <;>
            simp [Input.indicator, signed, markSign, Incidence.transfer, hu, he, hs, hd, Even] <;>
              first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨-1, by decide⟩
    · obtain ⟨hs, hd⟩ := not_or.mp hi
      simp [Incidence.transfer, hs, hd]

/-- An exhausted current row is the root of the open trail. -/
-- Sketch: The enabled net and the net difference are even, so the
-- marked net is even. If endpoint and root differ, the trail
-- invariant would make this net equal to −1.
theorem Valid.closed_at_empty {x : Input n m} {z : State n m} (hz : Valid x z)
    (hEven : x.EvenNet) (hc : z.current < n)
    (hrow : Buckets.row z.remaining ⟨z.current, hc⟩ = []) : z.root = z.current := by
  let v : Fin n := ⟨z.current, hc⟩
  have hdiff := hz.even_difference_at_empty (v := v) hrow
  rw [x.graph.net_sub] at hdiff
  obtain ⟨a, ha⟩ := hEven v
  obtain ⟨b, hb⟩ := hdiff
  have hmarked : Even (x.graph.net (signed z.marks) v) := ⟨a - b, by omega⟩
  rw [hz.balance v] at hmarked
  by_contra hn
  have heq : z.endpointNet v = -1 := by
    simp [State.endpointNet, v, hn]
  rw [heq] at hmarked
  obtain ⟨k, hk⟩ := hmarked
  omega

/-- Advancing the root after an exhausted row preserves Valid. -/
-- Sketch: Parity closes the trail, so the existing net is zero.
-- The exhausted root row joins the set of prior empty rows.
theorem Valid.nextRoot_empty {x : Input n m} {z : State n m} (hz : Valid x z)
    (hEven : x.EvenNet) (hc : z.current < n)
    (hrow : Buckets.row z.remaining ⟨z.current, hc⟩ = []) :
    Valid x z.nextRoot := by
  have hclosed := hz.closed_at_empty hEven hc hrow
  refine ⟨?_, ?_, ?_, ?_, hz.row_tail, hz.consumed, hz.marked_enabled, ?_⟩
  · change z.root + 1 ≤ n
    omega
  · intro h
    exact h
  · intro h
    exact h
  · intro v hv
    change v.val < z.root + 1 at hv
    by_cases hl : v.val < z.root
    · exact hz.earlier_empty v hl
    · have hvroot : v.val = z.root := by omega
      have h : v = ⟨z.current, hc⟩ := Fin.ext (hvroot.trans hclosed)
      change Buckets.row z.remaining v = []
      rwa [h]
  · intro v
    change x.graph.net (signed z.marks) v = z.nextRoot.endpointNet v
    rw [hz.balance v]
    simp [State.endpointNet, State.nextRoot, hclosed]

/-- Each executable tick preserves the row and balance invariant. -/
-- Sketch: For a nonempty row, either discard an already marked or
-- disabled incidence, or mark it and discard it. The two updates
-- commute. For an empty row use the parity argument above.
theorem advance_valid {x : Input n m} {z : State n m} (hz : Valid x z)
    (hEven : x.EvenNet) : Valid x (advance x z) := by
  by_cases hc : z.current < n
  · let v : Fin n := ⟨z.current, hc⟩
    cases hr : Buckets.row z.remaining v with
    | nil =>
      simpa [advance, hc, v, hr] using hz.nextRoot_empty hEven hc hr
    | cons a rest =>
      have ht : x.graph.tail a = v := hz.row_tail v a (by simp [hr])
      have hcur : (x.graph.tail a).val = z.current := congrArg Fin.val ht
      by_cases hnew : x.use a.1 && (z.marks[a.1.val]).isNone = true
      · have hn : x.use a.1 = true ∧ z.marks[a.1.val] = none := by simpa using hnew
        have hz' := hz.mark_fresh a hcur hn.1 hn.2
        have hskip : x.use a.1 = true → (z.mark x a).marks[a.1.val] ≠ none := by
          intro _
          rw [State.mark_read, if_pos rfl]
          simp
        have hdone := hz'.pop_marked (v := v) (a := a) (rest := rest) hr hskip
        simpa [advance, hc, v, hr, hn, State.pop_mark_comm] using hdone
      · have hskip : x.use a.1 = true → z.marks[a.1.val] ≠ none := by
          intro hu hnone
          exact hnew (by simp [hu, hnone])
        have hn : ¬ (x.use a.1 = true ∧ z.marks[a.1.val] = none) := by simpa using hnew
        simpa [advance, hc, v, hr, hn] using hz.pop_marked hr hskip
  · simpa [advance, hc] using hz

end Engine.Library.Euler
