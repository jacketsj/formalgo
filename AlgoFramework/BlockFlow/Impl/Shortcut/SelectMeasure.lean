import BlockFlow.Gen.Shortcut.Store.GlobalState
import Engine.Charged

/-!
# Measured live-queue selection on every path

A stale-pop sequence can exhaust the queue or fuel on invalid
numerical replies. The measured selection retains its cost even on
failure, and each successful pop reduces the actual heap population.
Only heap validity and a public population cap are needed for the
comparison and traversal bounds.
-/

namespace BlockFlow.Impl.Shortcut

open Engine Engine.Priority BlockFlow.Gen.Shortcut

variable {V : Type}

/-- Uniform structural allowance for a measured queue operation
at a public population cap. The leftist comparison count covers
the nontrivial meld steps, and the fixed multiplier charges its
constant local constructor/read work and control checks. -/
def heapUnit (cap : ℕ) : ℕ := 16 * ((cap + 1).log2 + 1)

/-- Select a current degree snapshot, retaining the actual structural
charge on both successful and exhausted paths. -/
def selectMeasured (active : V → Bool) (degree : V → ℕ) :
    ℕ → (heapQ V).Rep → Charged (Option (SelectResult (heapQ V)))
  | 0, _ => ⟨none, 4⟩
  | k + 1, q =>
    match (heapM V).pop q with
    | none => ⟨none, 4⟩
    | some (snap, rest, cost) =>
      let bill := 8 * (cost + 1)
      if active snap.1 && decide (snap.2 = degree snap.1) then
        ⟨some ⟨snap.1, rest, 1, cost⟩, bill⟩
      else
        let out := selectMeasured active degree k rest
        ⟨out.value.map (fun r => ⟨r.vertex, r.queue, r.pops + 1, r.charge + cost⟩),
          bill + out.cost⟩

-- Sketch: Every branch follows the original measured pop and the
-- same current-snapshot test. Erasing the new accumulated charge
-- gives the original optional selection result.
theorem selectMeasured_value (active : V → Bool) (degree : V → ℕ)
    (fuel : ℕ) (q : (heapQ V).Rep) :
    (selectMeasured active degree fuel q).value = takeLiveFuel (heapM V) active degree fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    cases hp : (heapM V).pop q with
    | none => simp [selectMeasured, takeLiveFuel, hp]
    | some t =>
      obtain ⟨snap, rest, cost⟩ := t
      by_cases h : active snap.1 = true ∧ snap.2 = degree snap.1
      · simp [selectMeasured, takeLiveFuel, hp, h]
      · simp [selectMeasured, takeLiveFuel, hp, h, ih]
        cases takeLiveFuel (heapM V) active degree fuel rest <;> rfl


/-- Selection's queue resource law. Successful selection retains a
valid smaller queue and the exact pop count; on failure all visits
fit the original population credit and one closure check. -/
def SelectMeasuredBound (q : (heapQ V).Rep) (cap : ℕ)
    (out : Charged (Option (SelectResult (heapQ V)))) : Prop :=
  match out.value with
  | none => out.cost ≤ heapUnit cap * ((heapQ V).contents q).length + 4
  | some r => (heapQ V).Valid r.queue ∧
      ((heapQ V).contents r.queue).length + r.pops = ((heapQ V).contents q).length ∧
      out.cost ≤ heapUnit cap * r.pops

-- Sketch: Induct on remaining pop fuel, using the queue pop theorem
-- and the leftist comparison bound at the public size cap. On
-- recursive failure the removed item's credit pays its own visits.
theorem selectMeasured_work (active : V → Bool) (degree : V → ℕ)
    (fuel cap : ℕ) (q : (heapQ V).Rep) (hq : (heapQ V).Valid q)
    (hc : ((heapQ V).contents q).length ≤ cap) :
    SelectMeasuredBound q cap (selectMeasured active degree fuel q) := by
  induction fuel generalizing q with
  | zero => simp [selectMeasured, SelectMeasuredBound]
  | succ fuel ih =>
    cases hp : (heapM V).pop q with
    | none => simp [selectMeasured, hp, SelectMeasuredBound]
    | some t =>
      obtain ⟨snap, rest, cost⟩ := t
      have he : (heapQ V).pop q = some (snap, rest) :=
        ((heapM V).pop_eq q).symm.trans (by simp [hp])
      obtain ⟨hvalid, hperm, _⟩ := (heapQ V).pop_some hq he
      have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen
      have hc' : ((heapQ V).contents rest).length ≤ cap := by omega
      have hcost := heap_pop_bound hq hc hp
      have hbill : 8 * (cost + 1) ≤ heapUnit cap := by
        unfold heapUnit
        omega
      have hrest := ih rest hvalid hc'
      simp only [selectMeasured, hp]
      split
      · refine ⟨hvalid, ?_, ?_⟩
        · change ((heapQ V).contents rest).length + 1 = ((heapQ V).contents q).length
          omega
        · simpa using hbill
      · let out := selectMeasured active degree fuel rest
        cases hr : out.value with
        | none =>
          change SelectMeasuredBound rest cap out at hrest
          simp only [SelectMeasuredBound, hr] at hrest
          change 8 * (cost + 1) + out.cost ≤ heapUnit cap * ((heapQ V).contents q).length + 4
          have hm : heapUnit cap * ((heapQ V).contents q).length =
              heapUnit cap * ((heapQ V).contents rest).length + heapUnit cap := by
            rw [hlen, Nat.mul_succ]
          rw [hm]
          omega
        | some r =>
          change SelectMeasuredBound rest cap out at hrest
          simp only [SelectMeasuredBound, hr] at hrest
          change (heapQ V).Valid r.queue ∧
            ((heapQ V).contents r.queue).length + (r.pops + 1) = ((heapQ V).contents q).length ∧
            8 * (cost + 1) + out.cost ≤ heapUnit cap * (r.pops + 1)
          refine ⟨hrest.1, by omega, ?_⟩
          exact (Nat.add_le_add hbill hrest.2.2).trans_eq (by ring)

end BlockFlow.Impl.Shortcut
