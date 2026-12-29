import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.TapeCount
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredDraw
import BlockFlow.Impl.Finite.OuterMeterInvariant
import Engine.Outcomes

set_option linter.all false

/-! # Reusing the max-flow loop for rounded block-flow stages

The next represented point may differ from an exact solver's point.
Require progress from the actual current state. Work, tape use and
validity of returned certificates hold even when progress fails.
The counters still need a physical cost proof for the compiled step. -/
namespace Formalgo.Algorithms.BlockConvexFlow.StageLoop

open Engine BlockFlow.Impl.Finite.Outer StoredTape
open scoped ENNReal

variable {S A : Type}

abbrev Step (S A : Type) := S → Method Ret (FiniteMeter (S ⊕ Option A))

/-- The structural invariant protects every execution. The stronger
live invariant and rank are used only for the probability estimate. -/
structure Contract (step : Step S A) (bounded live : S → Prop) (rank : S → ℕ)
    (valid : A → Prop) (work : FiniteWork) (bits : ℕ) (risk : ℝ≥0∞) : Prop where
  budget : ∀ s, bounded s → (step s).Within (fun _ => 1) bits
  cost : ∀ s, bounded s → (step s).Ensures (fun z => z.work ≤ work ∧ continues bounded z.value)
  safe : ∀ s, bounded s → (step s).Ensures (fun z => ∀ a, z.value = .inr (some a) → valid a)
  positive : ∀ s, live s → 0 < rank s
  progress : ∀ s, live s → Almost ((step s).interpret provide)
    (fun z => StopTape.progress live rank (· ≠ none) s z.value) risk

variable {step : Step S A} {bounded live : S → Prop} {rank : S → ℕ}
    {valid : A → Prop} {work : FiniteWork} {bits : ℕ} {risk : ℝ≥0∞}
    (h : Contract step bounded live rank valid work bits risk)

include h

theorem Contract.within (n : ℕ) (s : S) (hs : bounded s) :
    (meterLoop step none n s).Within (fun _ => 1) (n * bits) :=
  meterLoop_within_on step none _ bits bounded h.budget
    (fun t ht => (h.cost t ht).weaken (fun _ hw => hw.2)) n s hs

-- Sketch: a continuing step preserves the structural invariant.
-- A terminal success is checked even on an exceptional tape.
theorem Contract.sound (n : ℕ) (s : S) (hs : bounded s) :
    (meterLoop step none n s).Ensures (fun z => ∀ a, z.value = some a → valid a) := by
  induction n generalizing s with
  | zero => rw [meterLoop, Method.ensures_pure]; simp
  | succ n ih =>
    rw [meterLoop, Method.ensures_bind, Method.ensures_iff]
    intro z hz
    cases he : z.value with
    | inl t =>
      rw [Method.ensures_bind]
      have ht := ((Method.ensures_iff _ _).mp (h.cost s hs) z hz).2
      rw [he] at ht
      exact (ih t ht).weaken (fun _ ok => ok)
    | inr o =>
      rw [Method.ensures_pure]
      have ok := (Method.ensures_iff _ _).mp (h.safe s hs) z hz
      exact fun a ha => ok a (he.trans (congrArg Sum.inr ha))

/-- The cursor is absolute, including when a caller already used a prefix.
On short inputs this counts padded reads as well. -/
theorem Contract.atCursor (n : ℕ) (s : S) (hs : bounded s) (xs : List ℕ) (i : ℕ) :
    let out := BlockFlow.Gen.BinaryReplay.run xs (meterLoop step none n s) i
    i ≤ out.2 ∧ out.2 ≤ i + n * bits ∧ out.1.work ≤ FiniteWork.scale n work ∧
      ∀ a, out.1.value = some a → valid a := by
  obtain ⟨lo,hi⟩ := BlockFlow.Gen.BinaryReplay.run_count xs _ i _ (h.within n s hs)
  refine ⟨lo,hi,?_⟩
  rw [BlockFlow.Gen.BinaryReplay.run_value]
  have hw := meterLoop_work_on step none work bounded h.cost n s hs
  exact ⟨BlockFlow.Gen.BinaryReplay.sound hw _, BlockFlow.Gen.BinaryReplay.sound (h.sound n s hs) _⟩

/-- Reserve a suffix for the next caller. Early return leaves the unused
portion of this window available as well. -/
theorem Contract.onWindow (n : ℕ) (s : S) (hs : bounded s) (xs : List ℕ) (i rest : ℕ)
    (funded : i + n * bits + rest ≤ xs.length) :
    let out := BlockFlow.Gen.BinaryReplay.run xs (meterLoop step none n s) i
    i ≤ out.2 ∧ out.2 + rest ≤ xs.length ∧ out.1.work ≤ FiniteWork.scale n work ∧
      ∀ a, out.1.value = some a → valid a := by
  obtain ⟨lo,hi,ok⟩ := h.atCursor n s hs xs i
  exact ⟨lo, (Nat.add_le_add_right hi rest).trans funded, ok⟩

/-- Work, cursor and acceptance for the same execution on a Boolean tape. -/
theorem Contract.allTapes (n : ℕ) (s : S) (hs : bounded s) (xs : List Bool) :
    let out := replay (meterLoop step none n s) xs
    out.2 ≤ n * bits ∧ out.1.work ≤ FiniteWork.scale n work ∧
      ∀ a, out.1.value = some a → valid a := by
  simpa only [replay, zero_add] using (h.atCursor n s hs (xs.map Bool.toNat) 0).2

/-- Count actual rejecting strings. Extra reserved bits are allowed. -/
theorem Contract.counted (n N : ℕ) (s : S) (hs : bounded s) (hl : live s)
    (hr : rank s ≤ n) (hn : n * bits ≤ N) :
    ENNReal.ofReal (tapeFraction N (fun xs =>
      (replay (meterLoop step none n s) xs).1.value = none) : ℝ) ≤ n * risk := by
  have good := meterLoop_almost step none provide live rank (· ≠ none)
    h.positive h.progress n s hl hr
  rw [tapeFraction_eq]
  rw [← replay_law ((h.within n s hs).mono hn), Almost, PMF.toOuterMeasure_map_apply] at good
  simpa only [Set.preimage_setOf_eq, ne_eq, not_not] using good

end Formalgo.Algorithms.BlockConvexFlow.StageLoop
