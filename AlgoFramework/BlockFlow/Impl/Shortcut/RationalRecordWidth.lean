import BlockFlow.Impl.Shortcut.RationalRecord
import BlockFlow.Gen.CommonDenominator

/-!
# Common denominator of sparse shortcut records

Splicing never introduces a denominator: every emitted amount is
an existing amount or the remainder of two amounts on the same
grid. The statement follows the actual rational method evaluation,
including its comparison branches and discarded loops.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen

variable {V : Type} [DecidableEq V]

-- Sketch: The join is either empty or the singleton carrying its
-- specified amount.
theorem Record.join_denom (D : ℕ) (a b : Record ℚ V) (q : ℚ) (h : Denom D q) :
    ∀ r ∈ Record.join a b q, Denom D r.amount := by
  unfold Record.join
  split
  · simp
  · intro r hr; obtain rfl := List.mem_singleton.mp hr; exact h

-- Sketch: Evaluate both exact comparisons. Equal amounts give
-- only the matched record, and a strict comparison retains a
-- subtraction on the same grid in addition to the matched amount.
theorem Record.splice_denom (D : ℕ) (a b : Record ℚ V)
    (ha : Denom D a.amount) (hb : Denom D b.amount) :
    ∃ es, evalRat (Record.splice a b) = some es ∧ ∀ r ∈ es, Denom D r.amount := by
  unfold Record.splice
  by_cases hab : a.amount ≤ b.amount
  · by_cases hba : b.amount ≤ a.amount
    · refine ⟨Record.join a b a.amount, ?_, Record.join_denom D a b _ ha⟩
      simp [← bind_pure_comp, evalRat_bind, evalRat_ask, replyRat, hab, hba]
    · refine ⟨{b with amount := b.amount - a.amount} :: Record.join a b a.amount, ?_, ?_⟩
      · simp [← bind_pure_comp, evalRat_bind, evalRat_ask, replyRat, hab, hba]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hb.sub ha
        · exact Record.join_denom D a b _ ha r hr
  · refine ⟨{a with amount := a.amount - b.amount} :: Record.join a b b.amount, ?_, ?_⟩
    · simp [← bind_pure_comp, evalRat_bind, evalRat_ask, replyRat, hab]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ha.sub hb
      · exact Record.join_denom D a b _ hb r hr

end BlockFlow.Impl.Shortcut
