import BlockFlow.Impl.Finite.RationalService
import BlockFlow.Spec.RationalWidthTrace

/-!
# One word program for every bounded rational query

The input is the seven-word service record. The same finite
control handles every operator, width and caller. The total
includes the record read as well as the arithmetic.
-/

namespace BlockFlow.Impl.Finite.RationalService

open BlockFlow.Spec Engine Engine.RationalWords
open Formalgo Formalgo.Lib.IR MachineKit.Portable MachineKit.Control

abbrev Instruction (w : ℕ) := RAM.Instruction (BitVec w) (BitVec w)
  (RAM.Arithmetic (BitVec w) {op // op ∈ wordArithmetic})

theorem supported_width {w : ℕ} {q : OpQ ℚ} (h : OpWidth w q) : QueryWidth w q := by
  cases q <;> first | exact h | exact False.elim h

-- Sketch: A fixed tag and two signed rationals occupy seven
-- words regardless of the branch taken by the service.
theorem total_le {w : ℕ} {q : OpQ ℚ} (h : OpWidth w q) :
    total Service.work (query q) ≤ 24*w + 77 := by
  have ht := work_le_bits (supported_width h)
  have hl : (words (query q)).length = 7 := by rfl
  rw [total, hl]
  omega

variable {PC : Type} [Fintype PC]

abbrev Program (PC : Type) [Fintype PC] := TDAlgorithm Instruction PC Service.Query Service.Reply

/-- Semantic and physical guarantees for each supported call. -/
def Realizes (p : Program PC) (scale C w : ℕ) (q : OpQ ℚ) :=
  (∀ x, replyRat q = some x →
    Outputs p (tdWordRAM wordArithmetic) (query q) (replyCode q x)) ∧
  p.wordSize (query q) ≤ p.width + scale * (w+4) ∧
  ∃ t ≤ C * (24*w+77), HaltsWithin p (tdWordRAM wordArithmetic) (query q) t

-- Sketch: Use the certificate on raw query words. Rewrite the
-- unique reply, then instantiate the time and input metric bounds.
theorem word_service :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (p : Program PC) (scale : ℕ),
      (∀ q, p.wordBits q ≤ scale * TDMachine.logInputSize q) ∧
      ∀ {w : ℕ} {q : OpQ ℚ}, OpWidth w q → Realizes p scale C w q := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := Service.compiled
  let p : Program PC := ⟨width, prog, fun q => scale * TDMachine.logInputSize q⟩
  refine ⟨C, PC, inst, p, scale, fun _ => le_rfl, ?_⟩
  intro w q h
  refine ⟨?_, WordMetric.wordSize_le p (fun _ => le_rfl) _ (metric_le_bits (supported_width h)),
    _, Nat.mul_le_mul_left C (total_le h), ht (query q)⟩
  intro x hx
  obtain ⟨r, hr, he⟩ := hs (query q)
  change r = Service.reply (query q) at he
  rw [he, reply_eq, result, hx] at hr
  exact hr

end BlockFlow.Impl.Finite.RationalService
