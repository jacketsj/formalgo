import BlockFlow.Impl.Finite.OwnedAnswers
import Engine.FixedGridRetryWord

/-!
# The funded solver on the word RAM

One compiled retry controller is selected for all represented
systems and every retry count. Time includes the full primitive
header, both counts and the entire supplied tape. The failure
probability refers to the observable word-machine answer.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow.Gen BlockFlow.Rbcd Engine Engine.Independent
open Engine.FixedGrid Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Portable MachineKit.Control

abbrev Instruction (w : ℕ) := RAM.Instruction (BitVec w) (BitVec w)
  (RAM.Arithmetic (BitVec w) {op // op ∈ wordArithmetic})

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

-- Sketch: A tape needs one length word and one word per digit.
-- The two other fields record the attempt count and slice width.
theorem retry_words (r : ℕ) (xs : List (Fin 2)) :
    (words (c.retryInput r xs)).length = (words c.header).length + xs.length + 3 := by
  let ys := xs.map Fin.val
  have ht : (words ys).length = ys.length + 1 := by
    change ([ys.length] ++ ys.flatMap (fun i => [i])).length = _
    simp
  change (words c.header ++ ([r] ++ ([c.bitCount] ++ words ys))).length = _
  simp only [List.length_append, List.length_singleton, ht]
  rw [show ys.length = xs.length from List.length_map _]
  omega

/-- Bound including the raw read and controller launch. -/
noncomputable def retryTotal (r : ℕ) :=
  4 * c.allowance r + (words c.header).length + r * c.bitCount + 4

theorem retry_total (h : c.Sized) (r : ℕ) (xs : List (Fin 2))
    (hx : xs.length = r * c.bitCount) :
    total Retry.controllerWork (c.retryInput r xs) ≤ c.retryTotal r := by
  unfold total retryTotal Retry.controllerWork
  rw [retry_words, hx]
  have := c.owned_cost h r xs
  omega

variable {PC : Type} [Fintype PC]

abbrev RetryMachine (PC : Type) [Fintype PC] :=
  TDAlgorithm Instruction PC Retry.Input (Storage.Dynamic × ℕ)

set_option synthInstance.maxSize 8192
-- The machine interface contains all primitive arrays and header fields.
set_option synthInstance.maxHeartbeats 4000000
-- Resolve the full input and output word layouts.

/-- Successful observation of a valid numerical answer produced by
the actual fixed word-RAM program. -/
def WordSuccess (p : RetryMachine PC) (r : ℕ) (xs : List (Fin 2)) :=
  ∃ (y : Storage.Dynamic × ℕ) (z : Storage.Dynamic), Outputs p (tdWordRAM wordArithmetic) (c.retryInput r xs) y ∧
    readFlag y = some z ∧ c.valid z

-- Sketch: Expose the compiled machine's exact output. Its agreement
-- with the sliced solver is pointwise, so every failure event is
-- contained in the event that all independent trials fail.
theorem word_retry :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (p : RetryMachine PC),
      ∀ {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))
        {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {ε ζ : ℝ},
        c.Funded rs vs ε ζ → ∀ r : ℕ,
          (∀ xs : List (Fin 2), xs.length = r * c.bitCount →
            (∃ y : Storage.Dynamic × ℕ, Outputs p (tdWordRAM wordArithmetic) (c.retryInput r xs) y ∧
              readFlag y = c.solve r xs ∧ ∀ z, readFlag y = some z → c.valid z) ∧
            ∃ t ≤ C * c.retryTotal r, HaltsWithin p (tdWordRAM wordArithmetic)
              (c.retryInput r xs) t) ∧
          (Law.uniform (Fin 2)).probability (r * c.bitCount)
            (fun xs => ¬ c.WordSuccess p r xs) ≤ (1 / 4 : ℚ) ^ r := by
  obtain ⟨C, PC, inst, p, hs, ht⟩ := Retry.retryCompiled
  refine ⟨C, PC, inst, p, ?_⟩
  intro S b c rs vs ε ζ h r
  have he (xs : List (Fin 2)) :
      ∃ y : Storage.Dynamic × ℕ, Outputs p (tdWordRAM wordArithmetic) (c.retryInput r xs) y ∧
        readFlag y = c.solve r xs := by
    obtain ⟨y, hy, hy'⟩ := hs (c.retryInput r xs)
    refine ⟨y, hy, ?_⟩
    rw [hy']
    exact c.ownedAnswer_eq r xs
  constructor
  · intro xs hx
    obtain ⟨y, hy, heq⟩ := he xs
    exact ⟨⟨y, hy, heq, fun _ hz => c.solve_sound h.toSized r xs hx (heq.symm.trans hz)⟩,
      _, Nat.mul_le_mul_left C (c.retry_total h.toSized r xs hx), ht _⟩
  · apply le_trans _ (c.solve_failure h r)
    apply Law.probability_mono
    intro xs hx hf
    cases hsol : c.solve r xs with
    | none => rfl
    | some z =>
      obtain ⟨y, hy, heq⟩ := he xs
      exact False.elim (hf ⟨y,z,hy,heq.trans hsol,c.solve_sound h.toSized r xs hx hsol⟩)

end BlockFlow.Impl.Finite.AttemptSpec
