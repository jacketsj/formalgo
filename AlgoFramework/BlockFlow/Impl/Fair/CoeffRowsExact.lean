import BlockFlow.Impl.Fair.CoeffRows
import BlockFlow.Impl.Fair.TraceWeights
import BlockFlow.Impl.Finite.RationalService
import BlockFlow.Spec.EvalRatGather
import Engine.RationalRegisterTable

/-!
# Physical coefficient rows implement the signed potential formula

The three input registers contain the pair of signed weights and
the inverse row scale. Both instructions overwrite register zero.
-/

namespace BlockFlow.Impl.Fair.CoeffRows

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {L w v : ℕ} (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ)

def result (i : Fin L) := ((z i).2 - (z i).1) * inv i

def row (i : Fin L) : Row :=
  (encode (z i).1,encode (z i).2,encode (inv i))

def pack (C : Nat) : Env := (C,0,L,List.ofFn (row z inv))

def regs (i : Fin L) := [(z i).1, (z i).2, inv i]

-- Sketch: Each callback makes a subtraction and a multiplication.
theorem eval_eq :
    evalRat (Method.gather (fun i => coeffM (z i) (inv i))) = some (result z inv) := by
  apply evalRat_gather
  intro i
  rfl

theorem legal (C : ℕ) : Registers.Legal (RegisterBatch.params C 2 instruction) 3 := by
  change Registers.Legal (RegisterBatch.params 0 2 instruction) 3
  intro i hi
  change i < 2 at hi
  interval_cases i <;> decide

-- Sketch: Instantiate the fixed-depth compiler with the actual
-- row fields. The final observation reduces to the two operations.
theorem exact_rows {C : ℕ} (hz : ∀ i, Trace.Pair w (z i))
    (hi : ∀ i, RatWidth v (inv i)) (hc : 2 ^ Registers.width (max w v) 2 ≤ C) :
    (build (pack z inv C)).2.2 =
      List.ofFn (fun i => (1,encode (result z inv i))) := by
  refine RegisterBatch.table_exact 2 3 field observe instruction (pack z inv C)
    (regs z inv) _ rfl (legal C) hc (fun _ => rfl) ?_ ?_ ?_
  · intro j q hq
    simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact width_fits ((hz j).1.mono (le_max_left _ _))
    · exact width_fits ((hz j).2.mono (le_max_left _ _))
    · exact width_fits ((hi j).mono (le_max_right _ _))
  · intro j
    have h : RegisterBatch.header (pack z inv C) j.val = row z inv j := by
      simp [RegisterBatch.header,pack,Coordinates.read,j.isLt]
    rw [h]
    rfl
  · intro j
    rfl

end BlockFlow.Impl.Fair.CoeffRows
