import BlockFlow.Impl.Fair.UpdateRows
import BlockFlow.Impl.Fair.TraceWeights
import BlockFlow.Impl.Finite.RationalService
import Engine.RationalRegisterTable

/-!
# Exact signed multiplicative updates with a shared rate

One six-instruction tape serves every row. The first two
instructions compute the scaled error. The next two produce
the signed factors. The last two update the weight pair.
-/

namespace BlockFlow.Impl.Fair.UpdateRows

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {L w : ℕ} (z : Fin L → ℚ × ℚ) (inv err : Fin L → ℚ) (rate : ℚ)

def result (i : Fin L) :=
  let q := rate * (err i * inv i)
  ((z i).1 * (1 - q), (z i).2 * (1 + q))

def row (i : Fin L) : Row :=
  (encode (err i),encode (inv i),encode (z i).1,encode (z i).2)

def pack (C : Nat) : Env := (C,encode rate,L,List.ofFn (row z inv err))

def regs (i : Fin L) := [err i, inv i, (z i).1, (z i).2, rate, 1]

def answer (i : Fin L) :=
  (1,encode (result z inv err rate i).1,encode (result z inv err rate i).2)

theorem legal (C : ℕ) : Registers.Legal (RegisterBatch.params C 6 instruction) 6 := by
  change Registers.Legal (RegisterBatch.params 0 6 instruction) 6
  intro i hi
  change i < 6 at hi
  interval_cases i <;> decide

-- Sketch: Each instruction only needs valid source indices.
-- The register width law supplies all intermediate guard checks.
theorem exact_rows {C : ℕ} (hz : ∀ i, Trace.Pair w (z i))
    (hi : ∀ i, RatWidth w (inv i)) (he : ∀ i, RatWidth w (err i))
    (hr : RatWidth w rate) (hw : 1 ≤ w) (hc : 2 ^ Registers.width w 6 ≤ C) :
    (build (pack z inv err rate C)).2.2 = List.ofFn (answer z inv err rate) := by
  refine RegisterBatch.table_exact 6 6 field observe instruction (pack z inv err rate C)
    (regs z inv err rate) _ rfl (legal C) hc (fun _ => rfl) ?_ ?_ ?_
  · intro j q hq
    simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact width_fits (he j)
    · exact width_fits (hi j)
    · exact width_fits (hz j).1
    · exact width_fits (hz j).2
    · exact width_fits hr
    · exact width_fits (RatWidth.mono (w := 1) (by unfold RatWidth; decide) hw)
  · intro j
    have h : RegisterBatch.header (pack z inv err rate C) j.val = row z inv err j := by
      simp [RegisterBatch.header,pack,Coordinates.read,j.isLt]
    rw [h]
    rfl
  · intro j
    rfl

end BlockFlow.Impl.Fair.UpdateRows
