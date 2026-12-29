import BlockFlow.Impl.Fair.ResidualRows
import BlockFlow.Impl.Fair.TraceBox
import BlockFlow.Impl.Finite.RationalService
import Engine.RationalRegisterTable

/-! # Exact threshold and residual values on every edge -/

namespace BlockFlow.Impl.Fair.ResidualRows
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {m w : ℕ} (c f : Fin m → ℚ) (θ : ℚ)

def row (i : Fin m) : Row := (encode (c i),encode (f i))

def pack (C : ℕ) : Env := (C,encode θ,m,List.ofFn (row c f))

def regs (i : Fin m) := [c i,f i,θ,1]

def answer (i : Fin m) : Values :=
  (encode ((1-θ)*c i),encode (f i),encode (c i-f i),encode (c i+f i))

theorem legal (C : ℕ) : Registers.Legal (RegisterBatch.params C 4 instruction) 4 := by
  change Registers.Legal (RegisterBatch.params 0 4 instruction) 4
  intro i hi
  change i < 4 at hi
  interval_cases i <;> decide

-- Sketch: Load the three bounded inputs and one. Four operations
-- produce the threshold and both capacities while preserving flow.
theorem exact_rows {C : ℕ} (hc : ∀ i, RatWidth w (c i)) (hf : ∀ i, RatWidth w (f i))
    (ht : RatWidth w θ) (hw : 1 ≤ w) (hC : 2 ^ Registers.width w 4 ≤ C) :
    (build (pack c f θ C)).2.2 = List.ofFn (answer c f θ) := by
  refine RegisterBatch.table_exact 4 4 field observe instruction (pack c f θ C)
    (regs c f θ) _ rfl (legal C) hC (fun _ => rfl) ?_ ?_ ?_
  · intro j q hq
    simp only [regs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact width_fits (hc j)
    · exact width_fits (hf j)
    · exact width_fits ht
    · exact width_fits (RatWidth.mono (w := 1) (by unfold RatWidth; decide) hw)
  · intro j
    have h : RegisterBatch.header (pack c f θ C) j.val = row c f j := by
      simp [RegisterBatch.header,pack,Coordinates.read,j.isLt]
    rw [h]
    rfl
  · intro j
    rfl

end BlockFlow.Impl.Fair.ResidualRows
