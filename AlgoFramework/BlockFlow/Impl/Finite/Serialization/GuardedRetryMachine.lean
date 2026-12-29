import BlockFlow.Impl.Finite.Serialization.GuardedRetryWord

/-! A single compiled numerical retry program realizes each
actual passing retry guard. Both its exact returned natural flag
and the cap on the accepted coordinates apply to arbitrary tapes. -/

namespace Engine.FixedGrid.Storage.Retry
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable
open BlockFlow.Impl.Finite

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
/-- The actual compiled retry has a uniform pathwise word-machine
certificate at every pre-execution-checked header. -/
-- Sketch: Instantiate the existing retry machine certificate at
-- the actual primitive header and tape; use the guarded complete
-- cost and the unconditional observed coordinate bound.
theorem guardedRetry_word :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (prog : AttemptSpec.RetryMachine PC),
      ∀ (h : Header) (r width s b budget : ℕ) (xs : List ℕ),
        (retryCheck h r width s b budget).value=true → 0<r →
        (∃ y, Outputs prog (tdWordRAM wordArithmetic) (h,r,width,xs) y ∧
          y=flagResult (h,r,width,xs) ∧
          ∀ z, AttemptSpec.readFlag y=some z → CoordinatesWithin (2^b) z) ∧
        ∃ t ≤ C*(2*budget+xs.length+4), HaltsWithin prog (tdWordRAM wordArithmetic) (h,r,width,xs) t := by
  obtain ⟨C,PC,inst,prog,hs,ht⟩ := retryCompiled
  refine ⟨C,PC,inst,prog,?_⟩
  intro h r width s b budget xs hc hr
  obtain ⟨y,hy,he⟩ := hs (h,r,width,xs)
  exact ⟨⟨y,hy,he,fun z hz => retryCheck_coordinates h r width s b budget hc xs (he ▸ hz)⟩,
    _,Nat.mul_le_mul_left C (retryCheck_total h r width s b budget hc hr xs),ht _⟩

end Engine.FixedGrid.Storage.Retry
