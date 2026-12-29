import BlockFlow.Impl.Finite.OuterTrimInput
import BlockFlow.Impl.Finite.OuterTrimWidth
import BlockFlow.Impl.Finite.OwnedWord

/-! Link the actual finite singleton trim to its compiled complete
integer lower-trim machine. The actual flattened singleton input
and returned primal arrays agree on every physical point,
including points produced by inaccurate earlier randomness. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGridTrim Formalgo MachineKit.Control MachineKit.Portable

/-- The actual trim's guarded work includes the full primitive
input launch and the compiled conservative trimming region. -/
-- Sketch: Both the input scan and returned-list loads are
-- separately charged around the complete linked trim controller.
theorem singletonTrim_machine_cost {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    total LowerComplete.work (singletonTrimInput p S nb).value ≤
      (singletonTrimPlan p S nb).cost := by
  simp only [singletonTrimPlan,Charged.thenDo_cost,Charged.pay_cost,Charged.thenDo_value]
  omega

/-- One common compiled complete lower-trim program executes the
actual singleton trim, with exact returned arrays and time
bounded by its already charged finite integer plan. -/
-- Sketch: Instantiate the compiled certificate at the actual
-- shared singleton input. Its certified result equals the
-- existing conservative trim's exact primitive output.
theorem singletonTrim_word :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
      (prog : TDAlgorithm AttemptSpec.Instruction PC LowerComplete.Input LowerComplete.Output),
      ∀ {n m : ℕ} (p : PointData n m m) (S nb : ℕ),
        let x := (singletonTrimInput p S nb).value
        (∃ y, Outputs prog (tdWordRAM wordArithmetic) x y ∧
          LowerComplete.Valid x y ∧
          (singletonTrimPlan p S nb).value=(p.loadTrimPlan y).value) ∧
        ∃ t ≤ C*(singletonTrimPlan p S nb).cost, HaltsWithin prog (tdWordRAM wordArithmetic) x t := by
  obtain ⟨C,PC,inst,prog,hs,ht⟩ := LowerComplete.compiled
  refine ⟨C,PC,inst,prog,?_⟩
  intro n m p S nb x
  obtain ⟨y,hy,hvalid⟩ := hs x
  change LowerComplete.Valid x y at hvalid
  have hy' : y=LowerComplete.trim x := by
    have hchosen := Batch.Valid.eq_choose hvalid.1
    have hf := hvalid.2.1.1
    have hs := hvalid.2.2.1
    have hz := hvalid.2.2.2
    rcases y with ⟨a,f,s,z⟩
    change a=Batch.choose (Batch.packInput x.1.1) at hchosen
    subst a
    unfold LowerComplete.trim
    dsimp only
    exact Prod.ext rfl (Prod.ext hf (Prod.ext hs hz))
  refine ⟨⟨y,hy,hvalid,?_⟩,_,Nat.mul_le_mul_left C (singletonTrim_machine_cost p S nb),ht x⟩
  rw [hy']
  rfl

end BlockFlow.Impl.Finite.Outer
