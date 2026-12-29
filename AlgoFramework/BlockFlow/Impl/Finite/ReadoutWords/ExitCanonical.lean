import BlockFlow.Impl.Finite.ReadoutWords.ExitLink
import Engine.FixedGridCanonical

/-! The physical directed floor arrays are canonical sign-part
encodings of the exact source exit numerators. Hence the
actual quotient outputs can feed the physical grid repair
and certificate directly. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid BlockFlow.Impl.Settings

variable {n m J : ℕ}

/-- The actual blend quotient array is the canonical source
array, with no additional executable conversion. -/
-- Sketch: Every physical floor callback has canonical sign
-- parts and its decoded integer is the exact source floor.
theorem exitBlend_canonical (p : PointData n m J) (μ S : ℕ) (tau : Fraction) (root : Fin n)
    (U : Vector ℤ m) :
    ExitWords.blendOutput (exitBlendInput p μ U)=List.ofFn
      (fun e : Fin m => integerParts (exitWordsPlan p μ S tau root U).value.blend[e.val]) := by
  have h : IntVectorRep (ExitWords.blendOutput (exitBlendInput p μ U))
      (exitWordsPlan p μ S tau root U).value.blend :=
    ⟨by simp [ExitWords.blendOutput,exitBlendInput],exitBlend_entry p μ S tau root U⟩
  apply h.canonical_eq
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact floorParts_canonical _ _

/-- The actual anchored price quotient array is likewise the
canonical source array. -/
-- Sketch: Every signed floor callback is canonical and the
-- exact source price word is its integer interpretation.
theorem exitPrice_canonical (p : PointData n m J) (μ S : ℕ) (tau : Fraction) (root : Fin n)
    (U : Vector ℤ m) :
    ExitWords.priceOutput (exitPriceInput p μ S tau root)=List.ofFn
      (fun v : Fin n => integerParts (exitWordsPlan p μ S tau root U).value.price[v.val]) := by
  have h : IntVectorRep (ExitWords.priceOutput (exitPriceInput p μ S tau root))
      (exitWordsPlan p μ S tau root U).value.price :=
    ⟨by simp [ExitWords.priceOutput,exitPriceInput],exitPrice_entry p μ S tau root U⟩
  apply h.canonical_eq
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact floorParts_canonical _ _

end BlockFlow.Impl.Finite.Outer
