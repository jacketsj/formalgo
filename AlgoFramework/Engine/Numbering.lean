import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Computational enumerations of finite index types. Products use row-major order
and sums put the left summand first. -/

namespace Engine

/-- A numbering of an index type by a contiguous range of natural numbers. -/
class Numbering (ι : Type) where
  size : Nat
  equiv : Fin size ≃ ι

namespace Numbering

instance (n : Nat) : Numbering (Fin n) := ⟨n, Equiv.refl _⟩

instance : Numbering Bool := ⟨2, finTwoEquiv⟩

instance : Numbering Unit := ⟨1, finOneEquiv⟩

/-- Number the left summand before the right summand. -/
instance {ι κ : Type} [Numbering ι] [Numbering κ] : Numbering (ι ⊕ κ) where
  size := size ι + size κ
  equiv := finSumFinEquiv.symm.trans (Equiv.sumCongr (equiv (ι := ι)) (equiv (ι := κ)))

/-- Number products in row-major order, with the second component changing fastest. -/
instance {ι κ : Type} [Numbering ι] [Numbering κ] : Numbering (ι × κ) where
  size := size ι * size κ
  equiv := finProdFinEquiv.symm.trans (Equiv.prodCongr (equiv (ι := ι)) (equiv (ι := κ)))

/-- The number of indices. -/
abbrev count (ι : Type) [Numbering ι] : Nat := size ι

variable {ι κ : Type} [Numbering ι] [Numbering κ]

/-- The zero-based number of an index. -/
def index (i : ι) : Nat := (equiv.symm i).val

/-- Decode a number in the range of the enumeration. -/
def element (i : Fin (count ι)) : ι := equiv i

@[simp] theorem index_lt (i : ι) : index i < count ι :=
  (equiv.symm i).isLt

@[simp] theorem index_element (i : Fin (count ι)) : index (element i) = i.val := by
  simp [index, element]

@[simp] theorem element_index (i : ι) : element ⟨index i, index_lt i⟩ = i := by
  exact equiv.apply_symm_apply i

@[simp] theorem index_fin {n : Nat} (i : Fin n) : index i = i.val := rfl

@[simp] theorem index_false : index false = 0 := rfl

@[simp] theorem index_true : index true = 1 := rfl

@[simp] theorem index_inl (i : ι) : index (Sum.inl i : ι ⊕ κ) = index i := rfl

@[simp] theorem index_inr (j : κ) :
    index (Sum.inr j : ι ⊕ κ) = count ι + index j := rfl

@[simp] theorem index_prod (i : ι) (j : κ) :
    index (i, j) = index i * count κ + index j := by
  change index j + count κ * index i = _
  ac_rfl

/-- Comparison with the cardinality of any supplied `Fintype` structure. -/
theorem card [Fintype ι] : count ι = Fintype.card ι := by
  simpa [count] using Fintype.card_congr (equiv (ι := ι))

open scoped BigOperators in
/-- Reindex a finite sum by physical row numbers. -/
theorem sum {M : Type*} [AddCommMonoid M] [Fintype ι] (f : ι → M) :
    ∑ i, f i = ∑ i : Fin (count ι), f (element i) :=
  (Equiv.sum_comp (equiv (ι := ι)) f).symm

/-- Decode the first component by division by the number of columns. The
bounded product index makes the zero-column case vacuous. -/
@[simp] theorem element_prod_fst (i : Fin (count (ι × κ))) :
    (element (ι := ι × κ) i).1 = element i.divNat := rfl

/-- Decode the second component by remainder modulo the number of columns. -/
@[simp] theorem element_prod_snd (i : Fin (count (ι × κ))) :
    (element (ι := ι × κ) i).2 = element i.modNat := rfl

@[simp] theorem element_inl (i : Fin (count ι)) :
    element (ι := ι ⊕ κ) (Fin.castAdd (count κ) i) = Sum.inl (element i) := by
  change (Equiv.sumCongr (equiv (ι := ι)) (equiv (ι := κ)))
    (finSumFinEquiv.symm (Fin.castAdd (count κ) i)) = _
  simp [element]

@[simp] theorem element_inr (i : Fin (count κ)) :
    element (ι := ι ⊕ κ) (Fin.natAdd (count ι) i) = Sum.inr (element i) := by
  change (Equiv.sumCongr (equiv (ι := ι)) (equiv (ι := κ)))
    (finSumFinEquiv.symm (Fin.natAdd (count ι) i)) = _
  simp [element]

end Numbering
end Engine
