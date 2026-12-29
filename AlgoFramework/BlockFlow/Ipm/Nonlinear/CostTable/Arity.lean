import BlockFlow.Ipm.Nonlinear.CostTable.Layout
import BlockFlow.Core.Problem

/-! The represented row's length is exactly the corresponding
original fiber cardinality. Hence the maximum local dimension
is bounded by the problem's original block arity. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Finset

variable {J K : Nat} {L : Layout J K} {key : Fin J→Fin K}

theorem width_card (h : Valid L key) (B : Fin K) : width L B=(univ.filter fun j=>key j=B).card := by
  let f : Fin (width L B)→{j : Fin J // key j=B} := fun l=>⟨slot L B l,h.belongs B l⟩
  have hf : Function.Bijective f := by
    constructor
    · intro l l' he
      exact h.injective B (congrArg Subtype.val he)
    · rintro ⟨j,hj⟩
      obtain ⟨l,hl⟩ := h.covers j
      have he : ∃ l' : Fin (width L B),slot L B l'=j := by
        subst B
        exact ⟨l,hl⟩
      obtain ⟨l',hl'⟩ := he
      exact ⟨l',Subtype.ext hl'⟩
  simpa [Fintype.card_subtype] using Fintype.card_congr (Equiv.ofBijective f hf)

theorem width_le_arity (I : BlockInstance) {L : Layout I.J I.K} (h : Valid L I.block) (B : Fin I.K) :
    width L B ≤ I.arity := by
  rw [width_card h B]
  exact Finset.le_sup (f:=fun B=> (univ.filter fun j=>I.block j=B).card) (mem_univ B)

end BlockFlow.Ipm.Nonlinear.CostTable
