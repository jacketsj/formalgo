import BlockFlow.Ipm.Nonlinear.Words.Runtime.Buffers

/-! Price-only storage transaction. It changes only the selected decoded
price record and maintains the two array lengths and stopping norm. The top
heap representation is composed separately using Sampler.price_apply_rep. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Impl.Finite BlockFlow.Ipm.Driver

-- Sketch: applyPrice uses the existing setColumn transaction, which leaves
-- the primal table intact, writes one column, and maintains the norm.
-- The indexed read theorem determines the new price view at that key.
theorem price_transaction {S : SaddleSystem} {z : Mutable} (hz : Buffers S z)
    (a : Shape) (j : Fin S.p) (u : Updates.ColumnUpdate) (hu : u.1=j.val) :
    Buffers S (applyPrice a z u) ∧
      readState S (applyPrice a z u) =
        ((readState S z).1,Function.update (readState S z).2 j u.2.1) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simpa [applyPrice,setColumn] using hz.primals
  · simpa [applyPrice,setColumn] using hz.columns
  · exact setColumnState_norm _ hz.norm _ _
  · apply Prod.ext
    · funext c
      simp [readState,applyPrice,setColumn]
    · funext l
      change (read (setColumn z.1 u).2.1 l.val).1 = Function.update (readState S z).2 j u.2.1 l
      unfold setColumn
      rw [read_setColumnState _ _ _ _ (hz.columns.symm ▸ l.isLt),hu]
      by_cases he : l=j
      · subst l
        simp
      · simp [show l.val≠j.val from fun e => he (Fin.ext e),Function.update_of_ne he,readState]

end BlockFlow.Ipm.Nonlinear.Words.Runtime
