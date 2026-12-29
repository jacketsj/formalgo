import BlockFlow.Ipm.Nonlinear.Words.Runtime.Price
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Selector
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Patch

/-! # From one local price output to a represented update -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

structure PriceValid (q : Precision t) (n : ℕ) (z : Mutable) (j : Fin S.p)
    (u : Updates.ColumnUpdate) : Prop where
  key : u.1 = j.val
  close : |value n u.2.1 - S.predict (observe S n z).1 (observe S n z).2 j| ≤ q.p
  price : (u.2.2.2.1:ℝ)/(n:ℝ)^2 = q.mag.system.priceRate (observe S n z).1
    (Function.update (observe S n z).2 j (value n u.2.1)) j
  column : (u.2.2.2.2:ℝ)/(n:ℝ)^2 = 200*q.mag.system.aCoef
    (Function.update (observe S n z).2 j (value n u.2.1)) j*q.mag.system.colTotal j

variable {a : Layout} {q : Precision t} {j : Fin S.p} {u : Updates.ColumnUpdate}

theorem price_step (hz : State q n a z) (hu : PriceValid q n z j u) :
    let y := applyPrice (a.shape S.p S.q) z u
    State q n a y ∧ (observe S n y).1 = (observe S n z).1 ∧
    ∑ l, |(observe S n y).2 l -
      (S.priceStep (observe S n z).1 (observe S n z).2 j).2 l| ≤ q.p := by
  intro y
  obtain ⟨hb,hr⟩ := price_transaction hz.toBuffers (a.shape S.p S.q) j u hu.key
  have he : observe S n y =
      ((observe S n z).1,Function.update (observe S n z).2 j (value n u.2.1)) := by
    unfold observe y
    rw [hr]
    refine Prod.ext rfl ?_
    funext l
    by_cases hl : l = j <;> simp [decoded,hl]
  rw [he]
  refine ⟨⟨hb,?_⟩,rfl,?_⟩
  · obtain ⟨w,ht⟩ := hz.top
    rw [he]
    exact ⟨_,Sampler.price_apply_rep ht j _ u hu.key hu.price hu.column⟩
  · rw [Finset.sum_eq_single j]
    · simpa [SaddleSystem.priceStep] using hu.close
    · intro l _ hl
      simp [SaddleSystem.priceStep,hl]
    · simp

end BlockFlow.Ipm.Nonlinear.Words.Runtime
