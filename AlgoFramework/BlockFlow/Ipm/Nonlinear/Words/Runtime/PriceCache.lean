import BlockFlow.Ipm.Nonlinear.Words.Runtime.Prediction
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Reset

/-! Signed dot and block-weight cache representation, independent of
the sampler heap. A price update retains both summaries; only primal
updates need to change these caches. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- The cached dot uses signed grid coefficients; the weight uses
the rounded absolute block incidence and the entire block norm. -/
structure CacheRep (q : Precision t) (n : ℕ) (z : Mutable) : Prop where
  dot : ∀ j : Fin S.p, Dot.dotValue n (Storage.read z.1.2.1 j.val).2 =
    ∑ c, value n (truncateReal n (S.M c j)) * (observe S n z).1 c
  weight : ∀ j : Fin S.p, Dot.weightValue n (Storage.read z.1.2.1 j.val).2 =
    ∑ i, q.mag.system.mBlock i j*q.mag.system.bCoef (observe S n z).1 i

-- Sketch: preserve the primal table and all cache records. Only the
-- current price at the emitted key is replaced.
theorem CacheRep.price {q : Precision t} {n : ℕ} {z : Mutable}
    (h : CacheRep q n z) (hz : Buffers S z) (a : Shape) (j : Fin S.p)
    (u : Updates.ColumnUpdate) (hk : u.1=j.val)
    (hu : u.2.2.1=(Storage.read z.1.2.1 j.val).2) :
    CacheRep q n (applyPrice a z u) := by
  have hr := (price_transaction hz a j u hk).2
  have hp : (observe S n (applyPrice a z u)).1=(observe S n z).1 := by
    unfold observe decoded
    rw [hr]
  have hc (l : Fin S.p) :
      (Storage.read (applyPrice a z u).1.2.1 l.val).2 =
      (Storage.read z.1.2.1 l.val).2 := by
    change (Storage.read (setColumn z.1 u).2.1 l.val).2=_
    unfold setColumn
    rw [read_setColumnState _ _ _ _ (hz.columns.symm ▸ l.isLt),hk]
    by_cases he : l=j
    · subst l
      simpa using hu
    · simp [show l.val≠j.val from fun e => he (Fin.ext e)]
  exact ⟨fun l => by rw [hc,hp]; exact h.dot l,
    fun l => by rw [hc,hp]; exact h.weight l⟩

-- Sketch: Reset.column installs the given weight and a zero dot,
-- and read_zero identifies the initialized primal state.
theorem Reset.cacheRep (q : Precision t) (n : ℕ) (x : Reset.Input)
    (hn : x.1=S.N) (hp : x.2.1.length=S.p)
    (hw : ∀ j : Fin S.p, ((Storage.read x.2.1 j.val : ℕ) : ℝ)/(n:ℝ)^2 =
      ∑ i, q.mag.system.mBlock i j*q.mag.system.bCoef 0 i) :
    CacheRep q n (Reset.reset x) := by
  have ho := Reset.observe_zero x n hn hp
  have hc (j : Fin S.p) : Storage.read (Reset.reset x).1.2.1 j.val=Reset.column x j.val := by
    have hj : j.val<x.2.1.length := hp.symm ▸ j.isLt
    change (((List.range x.2.1.length).map (Reset.column x))[j.val]?.getD default)=_
    rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,List.getElem_range]
    rfl
  constructor
  · intro j
    rw [hc,ho]
    simp [Reset.column,Dot.dotValue,raw]
  · intro j
    rw [hc,ho]
    exact hw j

end BlockFlow.Ipm.Nonlinear.Words.Runtime
