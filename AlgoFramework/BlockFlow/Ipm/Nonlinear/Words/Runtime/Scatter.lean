import BlockFlow.Ipm.Nonlinear.Words.Runtime.Buffers
import BlockFlow.Ipm.Nonlinear.Words.Update.Laws

/-! # The represented state after an arbitrary vector scatter

Only finite coordinates are observed. Out-of-range writes are
ignored by the existing setters, and price caches need no semantic
contract. Multiple writes to the same valid key may carry distinct
cache records, provided their observed price is the same. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Impl.Finite BlockFlow.Ipm.Driver

variable {S : SaddleSystem}

-- Sketch: Both scatter passes preserve their array lengths. The
-- existing transaction law maintains the cached norm independently.
theorem apply_buffers (x : Update.Input) (hx : Buffers S x.2.2.2.2) :
    Buffers S (Update.apply x) := by
  have hs := Update.shape x.2.2.1 x.2.2.2.2.1
  refine ⟨?_,?_,Update.norm x hx.norm⟩
  · rw [Update.dynamic,writeColumns_primal,hs.1,hx.primals]
  · rw [Update.dynamic,writeColumns_length,hs.2,hx.columns]

-- Sketch: The existing indexed setter gives the observation at i.
-- Only writes at this one valid coordinate need a common target.
private theorem read_primals_at (us : List Update.Entry) (t : Storage.Dynamic)
    (i : Nat) (z : Parts) (hi : i < t.1.length)
    (h : ∀ u ∈ us, u.1=i → u.2=z) :
    read (Update.primals us t).1 i =
      if i ∈ us.map Prod.fst then z else read t.1 i := by
  induction us generalizing t with
  | nil => simp [Update.primals]
  | cons u rest ih =>
    have hi' : i < (Update.put t u).1.length := by simpa [Update.put] using hi
    change read (Update.primals rest (Update.put t u)).1 i = _
    rw [ih _ hi' (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    by_cases hm : i ∈ rest.map Prod.fst
    · simp [hm]
    · rw [if_neg hm]
      unfold Update.put
      rw [read_setPrimal _ _ _ _ hi]
      by_cases he : i=u.1
      · simp [he,h u (by simp) he.symm]
      · simp [he,hm]

-- Sketch: Project the actual column setter to its price field. The
-- other fields may be arbitrary, even on repeated writes.
private theorem read_prices_at (us : List Updates.ColumnUpdate) (t : Storage.Dynamic)
    (i : Nat) (z : Parts) (hi : i < t.2.1.length)
    (h : ∀ u ∈ us, u.1=i → u.2.1=z) :
    (read (writeColumns (us,t)).2.1 i).1 =
      if i ∈ us.map Prod.fst then z else (read t.2.1 i).1 := by
  induction us generalizing t with
  | nil => simp [writeColumns]
  | cons u rest ih =>
    have hi' : i < (setColumn t u).2.1.length := by simpa [setColumn] using hi
    change (read (writeColumns (rest,setColumn t u)).2.1 i).1 = _
    rw [ih _ hi' (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    by_cases hm : i ∈ rest.map Prod.fst
    · simp [hm]
    · rw [if_neg hm]
      unfold setColumn
      rw [read_setColumnState _ _ _ _ hi]
      by_cases he : i=u.1
      · simp [he,h u (by simp) he.symm]
      · simp [he,hm]

/-- Observe the actual finite tables after a block transaction. Emit
matching values on the valid written indices, and assume the target
keeps the old values on all other valid indices. No constraint on
any column cache or heap entry is required. -/
theorem apply_read (x : Update.Input) (hx : Buffers S x.2.2.2.2)
    (target : FiniteState S)
    (hprimal : ∀ u ∈ x.2.2.1, ∀ c : Fin S.N, u.1=c.val → u.2=target.1 c)
    (hprice : ∀ u ∈ x.2.2.2.1.1, ∀ j : Fin S.p, u.1=j.val → u.2.1=target.2 j)
    (hprimal_off : ∀ c : Fin S.N, c.val ∉ x.2.2.1.map Prod.fst →
      (readState S x.2.2.2.2).1 c=target.1 c)
    (hprice_off : ∀ j : Fin S.p, j.val ∉ x.2.2.2.1.1.map Prod.fst →
      (readState S x.2.2.2.2).2 j=target.2 j) :
    readState S (Update.apply x)=target := by
  apply Prod.ext
  · funext c
    change read (Update.apply x).1.1 c.val=target.1 c
    rw [Update.dynamic,writeColumns_primal]
    have hc : c.val < x.2.2.2.2.1.1.length := by rw [hx.primals]; exact c.isLt
    rw [read_primals_at _ _ _ _ hc (fun u hu h => hprimal u hu c h)]
    split
    · rfl
    · exact hprimal_off _ ‹_›
  · funext j
    change (read (Update.apply x).1.2.1 j.val).1=target.2 j
    rw [Update.dynamic]
    have hs := (Update.shape x.2.2.1 x.2.2.2.2.1).2
    have hj : j.val < (Update.primals x.2.2.1 x.2.2.2.2.1).2.1.length := by
      rw [hs,hx.columns]; exact j.isLt
    rw [read_prices_at _ _ _ _ hj (fun u hu h => hprice u hu j h)]
    split
    · rfl
    · rw [hs]
      exact hprice_off _ ‹_›

end BlockFlow.Ipm.Nonlinear.Words.Runtime
