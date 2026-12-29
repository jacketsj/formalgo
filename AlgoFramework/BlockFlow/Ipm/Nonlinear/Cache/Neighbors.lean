import BlockFlow.Ipm.Nonlinear.Cache.BlockPrepare

/-!
# One price correction per deduplicated block neighbor

The scratch array already contains the sum of every incident row
contribution. Each neighboring price is corrected exactly once
from that sum, the aggregate m_ij Δb_i is added to its column
cache, and the touched scratch entry is cleared.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Rbcd SaddleSystem

/-- One price neighbor update using the old rate and accumulated delta. -/
def neighborM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (db R zero : V) (st : State V N p q) (e : Fin p × V) :
    Method (OpRet V) (State V N p q) := do
  let j := e.1
  let dc := st.scratch j
  let mnew ← Method.ask (R := OpRet V) (.add (st.MTr j) dc)
  let cb ← Method.ask (R := OpRet V) (.mul e.2 db)
  let bnew ← Method.ask (R := OpRet V) (.add (st.colB j) cb)
  let hv ← Method.ask (R := OpRet V) (.H (st.v j))
  let frac ← Method.ask (R := OpRet V) (.div dc R)
  let arg ← Method.ask (R := OpRet V) (.sub hv frac)
  let vnew ← Method.ask (R := OpRet V) (.Hinv arg)
  let out ← writePriceM d st j vnew mnew bnew
  pure { out with scratch := Function.update out.scratch j zero }

/-- Mathematical content of one aggregate neighbor correction. -/
noncomputable def neighborModel {N p q : ℕ} (d : Data ℝ N p q)
    (db R zero : ℝ) (st : State ℝ N p q) (e : Fin p × ℝ) : State ℝ N p q :=
  let j := e.1
  let dc := st.scratch j
  let vnew := BlockFlow.Hinv (BlockFlow.H (st.v j) - dc/R)
  let out := writePriceModel d st j vnew (st.MTr j+dc) (st.colB j+e.2*db)
  {out with scratch := Function.update out.scratch j zero}

-- Sketch: The seven requests compute the compressed update and
-- the certified price patch writes all resulting fields.
theorem neighborM_eval {N p q : ℕ} (d : Data ℝ N p q) (db R zero : ℝ)
    (st : State ℝ N p q) (e : Fin p × ℝ) :
    evalExact (neighborM d db R zero st e) = neighborModel d db R zero st e := by
  simp [neighborM, neighborModel, evalOp, writePriceM_eval]

-- Sketch: Clearing the scratch entry has no effect on internal
-- consistency, and the price patch preserves that consistency.
theorem neighborModel_local {S : SaddleSystem} {d : Data ℝ S.N S.p S.q} (hd : d.Rep S)
    {st : State ℝ S.N S.p S.q} (h : LocalRep S st) (db R zero : ℝ) (e : Fin S.p × ℝ) :
    LocalRep S (neighborModel d db R zero st e) := by
  have h' := writePriceModel_local hd h e.1
    (BlockFlow.Hinv (BlockFlow.H (st.v e.1)-st.scratch e.1/R))
    (st.MTr e.1+st.scratch e.1) (st.colB e.1+e.2*db)
  exact ⟨h'.a_eq,h'.P_eq,h'.norm_eq,h'.leaves,h'.tree_inv⟩

-- Sketch: Five unit operations, two regularizer requests and one
-- price patch. The final scratch clear is a single indexed write.
theorem neighborM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (db R zero : V) (st : State V N p q) (e : Fin p × V) (hCost : ℕ) :
    (neighborM d db R zero st e).Within (opFee hCost)
      (18+2*hCost+8*(Nat.log 2 (p+q+p)+2)) := by
  unfold neighborM
  let T := 13+8*(Nat.log 2 (p+q+p)+2)
  refine ask_then_within (n := 4+2*hCost+T) (by unfold T; simp [opFee] <;> omega) ?_
  intro mnew
  refine ask_then_within (n := 3+2*hCost+T) (by simp [opFee] <;> omega) ?_
  intro cb
  refine ask_then_within (n := 2+2*hCost+T) (by simp [opFee] <;> omega) ?_
  intro bnew
  refine ask_then_within (n := 2+hCost+T) (by simp [opFee] <;> omega) ?_
  intro hv
  refine ask_then_within (n := 1+hCost+T) (by simp [opFee] <;> omega) ?_
  intro frac
  refine ask_then_within (n := hCost+T) (by simp [opFee] <;> omega) ?_
  intro arg
  refine ask_then_within (n := T) (by simp [opFee] <;> omega) ?_
  intro vnew
  exact (writePriceM_within d st e.1 vnew mnew bnew hCost).bind (m := 0) fun _ =>
    Method.within_pure _ _

/-- Iterate over the actual unique neighbor list. -/
def neighborsM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (db R zero : V) (es : Entries V (Fin p)) (st : State V N p q) :
    Method (OpRet V) (State V N p q) :=
  es.foldlM (neighborM d db R zero) st

/-- Pointwise result of processing any distinct list of neighbors.
The remaining columns have their original cached values. -/
structure NeighborsRep (S : SaddleSystem) (st out : State ℝ S.N S.p S.q)
    (es : Entries ℝ (Fin S.p)) (m : Fin S.p → ℝ) (db R : ℝ) : Prop where
  localRep : LocalRep S out
  r_eq : out.r = st.r
  b_eq : out.b = st.b
  v_eq : ∀ j, out.v j = if j ∈ es.map Prod.fst then
    BlockFlow.Hinv (BlockFlow.H (st.v j) - st.scratch j/R) else st.v j
  MTr_eq : ∀ j, out.MTr j = if j ∈ es.map Prod.fst then
    st.MTr j+st.scratch j else st.MTr j
  colB_eq : ∀ j, out.colB j = if j ∈ es.map Prod.fst then
    st.colB j+m j*db else st.colB j
  scratch_eq : ∀ j, out.scratch j = if j ∈ es.map Prod.fst then 0 else st.scratch j

-- Sketch: Distinctness ensures that the next neighbor still has
-- its original price, cached terms and complete scratch contribution.
-- The induction accounts for every visited key exactly once.
theorem neighborsM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q} (hd : d.Rep S)
    (db R : ℝ) (es : Entries ℝ (Fin S.p)) (m : Fin S.p → ℝ)
    (hn : (es.map Prod.fst).Nodup) (hm : ∀ e ∈ es, e.2 = m e.1)
    (st : State ℝ S.N S.p S.q) (h : LocalRep S st) :
    NeighborsRep S st (evalExact (neighborsM d db R 0 es st)) es m db R := by
  induction es generalizing st with
  | nil =>
    exact ⟨h,rfl,rfl,by simp [neighborsM],by simp [neighborsM],
      by simp [neighborsM],by simp [neighborsM]⟩
  | cons e es ih =>
    let st' := neighborModel d db R 0 st e
    have hlocal := neighborModel_local hd h db R 0 e
    have hnodup : e.1 ∉ es.map Prod.fst ∧ (es.map Prod.fst).Nodup := by
      simpa using hn
    have htail := ih hnodup.2 (fun f hf => hm f (List.mem_cons_of_mem e hf)) st' hlocal
    have he := hm e (List.mem_cons_self)
    unfold neighborsM
    rw [List.foldlM_cons, evalExact_bind, neighborM_eval]
    change NeighborsRep S st (evalExact (neighborsM d db R 0 es st')) (e::es) m db R
    have hv (j : Fin S.p) : st'.v j = Function.update st.v e.1
        (BlockFlow.Hinv (BlockFlow.H (st.v e.1)-st.scratch e.1/R)) j := rfl
    have hM (j : Fin S.p) : st'.MTr j = Function.update st.MTr e.1 (st.MTr e.1+st.scratch e.1) j := rfl
    have hC (j : Fin S.p) : st'.colB j = Function.update st.colB e.1 (st.colB e.1+e.2*db) j := rfl
    have hs (j : Fin S.p) : st'.scratch j = Function.update st.scratch e.1 0 j := rfl
    refine ⟨htail.localRep, htail.r_eq, htail.b_eq, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [htail.v_eq, hv, hs]
      by_cases hj : j=e.1
      · subst j; simp [hnodup.1]
      · simp only [Function.update_of_ne hj,List.map_cons]
        by_cases ht : j ∈ es.map Prod.fst
        · have htc : j ∈ e.1 :: es.map Prod.fst := List.mem_cons_of_mem _ ht
          rw [if_pos ht, if_pos htc]
        · have htc : j ∉ e.1 :: es.map Prod.fst := fun h => (List.mem_cons.mp h).elim hj ht
          rw [if_neg ht, if_neg htc]
    · intro j
      rw [htail.MTr_eq, hM, hs]
      by_cases hj : j=e.1
      · subst j; simp [hnodup.1]
      · simp only [Function.update_of_ne hj,List.map_cons]
        by_cases ht : j ∈ es.map Prod.fst
        · have htc : j ∈ e.1 :: es.map Prod.fst := List.mem_cons_of_mem _ ht
          rw [if_pos ht, if_pos htc]
        · have htc : j ∉ e.1 :: es.map Prod.fst := fun h => (List.mem_cons.mp h).elim hj ht
          rw [if_neg ht, if_neg htc]
    · intro j
      rw [htail.colB_eq, hC, he]
      by_cases hj : j=e.1
      · subst j; simp [hnodup.1]
      · simp only [Function.update_of_ne hj,List.map_cons]
        by_cases ht : j ∈ es.map Prod.fst
        · have htc : j ∈ e.1 :: es.map Prod.fst := List.mem_cons_of_mem _ ht
          rw [if_pos ht, if_pos htc]
        · have htc : j ∉ e.1 :: es.map Prod.fst := fun h => (List.mem_cons.mp h).elim hj ht
          rw [if_neg ht, if_neg htc]
    · intro j
      rw [htail.scratch_eq, hs]
      by_cases hj : j=e.1
      · subst j; simp [hnodup.1]
      · simp only [Function.update_of_ne hj,List.map_cons]
        by_cases ht : j ∈ es.map Prod.fst
        · have htc : j ∈ e.1 :: es.map Prod.fst := List.mem_cons_of_mem _ ht
          rw [if_pos ht, if_pos htc]
        · have htc : j ∉ e.1 :: es.map Prod.fst := fun h => (List.mem_cons.mp h).elim hj ht
          rw [if_neg ht, if_neg htc]

-- Sketch: Every stored neighbor incurs one fixed price-patch allowance.
theorem neighborsM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (db R zero : V) (es : Entries V (Fin p)) (st : State V N p q) (hCost : ℕ) :
    (neighborsM d db R zero es st).Within (opFee hCost)
      (es.length*(18+2*hCost+8*(Nat.log 2 (p+q+p)+2))) := by
  unfold neighborsM
  refine (Method.Within.foldlM (fun (_ : Fin p × V) => 18+2*hCost+8*(Nat.log 2 (p+q+p)+2))
    (fun a e => neighborM_within d db R zero a e hCost) st es).mono ?_
  simp

end BlockFlow.Ipm.Nonlinear.Cache
