import BlockFlow.Ipm.Nonlinear.Cache.Work

/-!
# Sparse local block-equation preparation

Predict each distinct incident price once, then compute the
matrix-vector term on each member row. The local right-hand side
is returned as a list in block-member order. The prediction scratch
can be restored by clearing exactly those same incident prices.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem Finset

/-- Cache the predicted values at the actual neighboring prices. -/
def predictionsM {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (es : Entries V (Fin p)) (acc : Fin p → V) :
    Method (OpRet V) (Fin p → V) :=
  es.foldlM (fun a e => do
    let p ← predictM d st e.1
    pure (Function.update a e.1 p)) acc

-- Sketch: A pointwise prediction is computed at every visited key;
-- the other accumulated coordinates retain their original values.
theorem predictionsM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (es : Entries ℝ (Fin S.p)) (acc : Fin S.p → ℝ) (j : Fin S.p) :
    evalExact (predictionsM d st es acc) j =
      if j ∈ es.map Prod.fst then S.predict r v j else acc j := by
  induction es generalizing acc with
  | nil => simp [predictionsM, List.foldlM]
  | cons e es ih =>
    unfold predictionsM at *
    rw [List.foldlM_cons, evalExact_bind]
    simp only [evalExact_bind, evalExact_pure, predictM_spec hd h]
    rw [ih]
    by_cases he : j=e.1
    · subst j; simp
    · simp only [Function.update_of_ne he, List.map_cons]
      by_cases ht : j ∈ es.map Prod.fst
      · have hc : j ∈ e.1 :: es.map Prod.fst := List.mem_cons_of_mem _ ht
        rw [if_pos ht, if_pos hc]
      · have hc : j ∉ e.1 :: es.map Prod.fst := fun hm => (List.mem_cons.mp hm).elim he ht
        rw [if_neg ht, if_neg hc]

-- Sketch: One cached prediction per stored neighbor, independent of
-- the width of the individual primal rows.
theorem predictionsM_within {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (es : Entries V (Fin p)) (acc : Fin p → V) (hCost : ℕ) :
    (predictionsM d st es acc).Within (opFee hCost) (es.length*(5+2*hCost)) := by
  unfold predictionsM
  refine (Method.Within.foldlM (fun (_ : Fin p × V) => 5+2*hCost) ?_ acc es).mono ?_
  · intro a e
    exact (predictM_within d st e.1 hCost).bind (m := 0) fun _ => Method.within_pure _ _
  · simp

/-- Clear precisely the keys of the prediction scratch. This is
ordinary array bookkeeping, with one write per stored key. -/
def clearScratch {V : Type} {p : ℕ} (es : Entries V (Fin p)) (zero : V) (a : Fin p → V) :
    Fin p → V :=
  es.foldl (fun acc e => Function.update acc e.1 zero) a

-- Sketch: A visited key is set to zero, and unvisited entries are unchanged.
theorem clearScratch_value {V : Type} {p : ℕ}
    (es : Entries V (Fin p)) (zero : V) (a : Fin p → V) (j : Fin p) :
    clearScratch es zero a j = if j ∈ es.map Prod.fst then zero else a j := by
  induction es generalizing a with
  | nil => simp [clearScratch]
  | cons e es ih =>
    unfold clearScratch at *
    rw [List.foldl_cons, ih]
    by_cases he : j=e.1
    · subst j; simp
    · simp only [Function.update_of_ne he, List.map_cons]
      by_cases ht : j ∈ es.map Prod.fst
      · rw [if_pos ht, if_pos (List.mem_cons_of_mem _ ht)]
      · have hc : j ∉ e.1 :: es.map Prod.fst := fun hm => (List.mem_cons.mp hm).elim he ht
        rw [if_neg ht, if_neg hc]

/-- Compute the right-hand side of equation (6) on a single primal row. -/
def rhsEntryM {V : Type} {N p q : ℕ} (d : Data V N p q) (st : State V N p q)
    (pred : Fin p → V) (R zero : V) (c : Fin N) : Method (OpRet V) V := do
  let mv ← weightedSumM (d.rows c) pred zero
  let h ← Method.ask (R := OpRet V) (.H (st.r c))
  let mh ← Method.ask (R := OpRet V) (.mul d.mu h)
  let num ← Method.ask (R := OpRet V) (.sub mv mh)
  let frac ← Method.ask (R := OpRet V) (.div num R)
  Method.ask (R := OpRet V) (.add h frac)

-- Sketch: Every nonzero entry of this member's row is a neighbor
-- of the selected block. Its prediction is therefore available.
theorem rhsEntryM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (i : Fin S.q) (pred : Fin S.p → ℝ) (R : ℝ)
    (hp : ∀ j ∈ (d.neighbors i).map Prod.fst, pred j = S.predict r v j)
    (c : Fin S.N) (hc : c ∈ d.members i) :
    evalExact (rhsEntryM d st pred R 0 c) =
      BlockFlow.H (r c) + (S.Mv (S.predict r v) c - S.mu*BlockFlow.H (r c))/R := by
  have hmv : evalExact (weightedSumM (d.rows c) pred 0) = S.Mv (S.predict r v) c := by
    rw [weightedSumM_spec (hd.rows c)]
    unfold Mv
    apply sum_congr rfl
    intro j _
    by_cases hM : S.M c j=0
    · simp [hM]
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp (((hd.rows c).keys j).mpr hM)
      have hne := hd.row_neighbor hc he
      rw [heq] at hne
      rw [hp j hne]
  simp only [rhsEntryM, evalExact_bind, evalExact_ask, evalOp]
  change BlockFlow.H (st.r c) +
    (evalExact (weightedSumM (d.rows c) pred 0) - d.mu*BlockFlow.H (st.r c))/R = _
  rw [hmv,h.r_eq,hd.mu]

-- Sketch: The sparse dot product and four arithmetic operations,
-- plus a single H evaluation, constitute the right-hand side bill.
theorem rhsEntryM_within {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (pred : Fin p → V) (R zero : V) (c : Fin N) (hCost : ℕ) :
    (rhsEntryM d st pred R zero c).Within (opFee hCost) (2*(d.rows c).length+4+hCost) := by
  unfold rhsEntryM
  refine ((weightedSumM_within (d.rows c) pred zero hCost).bind (m := 4+hCost) ?_).mono (by omega)
  intro mv
  refine ask_then_within (n := 4) (by simp [opFee] <;> omega) ?_
  intro h
  refine ask_then_within (n := 3) (by simp [opFee]) ?_
  intro mh
  refine ask_then_within (n := 2) (by simp [opFee]) ?_
  intro num
  refine ask_then_within (n := 1) (by simp [opFee]) ?_
  intro frac
  exact Method.within_ask (R := OpRet V) (.add h frac) (opFee hCost)

/-- Compute block RHS values in the represented member order. -/
def rhsListM {V : Type} {N p q : ℕ} (d : Data V N p q) (st : State V N p q)
    (pred : Fin p → V) (R zero : V) : List (Fin N) → Method (OpRet V) (List (Fin N × V))
  | [] => pure []
  | c::cs => do
      let val ← rhsEntryM d st pred R zero c
      let rest ← rhsListM d st pred R zero cs
      pure ((c,val)::rest)

-- Sketch: Exact execution preserves the order and computes the RHS
-- for each member of the block.
theorem rhsListM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (i : Fin S.q) (pred : Fin S.p → ℝ) (R : ℝ)
    (hp : ∀ j ∈ (d.neighbors i).map Prod.fst, pred j = S.predict r v j)
    (cs : List (Fin S.N)) (hc : ∀ c ∈ cs, c ∈ d.members i) :
    evalExact (rhsListM d st pred R 0 cs) =
      cs.map (fun c => (c, BlockFlow.H (r c) +
        (S.Mv (S.predict r v) c - S.mu*BlockFlow.H (r c))/R)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [rhsListM, evalExact_bind, evalExact_pure, List.map_cons,
      rhsEntryM_spec hd h i pred R hp c (hc c List.mem_cons_self)]
    rw [ih (fun c hmem => hc c (List.mem_cons_of_mem _ hmem))]

-- Sketch: Charge each stored member row and its fixed arithmetic.
theorem rhsListM_within {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (pred : Fin p → V) (R zero : V)
    (cs : List (Fin N)) (hCost : ℕ) :
    (rhsListM d st pred R zero cs).Within (opFee hCost)
      ((cs.map fun c => 2*(d.rows c).length+4+hCost).sum) := by
  induction cs with
  | nil => exact Method.within_pure _ _
  | cons c cs ih =>
    simp only [rhsListM, List.map_cons, List.sum_cons]
    exact (rhsEntryM_within d st pred R zero c hCost).bind fun val =>
      ih.bind (m := 0) fun rest => Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Cache
