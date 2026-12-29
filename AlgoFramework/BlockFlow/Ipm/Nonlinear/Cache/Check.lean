import BlockFlow.Ipm.Nonlinear.Cache.CheckCells

/-!
# Complete nonlinear residual check

Scan all price cells once, then all block fibers. Each block's F
oracle is called once, and every primal coordinate is visited
in that block's local layout. This full check occurs at trial boundaries.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Finset

/-- Conjoin the boolean results of an explicit list traversal. -/
def allM {V A : Type} (f : A → Method (OpRet V) Bool) (xs : List A) : Method (OpRet V) Bool :=
  xs.foldlM (fun acc a => do let ok ← f a; pure (acc && ok)) true

-- Sketch: Preserve the conjunction of results of all visited elements.
theorem allM_eval {A : Type} (f : A → Method (OpRet ℝ) Bool) (xs : List A) :
    evalExact (allM f xs) = true ↔ ∀ a ∈ xs, evalExact (f a) = true := by
  have h : ∀ b : Bool, evalExact (xs.foldlM (fun acc a => do let ok ← f a; pure (acc && ok)) b) = true ↔
      b = true ∧ ∀ a ∈ xs, evalExact (f a) = true := by
    induction xs with
    | nil => intro b; simp
    | cons a xs ih =>
      intro b
      rw [List.foldlM_cons, evalExact_bind]
      simp only [evalExact_bind, evalExact_pure, ih, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨hb,ha⟩,ht⟩
        refine ⟨hb,fun x hx => ?_⟩
        rcases hx with rfl | hx
        · exact ha
        · exact ht x hx
      · rintro ⟨hb,ht⟩
        exact ⟨⟨hb,ht a (Or.inl rfl)⟩,fun x hx => ht x (Or.inr hx)⟩
  simpa [allM] using h true

-- Sketch: Every list element is charged once by the fold.
theorem allM_within {V A : Type} (f : A → Method (OpRet V) Bool) (xs : List A)
    (hCost : ℕ) (fee : A → ℕ) (hf : ∀ a, (f a).Within (opFee hCost) (fee a)) :
    (allM f xs).Within (opFee hCost) ((xs.map fee).sum) := by
  unfold allM
  exact Method.Within.foldlM fee (fun acc a => (hf a).bind (m := 0)
    (fun _ => Method.within_pure _ _)) true xs

/-- Check the primal coordinates of one block with one F call. -/
def blockCheckM {S : SaddleSystem} {i : Fin S.q} {V : Type}
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (η zero : V) : Method (OpRet V) Bool := do
  let fs ← FCall (fun c => st.r c.val)
  allM (fun j => match axis.symm j with
    | .inl _ => pure true
    | .inr c => primalCheckM d st η zero c.val (fs c)) (List.finRange (dim S i))

-- Sketch: Block locality identifies F, and the layout covers the members.
theorem blockCheckM_spec {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (h : st.Rep S r v) (axis : Layout S i)
    (FCall : BlockCall S i ℝ) (hF : FSpec S i FCall) (η : ℝ) :
    evalExact (blockCheckM d st axis FCall η 0) = true ↔
      ∀ c, S.blk c = i → |S.primalResidual r v c| ≤ η ∧ S.lo c < r c := by
  let x := pack S i r
  have hf : evalExact (FCall (fun c => st.r c.val)) = fun c => S.F r c.val := by
    rw [h.r_eq]
    have he : (fun c : Fiber S i => r c.val) = fun c => x (.inr c) := rfl
    rw [he,hF]
    funext c
    apply S.F_local
    intro a ha
    exact put_pack S i r ⟨a,ha.trans c.property⟩
  unfold blockCheckM
  rw [evalExact_bind,hf,allM_eval]
  constructor
  · intro hh c hc
    let a : Fiber S i := ⟨c,hc⟩
    have ht := hh (axis (.inr a)) (List.mem_finRange _)
    simpa only [Equiv.symm_apply_apply, primalCheckM_spec hd h] using ht
  · intro hh j hj
    cases he : axis.symm j with
    | inl a => rfl
    | inr c => exact (primalCheckM_spec hd h η c.val).mpr (hh c.val c.property)

-- Sketch: One F call and at most one sparse row computation per axis.
theorem blockCheckM_within {S : SaddleSystem} {i : Fin S.q} {V : Type}
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (η zero : V) (L hCost Ffee : ℕ)
    (hrow : ∀ c, (d.rows c).length ≤ L)
    (hF : ∀ x, (FCall x).Within (opFee hCost) Ffee) :
    (blockCheckM d st axis FCall η zero).Within (opFee hCost)
      (Ffee+dim S i*(2*L+6+hCost)) := by
  unfold blockCheckM
  refine (hF _).bind ?_
  intro fs
  refine (allM_within _ _ hCost (fun _ => 2*L+6+hCost) ?_).mono (by simp)
  intro j
  split
  · exact Method.within_pure _ _
  · rename_i c he
    exact (primalCheckM_within d st η zero c.val (fs c) hCost).mono (by have := hrow c.val; omega)

/-- Check every price and every block. -/
def checkM {S : SaddleSystem} {V : Type}
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V) (η : V) : Method (OpRet V) Bool := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let prices ← allM (priceCheckM d st η) (List.finRange S.p)
  let blocks ← allM (fun i => blockCheckM d st (axis i) (FCall i) η zero) (List.finRange S.q)
  pure (prices && blocks)

-- Sketch: Every primal coordinate lies in its unique block. Thus the
-- conjunction of all local checks is precisely the full residual test.
theorem checkM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    (hF : ∀ i, FSpec S i (FCall i)) (η : ℝ) :
    evalExact (checkM d st axis FCall η) = true ↔
      (∀ j, |S.priceResidual r v j| ≤ η) ∧ (∀ c, |S.primalResidual r v c| ≤ η) ∧ S.Dom r := by
  simp only [checkM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero,evalExact_pure,
    Bool.and_eq_true, allM_eval, List.mem_finRange, true_implies, priceCheckM_spec hd h,
    blockCheckM_spec hd h _ _ (hF _)]
  constructor
  · rintro ⟨hp,hb⟩
    exact ⟨hp,fun c => (hb (S.blk c) c rfl).1,fun c => (hb (S.blk c) c rfl).2⟩
  · rintro ⟨hp,hc,hdom⟩
    exact ⟨hp,fun i c hc' => ⟨hc c,hdom c⟩⟩

/-- Full trial-boundary fee. -/
def checkFee (S : SaddleSystem) (L hCost : ℕ) (Ffee : Fin S.q → ℕ) : ℕ :=
  1+S.p*(5+hCost)+∑ i, (Ffee i+dim S i*(2*L+6+hCost))

-- Sketch: Charge both scans and a single zero constant.
theorem checkM_within {S : SaddleSystem} {V : Type} (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V) (η : V)
    (L hCost : ℕ) (Ffee : Fin S.q → ℕ) (hrow : ∀ c, (d.rows c).length ≤ L)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Ffee i)) :
    (checkM d st axis FCall η).Within (opFee hCost) (checkFee S L hCost Ffee) := by
  unfold checkM checkFee
  let W := ∑ i, (Ffee i+dim S i*(2*L+6+hCost))
  refine ask_then_within (n := S.p*(5+hCost)+W) (by unfold W; simp [opFee] <;> omega) ?_
  intro zero
  have hp := (allM_within (priceCheckM d st η) (List.finRange S.p) hCost (fun _ => 5+hCost)
    (fun j => priceCheckM_within d st η j hCost)).mono (show _ ≤ S.p*(5+hCost) by simp)
  refine hp.bind (m := W) ?_
  intro prices
  have hb := allM_within (fun i => blockCheckM d st (axis i) (FCall i) η zero) (List.finRange S.q)
    hCost (fun i => Ffee i+dim S i*(2*L+6+hCost))
    (fun i => blockCheckM_within d st (axis i) (FCall i) η zero L hCost (Ffee i) hrow (hF i))
  have hsum : ((List.finRange S.q).map (fun i => Ffee i+dim S i*(2*L+6+hCost))).sum = W := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rw [hsum] at hb
  exact hb.bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Cache
