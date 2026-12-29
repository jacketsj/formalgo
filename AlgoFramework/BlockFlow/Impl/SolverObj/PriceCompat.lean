import BlockFlow.Impl.SolverData

/-!
# L2b: the price step on the solver state (task L2b)

`priceM` (yours) performs `v_j ← v̂_j` (`priceStep`) on the representation of L2a: compute
`v̂_j = Hinv(H(v_j) − (g_j + (Mᵀr)_j + µ H(v_j)) / P_j)` from the maintained fields, then update
`v_j`, `a_j`, `P_j`, the price leaf `j` and the column leaf `j` (two sampler `set`s through
`Impl.sumTree`), and the norm. Generic over the opaque scalar type (D12).

Frozen statements; `priceM` is yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

/-! ### Helper lemmas for the implementation -/

lemma sumTree_set_tree_PriceCompat (S : SaddleSystem) (n : ℕ) (i : Fin n) (x : ℝ)
    (a : SumTreeState ℝ n) (hinv : STTreeInv n a.weights a.tree) :
    ((sdLift (N := S.N) ((sumTree ℝ n).update (.set i x) a)).link (exactL S)).Ensures
      (fun res => res.2.weights = Function.update a.weights i x ∧
        STTreeInv n (Function.update a.weights i x) res.2.tree) := by
  rw [sdLift_link_ensures]
  let p : Method (OpRet ℝ) (SResp ℝ n × SumTreeState ℝ n) :=
    (sumTree ℝ n).update (.set i x) a
  let g : Method.Reduction (fun q : OpQ ℝ => OpR q) (LR S) :=
    fun q => Method.ask (R := LR S) (.inl q)
  have heq : p.link (fun q => exactL S (Sum.inl q)) = (p.link exact).link g :=
    (Method.link_link p exact g).symm
  change (p.link (fun q => exactL S (Sum.inl q))).Ensures _
  rw [heq]
  refine Method.Ensures.link ?_ g
  dsimp only [p]
  simp only [sumTree]
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_rebuild n (stUpdateNode a.tree (STLevels n) i.val x)
    (STLevels n - 1) (i.val / 2)).weaken ?_
  intro tree2 htree2
  rw [htree2]
  rw [link_pure_ensures]
  exact ⟨rfl, STTreeInv_modelRebuild_set n a.weights a.tree hinv i x⟩

lemma sumTree_set_within {V : Type} [Inhabited V] {N p q : ℕ}
    (i : Fin (nLeaves p q)) (x : V)
    (a : SumTreeState V (nLeaves p q)) (hCost fCost : ℕ) :
    (sdLift (N := N) ((sumTree V (nLeaves p q)).update (.set i x) a)).Within
      (lFee hCost fCost) (sFee p q) := by
  have hst := sumTree_within V (nLeaves p q) hCost (.set i x) a
  have h' := sdLift_within (N := N) hCost fCost _ hst
  simpa [sFee, samplerFee] using h'

lemma sum_abs_update {p : ℕ} (v : Fin p → ℝ) (j : Fin p) (x : ℝ) :
    (∑ k, |Function.update v j x k|) =
      (∑ k, |v k|) - |v j| + |x| := by
  have hfun : (fun k => |Function.update v j x k|) =
      Function.update (fun k => |v k|) j |x| := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update, hk]
  rw [hfun]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  ring

lemma leafWeight_update_price_col (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) (vhat : ℝ) :
    Function.update
      (Function.update (S.leafWeight r v)
        (Fin.castAdd S.p (Fin.castAdd S.q j))
        (S.priceRate r (Function.update v j vhat) j))
      (Fin.natAdd (S.p + S.q) j)
      (200 * S.aCoef (Function.update v j vhat) j * S.colTotal j)
    = S.leafWeight r (Function.update v j vhat) := by
  funext k
  refine Fin.addCases (motive := fun k =>
    Function.update
      (Function.update (S.leafWeight r v)
        (Fin.castAdd S.p (Fin.castAdd S.q j))
        (S.priceRate r (Function.update v j vhat) j))
      (Fin.natAdd (S.p + S.q) j)
      (200 * S.aCoef (Function.update v j vhat) j * S.colTotal j) k
    = S.leafWeight r (Function.update v j vhat) k) ?_ ?_ k
  · intro l
    refine Fin.addCases (motive := fun l =>
      Function.update
        (Function.update (S.leafWeight r v)
          (Fin.castAdd S.p (Fin.castAdd S.q j))
          (S.priceRate r (Function.update v j vhat) j))
        (Fin.natAdd (S.p + S.q) j)
        (200 * S.aCoef (Function.update v j vhat) j * S.colTotal j)
        (Fin.castAdd S.p l)
      = S.leafWeight r (Function.update v j vhat) (Fin.castAdd S.p l)) ?_ ?_ l
    · intro j'
      simp only [SaddleSystem.leafWeight, Fin.addCases_left]
      by_cases hjj : j' = j
      · subst j'
        have hne : (Fin.castAdd S.p (Fin.castAdd S.q j) : Fin (S.p + S.q + S.p)) ≠
            Fin.natAdd (S.p + S.q) j := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.castAdd, Fin.natAdd] at hv
          have hj := j.isLt
          omega
        rw [Function.update_of_ne hne]
        simp
      · have hprice_ne : (Fin.castAdd S.p (Fin.castAdd S.q j') : Fin (S.p + S.q + S.p)) ≠
            (Fin.castAdd S.p (Fin.castAdd S.q j) : Fin (S.p + S.q + S.p)) := by
          intro h
          exact hjj (Fin.castAdd_inj.mp (Fin.castAdd_inj.mp h))
        have hcol_ne : (Fin.castAdd S.p (Fin.castAdd S.q j') : Fin (S.p + S.q + S.p)) ≠
            (Fin.natAdd (S.p + S.q) j : Fin (S.p + S.q + S.p)) := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.castAdd, Fin.natAdd] at hv
          have hj := j.isLt
          omega
        rw [Function.update_of_ne hcol_ne, Function.update_of_ne hprice_ne]
        simp only [SaddleSystem.leafWeight, Fin.addCases_left]
        unfold SaddleSystem.priceRate SaddleSystem.aCoef
        simp only [Function.update_of_ne hjj]
    · intro i
      simp only [SaddleSystem.leafWeight, Fin.addCases_left, Fin.addCases_right]
      have hprice_ne : (Fin.castAdd S.p (Fin.natAdd S.p i) : Fin (S.p + S.q + S.p)) ≠
          (Fin.castAdd S.p (Fin.castAdd S.q j) : Fin (S.p + S.q + S.p)) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.castAdd, Fin.natAdd] at hv
        have hi := i.isLt
        have hj := j.isLt
        omega
      have hcol_ne : (Fin.castAdd S.p (Fin.natAdd S.p i) : Fin (S.p + S.q + S.p)) ≠
          (Fin.natAdd (S.p + S.q) j : Fin (S.p + S.q + S.p)) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.castAdd, Fin.natAdd] at hv
        have hi := i.isLt
        have hj := j.isLt
        omega
      rw [Function.update_of_ne hcol_ne, Function.update_of_ne hprice_ne]
      simp only [SaddleSystem.leafWeight, Fin.addCases_left, Fin.addCases_right]
  · intro j'
    simp only [SaddleSystem.leafWeight, Fin.addCases_right]
    by_cases hjj : j' = j
    · subst j'
      simp
    · have hcol_ne : (Fin.natAdd (S.p + S.q) j' : Fin (S.p + S.q + S.p)) ≠
          (Fin.natAdd (S.p + S.q) j : Fin (S.p + S.q + S.p)) := by
        intro h
        exact hjj ((Fin.natAdd_inj (S.p + S.q)).mp h)
      have hprice_ne : (Fin.natAdd (S.p + S.q) j' : Fin (S.p + S.q + S.p)) ≠
          (Fin.castAdd S.p (Fin.castAdd S.q j) : Fin (S.p + S.q + S.p)) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.castAdd, Fin.natAdd] at hv
        have hj := j.isLt
        omega
      rw [Function.update_of_ne hcol_ne, Function.update_of_ne hprice_ne]
      simp only [SaddleSystem.leafWeight, Fin.addCases_right]
      unfold SaddleSystem.aCoef
      simp only [Function.update_of_ne hjj]

/-- Compute the predicted price `v̂_j` from the maintained fields. -/
def pricePredM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (j : Fin p) : Method (LRet V N) V := do
  let h ← Method.ask (R := LRet V N) (.inl (.H (st.v j)))
  let gM ← Method.ask (R := LRet V N) (.inl (.add (d.g j) (st.MTr j)))
  let muH ← Method.ask (R := LRet V N) (.inl (.mul d.mu h))
  let res ← Method.ask (R := LRet V N) (.inl (.add gM muH))
  let Pj := st.tree.weights (Fin.castAdd p (Fin.castAdd q j))
  let quotv ← Method.ask (R := LRet V N) (.inl (.div res Pj))
  let target ← Method.ask (R := LRet V N) (.inl (.sub h quotv))
  Method.ask (R := LRet V N) (.inl (.Hinv target))

lemma pricePredM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s) (j : Fin S.p) :
    ((pricePredM d st j).link (exactL S)).Ensures (fun x => x = S.predict s.1 s.2 j) := by
  obtain ⟨hblk, hcoord, hrowInj, hrowSup, hrowVal, hcolInj, hcolSup, hcolPre, hg, hF0, hlo,
    hmu, _⟩ := hd
  obtain ⟨hr, hv, hMTr, hcolB, hnorm, hweights, htreeInv⟩ := h
  unfold pricePredM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.H (st.v j)) _ ?_
  intro zh
  dsimp only [opRval]
  have hh : zh.val = H (st.v j) := zh.property
  refine exactL_inl_of S (.add (d.g j) (st.MTr j)) _ ?_
  intro zgm
  dsimp only [opRval]
  have hgm : zgm.val = d.g j + st.MTr j := zgm.property
  refine exactL_inl_of S (.mul d.mu zh.val) _ ?_
  intro zmu
  dsimp only [opRval]
  have hmuval : zmu.val = d.mu * zh.val := zmu.property
  refine exactL_inl_of S (.add zgm.val zmu.val) _ ?_
  intro zres
  dsimp only [opRval]
  have hres : zres.val = zgm.val + zmu.val := zres.property
  let Pj := st.tree.weights (Fin.castAdd S.p (Fin.castAdd S.q j))
  have hPj : Pj = S.priceRate s.1 s.2 j := by
    dsimp only [Pj]
    rw [hweights]
    simp only [SaddleSystem.leafWeight, Fin.addCases_left]
  refine exactL_inl_of S (.div zres.val Pj) _ ?_
  intro zdiv
  dsimp only [opRval]
  have hdiv : zdiv.val = zres.val / Pj := zdiv.property
  refine exactL_inl_of S (.sub zh.val zdiv.val) _ ?_
  intro zsub
  dsimp only [opRval]
  have hsub : zsub.val = zh.val - zdiv.val := zsub.property
  refine exactL_inl_of S (.Hinv zsub.val) _ ?_
  intro zhv
  dsimp only [opRval]
  rw [zhv.property]
  unfold SaddleSystem.predict
  congr 1
  rw [hsub, hdiv, hres, hmuval, hgm, hh, hPj]
  rw [show st.v j = s.2 j from congrFun hv j, hg j, hmu, show st.MTr j = S.MT s.1 j from
    congrFun hMTr j]
  unfold SaddleSystem.priceResidual SaddleSystem.MT
  ring

lemma pricePredM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (j : Fin p) (hCost fCost : ℕ) :
    (pricePredM d st j).Within (lFee hCost fCost) (2 * hCost + 5) := by
  unfold pricePredM
  rw [show 2 * hCost + 5 =
      lFee hCost fCost (Sum.inl (.H (st.v j)) : LQ V N) + (hCost + 5) by
    simp only [lFee, opFee] <;> omega]
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.H (st.v j)) : LQ V N)) (lFee hCost fCost)).bind
    (m := hCost + 5) ?_
  intro h
  rw [show hCost + 5 =
      lFee hCost fCost (Sum.inl (.add (d.g j) (st.MTr j)) : LQ V N) + (hCost + 4) by
    simp only [lFee, opFee] <;> omega]
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.add (d.g j) (st.MTr j)) : LQ V N)) (lFee hCost fCost)).bind
    (m := hCost + 4) ?_
  intro gM
  rw [show hCost + 4 =
      lFee hCost fCost (Sum.inl (.mul d.mu h) : LQ V N) + (hCost + 3) by
    simp only [lFee, opFee] <;> omega]
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.mul d.mu h) : LQ V N)) (lFee hCost fCost)).bind
    (m := hCost + 3) ?_
  intro muH
  rw [show hCost + 3 =
      lFee hCost fCost (Sum.inl (.add gM muH) : LQ V N) + (hCost + 2) by
    simp only [lFee, opFee] <;> omega]
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.add gM muH) : LQ V N)) (lFee hCost fCost)).bind
    (m := hCost + 2) ?_
  intro res
  rw [show hCost + 2 =
      lFee hCost fCost (Sum.inl (.div res
        (st.tree.weights (Fin.castAdd p (Fin.castAdd q j)))) : LQ V N) + (hCost + 1) by
    simp only [lFee, opFee] <;> omega]
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.div res
      (st.tree.weights (Fin.castAdd p (Fin.castAdd q j)))) : LQ V N))
    (lFee hCost fCost)).bind (m := hCost + 1) ?_
  intro quotv
  rw [show hCost + 1 =
      lFee hCost fCost (Sum.inl (.sub h quotv) : LQ V N) + hCost by
    simp only [lFee, opFee] <;> omega]
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.sub h quotv) : LQ V N)) (lFee hCost fCost)).bind
    (m := hCost) ?_
  intro target
  have hlast := Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.Hinv target) : LQ V N)) (lFee hCost fCost)
  simpa [lFee, opFee, LRet, OpRet] using hlast

/-- The price step (yours). -/
def priceM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (j : Fin p) : Method (LRet V N) (SolverSt V N p q) := do
  let vhat ← pricePredM d st j
  let one ← Method.ask (R := LRet V N) (.inl (.const 1))
  let ag ← Method.ask (R := LRet V N) (.inl (.abs (d.g j)))
  let av ← Method.ask (R := LRet V N) (.inl (.abs vhat))
  let av1 ← Method.ask (R := LRet V N) (.inl (.add av one))
  let s1 ← Method.ask (R := LRet V N) (.inl (.add av1 ag))
  let s2 ← Method.ask (R := LRet V N) (.inl (.add s1 (st.colB j)))
  let c200 ← Method.ask (R := LRet V N) (.inl (.const 200))
  let Pnew ← Method.ask (R := LRet V N) (.inl (.mul c200 s2))
  let Tj := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
  let aT ← Method.ask (R := LRet V N) (.inl (.mul av1 Tj))
  let Cnew ← Method.ask (R := LRet V N) (.inl (.mul c200 aT))
  let oldAbsV ← Method.ask (R := LRet V N) (.inl (.abs (st.v j)))
  let norm1 ← Method.ask (R := LRet V N) (.inl (.sub st.norm oldAbsV))
  let newNorm ← Method.ask (R := LRet V N) (.inl (.add norm1 av))
  let obj := sumTree V (nLeaves p q)
  let priceIdx : Fin (nLeaves p q) := Fin.castAdd p (Fin.castAdd q j)
  let colIdx : Fin (nLeaves p q) := Fin.natAdd (p + q) j
  let r1 ← sdLift (obj.update (.set priceIdx Pnew) st.tree)
  let r2 ← sdLift (obj.update (.set colIdx Cnew) r1.2)
  pure
    { r := st.r
      v := Function.update st.v j vhat
      MTr := st.MTr
      colB := st.colB
      norm := newNorm
      tree := r2.2 }

theorem priceM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s) (j : Fin S.p) :
    ((priceM d st j).link (exactL S)).Ensures
      (fun st' => RepSt S d st' (S.priceStep s.1 s.2 j)) := by
  have hd0 := hd
  have h0 := h
  obtain ⟨hblk, hcoord, hrowInj, hrowSup, hrowVal, hcolInj, hcolSup, hcolPre, hg, hF0, hlo,
    hmu, _⟩ := hd
  obtain ⟨hr, hv, hMTr, hcolB, hnorm, hweights, htreeInv⟩ := h
  unfold priceM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine (pricePredM_spec S d hd0 st s h0 j).weaken ?_
  intro vhat hvhat
  refine exactL_inl_of S (.const 1) _ ?_
  intro z1
  dsimp only [opRval]
  have h1 : z1.val = (1 : ℝ) := by simpa using z1.property
  refine exactL_inl_of S (.abs (d.g j)) _ ?_
  intro zag
  dsimp only [opRval]
  have hag : zag.val = |d.g j| := zag.property
  refine exactL_inl_of S (.abs vhat) _ ?_
  intro zav
  dsimp only [opRval]
  have hav : zav.val = |vhat| := zav.property
  refine exactL_inl_of S (.add zav.val z1.val) _ ?_
  intro zav1
  dsimp only [opRval]
  have hav1 : zav1.val = zav.val + z1.val := zav1.property
  refine exactL_inl_of S (.add zav1.val zag.val) _ ?_
  intro zs1
  dsimp only [opRval]
  have hs1 : zs1.val = zav1.val + zag.val := zs1.property
  refine exactL_inl_of S (.add zs1.val (st.colB j)) _ ?_
  intro zs2
  dsimp only [opRval]
  have hs2 : zs2.val = zs1.val + st.colB j := zs2.property
  refine exactL_inl_of S (.const 200) _ ?_
  intro zc
  dsimp only [opRval]
  have hc : zc.val = (200 : ℝ) := by simpa using zc.property
  refine exactL_inl_of S (.mul zc.val zs2.val) _ ?_
  intro zP
  dsimp only [opRval]
  have hP : zP.val = zc.val * zs2.val := zP.property
  refine exactL_inl_of S
    (.mul zav1.val (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) _ ?_
  intro zaT
  dsimp only [opRval]
  have haT : zaT.val = zav1.val * d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ :=
    zaT.property
  refine exactL_inl_of S (.mul zc.val zaT.val) _ ?_
  intro zC
  dsimp only [opRval]
  have hC : zC.val = zc.val * zaT.val := zC.property
  refine exactL_inl_of S (.abs (st.v j)) _ ?_
  intro zabsv
  dsimp only [opRval]
  have habsv : zabsv.val = |st.v j| := zabsv.property
  refine exactL_inl_of S (.sub st.norm zabsv.val) _ ?_
  intro zn1
  dsimp only [opRval]
  have hn1 : zn1.val = st.norm - zabsv.val := zn1.property
  refine exactL_inl_of S (.add zn1.val zav.val) _ ?_
  intro zN
  dsimp only [opRval]
  have hN : zN.val = zn1.val + zav.val := zN.property
  have hcolBj : st.colB j = ∑ i, S.mBlock i j * S.bCoef s.1 i := congrFun hcolB j
  have hPnew : zP.val =
      S.priceRate s.1 (Function.update s.2 j (S.predict s.1 s.2 j)) j := by
    rw [hP, hc, hs2, hs1, hav1, h1, hav, hvhat, hag, hg j, hcolBj]
    unfold SaddleSystem.priceRate SaddleSystem.aCoef
    simp only [Function.update_self]
    ring
  have hCnew : zC.val =
      200 * S.aCoef (Function.update s.2 j (S.predict s.1 s.2 j)) j * S.colTotal j := by
    rw [hC, hc, haT, hav1, h1, hav, hvhat]
    rw [colPre_last_eq_colTotal S d hd0 j]
    unfold SaddleSystem.aCoef
    simp only [Function.update_self]
    ring
  have hNval : zN.val = (∑ c, |s.1 c|) +
      ∑ k, |Function.update s.2 j (S.predict s.1 s.2 j) k| := by
    rw [hN, hn1, habsv, hnorm, hv, hav, hvhat, sum_abs_update]
    ring
  refine (sumTree_set_tree_PriceCompat S (nLeaves S.p S.q)
    (Fin.castAdd S.p (Fin.castAdd S.q j)) zP.val st.tree htreeInv).weaken ?_
  intro r1 hr1
  have hinv1 : STTreeInv (nLeaves S.p S.q) r1.2.weights r1.2.tree := by
    rw [hr1.1]
    exact hr1.2
  refine (sumTree_set_tree_PriceCompat S (nLeaves S.p S.q)
    (Fin.natAdd (S.p + S.q) j) zC.val r1.2 hinv1).weaken ?_
  intro r2 hr2
  have hfinalW : r2.2.weights = Function.update
      (Function.update st.tree.weights (Fin.castAdd S.p (Fin.castAdd S.q j)) zP.val)
      (Fin.natAdd (S.p + S.q) j) zC.val := by
    rw [hr2.1, hr1.1]
  have hinv2 : STTreeInv (nLeaves S.p S.q) r2.2.weights r2.2.tree := by
    rw [hr2.1]
    exact hr2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SaddleSystem.priceStep]
    exact hr
  · simp only [SaddleSystem.priceStep]
    rw [hv, hvhat]
  · simpa [SaddleSystem.priceStep] using hMTr
  · simpa [SaddleSystem.priceStep] using hcolB
  · simp only [SaddleSystem.priceStep]
    exact hNval
  · simp only [SaddleSystem.priceStep]
    rw [hfinalW, hweights, hPnew, hCnew]
    exact leafWeight_update_price_col S s.1 s.2 j (S.predict s.1 s.2 j)
  · exact hinv2

theorem priceM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (j : Fin p) (hCost fCost : ℕ) :
    (priceM d st j).Within (lFee hCost fCost) (4 * hCost + 4 * sFee p q + 40) := by
  have hmain : (priceM d st j).Within (lFee hCost fCost)
      ((2 * hCost + 5) + (13 + 2 * sFee p q)) := by
    unfold priceM
    refine (pricePredM_within d st j hCost fCost).bind (m := 13 + 2 * sFee p q) ?_
    intro vhat
    rw [show 13 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.const 1) : LQ V N) + (12 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.const 1) : LQ V N)) (lFee hCost fCost)).bind
      (m := 12 + 2 * sFee p q) ?_
    intro one
    rw [show 12 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.abs (d.g j)) : LQ V N) + (11 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.abs (d.g j)) : LQ V N)) (lFee hCost fCost)).bind
      (m := 11 + 2 * sFee p q) ?_
    intro ag
    rw [show 11 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.abs vhat) : LQ V N) + (10 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.abs vhat) : LQ V N)) (lFee hCost fCost)).bind
      (m := 10 + 2 * sFee p q) ?_
    intro av
    rw [show 10 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.add av one) : LQ V N) + (9 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.add av one) : LQ V N)) (lFee hCost fCost)).bind
      (m := 9 + 2 * sFee p q) ?_
    intro av1
    rw [show 9 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.add av1 ag) : LQ V N) + (8 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.add av1 ag) : LQ V N)) (lFee hCost fCost)).bind
      (m := 8 + 2 * sFee p q) ?_
    intro s1
    rw [show 8 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.add s1 (st.colB j)) : LQ V N) + (7 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.add s1 (st.colB j)) : LQ V N)) (lFee hCost fCost)).bind
      (m := 7 + 2 * sFee p q) ?_
    intro s2
    rw [show 7 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.const 200) : LQ V N) + (6 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.const 200) : LQ V N)) (lFee hCost fCost)).bind
      (m := 6 + 2 * sFee p q) ?_
    intro c200
    rw [show 6 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.mul c200 s2) : LQ V N) + (5 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.mul c200 s2) : LQ V N)) (lFee hCost fCost)).bind
      (m := 5 + 2 * sFee p q) ?_
    intro Pnew
    rw [show 5 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.mul av1
          (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) : LQ V N) +
          (4 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.mul av1
        (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) : LQ V N))
      (lFee hCost fCost)).bind (m := 4 + 2 * sFee p q) ?_
    intro aT
    rw [show 4 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.mul c200 aT) : LQ V N) + (3 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.mul c200 aT) : LQ V N)) (lFee hCost fCost)).bind
      (m := 3 + 2 * sFee p q) ?_
    intro Cnew
    rw [show 3 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.abs (st.v j)) : LQ V N) + (2 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.abs (st.v j)) : LQ V N)) (lFee hCost fCost)).bind
      (m := 2 + 2 * sFee p q) ?_
    intro oldAbsV
    rw [show 2 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.sub st.norm oldAbsV) : LQ V N) + (1 + 2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.sub st.norm oldAbsV) : LQ V N)) (lFee hCost fCost)).bind
      (m := 1 + 2 * sFee p q) ?_
    intro norm1
    rw [show 1 + 2 * sFee p q =
        lFee hCost fCost (Sum.inl (.add norm1 av) : LQ V N) + (2 * sFee p q) by
      simp only [lFee, opFee] <;> omega]
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.add norm1 av) : LQ V N)) (lFee hCost fCost)).bind
      (m := 2 * sFee p q) ?_
    intro newNorm
    rw [show 2 * sFee p q = sFee p q + sFee p q by omega]
    refine (sumTree_set_within (V := V) (N := N)
      (Fin.castAdd p (Fin.castAdd q j)) Pnew st.tree hCost fCost).bind
      (m := sFee p q) ?_
    intro r1
    refine (sumTree_set_within (V := V) (N := N)
      (Fin.natAdd (p + q) j) Cnew r1.2 hCost fCost).bind (m := 0) ?_
    intro r2
    exact Method.within_pure _ _
  refine hmain.mono ?_
  omega

end BlockFlow.Impl
