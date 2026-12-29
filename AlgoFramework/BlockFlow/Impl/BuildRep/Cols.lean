import BlockFlow.Impl.BuildSpec

/-!
# Correctness of `buildDataM`: columns (task L3r-Cols)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle Finset
open BlockFlow.Ipm.PriceRep


private lemma evalExact_eq_of_ensures {A : Type} (p : Method (OpRet ℝ) A) {a : A}
    (h : (p.link exact).Ensures (fun x => x = a)) : evalExact p = a :=
  evalExact_of_link h

private lemma evalExact_const (q : ℚ) : evalExact (l3a_const (V := ℝ) q) = (q : ℝ) :=
  evalExact_eq_of_ensures _ (l3a_const_spec q)

private lemma evalExact_const_zero : evalExact (l3a_const (V := ℝ) 0) = 0 := by
  rw [evalExact_const]; norm_num
private lemma evalExact_const_one : evalExact (l3a_const (V := ℝ) 1) = 1 := by
  rw [evalExact_const]; norm_num
private lemma evalExact_const_negOne : evalExact (l3a_const (V := ℝ) (-1)) = -1 := by
  rw [evalExact_const]; norm_num
private lemma evalExact_const_four : evalExact (l3a_const (V := ℝ) 4) = 4 := by
  rw [evalExact_const]; norm_num
private lemma evalExact_const_quarter : evalExact (l3a_const (V := ℝ) (1 / 4)) = (1 / 4 : ℝ) := by
  rw [evalExact_const]; norm_num

private lemma evalExact_add (a b : ℝ) : evalExact (l3a_add a b) = a + b :=
  evalExact_eq_of_ensures _ (l3a_add_spec a b)
private lemma evalExact_sub (a b : ℝ) : evalExact (l3a_sub a b) = a - b :=
  evalExact_eq_of_ensures _ (l3a_sub_spec a b)
private lemma evalExact_mul (a b : ℝ) : evalExact (l3a_mul a b) = a * b :=
  evalExact_eq_of_ensures _ (l3a_mul_spec a b)
private lemma evalExact_div (a b : ℝ) : evalExact (l3a_div a b) = a / b :=
  evalExact_eq_of_ensures _ (l3a_div_spec a b)
private lemma evalExact_abs (a : ℝ) : evalExact (l3a_abs a) = |a| :=
  evalExact_eq_of_ensures _ (l3a_abs_spec a)
private lemma evalExact_le (a b : ℝ) : evalExact (l3a_le a b) = decide (a ≤ b) :=
  evalExact_eq_of_ensures _ (l3a_le_spec a b)

private lemma evalExact_cond {A : Type} (b : Bool) (p : Method (OpRet ℝ) A) (x : A) :
    evalExact (l3a_cond b p x) = if b then evalExact p else x := by
  unfold l3a_cond
  by_cases h : b = true
  · simp [h]
  · have hb : b = false := by cases b <;> simp_all
    simp [hb]

private lemma evalExact_finArray {N : ℕ}
    (f : Fin N → Method (OpRet ℝ) ℝ) (F init : Fin N → ℝ)
    (hf : ∀ i, evalExact (f i) = F i) :
    evalExact (l3a_buildFinArray f init (List.finRange N)) = F := by
  apply evalExact_eq_of_ensures
  refine (l3a_buildFinArray_spec f F init ?_ (List.finRange N) (List.nodup_finRange N)).weaken ?_
  · intro i
    exact (link_exact_eval (f i)).weaken (fun z hz => by rw [hz, hf i])
  · intro arr harr
    funext i
    exact harr.1 i (List.mem_finRange i)

private lemma evalExact_cutLoop {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (zero : ℝ) (hzero : zero = 0) :
    ∀ (ks : List (Fin L))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      evalExact (l3a_cutLoop x resBal resCap zero ks rows cols gc) =
        List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks := by
  intro ks rows cols gc
  apply evalExact_eq_of_ensures
  refine (l3a_cutLoop_spec x resBal resCap zero hzero ks rows cols gc).weaken ?_
  intro out hout
  exact hout

private lemma evalExact_flowLoadLoop {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (zero four : ℝ) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)),
      evalExact (l3a_flowLoadLoop x zero four es rows cols) =
        (List.foldl (l3a_flowStepRow x zero four) rows es,
         List.foldl (l3a_flowStepCol x zero four) cols es) := by
  intro es rows cols
  apply evalExact_eq_of_ensures
  refine (l3a_flowLoadLoop_spec x zero four es rows cols).weaken ?_
  intro out hout
  exact Prod.ext hout.1 hout.2

private lemma evalExact_loadLoop {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four quarter : ℝ) (resLoad : Fin J → ℝ) :
    ∀ (js : List (Fin J))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      evalExact (l3a_loadLoop x four quarter resLoad js rows cols gc) =
        (List.foldl (l3a_loadStepRow x quarter) rows js,
         List.foldl (l3a_loadStepCol x quarter) cols js,
         List.foldl (l3a_loadStepG x four resLoad) gc js) := by
  intro js rows cols gc
  apply evalExact_eq_of_ensures
  refine (l3a_loadLoop_spec x four quarter resLoad js rows cols gc).weaken ?_
  intro out hout
  exact Prod.ext hout.1 (Prod.ext hout.2.1 hout.2.2)


private lemma evalExact_cutLoop0 {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (ks : List (Fin L))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) :
    evalExact (l3a_cutLoop x resBal resCap 0 ks rows cols gc) =
      List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks :=
  evalExact_cutLoop x resBal resCap 0 rfl ks rows cols gc

private lemma evalExact_flowLoadLoop04 {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)),
      evalExact (l3a_flowLoadLoop x 0 4 es rows cols) =
        (List.foldl (l3a_flowStepRow x 0 4) rows es,
         List.foldl (l3a_flowStepCol x 0 4) cols es) :=
  evalExact_flowLoadLoop x 0 4

private lemma evalExact_loadLoop4 {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resLoad : Fin J → ℝ) :
    ∀ (js : List (Fin J))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      evalExact (l3a_loadLoop x 4 (1/4) resLoad js rows cols gc) =
        (List.foldl (l3a_loadStepRow x (1/4)) rows js,
         List.foldl (l3a_loadStepCol x (1/4)) cols js,
         List.foldl (l3a_loadStepG x 4 resLoad) gc js) :=
  evalExact_loadLoop x 4 (1/4) resLoad



private lemma l3r_foldl_update {α β : Type} {p : ℕ}
    (l : List α) (key : α → Fin p) (upd : α → List β)
    (cols : Fin p → List β) (j : Fin p) :
    (l.foldl (fun cols i => Function.update cols (key i) (cols (key i) ++ upd i)) cols) j =
      cols j ++ (l.filter (fun i => key i = j)).flatMap upd := by
  induction l generalizing cols with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.filter_cons]
      by_cases h : key a = j
      · simp only [h, decide_true, if_true, List.flatMap_cons, Function.update_self]
        rw [ih (Function.update cols j (cols j ++ upd a))]
        simp only [Function.update_self]
        rw [List.append_assoc]
      · have hdec : decide (key a = j) = false := by simp [h]
        simp only [hdec, Bool.false_eq_true, if_false]
        have hupd : Function.update cols (key a) (cols (key a) ++ upd a) j = cols j := by
          rw [Function.update_of_ne (fun hj => h hj.symm)]
        rw [ih (Function.update cols (key a) (cols (key a) ++ upd a))]
        rw [hupd]

private lemma l3r_filter_eq_singleton {α : Type} {p : α → Bool} {l : List α} {i : α}
    (hnd : l.Nodup) (hi : i ∈ l) (h : ∀ x ∈ l, (p x = true ↔ x = i)) :
    l.filter p = [i] := by
  induction l with
  | nil => simp at hi
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      by_cases hai : a = i
      · subst hai
        have hf : as.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hp
          have hpx : p x = true := hp
          have hxi : x = a := (h x (List.mem_cons_of_mem a hx)).mp hpx
          exact hnd.1 (hxi ▸ hx)
        have hpa : p a = true := (h a (List.mem_cons_self)).mpr rfl
        simp [hpa, hf]
      · have hpa : p a = false := by
          cases hp : p a with
          | false => rfl
          | true => exact absurd ((h a List.mem_cons_self).mp hp) hai
        simp only [List.filter_cons, hpa, Bool.false_eq_true, if_false]
        apply ih hnd.2
        · simp only [List.mem_cons] at hi
          exact hi.resolve_left (fun hia => hai hia.symm)
        · intro x hx
          simpa using h x (List.mem_cons_of_mem a hx)

private lemma l3r_filter_finRange_singleton {N p : ℕ} (f : Fin N → Fin p)
    (hf : Function.Injective f) (i : Fin N) (j : Fin p) (hi : f i = j) :
    (List.finRange N).filter (fun k => f k = j) = [i] := by
  apply l3r_filter_eq_singleton (List.nodup_finRange N) (List.mem_finRange i)
  intro x _
  constructor
  · intro hx
    exact hf ((of_decide_eq_true hx).trans hi.symm)
  · intro hx
    rw [hx, hi]
    simp

private lemma l3r_filter_finRange_none {N p : ℕ} (f : Fin N → Fin p) (j : Fin p)
    (h : ∀ i, f i ≠ j) :
    (List.finRange N).filter (fun k => f k = j) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x _ hx
  exact h x (of_decide_eq_true hx)


private lemma l3r_symm_pCut {L J : ℕ} (k : Fin L) :
    finSumFinEquiv.symm (l3a_pCut (J := J) k) = Sum.inl k := by
  simp [l3a_pCut]

private lemma l3r_symm_pLoad {L J : ℕ} (j : Fin J) :
    finSumFinEquiv.symm (l3a_pLoad (L := L) j) = Sum.inr j := by
  simp [l3a_pLoad]

private lemma l3r_pCut_inj {L J : ℕ} : Function.Injective (l3a_pCut (J := J) : Fin L → Fin (L + J)) := by
  intro a b h
  have := congrArg finSumFinEquiv.symm h
  simpa [l3r_symm_pCut] using this

private lemma l3r_pLoad_inj {L J : ℕ} : Function.Injective (l3a_pLoad (L := L) : Fin J → Fin (L + J)) := by
  intro a b h
  have := congrArg finSumFinEquiv.symm h
  simpa [l3r_symm_pLoad] using this

private lemma l3r_pCut_ne_pLoad {L J : ℕ} (k : Fin L) (l : Fin J) :
    l3a_pCut (J := J) k ≠ l3a_pLoad (L := L) l := by
  intro h
  have hh := congrArg finSumFinEquiv.symm h
  simp [l3r_symm_pCut, l3r_symm_pLoad] at hh

private lemma l3r_pLoad_ne_pCut {L J : ℕ} (l : Fin J) (k : Fin L) :
    l3a_pLoad (L := L) l ≠ l3a_pCut (J := J) k :=
  (l3r_pCut_ne_pLoad k l).symm

private lemma l3r_applyColUps_eq {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (col : Fin (L + J))
    (ups : List (l3a_Upd m J)) :
    l3a_applyColUps x cols col ups =
      Function.update cols col
        (cols col ++ ups.map (fun u => (l3a_blockOfCoord x u.1, |u.2|))) := by
  induction ups generalizing cols with
  | nil => simp [l3a_applyColUps]
  | cons u us ih =>
      unfold l3a_applyColUps
      rw [List.foldl_cons]
      change l3a_applyColUps x _ col us = _
      rw [ih]
      funext j
      by_cases h : j = col
      · subst j
        simp only [Function.update_self, List.map_cons]
        rw [List.append_assoc, List.singleton_append]
      · rw [Function.update_of_ne h]
        rw [Function.update_of_ne h]
        simp only [Function.update_of_ne h]

private noncomputable def l3r_scanPairs {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) : List (Fin (m + (m + K)) × ℝ) :=
  (l3a_scan2Ups x k (l3a_cutW x k) (-l3a_cutW x k) (x.cuts k)).map
    (fun u => (l3a_blockOfCoord x u.1, |u.2|))

private noncomputable def l3r_finalCols {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin (L + J)) : List (Fin (m + (m + K)) × ℝ) :=
  match finSumFinEquiv.symm j with
  | Sum.inl k => l3r_scanPairs x k
  | Sum.inr l =>
      ((List.finRange m).filter (fun e => x.group e = l)).map
        (fun e => (l3a_bFlow e,
          |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)) ++
      [(l3a_bLoad (x.blockOf l), |(1 / 4 : ℝ)|)]

private lemma l3r_cutStep_cols {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) (k : Fin L) :
    (l3a_cutStep x resBal resCap (rows, (cols, gc)) k).2.1 =
      Function.update cols (l3a_pCut k)
        (cols (l3a_pCut k) ++ l3r_scanPairs x k) := by
  unfold l3a_cutStep l3r_scanPairs
  dsimp only
  rw [l3r_applyColUps_eq]

private lemma l3r_cutFold_cols {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (ks : List (Fin L))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) :
    (List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks).2.1 =
      ks.foldl (fun cols k => Function.update cols (l3a_pCut k)
        (cols (l3a_pCut k) ++ l3r_scanPairs x k)) cols := by
  induction ks generalizing rows cols gc with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldl_cons]
      rcases hst : l3a_cutStep x resBal resCap (rows, (cols, gc)) k with ⟨r1, c1, g1⟩
      have hc1 : c1 = Function.update cols (l3a_pCut k)
          (cols (l3a_pCut k) ++ l3r_scanPairs x k) := by
        have := congrArg (fun st => st.2.1) hst
        simpa [l3r_cutStep_cols] using this.symm
      rw [← hc1]
      exact ih r1 c1 g1

private lemma l3r_cutFold_apply {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (j : Fin (L + J)) :
    (List.foldl (fun cols k => Function.update cols (l3a_pCut k)
        (cols (l3a_pCut k) ++ l3r_scanPairs x k))
      (fun _ => ([] : List (Fin (m + (m + K)) × ℝ))) (List.finRange L)) j =
      match finSumFinEquiv.symm j with
      | Sum.inl k => l3r_scanPairs x k
      | Sum.inr _ => [] := by
  rw [l3r_foldl_update (List.finRange L) (fun k => l3a_pCut (J := J) k) (l3r_scanPairs x) (fun _ => []) j]
  cases h : finSumFinEquiv.symm j with
  | inl k =>
      have hj : j = l3a_pCut k := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pCut, h]
      rw [hj]
      rw [l3r_filter_finRange_singleton (fun k => l3a_pCut (J := J) k) l3r_pCut_inj k (l3a_pCut k) rfl]
      simp
  | inr l =>
      have hj : j = l3a_pLoad l := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pLoad, h]
      rw [hj]
      rw [l3r_filter_finRange_none (fun k => l3a_pCut (J := J) k) (l3a_pLoad l)
        (fun k => l3r_pCut_ne_pLoad k l)]
      simp


private lemma l3r_flatMap_map_singleton {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private lemma l3r_flowStepCol_eq {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (e : Fin m) :
    l3a_flowStepCol x 0 4 cols e =
      Function.update cols (l3a_pLoad (L := L) (x.group e))
        (cols (l3a_pLoad (L := L) (x.group e)) ++
          [(l3a_bFlow e, |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)]) := by
  unfold l3a_flowStepCol
  rfl

private lemma l3r_loadStepCol_eq {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (j : Fin J) :
    l3a_loadStepCol x (1 / 4) cols j =
      Function.update cols (l3a_pLoad (L := L) j)
        (cols (l3a_pLoad (L := L) j) ++
          [(l3a_bLoad (x.blockOf j), |(1 / 4 : ℝ)|)]) := by
  unfold l3a_loadStepCol
  rfl

private lemma l3r_flowFold_apply {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (j : Fin (L + J)) :
    (List.foldl (l3a_flowStepCol x 0 4) cols (List.finRange m)) j =
      cols j ++
        match finSumFinEquiv.symm j with
        | Sum.inl _ => []
        | Sum.inr l =>
            ((List.finRange m).filter (fun e => x.group e = l)).map
              (fun e => (l3a_bFlow e,
                |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)) := by
  have hstep : l3a_flowStepCol x 0 4 =
      fun (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (e : Fin m) =>
        Function.update cols (l3a_pLoad (L := L) (x.group e))
          (cols (l3a_pLoad (L := L) (x.group e)) ++
            [(l3a_bFlow e, |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)]) := by
    funext cols e
    exact l3r_flowStepCol_eq x cols e
  rw [hstep]
  rw [l3r_foldl_update (List.finRange m) (fun e => l3a_pLoad (L := L) (x.group e))
    (fun e => [(l3a_bFlow e, |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)]) cols j]
  cases h : finSumFinEquiv.symm j with
  | inl k =>
      have hj : j = l3a_pCut k := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pCut, h]
      rw [hj]
      have hnone : ∀ e : Fin m, l3a_pLoad (L := L) (x.group e) ≠ l3a_pCut (J := J) k := by
        intro e
        exact l3r_pLoad_ne_pCut (x.group e) k
      rw [l3r_filter_finRange_none (fun e => l3a_pLoad (L := L) (x.group e))
        (l3a_pCut (J := J) k) hnone]
      simp
  | inr l =>
      have hj : j = l3a_pLoad (L := L) l := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pLoad, h]
      rw [hj]
      have hfilt : (List.finRange m).filter
          (fun e => decide (l3a_pLoad (L := L) (x.group e) = l3a_pLoad (L := L) l)) =
          (List.finRange m).filter (fun e => x.group e = l) := by
        apply List.filter_congr
        intro e _
        simp only [decide_eq_decide]
        exact (l3r_pLoad_inj (L := L)).eq_iff
      rw [hfilt]
      rw [l3r_flatMap_map_singleton]

private lemma l3r_loadFold_apply {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (j : Fin (L + J)) :
    (List.foldl (l3a_loadStepCol x (1 / 4)) cols (List.finRange J)) j =
      cols j ++
        match finSumFinEquiv.symm j with
        | Sum.inl _ => []
        | Sum.inr l => [(l3a_bLoad (x.blockOf l), |(1 / 4 : ℝ)|)] := by
  have hstep : l3a_loadStepCol x (1 / 4) =
      fun (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (l : Fin J) =>
        Function.update cols (l3a_pLoad (L := L) l)
          (cols (l3a_pLoad (L := L) l) ++
            [(l3a_bLoad (x.blockOf l), |(1 / 4 : ℝ)|)]) := by
    funext cols l
    exact l3r_loadStepCol_eq x cols l
  rw [hstep]
  rw [l3r_foldl_update (List.finRange J) (fun l => l3a_pLoad (L := L) l)
    (fun l => [(l3a_bLoad (x.blockOf l), |(1 / 4 : ℝ)|)]) cols j]
  cases h : finSumFinEquiv.symm j with
  | inl k =>
      have hj : j = l3a_pCut k := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pCut, h]
      rw [hj]
      have hnone : ∀ l : Fin J, l3a_pLoad (L := L) l ≠ l3a_pCut (J := J) k := by
        intro l
        exact l3r_pLoad_ne_pCut l k
      rw [l3r_filter_finRange_none (fun l => l3a_pLoad (L := L) l)
        (l3a_pCut (J := J) k) hnone]
      simp
  | inr l =>
      have hj : j = l3a_pLoad (L := L) l := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pLoad, h]
      rw [hj]
      rw [l3r_filter_finRange_singleton (fun l => l3a_pLoad (L := L) l)
        (l3r_pLoad_inj (L := L)) l (l3a_pLoad (L := L) l) rfl]
      simp


private lemma l3r_rawCols_eq {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (j : Fin (L + J)) :
    (List.foldl (l3a_loadStepCol x (1 / 4))
      (List.foldl (l3a_flowStepCol x 0 4)
        ((List.foldl (l3a_cutStep x resBal resCap)
          (fun _ => [], fun _ => [], fun _ => (0 : ℝ))
          (List.finRange L)).2.1)
        (List.finRange m))
      (List.finRange J)) j = l3r_finalCols x j := by
  let rows0 : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) := fun _ => []
  let cols0 : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) := fun _ => []
  let gc0 : Fin (L + J) → ℝ := fun _ => 0
  change (List.foldl (l3a_loadStepCol x (1 / 4))
      (List.foldl (l3a_flowStepCol x 0 4)
        ((List.foldl (l3a_cutStep x resBal resCap)
          (rows0, (cols0, gc0))
          (List.finRange L)).2.1)
        (List.finRange m))
      (List.finRange J)) j = l3r_finalCols x j
  have hcut := l3r_cutFold_cols x resBal resCap (List.finRange L) rows0 cols0 gc0
  rw [hcut]
  set c1 : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
    List.foldl (fun cols k => Function.update cols (l3a_pCut k)
      (cols (l3a_pCut k) ++ l3r_scanPairs x k)) cols0 (List.finRange L)
  have hc1 : ∀ jj, c1 jj =
      match finSumFinEquiv.symm jj with
      | Sum.inl k => l3r_scanPairs x k
      | Sum.inr _ => [] := fun jj => l3r_cutFold_apply x resBal resCap jj
  set c2 : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
    List.foldl (l3a_flowStepCol x 0 4) c1 (List.finRange m)
  have hc2 : c2 j =
      c1 j ++
        match finSumFinEquiv.symm j with
        | Sum.inl _ => []
        | Sum.inr l =>
            ((List.finRange m).filter (fun e => x.group e = l)).map
              (fun e => (l3a_bFlow e,
                |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)) := by
    dsimp only [c2]
    exact l3r_flowFold_apply x c1 j
  have hload := l3r_loadFold_apply x c2 j
  rw [hload, hc2]
  cases h : finSumFinEquiv.symm j with
  | inl k =>
      simp [l3r_finalCols, h, hc1 j]
  | inr l =>
      simp [l3r_finalCols, h, hc1 j]



private noncomputable def l3r_sortedCols {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin (L + J)) : List (Fin (m + (m + K)) × ℝ) :=
  List.mergeSort (l3r_finalCols x j) (fun a b : Fin (m + (m + K)) × ℝ => a.1 ≤ b.1)

private lemma l3r_buildVal_colLen {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    (buildVal x).1.colLen = fun j => (l3r_sortedCols x j).length := by
  funext j
  simp only [buildVal, buildDataM, l3a_buildDataM, evalExact_bind, evalExact_pure,
    l3a_mkOut, evalExact_const_zero, evalExact_const_one, evalExact_const_negOne,
    evalExact_const_four, evalExact_const_quarter, evalExact_mul, evalExact_div,
    evalExact_cutLoop0, evalExact_flowLoadLoop04, evalExact_loadLoop4,
    l3r_rawCols_eq, l3r_sortedCols]

private noncomputable def l3r_rawCols {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) :
    Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
  fun j => (List.foldl (l3a_loadStepCol x (1 / 4))
      (List.foldl (l3a_flowStepCol x 0 4)
        ((List.foldl (l3a_cutStep x resBal resCap)
          (fun _ => [], fun _ => [], fun _ => (0 : ℝ))
          (List.finRange L)).2.1)
        (List.finRange m))
      (List.finRange J)) j

private lemma l3r_rawCols_eq' {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (j : Fin (L + J)) :
    l3r_rawCols x resBal resCap j = l3r_finalCols x j :=
  l3r_rawCols_eq x resBal resCap j

private noncomputable def l3r_resBalOf {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) : Fin n → ℝ :=
  evalExact (l3a_buildFinArray (fun v => l3a_resBalVertex x 0 v) (fun _ => 0) (List.finRange n))

private noncomputable def l3r_resCapOf {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) : Fin m → ℝ :=
  evalExact (l3a_buildFinArray (fun e => l3a_resCap x e) (fun _ => 0) (List.finRange m))

private noncomputable def l3r_sortedRaw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (j : Fin (L + J)) :
    List (Fin (m + (m + K)) × ℝ) :=
  List.mergeSort (l3r_rawCols x resBal resCap j)
    (fun a b : Fin (m + (m + K)) × ℝ => a.1 ≤ b.1)

private lemma l3r_buildVal_colLen_raw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    (buildVal x).1.colLen =
      fun j => (l3r_sortedRaw x (l3r_resBalOf x) (l3r_resCapOf x) j).length := by
  funext j
  simp only [buildVal, buildDataM, l3a_buildDataM, evalExact_bind, evalExact_pure,
    l3a_mkOut, evalExact_const_zero, evalExact_const_one, evalExact_const_negOne,
    evalExact_const_four, evalExact_const_quarter, evalExact_mul, evalExact_div,
    evalExact_cutLoop0, evalExact_flowLoadLoop04, evalExact_loadLoop4,
    l3r_resBalOf, l3r_resCapOf, l3r_sortedRaw, l3r_rawCols]

private noncomputable def l3r_dataSorted {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
  let zero : ℝ := evalExact (l3a_const 0)
  let one : ℝ := evalExact (l3a_const 1)
  let negOne : ℝ := evalExact (l3a_const (-1))
  let four : ℝ := evalExact (l3a_const 4)
  let quarter : ℝ := evalExact (l3a_const (1 / 4))
  let denomAH : ℝ := evalExact (l3a_mul x.alpha x.h)
  let resBal : Fin n → ℝ :=
    evalExact (l3a_buildFinArray (fun v => l3a_resBalVertex x zero v)
      (fun _ => zero) (List.finRange n))
  let resCap : Fin m → ℝ :=
    evalExact (l3a_buildFinArray (fun e => l3a_resCap x e)
      (fun _ => zero) (List.finRange m))
  let resLoad : Fin J → ℝ :=
    evalExact (l3a_buildFinArray (fun j => l3a_resLoadVertex x zero j)
      (fun _ => zero) (List.finRange J))
  let coefs : Fin (m + (m + J)) → ℝ × ℝ × ℝ :=
    evalExact (l3a_buildFinArray (fun c => l3a_coefAt x one denomAH c)
      (fun _ => (zero, zero, zero)) (List.finRange (m + (m + J))))
  let N := m + (m + J)
  let p := L + J
  let q := m + (m + K)
  let f0coord : Fin N → ℝ :=
    evalExact (l3a_buildFinArray
      (fun c => l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2)
      (fun _ => zero) (List.finRange N))
  let f0 : Fin q → ℝ :=
    evalExact (l3a_f0Loop (l3a_blockOfCoord x) f0coord (List.finRange N)
      (fun _ => zero))
  let rows0 : Fin N → List (Fin p × ℝ × ℝ) := fun _ => []
  let cols0 : Fin p → List (Fin q × ℝ) := fun _ => []
  let gc0 : Fin p → ℝ := fun _ => zero
  let st1 := evalExact (l3a_cutLoop x resBal resCap zero (List.finRange L)
    rows0 cols0 gc0)
  let rows1 := st1.1
  let cols1 := st1.2.1
  let gc1 := st1.2.2
  let rc2 := evalExact (l3a_flowLoadLoop x zero four (List.finRange m) rows1 cols1)
  let rows2 := rc2.1
  let cols2 := rc2.2
  let st3 := evalExact (l3a_loadLoop x four quarter resLoad (List.finRange J)
    rows2 cols2 gc1)
  let cols3 := st3.2.1
  fun j => List.mergeSort (cols3 j) (fun a b : Fin q × ℝ => a.1 ≤ b.1)

private noncomputable def l3r_dataPreLists {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    Fin (L + J) → List ℝ :=
  evalExact (l3a_buildFinArray
    (fun j => do
      let a ← l3a_prefixLoopM (evalExact (l3a_const 0))
        ((l3r_dataSorted x j).map Prod.snd)
      pure a.val)
    (fun _ => []) (List.finRange (L + J)))

private noncomputable def l3r_dataRaw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    SysData ℝ (m + (m + J)) (L + J) (m + (m + K)) :=
  let zero : ℝ := evalExact (l3a_const 0)
  let one : ℝ := evalExact (l3a_const 1)
  let negOne : ℝ := evalExact (l3a_const (-1))
  let four : ℝ := evalExact (l3a_const 4)
  let quarter : ℝ := evalExact (l3a_const (1 / 4))
  let denomAH : ℝ := evalExact (l3a_mul x.alpha x.h)
  let resBal : Fin n → ℝ :=
    evalExact (l3a_buildFinArray (fun v => l3a_resBalVertex x zero v)
      (fun _ => zero) (List.finRange n))
  let resCap : Fin m → ℝ :=
    evalExact (l3a_buildFinArray (fun e => l3a_resCap x e)
      (fun _ => zero) (List.finRange m))
  let resLoad : Fin J → ℝ :=
    evalExact (l3a_buildFinArray (fun j => l3a_resLoadVertex x zero j)
      (fun _ => zero) (List.finRange J))
  let coefs : Fin (m + (m + J)) → ℝ × ℝ × ℝ :=
    evalExact (l3a_buildFinArray (fun c => l3a_coefAt x one denomAH c)
      (fun _ => (zero, zero, zero)) (List.finRange (m + (m + J))))
  let N := m + (m + J)
  let p := L + J
  let q := m + (m + K)
  let f0coord : Fin N → ℝ :=
    evalExact (l3a_buildFinArray
      (fun c => l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2)
      (fun _ => zero) (List.finRange N))
  let f0 : Fin q → ℝ :=
    evalExact (l3a_f0Loop (l3a_blockOfCoord x) f0coord (List.finRange N)
      (fun _ => zero))
  let rows0 : Fin N → List (Fin p × ℝ × ℝ) := fun _ => []
  let cols0 : Fin p → List (Fin q × ℝ) := fun _ => []
  let gc0 : Fin p → ℝ := fun _ => zero
  let st1 := evalExact (l3a_cutLoop x resBal resCap zero (List.finRange L)
    rows0 cols0 gc0)
  let rows1 := st1.1
  let cols1 := st1.2.1
  let gc1 := st1.2.2
  let rc2 := evalExact (l3a_flowLoadLoop x zero four (List.finRange m) rows1 cols1)
  let rows2 := rc2.1
  let cols2 := rc2.2
  let st3 := evalExact (l3a_loadLoop x four quarter resLoad (List.finRange J)
    rows2 cols2 gc1)
  let rows3 := st3.1
  let gc3 := st3.2.2
  let loVal : ℝ := evalExact (l3a_div negOne x.h)
  { coord := l3a_coordOfBlock x
    rowLen := fun c => (rows3 c).length
    rowCol := fun c i => ((rows3 c).get i).1
    rowVal := fun c i => ((rows3 c).get i).2.1
    rowAbs := fun c i => ((rows3 c).get i).2.2
    colLen := fun j => (l3r_dataSorted x j).length
    colBlk := fun j i => ((l3r_dataSorted x j).get i).1
    colPre := fun j i => (l3r_dataPreLists x j).getD i.val zero
    g := gc3
    F0 := f0
    lo := fun _ => loVal
    mu := x.mu }

private lemma l3r_buildVal_fst_eq_raw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    (buildVal x).1 = l3r_dataRaw x := by
  unfold buildVal buildDataM l3a_buildDataM l3r_dataRaw l3r_dataSorted l3r_dataPreLists
  simp only [evalExact_bind, evalExact_pure]
  rfl

private lemma l3r_dataRaw_colLen_raw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    (l3r_dataRaw x).colLen = fun j => (l3r_dataSorted x j).length := rfl

private lemma l3r_dataRaw_colBlk_raw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    (l3r_dataRaw x).colBlk =
      fun j i => ((l3r_dataSorted x j).get i).1 := rfl

private lemma l3r_dataRaw_colPre_raw {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    (l3r_dataRaw x).colPre =
      fun j i => (l3r_dataPreLists x j).getD i.val (evalExact (l3a_const 0)) := rfl

private lemma l3r_dataSorted_eq {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin (L + J)) :
    l3r_dataSorted x j = l3r_sortedCols x j := by
  unfold l3r_dataSorted l3r_sortedCols
  simp only [evalExact_const_zero, evalExact_const_one,
    evalExact_const_negOne, evalExact_const_four, evalExact_const_quarter,
    evalExact_mul, evalExact_div, evalExact_cutLoop0, evalExact_flowLoadLoop04,
    evalExact_loadLoop4]
  change List.mergeSort (l3r_rawCols x (l3r_resBalOf x) (l3r_resCapOf x) j)
      (fun a b : Fin (m + (m + K)) × ℝ => a.1 ≤ b.1) =
    List.mergeSort (l3r_finalCols x j)
      (fun a b : Fin (m + (m + K)) × ℝ => a.1 ≤ b.1)
  rw [l3r_rawCols_eq']

private lemma l3r_finSum_symm_bFlow {m K : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_bFlow (K := K) e) = Sum.inl e := by
  simp [l3a_bFlow]

private lemma l3r_finSum_symm_bSlack {m K : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_bSlack (m := m) (K := K) e) =
      Sum.inr (Fin.castAdd K e) := by
  simp [l3a_bSlack]

private lemma l3r_finSum_symm_bLoad {m K : ℕ} (k : Fin K) :
    finSumFinEquiv.symm (l3a_bLoad (m := m) k) =
      Sum.inr (Fin.natAdd m k) := by
  simp [l3a_bLoad]

private lemma l3r_blockOfCoord_coordOfBlock {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (hinv : ∀ k, x.blockOf (x.blockInv k) = k) :
    ∀ i : Fin (m + (m + K)),
      l3a_blockOfCoord x (l3a_coordOfBlock x i) = i := by
  intro i
  cases h : finSumFinEquiv.symm i with
  | inl e =>
      have hi : i = l3a_bFlow (K := K) e := by
        have h1 : i = finSumFinEquiv (Sum.inl e) := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv i, h]
        simpa [l3a_bFlow] using h1
      rw [hi]
      simp [l3a_coordOfBlock, l3a_blockOfCoord, l3a_bFlow, l3a_finSum_symm_cFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hi : i = l3a_bSlack (m := m) (K := K) e := by
            have hi1 : i = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv i, h]
            have hrest : rest = Fin.castAdd K e := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hi1
            simpa [l3a_bSlack] using hi1
          rw [hi]
          simp [l3a_coordOfBlock, l3a_blockOfCoord, l3a_bSlack, l3a_finSum_symm_cSlack, l3a_finSum_symm_cSlack']
      | inr j =>
          have hi : i = l3a_bLoad (m := m) j := by
            have hi1 : i = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv i, h]
            have hrest : rest = Fin.natAdd m j := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hi1
            simpa [l3a_bLoad] using hi1
          rw [hi]
          simp [l3a_coordOfBlock, l3a_blockOfCoord, l3a_bLoad, l3a_finSum_symm_cLoad, l3a_finSum_symm_cLoad', hinv j]

private lemma l3r_coordOfBlock_blockOfCoord {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (hinv : ∀ j, x.blockInv (x.blockOf j) = j) :
    ∀ c : Fin (m + (m + J)),
      l3a_coordOfBlock x (l3a_blockOfCoord x c) = c := by
  intro c
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      have hc : c = l3a_cFlow e := by
        have h1 : c = finSumFinEquiv (Sum.inl e) := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
        simpa [l3a_cFlow] using h1
      rw [hc]
      simp [l3a_coordOfBlock, l3a_blockOfCoord, l3a_cFlow, l3a_bFlow,
        l3a_finSum_symm_cFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc : c = l3a_cSlack e := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
            have hrest : rest = Fin.castAdd J e := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cSlack] using hc1
          rw [hc]
          simp [l3a_coordOfBlock, l3a_blockOfCoord, l3a_cSlack, l3a_bSlack,
            l3a_finSum_symm_cSlack]
      | inr j =>
          have hc : c = l3a_cLoad j := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
            have hrest : rest = Fin.natAdd m j := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cLoad] using hc1
          rw [hc]
          simp [l3a_coordOfBlock, l3a_blockOfCoord, l3a_cLoad, l3a_bLoad,
            l3a_finSum_symm_cLoad, l3a_finSum_symm_cLoad', hinv j]
private lemma l3r_sysE_blk {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).blk c = l3a_blockOfCoord x c := by
  obtain ⟨_, _, _, _, hxblk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hx
  unfold sysE BlockFlow.Rbcd.SaddleSystem.reindexE system systemWith
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      have hc : c = l3a_cFlow e := by
        have h1 : c = finSumFinEquiv (Sum.inl e) := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
        simpa [l3a_cFlow] using h1
      rw [hc]
      simp [numB, numC, l3a_blockOfCoord, blkOf, hxblk, l3a_bFlow, l3a_bSlack, l3a_bLoad, l3a_finSum_symm_cFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc : c = l3a_cSlack e := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
            have hrest : rest = Fin.castAdd I.J e := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cSlack] using hc1
          rw [hc]
          simp [numB, numC, l3a_blockOfCoord, blkOf, hxblk, l3a_bFlow, l3a_bSlack, l3a_bLoad, l3a_finSum_symm_cSlack]
      | inr j =>
          have hc : c = l3a_cLoad j := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
            have hrest : rest = Fin.natAdd I.m j := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cLoad] using hc1
          rw [hc]
          simp [numB, numC, l3a_blockOfCoord, blkOf, hxblk, l3a_bFlow, l3a_bSlack, l3a_bLoad, l3a_finSum_symm_cLoad]

private lemma l3r_sysE_M {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) (j : Fin (𝒞.length + I.J)) :
    (sysE I X y st w 𝒞 hyp hτ).M c j =
      X ((numC I).symm c) *
        I.AT (colQ I X 𝒞 ((numP I 𝒞.length).symm j)) ((numC I).symm c) := by
  unfold sysE BlockFlow.Rbcd.SaddleSystem.reindexE system systemWith
  simp [numC, numP]

private lemma l3r_sysE_blk_coord {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (i : Fin (I.m + (I.m + I.K))) :
    (sysE I X y st w 𝒞 hyp hτ).blk (l3a_coordOfBlock x i) = i := by
  have hxblk : x.blockOf = I.block := hx.2.2.2.2.1
  have hxinv1 : ∀ k, I.block (x.blockInv k) = k := hx.2.2.2.2.2.1
  rw [l3r_sysE_blk X y st w 𝒞 hyp hτ x hx]
  exact l3r_blockOfCoord_coordOfBlock x (by simpa [hxblk] using hxinv1) i

private lemma l3r_sysE_coord_blk {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) :
    l3a_coordOfBlock x ((sysE I X y st w 𝒞 hyp hτ).blk c) = c := by
  have hxblk : x.blockOf = I.block := hx.2.2.2.2.1
  have hxinv2 : ∀ j, x.blockInv (I.block j) = j := hx.2.2.2.2.2.2.1
  rw [l3r_sysE_blk X y st w 𝒞 hyp hτ x hx]
  exact l3r_coordOfBlock_blockOfCoord x (by simpa [hxblk] using hxinv2) c

private lemma l3r_sysE_mBlock {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (i : Fin (I.m + (I.m + I.K))) (j : Fin (𝒞.length + I.J)) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock i j =
      |(sysE I X y st w 𝒞 hyp hτ).M (l3a_coordOfBlock x i) j| := by
  unfold SaddleSystem.mBlock
  change (Finset.univ.filter (fun c : Fin (I.m + (I.m + I.J)) =>
      (sysE I X y st w 𝒞 hyp hτ).blk c = i)).sum
      (fun c => |(sysE I X y st w 𝒞 hyp hτ).M c j|) = _
  have hset : (Finset.univ.filter fun c : Fin (I.m + (I.m + I.J)) =>
      (sysE I X y st w 𝒞 hyp hτ).blk c = i) =
      {l3a_coordOfBlock x i} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      have hcc := congrArg (l3a_coordOfBlock x) hc
      rw [l3r_sysE_coord_blk X y st w 𝒞 hyp hτ x hx c] at hcc
      exact hcc
    · intro hc
      rw [hc]
      exact l3r_sysE_blk_coord X y st w 𝒞 hyp hτ x hx i
  rw [hset, Finset.sum_singleton]

private lemma l3r_cFlow_inj {m J : ℕ} {e e' : Fin m}
    (h : l3a_cFlow (J := J) e = l3a_cFlow (J := J) e') : e = e' := by
  have := congrArg finSumFinEquiv.symm h
  simpa [l3a_finSum_symm_cFlow] using this

private lemma l3r_cSlack_inj {m J : ℕ} {e e' : Fin m}
    (h : l3a_cSlack (m := m) (J := J) e = l3a_cSlack (m := m) (J := J) e') : e = e' := by
  have h1 := congrArg finSumFinEquiv.symm h
  simp only [l3a_finSum_symm_cSlack] at h1
  injection h1 with h2
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma l3r_cLoad_inj {m J : ℕ} {j j' : Fin J}
    (h : l3a_cLoad (m := m) j = l3a_cLoad (m := m) j') : j = j' := by
  have h1 := congrArg finSumFinEquiv.symm h
  simp only [l3a_finSum_symm_cLoad] at h1
  injection h1 with h2
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma l3r_cFlow_ne_cSlack {m J : ℕ} (e e' : Fin m) :
    l3a_cFlow (J := J) e ≠ l3a_cSlack (m := m) (J := J) e' := by
  intro h
  have h1 := congrArg finSumFinEquiv.symm h
  simp [l3a_finSum_symm_cFlow, l3a_finSum_symm_cSlack] at h1

private lemma l3r_cFlow_ne_cLoad {m J : ℕ} (e : Fin m) (j : Fin J) :
    l3a_cFlow (J := J) e ≠ l3a_cLoad (m := m) j := by
  intro h
  have h1 := congrArg finSumFinEquiv.symm h
  simp [l3a_finSum_symm_cFlow, l3a_finSum_symm_cLoad] at h1

private lemma l3r_cSlack_ne_cLoad {m J : ℕ} (e : Fin m) (j : Fin J) :
    l3a_cSlack (m := m) (J := J) e ≠ l3a_cLoad (m := m) j := by
  intro h
  have h1 := congrArg finSumFinEquiv.symm h
  simp [l3a_finSum_symm_cSlack, l3a_finSum_symm_cLoad] at h1
  have hv := congrArg Fin.val h1
  simp at hv
  omega

private lemma l3r_cSlack_ne_cFlow {m J : ℕ} (e e' : Fin m) :
    l3a_cSlack (m := m) (J := J) e ≠ l3a_cFlow (J := J) e' :=
  (l3r_cFlow_ne_cSlack e' e).symm

private lemma l3r_cLoad_ne_cFlow {m J : ℕ} (j : Fin J) (e : Fin m) :
    l3a_cLoad (m := m) j ≠ l3a_cFlow (J := J) e :=
  (l3r_cFlow_ne_cLoad e j).symm

private lemma l3r_cLoad_ne_cSlack {m J : ℕ} (j : Fin J) (e : Fin m) :
    l3a_cLoad (m := m) j ≠ l3a_cSlack (m := m) (J := J) e :=
  (l3r_cSlack_ne_cLoad e j).symm

private lemma l3r_mem_vUps_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L)
    (denom : ℝ) (v : Fin n) (es : List (Fin m)) (e : Fin m) (val : ℝ) :
    ((l3a_cFlow (J := J) e, val) ∈ l3a_vUps x k denom v es) ↔
      e ∈ es ∧ x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k ∧ val = x.flow e / denom := by
  induction es with
  | nil => simp [l3a_vUps]
  | cons a as ih =>
      rw [l3a_vUps]
      have hmem1 : ((l3a_cFlow (J := J) e, val) ∈
          (if x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k then
            [(l3a_cFlow (J := J) a, x.flow a / denom)] else [])) ↔
          (e = a ∧ x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k ∧
            val = x.flow a / denom) := by
        by_cases h1 : x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h1]
          simp only [List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨he, hv⟩
            exact ⟨l3r_cFlow_inj he, h1.1, h1.2, hv⟩
          · rintro ⟨rfl, hta, hma, hv⟩
            exact ⟨rfl, hv⟩
        · rw [if_neg h1]
          simp only [List.not_mem_nil, false_iff]
          intro h
          exact h1 ⟨h.2.1, h.2.2.1⟩
      have hmem2 : ((l3a_cFlow (J := J) e, val) ∈
          (if x.head a = v ∧ l3a_midIdx a ∉ x.cuts k then
            [(l3a_cSlack (J := J) a, x.slack a / denom)] else [])) ↔ False := by
        by_cases h2 : x.head a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h2]
          simp only [List.mem_singleton, Prod.mk.injEq]
          exact ⟨fun h => l3r_cFlow_ne_cSlack e a h.1, False.elim⟩
        · rw [if_neg h2]
          simp
      simp only [List.mem_append]
      rw [hmem1, hmem2, ih]
      simp only [List.mem_cons, false_or]
      constructor
      · rintro (⟨rfl, hta, hma, hv⟩ | ⟨hmem, ht, hmid, hv⟩)
        · exact ⟨by simp, hta, hma, hv⟩
        · exact ⟨by simp [hmem], ht, hmid, hv⟩
      · rintro ⟨hmem, ht, hmid, hv⟩
        rcases hmem with rfl | hmem'
        · exact Or.inl ⟨rfl, ht, hmid, hv⟩
        · exact Or.inr ⟨hmem', ht, hmid, hv⟩

private lemma l3r_mem_vUps_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L)
    (denom : ℝ) (v : Fin n) (es : List (Fin m)) (e : Fin m) (val : ℝ) :
    ((l3a_cSlack (J := J) e, val) ∈ l3a_vUps x k denom v es) ↔
      e ∈ es ∧ x.head e = v ∧ l3a_midIdx e ∉ x.cuts k ∧ val = x.slack e / denom := by
  induction es with
  | nil => simp [l3a_vUps]
  | cons a as ih =>
      rw [l3a_vUps]
      have hmem1 : ((l3a_cSlack (J := J) e, val) ∈
          (if x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k then
            [(l3a_cFlow (J := J) a, x.flow a / denom)] else [])) ↔ False := by
        by_cases h1 : x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h1]
          simp only [List.mem_singleton, Prod.mk.injEq]
          exact ⟨fun h => l3r_cSlack_ne_cFlow e a h.1, False.elim⟩
        · rw [if_neg h1]
          simp
      have hmem2 : ((l3a_cSlack (J := J) e, val) ∈
          (if x.head a = v ∧ l3a_midIdx a ∉ x.cuts k then
            [(l3a_cSlack (J := J) a, x.slack a / denom)] else [])) ↔
          (e = a ∧ x.head a = v ∧ l3a_midIdx a ∉ x.cuts k ∧
            val = x.slack a / denom) := by
        by_cases h2 : x.head a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h2]
          simp only [List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨he, hv⟩
            exact ⟨l3r_cSlack_inj he, h2.1, h2.2, hv⟩
          · rintro ⟨rfl, hta, hma, hv⟩
            exact ⟨rfl, hv⟩
        · rw [if_neg h2]
          simp only [List.not_mem_nil, false_iff]
          intro h
          exact h2 ⟨h.2.1, h.2.2.1⟩
      simp only [List.mem_append]
      rw [hmem1, hmem2, ih]
      simp only [List.mem_cons, false_or]
      constructor
      · rintro (⟨rfl, hta, hma, hv⟩ | ⟨hmem, ht, hmid, hv⟩)
        · exact ⟨by simp, hta, hma, hv⟩
        · exact ⟨by simp [hmem], ht, hmid, hv⟩
      · rintro ⟨hmem, ht, hmid, hv⟩
        rcases hmem with rfl | hmem'
        · exact Or.inl ⟨rfl, ht, hmid, hv⟩
        · exact Or.inr ⟨hmem', ht, hmid, hv⟩

private lemma l3r_mem_midUps_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L)
    (denom : ℝ) (a e : Fin m) (val : ℝ) :
    ((l3a_cFlow (J := J) e, val) ∈ l3a_midUps x k denom a) ↔
      a = e ∧ l3a_origIdx (x.tail e) ∉ x.cuts k ∧ val = x.flow e / denom := by
  unfold l3a_midUps
  have hmem1 : ((l3a_cFlow (J := J) e, val) ∈
      (if l3a_origIdx (x.tail a) ∉ x.cuts k then
        [(l3a_cFlow (J := J) a, x.flow a / denom)] else [])) ↔
      (a = e ∧ l3a_origIdx (x.tail a) ∉ x.cuts k ∧ val = x.flow a / denom) := by
    by_cases h1 : l3a_origIdx (x.tail a) ∉ x.cuts k
    · rw [if_pos h1]
      simp only [List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨he, hv⟩
        have he' : a = e := (l3r_cFlow_inj he).symm
        exact ⟨he', h1, hv⟩
      · rintro ⟨rfl, ha, hv⟩
        exact ⟨rfl, hv⟩
    · rw [if_neg h1]
      simp only [List.not_mem_nil, false_iff]
      intro h
      exact h1 h.2.1
  have hmem2 : ((l3a_cFlow (J := J) e, val) ∈
      (if l3a_origIdx (x.head a) ∉ x.cuts k then
        [(l3a_cSlack (J := J) a, x.slack a / denom)] else [])) ↔ False := by
    by_cases h2 : l3a_origIdx (x.head a) ∉ x.cuts k
    · rw [if_pos h2]
      simp only [List.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => l3r_cFlow_ne_cSlack e a h.1, False.elim⟩
    · rw [if_neg h2]
      simp
  simp only [List.mem_append]
  rw [hmem1, hmem2, or_false]
  constructor
  · rintro ⟨rfl, h, hv⟩
    exact ⟨rfl, h, hv⟩
  · rintro ⟨rfl, h, hv⟩
    exact ⟨rfl, h, hv⟩

private lemma l3r_mem_midUps_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L)
    (denom : ℝ) (a e : Fin m) (val : ℝ) :
    ((l3a_cSlack (J := J) e, val) ∈ l3a_midUps x k denom a) ↔
      a = e ∧ l3a_origIdx (x.head e) ∉ x.cuts k ∧ val = x.slack e / denom := by
  unfold l3a_midUps
  have hmem1 : ((l3a_cSlack (J := J) e, val) ∈
      (if l3a_origIdx (x.tail a) ∉ x.cuts k then
        [(l3a_cFlow (J := J) a, x.flow a / denom)] else [])) ↔ False := by
    by_cases h1 : l3a_origIdx (x.tail a) ∉ x.cuts k
    · rw [if_pos h1]
      simp only [List.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => l3r_cSlack_ne_cFlow e a h.1, False.elim⟩
    · rw [if_neg h1]
      simp
  have hmem2 : ((l3a_cSlack (J := J) e, val) ∈
      (if l3a_origIdx (x.head a) ∉ x.cuts k then
        [(l3a_cSlack (J := J) a, x.slack a / denom)] else [])) ↔
      (a = e ∧ l3a_origIdx (x.head a) ∉ x.cuts k ∧ val = x.slack a / denom) := by
    by_cases h2 : l3a_origIdx (x.head a) ∉ x.cuts k
    · rw [if_pos h2]
      simp only [List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨he, hv⟩
        have he' : a = e := (l3r_cSlack_inj he).symm
        exact ⟨he', h2, hv⟩
      · rintro ⟨rfl, ha, hv⟩
        exact ⟨rfl, hv⟩
    · rw [if_neg h2]
      simp only [List.not_mem_nil, false_iff]
      intro h
      exact h2 h.2.1
  simp only [List.mem_append]
  rw [hmem1, hmem2, false_or]
  constructor
  · rintro ⟨rfl, h, hv⟩
    exact ⟨rfl, h, hv⟩
  · rintro ⟨rfl, h, hv⟩
    exact ⟨rfl, h, hv⟩

private lemma l3r_origIdx_inj {n m : ℕ} :
    Function.Injective (l3a_origIdx (m := m) : Fin n → Fin (n + m)) := by
  intro a b h
  have := congrArg finSumFinEquiv.symm h
  simpa [l3a_origIdx] using this

private lemma l3r_midIdx_inj {n m : ℕ} :
    Function.Injective (l3a_midIdx (n := n) : Fin m → Fin (n + m)) := by
  intro a b h
  have := congrArg finSumFinEquiv.symm h
  simpa [l3a_midIdx] using this

private lemma l3r_origIdx_ne_midIdx {n m : ℕ} (v : Fin n) (e : Fin m) :
    l3a_origIdx (m := m) v ≠ l3a_midIdx (n := n) e := by
  intro h
  have := congrArg finSumFinEquiv.symm h
  simp [l3a_origIdx, l3a_midIdx] at this

private lemma l3r_midIdx_ne_origIdx {n m : ℕ} (e : Fin m) (v : Fin n) :
    l3a_midIdx (n := n) e ≠ l3a_origIdx (m := m) v :=
  (l3r_origIdx_ne_midIdx v e).symm

private lemma l3r_mem_scanUps_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ) :
    ∀ (us : List (Fin (n + m))) (e : Fin m) (val : ℝ),
      ((l3a_cFlow (J := J) e, val) ∈ l3a_scan2Ups x k W negW us) ↔
        ((∃ v : Fin n, l3a_origIdx v ∈ us ∧ x.tail e = v ∧ e ∈ x.inc v ∧
            l3a_midIdx e ∉ x.cuts k ∧ val = x.flow e / negW) ∨
          (l3a_midIdx e ∈ us ∧ l3a_origIdx (x.tail e) ∉ x.cuts k ∧
            val = x.flow e / W)) := by
  intro us
  induction us with
  | nil => intro e val; simp [l3a_scan2Ups]
  | cons u us ih =>
      intro e val
      rw [l3a_scan2Ups]
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          have hu : u = l3a_origIdx (m := m) v := by
            have h1 : u = finSumFinEquiv (Sum.inl v) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv u, h]
            simpa [l3a_origIdx] using h1
          simp only [List.mem_append, l3r_mem_vUps_flow, ih, hu, List.mem_cons,
            l3r_origIdx_inj.eq_iff, l3r_midIdx_ne_origIdx, false_or]
          constructor
          · rintro (hchunk | hrest)
            · rcases hchunk with ⟨hinc, htail, hmid, hv⟩
              exact Or.inl ⟨v, Or.inl rfl, htail, hinc, hmid, hv⟩
            · rcases hrest with ⟨v', hmem, htail, hinc, hmid, hv⟩ | hmid
              · exact Or.inl ⟨v', Or.inr hmem, htail, hinc, hmid, hv⟩
              · exact Or.inr hmid
          · rintro (⟨v', hnorm, htail, hinc, hmid, hv⟩ | hmid)
            · rcases hnorm with hveq | hmem
              · subst hveq
                exact Or.inl ⟨hinc, htail, hmid, hv⟩
              · exact Or.inr (Or.inl ⟨v', hmem, htail, hinc, hmid, hv⟩)
            · exact Or.inr (Or.inr hmid)
      | inr ei =>
          have hu : u = l3a_midIdx (n := n) ei := by
            have h1 : u = finSumFinEquiv (Sum.inr ei) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv u, h]
            simpa [l3a_midIdx] using h1
          simp only [List.mem_append, l3r_mem_midUps_flow, ih, hu, List.mem_cons,
            l3r_midIdx_inj.eq_iff, l3r_origIdx_ne_midIdx, false_or]
          constructor
          · rintro (hchunk | hrest)
            · rcases hchunk with ⟨hea, hnot, hv⟩
              cases hea
              exact Or.inr ⟨Or.inl rfl, hnot, hv⟩
            · rcases hrest with hrestE | hmid
              · rcases hrestE with ⟨v, hmem, htail, hinc, hmid, hval⟩
                exact Or.inl ⟨v, hmem, htail, hinc, hmid, hval⟩
              · rcases hmid with ⟨hmid, hnot, hv⟩
                exact Or.inr ⟨Or.inr hmid, hnot, hv⟩
          · rintro (⟨v, hmem, htail, hinc, hmid, hval⟩ | ⟨heq | hmid, hnot, hv⟩)
            · exact Or.inr (Or.inl ⟨v, hmem, htail, hinc, hmid, hval⟩)
            · cases heq
              exact Or.inl ⟨rfl, hnot, hv⟩
            · exact Or.inr (Or.inr ⟨hmid, hnot, hv⟩)

private lemma l3r_mem_scanUps_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ) :
    ∀ (us : List (Fin (n + m))) (e : Fin m) (val : ℝ),
      ((l3a_cSlack (J := J) e, val) ∈ l3a_scan2Ups x k W negW us) ↔
        ((∃ v : Fin n, l3a_origIdx v ∈ us ∧ x.head e = v ∧ e ∈ x.inc v ∧
            l3a_midIdx e ∉ x.cuts k ∧ val = x.slack e / negW) ∨
          (l3a_midIdx e ∈ us ∧ l3a_origIdx (x.head e) ∉ x.cuts k ∧
            val = x.slack e / W)) := by
  intro us
  induction us with
  | nil => intro e val; simp [l3a_scan2Ups]
  | cons u us ih =>
      intro e val
      rw [l3a_scan2Ups]
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          have hu : u = l3a_origIdx (m := m) v := by
            have h1 : u = finSumFinEquiv (Sum.inl v) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv u, h]
            simpa [l3a_origIdx] using h1
          simp only [List.mem_append, l3r_mem_vUps_slack, ih, hu, List.mem_cons,
            l3r_origIdx_inj.eq_iff, l3r_midIdx_ne_origIdx, false_or]
          constructor
          · rintro (hchunk | hrest)
            · rcases hchunk with ⟨hinc, htail, hmid, hv⟩
              exact Or.inl ⟨v, Or.inl rfl, htail, hinc, hmid, hv⟩
            · rcases hrest with ⟨v', hmem, htail, hinc, hmid, hv⟩ | hmid
              · exact Or.inl ⟨v', Or.inr hmem, htail, hinc, hmid, hv⟩
              · exact Or.inr hmid
          · rintro (⟨v', hnorm, htail, hinc, hmid, hv⟩ | hmid)
            · rcases hnorm with hveq | hmem
              · subst hveq
                exact Or.inl ⟨hinc, htail, hmid, hv⟩
              · exact Or.inr (Or.inl ⟨v', hmem, htail, hinc, hmid, hv⟩)
            · exact Or.inr (Or.inr hmid)
      | inr ei =>
          have hu : u = l3a_midIdx (n := n) ei := by
            have h1 : u = finSumFinEquiv (Sum.inr ei) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv u, h]
            simpa [l3a_midIdx] using h1
          simp only [List.mem_append, l3r_mem_midUps_slack, ih, hu, List.mem_cons,
            l3r_midIdx_inj.eq_iff, l3r_origIdx_ne_midIdx, false_or]
          constructor
          · rintro (hchunk | hrest)
            · rcases hchunk with ⟨hea, hnot, hv⟩
              cases hea
              exact Or.inr ⟨Or.inl rfl, hnot, hv⟩
            · rcases hrest with hrestE | hmid
              · rcases hrestE with ⟨v, hmem, htail, hinc, hmid, hval⟩
                exact Or.inl ⟨v, hmem, htail, hinc, hmid, hval⟩
              · rcases hmid with ⟨hmid, hnot, hv⟩
                exact Or.inr ⟨Or.inr hmid, hnot, hv⟩
          · rintro (⟨v, hmem, htail, hinc, hmid, hval⟩ | ⟨heq | hmid, hnot, hv⟩)
            · exact Or.inr (Or.inl ⟨v, hmem, htail, hinc, hmid, hval⟩)
            · cases heq
              exact Or.inl ⟨rfl, hnot, hv⟩
            · exact Or.inr (Or.inr ⟨hmid, hnot, hv⟩)

private lemma l3r_not_mem_vUps_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (es : List (Fin m)) (j : Fin J) (val : ℝ) :
    (l3a_cLoad (m := m) j, val) ∉ l3a_vUps x k denom v es := by
  induction es with
  | nil => simp [l3a_vUps]
  | cons a as ih =>
      rw [l3a_vUps]
      have h1 : (l3a_cLoad (m := m) j, val) ∉
          (if x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k then
            [(l3a_cFlow (J := J) a, x.flow a / denom)] else []) := by
        by_cases h : x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h]
          simp [l3r_cLoad_ne_cFlow]
        · rw [if_neg h]; simp
      have h2 : (l3a_cLoad (m := m) j, val) ∉
          (if x.head a = v ∧ l3a_midIdx a ∉ x.cuts k then
            [(l3a_cSlack (J := J) a, x.slack a / denom)] else []) := by
        by_cases h : x.head a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h]
          simp [l3r_cLoad_ne_cSlack]
        · rw [if_neg h]; simp
      simp [List.mem_append, h1, h2, ih]

private lemma l3r_not_mem_midUps_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (a : Fin m) (j : Fin J) (val : ℝ) :
    (l3a_cLoad (m := m) j, val) ∉ l3a_midUps x k denom a := by
  unfold l3a_midUps
  by_cases h1 : l3a_origIdx (x.tail a) ∉ x.cuts k
  · by_cases h2 : l3a_origIdx (x.head a) ∉ x.cuts k
    · simp [h1, h2, l3r_cLoad_ne_cFlow, l3r_cLoad_ne_cSlack]
    · simp [h1, h2, l3r_cLoad_ne_cFlow]
  · by_cases h2 : l3a_origIdx (x.head a) ∉ x.cuts k
    · simp [h1, h2, l3r_cLoad_ne_cSlack]
    · simp [h1, h2]

private lemma l3r_not_mem_scanUps_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ) :
    ∀ (us : List (Fin (n + m))) (j : Fin J) (val : ℝ),
      (l3a_cLoad (m := m) j, val) ∉ l3a_scan2Ups x k W negW us := by
  intro us
  induction us with
  | nil => intro j val; simp [l3a_scan2Ups]
  | cons u us ih =>
      intro j val
      rw [l3a_scan2Ups]
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          rw [List.mem_append]
          exact not_or.mpr ⟨l3r_not_mem_vUps_load x k negW v (x.inc v) j val, ih j val⟩
      | inr e =>
          simp only [h]
          rw [List.mem_append]
          exact not_or.mpr ⟨l3r_not_mem_midUps_load x k W e j val, ih j val⟩

private lemma l3r_splitWeights_pos {I : BlockInstance} {X : I.Coord → ℝ} (hX : I.Pos X) :
    ∀ e : Fin (I.m + I.m), 0 < splitWeights I X e := by
  intro e
  refine Fin.addCases (motive := fun e => 0 < splitWeights I X e) ?_ ?_ e
  · intro i
    simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
    exact hX (.inl i)
  · intro i
    simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
    exact hX (.inr (.inl i))

private lemma l3r_boundary_pos {I : BlockInstance} {X : I.Coord → ℝ} (hX : I.Pos X)
    (S : Finset (Fin (I.n + I.m))) (edge : Fin (I.m + I.m))
    (hc : (splitGraph I.G).Crosses S edge) :
    0 < (splitGraph I.G).boundary (splitWeights I X) S := by
  unfold Digraph.boundary
  have hw := l3r_splitWeights_pos (I := I) hX
  let f : Fin (I.m + I.m) → ℝ := fun e =>
    if (splitGraph I.G).Crosses S e then splitWeights I X e else 0
  have hnonneg : ∀ e ∈ (Finset.univ : Finset (Fin (I.m + I.m))), 0 ≤ f e := by
    intro e _
    by_cases h : (splitGraph I.G).Crosses S e
    · simp only [f, h, if_true]
      exact le_of_lt (hw e)
    · simp [f, h]
  have hpos : 0 < f edge := by
    simp only [f, hc, if_true]
    exact hw edge
  have hle : f edge ≤ ∑ e, f e :=
    Finset.single_le_sum (fun e he => hnonneg e he) (Finset.mem_univ edge)
  linarith

private lemma l3r_rep_tail {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.tail = I.G.tail := hx.1
private lemma l3r_rep_head {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.head = I.G.head := hx.2.1
private lemma l3r_rep_group {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.group = I.group := hx.2.2.1
private lemma l3r_rep_blockOf {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.blockOf = I.block := hx.2.2.2.2.1
private lemma l3r_rep_inv1 {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : ∀ k, I.block (x.blockInv k) = k := hx.2.2.2.2.2.1
private lemma l3r_rep_inv2 {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : ∀ j, x.blockInv (I.block j) = j := hx.2.2.2.2.2.2.1
private lemma l3r_rep_inc {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : ∀ v e, e ∈ x.inc v ↔ (I.G.tail e = v ∨ I.G.head e = v) := hx.2.2.2.2.2.2.2.1
private lemma l3r_rep_incNodup {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : ∀ v, (x.inc v).Nodup := hx.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_cuts {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : ∀ k, (x.cuts k).toFinset = 𝒞.get k ∧ (x.cuts k).Nodup := hx.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_coeff {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.coeff = I.coeff := hx.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_flow {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.flow = I.flowOf X := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_slack {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.slack = I.slackOf X := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_load {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.load = I.loadOf X := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_yCap {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.yCap = fun e => y (.inr (.inl e)) := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_tau {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.tau = st.tau := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_w {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.w = w := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_sDemand {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.sDemand = I.shiftedDemand := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma l3r_rep_cap {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) : x.cap = I.cap := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma l3r_numP_symm_cut {I : BlockInstance} {L : ℕ} (k : Fin L) :
    (numP I L).symm (l3a_pCut (J := I.J) k) = Sum.inl k := by
  rw [← l3a_numP_cut, Equiv.symm_apply_apply]

private lemma l3r_numP_symm_load {I : BlockInstance} {L : ℕ} (l : Fin I.J) :
    (numP I L).symm (l3a_pLoad (L := L) l) = Sum.inr l := by
  rw [← l3a_numP_load, Equiv.symm_apply_apply]

private lemma l3r_sysE_M_load_flow {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) (e : Fin I.m) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pLoad (L := 𝒞.length) l) =
      if x.group e = l then -(x.flow e * x.coeff e) / (4 * x.load l) else 0 := by
  rw [l3r_sysE_M X y st w 𝒞 hyp hτ x hx]
  rw [l3a_numC_symm_flow, l3r_numP_symm_load]
  have hflowE : X (Sum.inl e) = x.flow e := by
    have h := congrFun (l3r_rep_flow X y st w 𝒞 α h mu x hx) e
    simpa [BlockInstance.flowOf] using h.symm
  have hcoeff : x.coeff e = I.coeff e := congrFun (l3r_rep_coeff X y st w 𝒞 α h mu x hx) e
  have hgroup : x.group e = I.group e := congrFun (l3r_rep_group X y st w 𝒞 α h mu x hx) e
  have hload : x.load l = I.loadOf X l := congrFun (l3r_rep_load X y st w 𝒞 α h mu x hx) l
  simp only [colQ, loadPrice, BlockInstance.AT, hflowE, hcoeff, hgroup, ← hload]
  split_ifs with hg
  · ring
  · ring

private lemma l3r_sysE_M_load_slack {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) (e : Fin I.m) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
        (l3a_pLoad (L := 𝒞.length) l) = 0 := by
  rw [l3r_sysE_M X y st w 𝒞 hyp hτ x hx]
  rw [l3a_numC_symm_slack, l3r_numP_symm_load]
  simp [colQ, loadPrice, BlockInstance.AT]

private lemma l3r_sysE_M_load_load {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cLoad (m := I.m) j)
        (l3a_pLoad (L := 𝒞.length) l) = if j = l then (1 / 4 : ℝ) else 0 := by
  rw [l3r_sysE_M X y st w 𝒞 hyp hτ x hx]
  rw [l3a_numC_symm_load, l3r_numP_symm_load]
  have hloadj : X (Sum.inr (Sum.inr j)) = x.load j := by
    have h := congrFun (l3r_rep_load X y st w 𝒞 α h mu x hx) j
    simpa [BlockInstance.loadOf] using h.symm
  have hloadl : x.load l = I.loadOf X l := congrFun (l3r_rep_load X y st w 𝒞 α h mu x hx) l
  simp only [colQ, loadPrice, BlockInstance.AT, hloadj, ← hloadl]
  split_ifs with hjl
  · subst l
    have hpos : 0 < x.load j := by
      rw [hloadl]
      exact hyp.pos (.inr (.inr j))
    field_simp [ne_of_gt hpos]
  · ring

private lemma l3r_cutW_eq_boundary {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) :
    l3a_cutW x k = (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  unfold l3a_cutW
  exact l3a_WTerm_sum_eq_boundary I X y st w 𝒞 x hx k

private lemma l3r_orig_mem_cuts_iff {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (v : Fin I.n) :
    l3a_origIdx v ∈ x.cuts k ↔ Fin.castAdd I.m v ∈ 𝒞.get k := by
  have hcut := (l3r_rep_cuts X y st w 𝒞 α h mu x hx k).1
  rw [← List.mem_toFinset, hcut]
  simp [l3a_origIdx]

private lemma l3r_mid_mem_cuts_iff {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    l3a_midIdx e ∈ x.cuts k ↔ Fin.natAdd I.n e ∈ 𝒞.get k := by
  have hcut := (l3r_rep_cuts X y st w 𝒞 α h mu x hx k).1
  rw [← List.mem_toFinset, hcut]
  simp [l3a_midIdx]

private lemma l3r_ind_orig_cut {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (v : Fin I.n) :
    ind I (𝒞.get k) (Fin.castAdd I.m v) =
      if l3a_origIdx v ∈ x.cuts k then (1 : ℝ) else 0 := by
  unfold ind
  by_cases hv : l3a_origIdx v ∈ x.cuts k
  · have hS : Fin.castAdd I.m v ∈ 𝒞.get k :=
      (l3r_orig_mem_cuts_iff X y st w 𝒞 α h mu x hx k v).mp hv
    rw [if_pos hS, if_pos hv]
  · have hS : Fin.castAdd I.m v ∉ 𝒞.get k := fun hmem =>
      hv ((l3r_orig_mem_cuts_iff X y st w 𝒞 α h mu x hx k v).mpr hmem)
    rw [if_neg hS, if_neg hv]

private lemma l3r_ind_mid_cut {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    ind I (𝒞.get k) (Fin.natAdd I.n e) =
      if l3a_midIdx e ∈ x.cuts k then (1 : ℝ) else 0 := by
  unfold ind
  by_cases he : l3a_midIdx e ∈ x.cuts k
  · have hS : Fin.natAdd I.n e ∈ 𝒞.get k :=
      (l3r_mid_mem_cuts_iff X y st w 𝒞 α h mu x hx k e).mp he
    rw [if_pos hS, if_pos he]
  · have hS : Fin.natAdd I.n e ∉ 𝒞.get k := fun hmem =>
      he ((l3r_mid_mem_cuts_iff X y st w 𝒞 α h mu x hx k e).mpr hmem)
    rw [if_neg hS, if_neg he]

private lemma l3r_sysE_M_cut_flow {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k) =
      x.flow e *
        ((if l3a_midIdx (n := I.n) e ∈ x.cuts k then (1 : ℝ) else 0) -
         (if l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k then (1 : ℝ) else 0)) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  rw [l3r_sysE_M X y st w 𝒞 hyp hτ x hx]
  rw [l3a_numC_symm_flow, l3r_numP_symm_cut]
  have hflowE : X (Sum.inl e) = x.flow e := by
    have h := congrFun (l3r_rep_flow X y st w 𝒞 α h mu x hx) e
    simpa [BlockInstance.flowOf] using h.symm
  have hAT : I.AT (colQ I X 𝒞 (Sum.inl k)) (Sum.inl e) =
      (splitGraph I.G).grad
        (fun u => ind I (𝒞.get k) u /
          ((splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)))
        (Fin.castAdd I.m e) := by
    simp only [colQ]
    exact (AT_priceOf (I := I)
      (fun u => ind I (𝒞.get k) u /
        ((splitGraph I.G).boundary (splitWeights I X) (𝒞.get k))) 0).1 e
  rw [hflowE, hAT]
  unfold Digraph.grad splitGraph
  simp only [Fin.addCases_left, Fin.addCases_right]
  have htailE : x.tail e = I.G.tail e := congrFun (l3r_rep_tail X y st w 𝒞 α h mu x hx) e
  rw [l3r_ind_mid_cut X y st w 𝒞 α h mu x hx k e]
  rw [l3r_ind_orig_cut X y st w 𝒞 α h mu x hx k (I.G.tail e)]
  rw [← htailE]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma l3r_sysE_M_cut_slack {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
        (l3a_pCut (J := I.J) k) =
      x.slack e *
        ((if l3a_midIdx (n := I.n) e ∈ x.cuts k then (1 : ℝ) else 0) -
         (if l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k then (1 : ℝ) else 0)) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  rw [l3r_sysE_M X y st w 𝒞 hyp hτ x hx]
  rw [l3a_numC_symm_slack, l3r_numP_symm_cut]
  have hslackE : X (Sum.inr (Sum.inl e)) = x.slack e := by
    have h := congrFun (l3r_rep_slack X y st w 𝒞 α h mu x hx) e
    simpa [BlockInstance.slackOf] using h.symm
  have hAT : I.AT (colQ I X 𝒞 (Sum.inl k)) (Sum.inr (Sum.inl e)) =
      (splitGraph I.G).grad
        (fun u => ind I (𝒞.get k) u /
          ((splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)))
        (Fin.natAdd I.m e) := by
    simp only [colQ]
    exact (AT_priceOf (I := I)
      (fun u => ind I (𝒞.get k) u /
        ((splitGraph I.G).boundary (splitWeights I X) (𝒞.get k))) 0).2.1 e
  rw [hslackE, hAT]
  unfold Digraph.grad splitGraph
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hheadE : x.head e = I.G.head e := congrFun (l3r_rep_head X y st w 𝒞 α h mu x hx) e
  rw [l3r_ind_mid_cut X y st w 𝒞 α h mu x hx k e]
  rw [l3r_ind_orig_cut X y st w 𝒞 α h mu x hx k (I.G.head e)]
  rw [← hheadE]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma l3r_mem_scanUps_flow_cuts {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (e : Fin m) (val : ℝ) :
    ((l3a_cFlow (J := J) e, val) ∈ l3a_scan2Ups x k W negW (x.cuts k)) ↔
      ((l3a_origIdx (x.tail e) ∈ x.cuts k ∧ l3a_midIdx e ∉ x.cuts k ∧
          val = x.flow e / negW) ∨
        (l3a_midIdx e ∈ x.cuts k ∧ l3a_origIdx (x.tail e) ∉ x.cuts k ∧
          val = x.flow e / W)) := by
  rw [l3r_mem_scanUps_flow]
  constructor
  · rintro (⟨v, hv, htail, hincv, hmid, hval⟩ | hsecond)
    · have hv' : v = x.tail e := htail.symm
      subst hv'
      exact Or.inl ⟨hv, hmid, hval⟩
    · exact Or.inr hsecond
  · rintro (⟨hv, hmid, hval⟩ | hsecond)
    · exact Or.inl ⟨x.tail e, hv, rfl, (hinc (x.tail e) e).mpr (Or.inl rfl), hmid, hval⟩
    · exact Or.inr hsecond

private lemma l3r_mem_scanUps_slack_cuts {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (e : Fin m) (val : ℝ) :
    ((l3a_cSlack (J := J) e, val) ∈ l3a_scan2Ups x k W negW (x.cuts k)) ↔
      ((l3a_origIdx (x.head e) ∈ x.cuts k ∧ l3a_midIdx e ∉ x.cuts k ∧
          val = x.slack e / negW) ∨
        (l3a_midIdx e ∈ x.cuts k ∧ l3a_origIdx (x.head e) ∉ x.cuts k ∧
          val = x.slack e / W)) := by
  rw [l3r_mem_scanUps_slack]
  constructor
  · rintro (⟨v, hv, hhead, hincv, hmid, hval⟩ | hsecond)
    · have hv' : v = x.head e := hhead.symm
      subst hv'
      exact Or.inl ⟨hv, hmid, hval⟩
    · exact Or.inr hsecond
  · rintro (⟨hv, hmid, hval⟩ | hsecond)
    · exact Or.inl ⟨x.head e, hv, rfl, (hinc (x.head e) e).mpr (Or.inr rfl), hmid, hval⟩
    · exact Or.inr hsecond

private lemma l3r_cut_flow_val_tail_in {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∉ x.cuts k) :
    x.flow e / (- l3a_cutW x k) =
      (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k) := by
  rw [l3r_sysE_M_cut_flow X y st w 𝒞 hyp hτ x hx k e, l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  have ht' : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k := ht
  have hm' : l3a_midIdx (n := I.n) e ∉ x.cuts k := hm
  simp only [hm', ht', if_false, if_true, sub_zero, zero_sub]
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_neg]
  ring

private lemma l3r_cut_flow_val_mid_in {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∈ x.cuts k) :
    x.flow e / l3a_cutW x k =
      (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k) := by
  rw [l3r_sysE_M_cut_flow X y st w 𝒞 hyp hτ x hx k e, l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  have ht' : l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k := ht
  have hm' : l3a_midIdx (n := I.n) e ∈ x.cuts k := hm
  simp only [hm', ht', if_false, if_true, sub_zero]
  ring

private lemma l3r_cut_slack_val_head_in {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∉ x.cuts k) :
    x.slack e / (- l3a_cutW x k) =
      (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
        (l3a_pCut (J := I.J) k) := by
  rw [l3r_sysE_M_cut_slack X y st w 𝒞 hyp hτ x hx k e, l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  have ht' : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k := ht
  have hm' : l3a_midIdx (n := I.n) e ∉ x.cuts k := hm
  simp only [hm', ht', if_false, if_true, sub_zero, zero_sub]
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_neg]
  ring

private lemma l3r_cut_slack_val_mid_in {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∈ x.cuts k) :
    x.slack e / l3a_cutW x k =
      (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
        (l3a_pCut (J := I.J) k) := by
  rw [l3r_sysE_M_cut_slack X y st w 𝒞 hyp hτ x hx k e, l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  have ht' : l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k := ht
  have hm' : l3a_midIdx (n := I.n) e ∈ x.cuts k := hm
  simp only [hm', ht', if_false, if_true, sub_zero]
  ring

private lemma l3r_mem_map_fst {α : Type} {N : ℕ} {l : List (Fin N × α)} {c : Fin N} :
    c ∈ l.map Prod.fst ↔ ∃ val, (c, val) ∈ l := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨p, hp, hfst⟩
    exact ⟨p.2, by rw [← hfst]; exact hp⟩
  · rintro ⟨val, h⟩
    exact List.mem_map.mpr ⟨(c, val), h, rfl⟩

private lemma l3r_cFlow_not_mem_vUps_as {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (a : Fin m) (as : List (Fin m))
    (ha : a ∉ as) :
    l3a_cFlow (J := J) a ∉ (l3a_vUps x k denom v as).map Prod.fst := by
  rw [l3r_mem_map_fst]
  rintro ⟨val, hval⟩
  exact ha ((l3r_mem_vUps_flow x k denom v as a val).mp hval).1

private lemma l3r_cSlack_not_mem_vUps_as {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (a : Fin m) (as : List (Fin m))
    (ha : a ∉ as) :
    l3a_cSlack (J := J) a ∉ (l3a_vUps x k denom v as).map Prod.fst := by
  rw [l3r_mem_map_fst]
  rintro ⟨val, hval⟩
  exact ha ((l3r_mem_vUps_slack x k denom v as a val).mp hval).1

private lemma l3r_nodup_append_singleton_map {α : Type} {c : α} {l : List (Fin 0 × α)} :
    True := trivial

private lemma l3r_vUps_fst_nodup {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (es : List (Fin m)) (hnd : es.Nodup) :
    ((l3a_vUps x k denom v es).map Prod.fst).Nodup := by
  induction es with
  | nil => simp [l3a_vUps]
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      have hnod_as := ih hnd.2
      have hnoFlow := l3r_cFlow_not_mem_vUps_as x k denom v a as hnd.1
      have hnoSlack := l3r_cSlack_not_mem_vUps_as x k denom v a as hnd.1
      rw [l3a_vUps]
      by_cases h1 : x.tail a = v ∧ l3a_midIdx a ∉ x.cuts k
      · by_cases h2 : x.head a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_pos h1, if_pos h2]
          simp only [List.map_append, List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨by simp, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨by simp, hnod_as, ?_⟩
            intro c hc d hd heq
            simp only [List.mem_singleton] at hc
            subst hc
            subst heq
            exact hnoSlack hd
          · intro c hc d hd heq
            simp only [List.mem_singleton] at hc
            subst hc
            subst heq
            rcases List.mem_append.mp hd with hd1 | hd2
            · exact l3r_cFlow_ne_cSlack a a (by simpa using hd1)
            · exact hnoFlow hd2
        · rw [if_pos h1, if_neg h2]
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil]
          rw [List.nodup_append]
          refine ⟨by simp, hnod_as, ?_⟩
          intro c hc d hd heq
          simp only [List.mem_singleton] at hc
          subst hc
          subst heq
          exact hnoFlow hd
      · by_cases h2 : x.head a = v ∧ l3a_midIdx a ∉ x.cuts k
        · rw [if_neg h1, if_pos h2]
          simp only [List.map_append, List.map_nil, List.nil_append, List.map_cons]
          rw [List.nodup_append]
          refine ⟨by simp, hnod_as, ?_⟩
          intro c hc d hd heq
          simp only [List.mem_singleton] at hc
          subst hc
          subst heq
          exact hnoSlack hd
        · rw [if_neg h1, if_neg h2]
          simp only [List.map_append, List.map_nil, List.nil_append]
          exact hnod_as

private lemma l3r_midUps_fst_nodup {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (a : Fin m) :
    ((l3a_midUps x k denom a).map Prod.fst).Nodup := by
  unfold l3a_midUps
  by_cases h1 : l3a_origIdx (x.tail a) ∉ x.cuts k
  · by_cases h2 : l3a_origIdx (x.head a) ∉ x.cuts k
    · rw [if_pos h1, if_pos h2]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨by simp, by simp, ?_⟩
      intro c hc d hd heq
      simp only [List.mem_singleton] at hc hd
      subst hc
      subst hd
      exact l3r_cFlow_ne_cSlack a a heq
    · rw [if_pos h1, if_neg h2]
      simp [List.map_append]
  · by_cases h2 : l3a_origIdx (x.head a) ∉ x.cuts k
    · rw [if_neg h1, if_pos h2]
      simp [List.map_append]
    · rw [if_neg h1, if_neg h2]
      simp

private lemma l3r_scanUps_fst_nodup_subset {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (hincnd : ∀ v, (x.inc v).Nodup) :
    ∀ (us : List (Fin (n + m))), us.Nodup → (∀ u ∈ us, u ∈ x.cuts k) →
      ((l3a_scan2Ups x k W negW us).map Prod.fst).Nodup := by
  intro us
  induction us with
  | nil => intro _ _; simp [l3a_scan2Ups]
  | cons u us ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      have hnod_us := ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem u hz))
      have hu_cuts : u ∈ x.cuts k := hsub u List.mem_cons_self
      rw [l3a_scan2Ups]
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          have hu : u = l3a_origIdx (m := m) v := by
            have h1 : u = finSumFinEquiv (Sum.inl v) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv u, h]
            simpa [l3a_origIdx] using h1
          have hchunk : ((l3a_vUps x k negW v (x.inc v)).map Prod.fst).Nodup :=
            l3r_vUps_fst_nodup x k negW v (x.inc v) (hincnd v)
          have hrest : ((l3a_scan2Ups x k W negW us).map Prod.fst).Nodup := hnod_us
          simp only [List.map_append]
          rw [List.nodup_append]
          refine ⟨hchunk, hrest, ?_⟩
          intro c hc d hd heq
          subst d
          rw [l3r_mem_map_fst] at hc hd
          rcases hc with ⟨val, hval⟩
          cases hc_coord : finSumFinEquiv.symm c with
          | inl e =>
              have hc' : c = l3a_cFlow (J := J) e := by
                have hc'' : c = finSumFinEquiv (Sum.inl e) := by
                  rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc_coord]
                simpa [l3a_cFlow] using hc''
              rw [hc'] at hval hd
              have hch := (l3r_mem_vUps_flow x k negW v (x.inc v) e val).mp hval
              rcases hd with ⟨val2, hval2⟩
              have hrst := (l3r_mem_scanUps_flow x k W negW us e val2).mp hval2
              rcases hrst with ⟨v', hv', htail, hincv, hmid, hval'⟩ | ⟨hmid, horig, hval'⟩
              · have hv_eq : v' = v := by
                  rw [← hch.2.1, htail]
                subst hv_eq
                apply hnd.1
                rw [hu]
                exact hv'
              · exact hch.2.2.1 (hsub (l3a_midIdx e) (List.mem_cons_of_mem u hmid))
          | inr rest =>
              cases h2 : finSumFinEquiv.symm rest with
              | inl e =>
                  have hc' : c = l3a_cSlack (m := m) (J := J) e := by
                    have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
                      rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc_coord]
                    have hrest' : rest = Fin.castAdd J e := by
                      have := congrArg finSumFinEquiv h2
                      simpa using this
                    rw [hrest'] at hc1
                    simpa [l3a_cSlack] using hc1
                  rw [hc'] at hval hd
                  have hch := (l3r_mem_vUps_slack x k negW v (x.inc v) e val).mp hval
                  rcases hd with ⟨val2, hval2⟩
                  have hrst := (l3r_mem_scanUps_slack x k W negW us e val2).mp hval2
                  rcases hrst with ⟨v', hv', hhead, hincv, hmid, hval'⟩ | ⟨hmid, horig, hval'⟩
                  · have hv_eq : v' = v := by
                      rw [← hch.2.1, hhead]
                    subst hv_eq
                    apply hnd.1
                    rw [hu]
                    exact hv'
                  · exact hch.2.2.1 (hsub (l3a_midIdx e) (List.mem_cons_of_mem u hmid))
              | inr j =>
                  have hc' : c = l3a_cLoad (m := m) j := by
                    have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
                      rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc_coord]
                    have hrest' : rest = Fin.natAdd m j := by
                      have := congrArg finSumFinEquiv h2
                      simpa using this
                    rw [hrest'] at hc1
                    simpa [l3a_cLoad] using hc1
                  rw [hc'] at hval
                  exact l3r_not_mem_vUps_load x k negW v (x.inc v) j val hval
      | inr ei =>
          have hu : u = l3a_midIdx (n := n) ei := by
            have h1 : u = finSumFinEquiv (Sum.inr ei) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv u, h]
            simpa [l3a_midIdx] using h1
          have hchunk : ((l3a_midUps x k W ei).map Prod.fst).Nodup :=
            l3r_midUps_fst_nodup x k W ei
          have hrest : ((l3a_scan2Ups x k W negW us).map Prod.fst).Nodup := hnod_us
          simp only [List.map_append]
          rw [List.nodup_append]
          refine ⟨hchunk, hrest, ?_⟩
          intro c hc d hd heq
          subst d
          rw [l3r_mem_map_fst] at hc hd
          rcases hc with ⟨val, hval⟩
          cases hc_coord : finSumFinEquiv.symm c with
          | inl e =>
              have hc' : c = l3a_cFlow (J := J) e := by
                have hc'' : c = finSumFinEquiv (Sum.inl e) := by
                  rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc_coord]
                simpa [l3a_cFlow] using hc''
              rw [hc'] at hval hd
              have hch := (l3r_mem_midUps_flow x k W ei e val).mp hval
              rcases hd with ⟨val2, hval2⟩
              have hrst := (l3r_mem_scanUps_flow x k W negW us e val2).mp hval2
              rcases hrst with ⟨v', hv', htail, hincv, hmid, hval'⟩ | ⟨hmid, horig, hval'⟩
              · have hsubv : l3a_origIdx v' ∈ x.cuts k :=
                  hsub (l3a_origIdx v') (List.mem_cons_of_mem u hv')
                exact hch.2.1 (by rw [htail]; exact hsubv)
              · have he : ei = e := hch.1
                subst he
                apply hnd.1
                rw [hu]
                exact hmid
          | inr rest =>
              cases h2 : finSumFinEquiv.symm rest with
              | inl e =>
                  have hc' : c = l3a_cSlack (m := m) (J := J) e := by
                    have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
                      rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc_coord]
                    have hrest' : rest = Fin.castAdd J e := by
                      have := congrArg finSumFinEquiv h2
                      simpa using this
                    rw [hrest'] at hc1
                    simpa [l3a_cSlack] using hc1
                  rw [hc'] at hval hd
                  have hch := (l3r_mem_midUps_slack x k W ei e val).mp hval
                  rcases hd with ⟨val2, hval2⟩
                  have hrst := (l3r_mem_scanUps_slack x k W negW us e val2).mp hval2
                  rcases hrst with ⟨v', hv', hhead, hincv, hmid, hval'⟩ | ⟨hmid, horig, hval'⟩
                  · have hsubv : l3a_origIdx v' ∈ x.cuts k :=
                      hsub (l3a_origIdx v') (List.mem_cons_of_mem u hv')
                    exact hch.2.1 (by rw [hhead]; exact hsubv)
                  · have he : ei = e := hch.1
                    subst he
                    apply hnd.1
                    rw [hu]
                    exact hmid
              | inr j =>
                  have hc' : c = l3a_cLoad (m := m) j := by
                    have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
                      rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc_coord]
                    have hrest' : rest = Fin.natAdd m j := by
                      have := congrArg finSumFinEquiv h2
                      simpa using this
                    rw [hrest'] at hc1
                    simpa [l3a_cLoad] using hc1
                  rw [hc'] at hval
                  exact l3r_not_mem_midUps_load x k W ei j val hval

private lemma l3r_blockOfCoord_inj {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (hinv2 : ∀ j, x.blockInv (x.blockOf j) = j) :
    Function.Injective (l3a_blockOfCoord x) := by
  intro c c' h
  have hc := congrArg (l3a_coordOfBlock x) h
  rw [l3r_coordOfBlock_blockOfCoord x hinv2 c,
    l3r_coordOfBlock_blockOfCoord x hinv2 c'] at hc
  exact hc

private lemma l3r_mBlock_blockOfCoord {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) (j : Fin (𝒞.length + I.J)) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock (l3a_blockOfCoord x c) j =
      |(sysE I X y st w 𝒞 hyp hτ).M c j| := by
  rw [l3r_sysE_mBlock X y st w 𝒞 hyp hτ x hx (l3a_blockOfCoord x c) j]
  have hinv2 : ∀ k, x.blockInv (x.blockOf k) = k := by
    intro k
    rw [l3r_rep_blockOf X y st w 𝒞 α h mu x hx]
    exact l3r_rep_inv2 X y st w 𝒞 α h mu x hx k
  rw [l3r_coordOfBlock_blockOfCoord x hinv2 c]

private lemma l3r_scanPairs_fst_nodup {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) :
    ((l3r_scanPairs x k).map Prod.fst).Nodup := by
  have hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v) := by
    intro v e
    have htail := l3r_rep_tail X y st w 𝒞 α h mu x hx
    have hhead := l3r_rep_head X y st w 𝒞 α h mu x hx
    simpa [← htail, ← hhead] using l3r_rep_inc X y st w 𝒞 α h mu x hx v e
  have hincnd : ∀ v, (x.inc v).Nodup :=
    l3r_rep_incNodup X y st w 𝒞 α h mu x hx
  have hcutsnd : (x.cuts k).Nodup :=
    (l3r_rep_cuts X y st w 𝒞 α h mu x hx k).2
  have hscan := l3r_scanUps_fst_nodup_subset x k (l3a_cutW x k) (- l3a_cutW x k)
    hinc hincnd (x.cuts k) hcutsnd (fun u hu => hu)
  have hinv2 : ∀ j, x.blockInv (x.blockOf j) = j := by
    intro j
    rw [l3r_rep_blockOf X y st w 𝒞 α h mu x hx]
    exact l3r_rep_inv2 X y st w 𝒞 α h mu x hx j
  have hinj := l3r_blockOfCoord_inj x hinv2
  have hmapped : List.Nodup (List.map (l3a_blockOfCoord x) (List.map Prod.fst
      (l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k)))) :=
    hscan.map hinj
  simpa [l3r_scanPairs, List.map_map, Function.comp_def] using hmapped

private lemma l3r_scanPairs_val {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) :
    ∀ p ∈ l3r_scanPairs x k,
      p.2 = (sysE I X y st w 𝒞 hyp hτ).mBlock p.1 (l3a_pCut (J := I.J) k) := by
  intro p hp
  unfold l3r_scanPairs at hp
  rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
  rcases u with ⟨c, val⟩
  rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx c (l3a_pCut k)]
  simp only
  have hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v) := by
    intro v e
    have htail := l3r_rep_tail X y st w 𝒞 α h mu x hx
    have hhead := l3r_rep_head X y st w 𝒞 α h mu x hx
    simpa [← htail, ← hhead] using l3r_rep_inc X y st w 𝒞 α h mu x hx v e
  cases hc : finSumFinEquiv.symm c with
  | inl e =>
      have hc' : c = l3a_cFlow (J := I.J) e := by
        have h1 : c = finSumFinEquiv (Sum.inl e) := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
        simpa [l3a_cFlow] using h1
      rw [hc'] at hu ⊢
      have hmem := (l3r_mem_scanUps_flow_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
        hinc e val).mp hu
      rcases hmem with ⟨ht, hm, hv⟩ | ⟨hm, ht, hv⟩
      · rw [hv]
        rw [l3r_cut_flow_val_tail_in X y st w 𝒞 hyp hτ x hx k e ht hm]
      · rw [hv]
        rw [l3r_cut_flow_val_mid_in X y st w 𝒞 hyp hτ x hx k e ht hm]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc' : c = l3a_cSlack (m := I.m) (J := I.J) e := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
            have hrest : rest = Fin.castAdd I.J e := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cSlack] using hc1
          rw [hc'] at hu ⊢
          have hmem := (l3r_mem_scanUps_slack_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
            hinc e val).mp hu
          rcases hmem with ⟨ht, hm, hv⟩ | ⟨hm, ht, hv⟩
          · rw [hv]
            rw [l3r_cut_slack_val_head_in X y st w 𝒞 hyp hτ x hx k e ht hm]
          · rw [hv]
            rw [l3r_cut_slack_val_mid_in X y st w 𝒞 hyp hτ x hx k e ht hm]
      | inr j =>
          have hc' : c = l3a_cLoad (m := I.m) j := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
            have hrest : rest = Fin.natAdd I.m j := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cLoad] using hc1
          rw [hc'] at hu
          exact absurd hu (l3r_not_mem_scanUps_load x k (l3a_cutW x k) (- l3a_cutW x k)
            (x.cuts k) j val)

private lemma l3r_exists_scanPairs_block_iff {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (hinj : Function.Injective (l3a_blockOfCoord x)) (k : Fin L)
    (i : Fin (m + (m + K))) :
    (∃ p ∈ l3r_scanPairs x k, p.1 = i) ↔
      ∃ c val, l3a_blockOfCoord x c = i ∧
        (c, val) ∈ l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k) := by
  constructor
  · rintro ⟨p, hp, hpi⟩
    unfold l3r_scanPairs at hp
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    rcases u with ⟨c, val⟩
    exact ⟨c, val, hpi, hu⟩
  · rintro ⟨c, val, hc, hu⟩
    refine ⟨(l3a_blockOfCoord x c, |val|), ?_, hc⟩
    unfold l3r_scanPairs
    exact List.mem_map.mpr ⟨(c, val), hu, rfl⟩

private lemma l3r_sysE_M_cut_load {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cLoad (m := I.m) j) (l3a_pCut (J := I.J) k) = 0 := by
  rw [l3r_sysE_M X y st w 𝒞 hyp hτ x hx]
  rw [l3a_numC_symm_load, l3r_numP_symm_cut]
  simp [colQ, priceOf, BlockInstance.AT]

private lemma l3r_flow_pos {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) : 0 < x.flow e := by
  rw [l3r_rep_flow X y st w 𝒞 α h mu x hx]
  simpa [BlockInstance.flowOf] using hyp.pos (.inl e)

private lemma l3r_slack_pos {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) : 0 < x.slack e := by
  rw [l3r_rep_slack X y st w 𝒞 α h mu x hx]
  simpa [BlockInstance.slackOf] using hyp.pos (.inr (.inl e))

private lemma l3r_cutW_ne_zero_of_flow_tail_in {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∉ x.cuts k) :
    l3a_cutW x k ≠ 0 := by
  rw [l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  apply ne_of_gt
  have htailE : x.tail e = I.G.tail e := congrFun (l3r_rep_tail X y st w 𝒞 α h mu x hx) e
  have htS : Fin.castAdd I.m (x.tail e) ∈ 𝒞.get k :=
    (l3r_orig_mem_cuts_iff X y st w 𝒞 α h mu x hx k (x.tail e)).mp ht
  have hmS : Fin.natAdd I.n e ∉ 𝒞.get k := fun hmem =>
    hm ((l3r_mid_mem_cuts_iff X y st w 𝒞 α h mu x hx k e).mpr hmem)
  have hcross : (splitGraph I.G).Crosses (𝒞.get k) (Fin.castAdd I.m e) := by
    unfold Digraph.Crosses
    left
    constructor
    · have h1 : (splitGraph I.G).tail (Fin.castAdd I.m e) = Fin.castAdd I.m (I.G.tail e) := by
        simp [splitGraph]
      rw [h1]
      simpa [htailE] using htS
    · have h1 : (splitGraph I.G).head (Fin.castAdd I.m e) = Fin.natAdd I.n e := by
        simp [splitGraph]
      rw [h1]
      exact hmS
  exact l3r_boundary_pos hyp.pos (𝒞.get k) (Fin.castAdd I.m e) hcross

private lemma l3r_cutW_ne_zero_of_flow_mid_in {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∈ x.cuts k) :
    l3a_cutW x k ≠ 0 := by
  rw [l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  apply ne_of_gt
  have htailE : x.tail e = I.G.tail e := congrFun (l3r_rep_tail X y st w 𝒞 α h mu x hx) e
  have htS : Fin.castAdd I.m (x.tail e) ∉ 𝒞.get k := fun hmem =>
    ht ((l3r_orig_mem_cuts_iff X y st w 𝒞 α h mu x hx k (x.tail e)).mpr hmem)
  have hmS : Fin.natAdd I.n e ∈ 𝒞.get k :=
    (l3r_mid_mem_cuts_iff X y st w 𝒞 α h mu x hx k e).mp hm
  have hcross : (splitGraph I.G).Crosses (𝒞.get k) (Fin.castAdd I.m e) := by
    unfold Digraph.Crosses
    right
    constructor
    · have h1 : (splitGraph I.G).tail (Fin.castAdd I.m e) = Fin.castAdd I.m (I.G.tail e) := by
        simp [splitGraph]
      rw [h1]
      simpa [htailE] using htS
    · have h1 : (splitGraph I.G).head (Fin.castAdd I.m e) = Fin.natAdd I.n e := by
        simp [splitGraph]
      rw [h1]
      exact hmS
  exact l3r_boundary_pos hyp.pos (𝒞.get k) (Fin.castAdd I.m e) hcross

private lemma l3r_cutW_ne_zero_of_slack_head_in {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∉ x.cuts k) :
    l3a_cutW x k ≠ 0 := by
  rw [l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  apply ne_of_gt
  have hheadE : x.head e = I.G.head e := congrFun (l3r_rep_head X y st w 𝒞 α h mu x hx) e
  have htS : Fin.castAdd I.m (x.head e) ∈ 𝒞.get k :=
    (l3r_orig_mem_cuts_iff X y st w 𝒞 α h mu x hx k (x.head e)).mp ht
  have hmS : Fin.natAdd I.n e ∉ 𝒞.get k := fun hmem =>
    hm ((l3r_mid_mem_cuts_iff X y st w 𝒞 α h mu x hx k e).mpr hmem)
  have hcross : (splitGraph I.G).Crosses (𝒞.get k) (Fin.natAdd I.m e) := by
    unfold Digraph.Crosses
    left
    constructor
    · have h1 : (splitGraph I.G).tail (Fin.natAdd I.m e) = Fin.castAdd I.m (I.G.head e) := by
        simp only [splitGraph, Fin.addCases_right]
      rw [h1]
      simpa [hheadE] using htS
    · have h1 : (splitGraph I.G).head (Fin.natAdd I.m e) = Fin.natAdd I.n e := by
        simp only [splitGraph, Fin.addCases_right]
      rw [h1]
      exact hmS
  exact l3r_boundary_pos hyp.pos (𝒞.get k) (Fin.natAdd I.m e) hcross

private lemma l3r_cutW_ne_zero_of_slack_mid_in {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (ht : l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k)
    (hm : l3a_midIdx (n := I.n) e ∈ x.cuts k) :
    l3a_cutW x k ≠ 0 := by
  rw [l3r_cutW_eq_boundary X y st w 𝒞 hyp hτ x hx k]
  apply ne_of_gt
  have hheadE : x.head e = I.G.head e := congrFun (l3r_rep_head X y st w 𝒞 α h mu x hx) e
  have htS : Fin.castAdd I.m (x.head e) ∉ 𝒞.get k := fun hmem =>
    ht ((l3r_orig_mem_cuts_iff X y st w 𝒞 α h mu x hx k (x.head e)).mpr hmem)
  have hmS : Fin.natAdd I.n e ∈ 𝒞.get k :=
    (l3r_mid_mem_cuts_iff X y st w 𝒞 α h mu x hx k e).mp hm
  have hcross : (splitGraph I.G).Crosses (𝒞.get k) (Fin.natAdd I.m e) := by
    unfold Digraph.Crosses
    right
    constructor
    · have h1 : (splitGraph I.G).tail (Fin.natAdd I.m e) = Fin.castAdd I.m (I.G.head e) := by
        simp only [splitGraph, Fin.addCases_right]
      rw [h1]
      simpa [hheadE] using htS
    · have h1 : (splitGraph I.G).head (Fin.natAdd I.m e) = Fin.natAdd I.n e := by
        simp only [splitGraph, Fin.addCases_right]
      rw [h1]
      exact hmS
  exact l3r_boundary_pos hyp.pos (𝒞.get k) (Fin.natAdd I.m e) hcross

private lemma l3r_cut_coord_support_flow {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock (l3a_blockOfCoord x (l3a_cFlow (J := I.J) e))
        (l3a_pCut (J := I.J) k) ≠ 0 ↔
      ∃ val, (l3a_cFlow (J := I.J) e, val) ∈
        l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k) := by
  rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx]
  rw [abs_ne_zero]
  have hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v) := by
    intro v e'
    have htail := l3r_rep_tail X y st w 𝒞 α h mu x hx
    have hhead := l3r_rep_head X y st w 𝒞 α h mu x hx
    simpa [← htail, ← hhead] using l3r_rep_inc X y st w 𝒞 α h mu x hx v e'
  have hmem_iff : (∃ val, (l3a_cFlow (J := I.J) e, val) ∈
        l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k)) ↔
      ((l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k)) := by
    constructor
    · rintro ⟨val, hv⟩
      rcases (l3r_mem_scanUps_flow_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
        hinc e val).mp hv with h1 | h2
      · exact Or.inl ⟨h1.1, h1.2.1⟩
      · exact Or.inr ⟨h2.1, h2.2.1⟩
    · rintro (⟨ht, hm⟩ | ⟨hm, ht⟩)
      · exact ⟨x.flow e / (- l3a_cutW x k),
          (l3r_mem_scanUps_flow_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
            hinc e _).mpr (Or.inl ⟨ht, hm, rfl⟩)⟩
      · exact ⟨x.flow e / l3a_cutW x k,
          (l3r_mem_scanUps_flow_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
            hinc e _).mpr (Or.inr ⟨hm, ht, rfl⟩)⟩
  rw [hmem_iff]
  constructor
  · intro hM; by_contra hnot
    apply hM
    rw [l3r_sysE_M_cut_flow X y st w 𝒞 hyp hτ x hx k e]
    by_cases ht : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k <;>
      by_cases hm : l3a_midIdx (n := I.n) e ∈ x.cuts k <;>
      simp_all
  · rintro (⟨ht, hm⟩ | ⟨hm, ht⟩)
    · rw [← l3r_cut_flow_val_tail_in X y st w 𝒞 hyp hτ x hx k e ht hm]
      exact div_ne_zero (ne_of_gt (l3r_flow_pos X y st w 𝒞 α h mu hyp x hx e))
        (neg_ne_zero.mpr (l3r_cutW_ne_zero_of_flow_tail_in X y st w 𝒞 hyp hτ x hx k e ht hm))
    · rw [← l3r_cut_flow_val_mid_in X y st w 𝒞 hyp hτ x hx k e ht hm]
      exact div_ne_zero (ne_of_gt (l3r_flow_pos X y st w 𝒞 α h mu hyp x hx e))
        (l3r_cutW_ne_zero_of_flow_mid_in X y st w 𝒞 hyp hτ x hx k e ht hm)

private lemma l3r_cut_coord_support_slack {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock (l3a_blockOfCoord x (l3a_cSlack (J := I.J) e))
        (l3a_pCut (J := I.J) k) ≠ 0 ↔
      ∃ val, (l3a_cSlack (J := I.J) e, val) ∈
        l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k) := by
  rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx]
  rw [abs_ne_zero]
  have hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v) := by
    intro v e'
    have htail := l3r_rep_tail X y st w 𝒞 α h mu x hx
    have hhead := l3r_rep_head X y st w 𝒞 α h mu x hx
    simpa [← htail, ← hhead] using l3r_rep_inc X y st w 𝒞 α h mu x hx v e'
  have hmem_iff : (∃ val, (l3a_cSlack (J := I.J) e, val) ∈
        l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k)) ↔
      ((l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k)) := by
    constructor
    · rintro ⟨val, hv⟩
      rcases (l3r_mem_scanUps_slack_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
        hinc e val).mp hv with h1 | h2
      · exact Or.inl ⟨h1.1, h1.2.1⟩
      · exact Or.inr ⟨h2.1, h2.2.1⟩
    · rintro (⟨ht, hm⟩ | ⟨hm, ht⟩)
      · exact ⟨x.slack e / (- l3a_cutW x k),
          (l3r_mem_scanUps_slack_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
            hinc e _).mpr (Or.inl ⟨ht, hm, rfl⟩)⟩
      · exact ⟨x.slack e / l3a_cutW x k,
          (l3r_mem_scanUps_slack_cuts x k (l3a_cutW x k) (- l3a_cutW x k)
            hinc e _).mpr (Or.inr ⟨hm, ht, rfl⟩)⟩
  rw [hmem_iff]
  constructor
  · intro hM; by_contra hnot
    apply hM
    rw [l3r_sysE_M_cut_slack X y st w 𝒞 hyp hτ x hx k e]
    by_cases ht : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k <;>
      by_cases hm : l3a_midIdx (n := I.n) e ∈ x.cuts k <;>
      simp_all
  · rintro (⟨ht, hm⟩ | ⟨hm, ht⟩)
    · rw [← l3r_cut_slack_val_head_in X y st w 𝒞 hyp hτ x hx k e ht hm]
      exact div_ne_zero (ne_of_gt (l3r_slack_pos X y st w 𝒞 α h mu hyp x hx e))
        (neg_ne_zero.mpr (l3r_cutW_ne_zero_of_slack_head_in X y st w 𝒞 hyp hτ x hx k e ht hm))
    · rw [← l3r_cut_slack_val_mid_in X y st w 𝒞 hyp hτ x hx k e ht hm]
      exact div_ne_zero (ne_of_gt (l3r_slack_pos X y st w 𝒞 α h mu hyp x hx e))
        (l3r_cutW_ne_zero_of_slack_mid_in X y st w 𝒞 hyp hτ x hx k e ht hm)

private lemma l3r_cut_coord_support_load {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock (l3a_blockOfCoord x (l3a_cLoad (m := I.m) j))
        (l3a_pCut (J := I.J) k) ≠ 0 ↔
      ∃ val, (l3a_cLoad (m := I.m) j, val) ∈
        l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k) := by
  rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx]
  rw [l3r_sysE_M_cut_load X y st w 𝒞 hyp hτ x hx k j]
  simp only [abs_zero, ne_eq, not_true_eq_false, false_iff]
  rintro ⟨val, hv⟩
  exact l3r_not_mem_scanUps_load x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k) j val hv

private lemma l3r_cut_coord_support {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock (l3a_blockOfCoord x c)
        (l3a_pCut (J := I.J) k) ≠ 0 ↔
      ∃ val, (c, val) ∈
        l3a_scan2Ups x k (l3a_cutW x k) (- l3a_cutW x k) (x.cuts k) := by
  cases hc : finSumFinEquiv.symm c with
  | inl e =>
      have hc' : c = l3a_cFlow (J := I.J) e := by
        have h1 : c = finSumFinEquiv (Sum.inl e) := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
        simpa [l3a_cFlow] using h1
      rw [hc']
      exact l3r_cut_coord_support_flow X y st w 𝒞 hyp hτ x hx k e
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc' : c = l3a_cSlack (m := I.m) (J := I.J) e := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
            have hrest : rest = Fin.castAdd I.J e := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cSlack] using hc1
          rw [hc']
          exact l3r_cut_coord_support_slack X y st w 𝒞 hyp hτ x hx k e
      | inr j =>
          have hc' : c = l3a_cLoad (m := I.m) j := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
            have hrest : rest = Fin.natAdd I.m j := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cLoad] using hc1
          rw [hc']
          exact l3r_cut_coord_support_load X y st w 𝒞 hyp hτ x hx k j

private lemma l3r_scanPairs_support_cut {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (i : Fin (I.m + (I.m + I.K))) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock i (l3a_pCut (J := I.J) k) ≠ 0 ↔
      ∃ p ∈ l3r_scanPairs x k, p.1 = i := by
  have hxblk : x.blockOf = I.block := l3r_rep_blockOf X y st w 𝒞 α h mu x hx
  have hinv1 : ∀ k', x.blockOf (x.blockInv k') = k' := by
    intro k'
    rw [hxblk]
    exact l3r_rep_inv1 X y st w 𝒞 α h mu x hx k'
  have hinv2 : ∀ j', x.blockInv (x.blockOf j') = j' := by
    intro j'
    rw [hxblk]
    exact l3r_rep_inv2 X y st w 𝒞 α h mu x hx j'
  have hinj : Function.Injective (l3a_blockOfCoord x) := l3r_blockOfCoord_inj x hinv2
  let c : Fin (I.m + (I.m + I.J)) := l3a_coordOfBlock x i
  have hbc : l3a_blockOfCoord x c = i :=
    l3r_blockOfCoord_coordOfBlock x hinv1 i
  conv_lhs => rw [← hbc]
  rw [l3r_cut_coord_support X y st w 𝒞 hyp hτ x hx k c,
    l3r_exists_scanPairs_block_iff x hinj k i]
  constructor
  · rintro ⟨val, hv⟩
    exact ⟨c, val, hbc, hv⟩
  · rintro ⟨c', val, hc', hv⟩
    have hcc : c' = c := hinj (hc'.trans hbc.symm)
    subst hcc
    exact ⟨val, hv⟩

private lemma l3r_bFlow_inj {m K : ℕ} {e e' : Fin m}
    (h : l3a_bFlow (K := K) e = l3a_bFlow (K := K) e') : e = e' := by
  have h1 := congrArg finSumFinEquiv.symm h
  simpa [l3r_finSum_symm_bFlow] using h1

private lemma l3r_bSlack_inj {m K : ℕ} {e e' : Fin m}
    (h : l3a_bSlack (m := m) (K := K) e = l3a_bSlack (m := m) (K := K) e') : e = e' := by
  have h1 := congrArg finSumFinEquiv.symm h
  simp only [l3r_finSum_symm_bSlack] at h1
  injection h1 with h2
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma l3r_bLoad_inj {m K : ℕ} {j j' : Fin K}
    (h : l3a_bLoad (m := m) j = l3a_bLoad (m := m) j') : j = j' := by
  have h1 := congrArg finSumFinEquiv.symm h
  simp only [l3r_finSum_symm_bLoad] at h1
  injection h1 with h2
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma l3r_bFlow_ne_bSlack {m K : ℕ} (e e' : Fin m) :
    l3a_bFlow (K := K) e ≠ l3a_bSlack (m := m) (K := K) e' := by
  intro h
  have h1 := congrArg finSumFinEquiv.symm h
  simp [l3r_finSum_symm_bFlow, l3r_finSum_symm_bSlack] at h1

private lemma l3r_bFlow_ne_bLoad {m K : ℕ} (e : Fin m) (k : Fin K) :
    l3a_bFlow (K := K) e ≠ l3a_bLoad (m := m) k := by
  intro h
  have h1 := congrArg finSumFinEquiv.symm h
  simp [l3r_finSum_symm_bFlow, l3r_finSum_symm_bLoad] at h1

private lemma l3r_bSlack_ne_bLoad {m K : ℕ} (e : Fin m) (k : Fin K) :
    l3a_bSlack (m := m) (K := K) e ≠ l3a_bLoad (m := m) k := by
  intro h
  have h1 := congrArg finSumFinEquiv.symm h
  simp [l3r_finSum_symm_bSlack, l3r_finSum_symm_bLoad] at h1
  have hv := congrArg Fin.val h1
  simp at hv
  omega

private lemma l3r_bLoad_ne_bFlow {m K : ℕ} (k : Fin K) (e : Fin m) :
    l3a_bLoad (m := m) k ≠ l3a_bFlow (K := K) e :=
  (l3r_bFlow_ne_bLoad e k).symm

private lemma l3r_bLoad_ne_bSlack {m K : ℕ} (k : Fin K) (e : Fin m) :
    l3a_bLoad (m := m) k ≠ l3a_bSlack (m := m) (K := K) e :=
  (l3r_bSlack_ne_bLoad e k).symm

private lemma l3r_blockOfCoord_cFlow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (e : Fin m) :
    l3a_blockOfCoord x (l3a_cFlow (J := J) e) = l3a_bFlow (K := K) e := by
  simp [l3a_blockOfCoord, l3a_cFlow, l3a_bFlow, l3a_finSum_symm_cFlow]

private lemma l3r_blockOfCoord_cSlack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (e : Fin m) :
    l3a_blockOfCoord x (l3a_cSlack (m := m) (J := J) e) = l3a_bSlack (m := m) (K := K) e := by
  simp [l3a_blockOfCoord, l3a_cSlack, l3a_bSlack, l3a_finSum_symm_cSlack,
    l3a_finSum_symm_cSlack']

private lemma l3r_blockOfCoord_cLoad {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (j : Fin J) :
    l3a_blockOfCoord x (l3a_cLoad (m := m) j) = l3a_bLoad (m := m) (x.blockOf j) := by
  simp [l3a_blockOfCoord, l3a_cLoad, l3a_bLoad, l3a_finSum_symm_cLoad,
    l3a_finSum_symm_cLoad']

private lemma l3r_finalCols_pCut {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) :
    l3r_finalCols x (l3a_pCut (J := J) k) = l3r_scanPairs x k := by
  unfold l3r_finalCols
  rw [l3r_symm_pCut]

private lemma l3r_finalCols_pLoad {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (l : Fin J) :
    l3r_finalCols x (l3a_pLoad (L := L) l) =
      ((List.finRange m).filter (fun e => x.group e = l)).map
        (fun e => (l3a_bFlow (K := K) e,
          |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|)) ++
      [(l3a_bLoad (m := m) (x.blockOf l), |(1 / 4 : ℝ)|)] := by
  unfold l3r_finalCols
  rw [l3r_symm_pLoad]

private lemma l3r_load_pos {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin I.J) : 0 < x.load j := by
  rw [l3r_rep_load X y st w 𝒞 α h mu x hx]
  simpa [BlockInstance.loadOf] using hyp.pos (.inr (.inr j))

private lemma l3r_coeff_pos {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) : 0 < x.coeff e := by
  rw [l3r_rep_coeff X y st w 𝒞 α h mu x hx]
  exact I.coeff_pos e

private lemma l3r_loadCol_val {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) :
    ∀ p ∈ l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l),
      p.2 = (sysE I X y st w 𝒞 hyp hτ).mBlock p.1 (l3a_pLoad (L := 𝒞.length) l) := by
  intro p hp
  rw [l3r_finalCols_pLoad] at hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · rcases List.mem_map.mp hp1 with ⟨e, he, rfl⟩
    have hgroup : x.group e = l := by
      have h := (List.mem_filter.mp he).2
      simpa using h
    dsimp only
    rw [← l3r_blockOfCoord_cFlow x e,
      l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx
        (l3a_cFlow (J := I.J) e) (l3a_pLoad (L := 𝒞.length) l)]
    rw [l3r_sysE_M_load_flow X y st w 𝒞 hyp hτ x hx l e, if_pos hgroup]
    congr 1
    rw [hgroup]
    ring
  · simp only [List.mem_singleton] at hp2
    subst hp2
    dsimp only
    rw [← l3r_blockOfCoord_cLoad x l,
      l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx (l3a_cLoad (m := I.m) l)
        (l3a_pLoad (L := 𝒞.length) l)]
    rw [l3r_sysE_M_load_load X y st w 𝒞 hyp hτ x hx l l]
    simp

private lemma l3r_loadCol_fst_nodup {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) :
    ((l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l)).map Prod.fst).Nodup := by
  rw [l3r_finalCols_pLoad]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def]
  have hfilter : ((List.finRange I.m).filter (fun e => decide (x.group e = l))).Nodup :=
    (List.nodup_finRange I.m).filter (fun e => decide (x.group e = l))
  have hmap : (List.map (fun e => l3a_bFlow (K := I.K) e)
      ((List.finRange I.m).filter (fun e => decide (x.group e = l)))).Nodup := by
    apply List.Nodup.map
    · intro a b hab
      exact l3r_bFlow_inj hab
    · exact hfilter
  rw [List.nodup_append]
  refine ⟨hmap, by simp, ?_⟩
  intro c hc d hd heq
  simp only [List.mem_singleton] at hd
  subst hd
  rw [List.mem_map] at hc
  rcases hc with ⟨e, _, rfl⟩
  exact l3r_bLoad_ne_bFlow (x.blockOf l) e heq.symm

private lemma l3r_load_exists_bFlow {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) (e : Fin I.m) :
    (∃ p ∈ l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l),
        p.1 = l3a_bFlow (K := I.K) e) ↔ x.group e = l := by
  rw [l3r_finalCols_pLoad]
  constructor
  · rintro ⟨p, hp, hp1⟩
    rcases List.mem_append.mp hp with hp1' | hp2
    · rcases List.mem_map.mp hp1' with ⟨e', he', rfl⟩
      have hg : x.group e' = l := by
        have h := (List.mem_filter.mp he').2
        simpa using h
      have heq : e' = e := l3r_bFlow_inj hp1
      subst heq
      exact hg
    · simp only [List.mem_singleton] at hp2
      subst hp2
      exact absurd hp1 (l3r_bLoad_ne_bFlow (x.blockOf l) e)
  · intro hg
    refine ⟨(l3a_bFlow (K := I.K) e,
      |0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))|), ?_, rfl⟩
    rw [List.mem_append]
    left
    apply List.mem_map.mpr
    refine ⟨e, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_finRange e, by simp [hg]⟩

private lemma l3r_load_exists_bSlack {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) (e : Fin I.m) :
    (∃ p ∈ l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l),
        p.1 = l3a_bSlack (m := I.m) (K := I.K) e) ↔ False := by
  rw [l3r_finalCols_pLoad]
  constructor
  · rintro ⟨p, hp, hp1⟩
    rcases List.mem_append.mp hp with hp1' | hp2
    · rcases List.mem_map.mp hp1' with ⟨e', he', rfl⟩
      exact l3r_bFlow_ne_bSlack e' e hp1
    · simp only [List.mem_singleton] at hp2
      subst hp2
      exact l3r_bLoad_ne_bSlack (x.blockOf l) e hp1
  · exact False.elim

private lemma l3r_load_exists_bLoad {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l j : Fin I.J) :
    (∃ p ∈ l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l),
        p.1 = l3a_bLoad (m := I.m) (x.blockOf j)) ↔ j = l := by
  rw [l3r_finalCols_pLoad]
  constructor
  · rintro ⟨p, hp, hp1⟩
    rcases List.mem_append.mp hp with hp1' | hp2
    · rcases List.mem_map.mp hp1' with ⟨e', he', rfl⟩
      exact absurd hp1 (l3r_bFlow_ne_bLoad e' (x.blockOf j))
    · simp only [List.mem_singleton] at hp2
      subst hp2
      have hblk : x.blockOf l = x.blockOf j := l3r_bLoad_inj hp1
      have hxblk : x.blockOf = I.block := l3r_rep_blockOf X y st w 𝒞 α h mu x hx
      have hinv2 : ∀ k, x.blockInv (x.blockOf k) = k := by
        intro k
        rw [hxblk]
        exact l3r_rep_inv2 X y st w 𝒞 α h mu x hx k
      calc
        j = x.blockInv (x.blockOf j) := (hinv2 j).symm
        _ = x.blockInv (x.blockOf l) := by rw [hblk]
        _ = l := hinv2 l
  · intro hjl
    subst j
    refine ⟨(l3a_bLoad (m := I.m) (x.blockOf l), |(1 / 4 : ℝ)|), ?_, rfl⟩
    rw [List.mem_append]
    right
    simp

private lemma l3r_load_coord_support {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock (l3a_blockOfCoord x c)
        (l3a_pLoad (L := 𝒞.length) l) ≠ 0 ↔
      ∃ p ∈ l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l),
        p.1 = l3a_blockOfCoord x c := by
  cases hc : finSumFinEquiv.symm c with
  | inl e =>
      have hc' : c = l3a_cFlow (J := I.J) e := by
        have h1 : c = finSumFinEquiv (Sum.inl e) := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
        simpa [l3a_cFlow] using h1
      rw [hc']
      rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx (l3a_cFlow (J := I.J) e)
          (l3a_pLoad (L := 𝒞.length) l)]
      rw [l3r_blockOfCoord_cFlow x e, abs_ne_zero,
        l3r_sysE_M_load_flow X y st w 𝒞 hyp hτ x hx l e]
      have hex := l3r_load_exists_bFlow X y st w 𝒞 α h mu x hx l e
      by_cases hg : x.group e = l
      · rw [if_pos hg]
        constructor
        · intro _; exact hex.mpr hg
        · intro _; apply div_ne_zero
          · apply neg_ne_zero.mpr
            exact mul_ne_zero (ne_of_gt (l3r_flow_pos X y st w 𝒞 α h mu hyp x hx e))
              (ne_of_gt (l3r_coeff_pos X y st w 𝒞 α h mu x hx e))
          · exact mul_ne_zero (by norm_num) (ne_of_gt (l3r_load_pos X y st w 𝒞 α h mu hyp x hx l))
      · rw [if_neg hg]
        constructor
        · intro h; exact absurd rfl h
        · intro h; exact absurd (hex.mp h) hg
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc' : c = l3a_cSlack (m := I.m) (J := I.J) e := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
            have hrest : rest = Fin.castAdd I.J e := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cSlack] using hc1
          rw [hc']
          rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx
              (l3a_cSlack (m := I.m) (J := I.J) e) (l3a_pLoad (L := 𝒞.length) l)]
          rw [l3r_blockOfCoord_cSlack x e, abs_ne_zero,
            l3r_sysE_M_load_slack X y st w 𝒞 hyp hτ x hx l e,
            l3r_load_exists_bSlack X y st w 𝒞 α h mu x hx l e]
          simp
      | inr j =>
          have hc' : c = l3a_cLoad (m := I.m) j := by
            have hc1 : c = finSumFinEquiv (Sum.inr rest) := by
              rw [← Equiv.apply_symm_apply finSumFinEquiv c, hc]
            have hrest : rest = Fin.natAdd I.m j := by
              have := congrArg finSumFinEquiv h2
              simpa using this
            rw [hrest] at hc1
            simpa [l3a_cLoad] using hc1
          rw [hc']
          rw [l3r_mBlock_blockOfCoord X y st w 𝒞 hyp hτ x hx
              (l3a_cLoad (m := I.m) j) (l3a_pLoad (L := 𝒞.length) l)]
          rw [l3r_blockOfCoord_cLoad x j, abs_ne_zero,
            l3r_sysE_M_load_load X y st w 𝒞 hyp hτ x hx l j,
            l3r_load_exists_bLoad X y st w 𝒞 α h mu x hx l j]
          by_cases hjl : j = l
          · rw [if_pos hjl]
            simp [hjl]
          · rw [if_neg hjl]
            simp [hjl]

private lemma l3r_loadCol_support {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (l : Fin I.J) (i : Fin (I.m + (I.m + I.K))) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock i (l3a_pLoad (L := 𝒞.length) l) ≠ 0 ↔
      ∃ p ∈ l3r_finalCols x (l3a_pLoad (L := 𝒞.length) l), p.1 = i := by
  have hxblk : x.blockOf = I.block := l3r_rep_blockOf X y st w 𝒞 α h mu x hx
  have hinv1 : ∀ k', x.blockOf (x.blockInv k') = k' := by
    intro k'
    rw [hxblk]
    exact l3r_rep_inv1 X y st w 𝒞 α h mu x hx k'
  let c : Fin (I.m + (I.m + I.J)) := l3a_coordOfBlock x i
  have hbc : l3a_blockOfCoord x c = i :=
    l3r_blockOfCoord_coordOfBlock x hinv1 i
  conv_lhs => rw [← hbc]
  rw [l3r_load_coord_support X y st w 𝒞 hyp hτ x hx l c, hbc]

private lemma l3r_finalCols_val {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) :
    ∀ p ∈ l3r_finalCols x j,
      p.2 = (sysE I X y st w 𝒞 hyp hτ).mBlock p.1 j := by
  intro p hp
  cases hj : finSumFinEquiv.symm j with
  | inl k =>
      have hj' : j = l3a_pCut (J := I.J) k := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pCut, hj]
      subst j
      rw [l3r_finalCols_pCut] at hp
      exact l3r_scanPairs_val X y st w 𝒞 hyp hτ x hx k p hp
  | inr l =>
      have hj' : j = l3a_pLoad (L := 𝒞.length) l := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pLoad, hj]
      subst j
      exact l3r_loadCol_val X y st w 𝒞 hyp hτ x hx l p hp

private lemma l3r_finalCols_support {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) (i : Fin (I.m + (I.m + I.K))) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock i j ≠ 0 ↔
      ∃ p ∈ l3r_finalCols x j, p.1 = i := by
  cases hj : finSumFinEquiv.symm j with
  | inl k =>
      have hj' : j = l3a_pCut (J := I.J) k := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pCut, hj]
      subst j
      rw [l3r_finalCols_pCut]
      exact l3r_scanPairs_support_cut X y st w 𝒞 hyp hτ x hx k i
  | inr l =>
      have hj' : j = l3a_pLoad (L := 𝒞.length) l := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pLoad, hj]
      subst j
      exact l3r_loadCol_support X y st w 𝒞 hyp hτ x hx l i

private lemma l3r_finalCols_fst_nodup {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) :
    ((l3r_finalCols x j).map Prod.fst).Nodup := by
  cases hj : finSumFinEquiv.symm j with
  | inl k =>
      have hj' : j = l3a_pCut (J := I.J) k := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pCut, hj]
      subst j
      rw [l3r_finalCols_pCut]
      exact l3r_scanPairs_fst_nodup X y st w 𝒞 α h mu x hx k
  | inr l =>
      have hj' : j = l3a_pLoad (L := 𝒞.length) l := by
        apply finSumFinEquiv.symm.injective
        rw [l3r_symm_pLoad, hj]
      subst j
      exact l3r_loadCol_fst_nodup X y st w 𝒞 α h mu x hx l

private lemma l3r_foldl_update_const {α : Type} {N : ℕ} (l : List (Fin N))
    (F init : Fin N → α) (hnd : l.Nodup) :
    l.foldl (fun arr i => Function.update arr i (F i)) init =
      fun i => if i ∈ l then F i else init i := by
  induction l generalizing init with
  | nil => funext i; simp
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons, ih (Function.update init a (F a)) hnd.2]
      funext i
      by_cases hia : i = a
      · subst i
        simp [Function.update_self, hnd.1]
      · rw [Function.update_of_ne hia]
        simp only [List.mem_cons, hia, false_or]

private lemma l3r_evalExact_buildFinArray_gen {A : Type} {N : ℕ}
    (f : Fin N → Method (OpRet ℝ) A) (init : Fin N → A) :
    ∀ l : List (Fin N),
      evalExact (l3a_buildFinArray f init l) =
        l.foldl (fun arr i => Function.update arr i (evalExact (f i))) init := by
  intro l
  induction l generalizing init with
  | nil => rfl
  | cons i is ih =>
      unfold l3a_buildFinArray
      simp only [evalExact_bind, evalExact_pure]
      exact ih (Function.update init i (evalExact (f i)))

private lemma l3r_evalExact_buildFinArray_finRange {A : Type} {N : ℕ}
    (f : Fin N → Method (OpRet ℝ) A) (init : Fin N → A) (F : Fin N → A)
    (hf : ∀ i, evalExact (f i) = F i) :
    evalExact (l3a_buildFinArray f init (List.finRange N)) = F := by
  rw [l3r_evalExact_buildFinArray_gen]
  have hnd := List.nodup_finRange N
  have hfold := l3r_foldl_update_const (List.finRange N) (fun i => evalExact (f i)) init hnd
  rw [hfold]
  funext i
  simp [List.mem_finRange, hf i]

private def l3r_prefixSums (acc : ℝ) : List ℝ → List ℝ
  | [] => [acc]
  | v :: vs => acc :: l3r_prefixSums (acc + v) vs

private lemma l3r_prefixLoopM_val (acc : ℝ) :
    ∀ vals : List ℝ,
      (evalExact (l3a_prefixLoopM (V := ℝ) acc vals)).val = l3r_prefixSums acc vals := by
  intro vals
  induction vals generalizing acc with
  | nil =>
      simp [l3a_prefixLoopM, l3r_prefixSums]
  | cons v vs ih =>
      unfold l3a_prefixLoopM
      simp only [evalExact_bind, evalExact_add]
      change acc :: (evalExact (l3a_prefixLoopM (acc + v) vs)).val =
        l3r_prefixSums acc (v :: vs)
      rw [ih (acc + v)]
      rfl

private lemma l3r_prefixSums_length (acc : ℝ) :
    ∀ vals : List ℝ, (l3r_prefixSums acc vals).length = vals.length + 1 := by
  intro vals
  induction vals generalizing acc with
  | nil => rfl
  | cons v vs ih =>
      simp [l3r_prefixSums, ih (acc + v)]

private lemma l3r_prefixSums_getElem? (acc : ℝ) :
    ∀ (vals : List ℝ) (k : ℕ), k ≤ vals.length →
      (l3r_prefixSums acc vals)[k]? = some (acc + (vals.take k).sum) := by
  intro vals
  induction vals generalizing acc with
  | nil =>
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [l3r_prefixSums]
  | cons v vs ih =>
      intro k hk
      cases k with
      | zero => simp [l3r_prefixSums]
      | succ k =>
          have hk' : k ≤ vs.length := by simpa using hk
          simp only [l3r_prefixSums, List.getElem?_cons_succ, List.take_succ_cons,
            List.sum_cons]
          rw [ih (acc + v) k hk']
          ring

private lemma l3r_dataPreLists_apply {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin (L + J)) :
    l3r_dataPreLists x j =
      l3r_prefixSums (evalExact (l3a_const (V := ℝ) 0))
        ((l3r_dataSorted x j).map Prod.snd) := by
  unfold l3r_dataPreLists
  let f : Fin (L + J) → Method (OpRet ℝ) (List ℝ) := fun j => do
    let a ← l3a_prefixLoopM (evalExact (l3a_const (V := ℝ) 0))
      ((l3r_dataSorted x j).map Prod.snd)
    pure a.val
  let F : Fin (L + J) → List ℝ := fun j =>
    l3r_prefixSums (evalExact (l3a_const (V := ℝ) 0))
      ((l3r_dataSorted x j).map Prod.snd)
  have hF : ∀ i, evalExact (f i) = F i := by
    intro i
    simp only [f, F, evalExact_bind]
    exact l3r_prefixLoopM_val _ _
  change evalExact (l3a_buildFinArray f (fun _ => []) (List.finRange (L + J))) j = F j
  rw [l3r_evalExact_buildFinArray_finRange f (fun _ => []) F hF]

private lemma l3r_fin_sum_filter_succ {M : Type} [AddCommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (k : ℕ) :
    (∑ i : Fin (n + 1) with i.val < k + 1, f i) =
      f 0 + ∑ i : Fin n with i.val < k, f i.succ := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ]
  have h0 : (0 : Fin (n + 1)).val < k + 1 := by simp
  rw [if_pos h0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ]
  by_cases hi : i.val < k
  · have hlt : i.val + 1 < k + 1 := Nat.succ_lt_succ hi
    rw [if_pos hlt, if_pos hi]
  · have hnot : ¬ i.val + 1 < k + 1 := by omega
    rw [if_neg hnot, if_neg hi]

private lemma l3r_sum_take_eq_finset {M : Type} [AddCommMonoid M] :
    ∀ (l : List M) (k : ℕ),
      (l.take k).sum =
        ∑ i : Fin l.length with i.val < k, l.get i := by
  intro l
  induction l with
  | nil => intro k; simp
  | cons a as ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
          rw [List.take_succ_cons, List.sum_cons]
          change a + (as.take k).sum =
            ∑ i : Fin (as.length + 1) with i.val < k + 1, (a :: as).get i
          rw [l3r_fin_sum_filter_succ
            (n := as.length) (f := fun i : Fin (as.length + 1) => (a :: as).get i) (k := k)]
          rw [ih k]
          simp [List.get_eq_getElem]

private lemma l3r_strictMono_get_fst {q : ℕ} {L : List (Fin q × ℝ)}
    (hp : L.Pairwise (fun a b => a.1 ≤ b.1))
    (hnd : (L.map Prod.fst).Nodup) :
    StrictMono (fun i : Fin L.length => (L.get i).1) := by
  intro i j hij
  have hle : (L.get i).1 ≤ (L.get j).1 := (List.pairwise_iff_get.mp hp) i j hij
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    let i' : Fin (L.map Prod.fst).length := ⟨i.val, by simp [i.isLt]⟩
    let j' : Fin (L.map Prod.fst).length := ⟨j.val, by simp [j.isLt]⟩
    have hget : (L.map Prod.fst).get i' = (L.map Prod.fst).get j' := by
      simp only [List.get_eq_getElem, List.getElem_map, i', j']
      exact heq
    have hij' : i' = j' := (List.nodup_iff_injective_get.mp hnd) hget
    have hvals : i.val = j.val := by
      have := congrArg Fin.val hij'
      simpa [i', j'] using this
    exact (ne_of_lt hij) (Fin.ext hvals)

private lemma l3r_sortedCols_fst_nodup {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) :
    ((l3r_sortedCols x j).map Prod.fst).Nodup := by
  unfold l3r_sortedCols
  have hperm : ((List.mergeSort (l3r_finalCols x j)
      (fun a b : Fin (I.m + (I.m + I.K)) × ℝ => a.1 ≤ b.1)).map Prod.fst).Perm
      ((l3r_finalCols x j).map Prod.fst) := by
    simpa using (List.mergeSort_perm (l3r_finalCols x j)
      (fun a b : Fin (I.m + (I.m + I.K)) × ℝ => a.1 ≤ b.1)).map Prod.fst
  exact hperm.nodup_iff.mpr
    (l3r_finalCols_fst_nodup X y st w 𝒞 α h mu x hx j)

private lemma l3r_sortedCols_pairwise {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin (L + J)) :
    (l3r_sortedCols x j).Pairwise (fun a b : Fin (m + (m + K)) × ℝ => a.1 ≤ b.1) := by
  unfold l3r_sortedCols
  exact List.pairwise_mergeSort' (r := fun a b : Fin (m + (m + K)) × ℝ => a.1 ≤ b.1)
    (l3r_finalCols x j)

private lemma l3r_exists_get_fst_iff_mem {q : ℕ} (L : List (Fin q × ℝ))
    (i : Fin q) :
    (∃ k : Fin L.length, (L.get k).1 = i) ↔ ∃ p ∈ L, p.1 = i := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨L.get k, List.get_mem L k, rfl⟩
  · rintro ⟨p, hp, hp1⟩
    rcases List.mem_iff_get.mp hp with ⟨k, rfl⟩
    exact ⟨k, hp1⟩

private lemma l3r_sum_take_snd_eq {q : ℕ} :
    ∀ (L : List (Fin q × ℝ)) (k : ℕ),
      ((L.map Prod.snd).take k).sum =
        ∑ i : Fin L.length with i.val < k, (L.get i).2 := by
  intro L
  induction L with
  | nil => intro k; simp
  | cons a as ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
          rw [List.map_cons, List.take_succ_cons, List.sum_cons]
          change a.2 + ((as.map Prod.snd).take k).sum =
            ∑ i : Fin (as.length + 1) with i.val < k + 1, ((a :: as).get i).2
          rw [l3r_fin_sum_filter_succ
            (f := fun i : Fin (as.length + 1) => ((a :: as).get i).2) (k := k)]
          rw [ih k]
          congr 1

private lemma l3r_dataSorted_val {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) :
    ∀ p ∈ l3r_dataSorted x j,
      p.2 = (sysE I X y st w 𝒞 hyp hτ).mBlock p.1 j := by
  intro p hp
  rw [l3r_dataSorted_eq x j] at hp
  unfold l3r_sortedCols at hp
  have hp' := List.mem_mergeSort.mp hp
  exact l3r_finalCols_val X y st w 𝒞 hyp hτ x hx j p hp'

private lemma l3r_dataSorted_strictMono {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) :
    StrictMono (fun i : Fin (l3r_dataSorted x j).length =>
      ((l3r_dataSorted x j).get i).1) := by
  have hpair : (l3r_dataSorted x j).Pairwise
      (fun a b : Fin (I.m + (I.m + I.K)) × ℝ => a.1 ≤ b.1) := by
    rw [l3r_dataSorted_eq x j]
    exact l3r_sortedCols_pairwise x j
  have hnod : ((l3r_dataSorted x j).map Prod.fst).Nodup := by
    rw [l3r_dataSorted_eq x j]
    exact l3r_sortedCols_fst_nodup X y st w 𝒞 α h mu x hx j
  exact l3r_strictMono_get_fst hpair hnod

private lemma l3r_dataSorted_support {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J)) (i : Fin (I.m + (I.m + I.K))) :
    (sysE I X y st w 𝒞 hyp hτ).mBlock i j ≠ 0 ↔
      ∃ k : Fin (l3r_dataSorted x j).length,
        ((l3r_dataSorted x j).get k).1 = i := by
  rw [l3r_exists_get_fst_iff_mem]
  have hmemiff : (∃ p ∈ l3r_dataSorted x j, p.1 = i) ↔
      ∃ p ∈ l3r_finalCols x j, p.1 = i := by
    have hEq := l3r_dataSorted_eq x j
    constructor
    · rintro ⟨p, hp, hp1⟩
      rw [hEq] at hp
      unfold l3r_sortedCols at hp
      exact ⟨p, List.mem_mergeSort.mp hp, hp1⟩
    · rintro ⟨p, hp, hp1⟩
      refine ⟨p, ?_, hp1⟩
      rw [hEq]
      unfold l3r_sortedCols
      exact List.mem_mergeSort.mpr hp
  rw [hmemiff]
  exact l3r_finalCols_support X y st w 𝒞 hyp hτ x hx j i

private lemma l3r_dataPreLists_colPre {I : BlockInstance} (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin (𝒞.length + I.J))
    (k : Fin ((l3r_dataSorted x j).length + 1)) :
    (l3r_dataPreLists x j).getD k.val (evalExact (l3a_const (V := ℝ) 0)) =
      ∑ k' : Fin (l3r_dataSorted x j).length with k'.val < k.val,
        (sysE I X y st w 𝒞 hyp hτ).mBlock
          (((l3r_dataSorted x j).get k').1) j := by
  let L := l3r_dataSorted x j
  change (l3r_dataPreLists x j).getD k.val (evalExact (l3a_const (V := ℝ) 0)) =
      ∑ k' : Fin L.length with k'.val < k.val,
        (sysE I X y st w 𝒞 hyp hτ).mBlock ((L.get k').1) j
  rw [l3r_dataPreLists_apply x j, evalExact_const_zero]
  have hklen : k.val ≤ (L.map Prod.snd).length := by
    rw [List.length_map]
    exact Nat.lt_succ_iff.mp k.isLt
  have hlenP : k.val < (l3r_prefixSums 0 (L.map Prod.snd)).length := by
    rw [l3r_prefixSums_length]
    omega
  rw [List.getD_eq_getElem _ _ hlenP]
  have hval : (l3r_prefixSums 0 (L.map Prod.snd))[k.val] =
      ((L.map Prod.snd).take k.val).sum := by
    have hsome : some ((l3r_prefixSums 0 (L.map Prod.snd))[k.val]) =
        some (((L.map Prod.snd).take k.val).sum) := by
      rw [← List.getElem?_eq_getElem hlenP]
      simpa using l3r_prefixSums_getElem? 0 (L.map Prod.snd) k.val hklen
    exact Option.some.inj hsome
  rw [hval, l3r_sum_take_snd_eq L k.val]
  apply Finset.sum_congr rfl
  intro i _
  exact l3r_dataSorted_val X y st w 𝒞 hyp hτ x hx j (L.get i) (List.get_mem L i)

private lemma l3r_dataRaw_cols {I : BlockInstance} (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := sysE I X y st w 𝒞 hyp hτ
    let L := fun j : Fin (𝒞.length + I.J) => l3r_dataSorted x j
    let P := l3r_dataPreLists x
    (∀ j, Function.Injective (fun i : Fin (L j).length => ((L j).get i).1)) ∧
    (∀ j i, S.mBlock i j ≠ 0 ↔
      ∃ k : Fin (L j).length, ((L j).get k).1 = i) ∧
    (∀ j (k : Fin ((L j).length + 1)),
      (P j).getD k.val (evalExact (l3a_const (V := ℝ) 0)) =
        ∑ k' : Fin (L j).length with k'.val < k.val,
          S.mBlock (((L j).get k').1) j) ∧
    (∀ j, StrictMono (fun i : Fin (L j).length => ((L j).get i).1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    exact (l3r_dataSorted_strictMono X y st w 𝒞 α h mu x hx j).injective
  · intro j i
    exact l3r_dataSorted_support X y st w 𝒞 hyp hτ x hx j i
  · intro j k
    exact l3r_dataPreLists_colPre X y st w 𝒞 hyp hτ x hx j k
  · intro j
    exact l3r_dataSorted_strictMono X y st w 𝒞 α h mu x hx j

-- Sketch: Columns are the transposed rows, block indices sorted increasingly, prefix sums of |entries| (one-coordinate blocks: `mBlock i j = |M (coord i) j|`). Work with `buildVal x = evalExact (buildDataM x)` (`evalExact_bind`,
-- `evalExact_ask`, `evalExact_pure` simp lemmas, Spec/Eval.lean) and the helper lemmas already
-- proved in Impl/BuildData.lean; the system's fields via `sysE`, `reindexE`, `system`, `colQ`,
-- `priceOf`, `loadPrice`, `AT` (`Equiv.symm_apply_apply` cancels `Fintype.equivFin`).
theorem buildRep_cols (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := sysE I X y st w 𝒞 hyp hτ
    let d := (buildVal x).1
    (∀ j, Function.Injective (d.colBlk j)) ∧ (∀ j i, S.mBlock i j ≠ 0 ↔ ∃ k, d.colBlk j k = i) ∧
      (∀ j (k : Fin (d.colLen j + 1)),
        d.colPre j k = ∑ k' : Fin (d.colLen j) with k'.val < k.val, S.mBlock (d.colBlk j k') j) ∧
      (∀ j, StrictMono (d.colBlk j)) := by
  dsimp only
  rw [l3r_buildVal_fst_eq_raw x]
  exact l3r_dataRaw_cols X y st w 𝒞 hyp hτ x hx

end BlockFlow.Impl
