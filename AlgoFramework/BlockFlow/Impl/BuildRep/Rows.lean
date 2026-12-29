import BlockFlow.Impl.BuildSpec

/-!
# Correctness of `buildDataM`: rows of M (task L3r-Rows)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep Finset

/-! ### Exact evaluation of the build -/

private lemma l3r_eval_spec {A : Type} {p : Method (OpRet ℝ) A} {P : A → Prop}
    (h : (p.link exact).Ensures P) : P (evalExact p) := by
  induction p with
  | done x => exact h
  | call q k ih =>
    cases q with
    | const c =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.const c)) (h ⟨evalOp (OpQ.const c), rfl⟩)
    | add a b =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.add a b)) (h ⟨evalOp (OpQ.add a b), rfl⟩)
    | sub a b =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.sub a b)) (h ⟨evalOp (OpQ.sub a b), rfl⟩)
    | mul a b =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.mul a b)) (h ⟨evalOp (OpQ.mul a b), rfl⟩)
    | div a b =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.div a b)) (h ⟨evalOp (OpQ.div a b), rfl⟩)
    | abs a =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.abs a)) (h ⟨evalOp (OpQ.abs a), rfl⟩)
    | le a b =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.le a b)) (h ⟨evalOp (OpQ.le a b), rfl⟩)
    | H a =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.H a)) (h ⟨evalOp (OpQ.H a), rfl⟩)
    | Hinv a =>
      simp only [exact, Method.ask, Method.thenDo, Method.link, Method.ensures_bind,
        Method.ensures_ask] at h
      exact ih (evalOp (OpQ.Hinv a)) (h ⟨evalOp (OpQ.Hinv a), rfl⟩)

private lemma l3r_eval_const (q : ℚ) :
    evalExact (l3a_const (V := ℝ) q) = (q : ℝ) :=
  l3r_eval_spec (l3a_const_spec q)

private lemma l3r_eval_zero : evalExact (l3a_const (V := ℝ) 0) = 0 := by
  rw [l3r_eval_const]; norm_num
private lemma l3r_eval_one : evalExact (l3a_const (V := ℝ) 1) = 1 := by
  rw [l3r_eval_const]; norm_num
private lemma l3r_eval_negOne : evalExact (l3a_const (V := ℝ) (-1)) = -1 := by
  rw [l3r_eval_const]; norm_num
private lemma l3r_eval_four : evalExact (l3a_const (V := ℝ) 4) = 4 := by
  rw [l3r_eval_const]; norm_num
private lemma l3r_eval_quarter : evalExact (l3a_const (V := ℝ) (1 / 4)) = 1 / 4 := by
  rw [l3r_eval_const]; norm_num

private lemma l3r_eval_add (a b : ℝ) : evalExact (l3a_add a b) = a + b :=
  l3r_eval_spec (l3a_add_spec a b)
private lemma l3r_eval_sub (a b : ℝ) : evalExact (l3a_sub a b) = a - b :=
  l3r_eval_spec (l3a_sub_spec a b)
private lemma l3r_eval_mul (a b : ℝ) : evalExact (l3a_mul a b) = a * b :=
  l3r_eval_spec (l3a_mul_spec a b)
private lemma l3r_eval_div (a b : ℝ) : evalExact (l3a_div a b) = a / b :=
  l3r_eval_spec (l3a_div_spec a b)
private lemma l3r_eval_abs (a : ℝ) : evalExact (l3a_abs a) = |a| :=
  l3r_eval_spec (l3a_abs_spec a)

private lemma l3r_eval_cutLoop {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (ks : List (Fin L))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) :
    evalExact (l3a_cutLoop x resBal resCap 0 ks rows cols gc) =
      List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks := by
  have h := l3r_eval_spec (l3a_cutLoop_spec x resBal resCap 0 rfl ks rows cols gc)
  simpa using h

private lemma l3r_eval_flowLoadLoop {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K)
    (es : List (Fin m))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) :
    evalExact (l3a_flowLoadLoop x 0 4 es rows cols) =
      (List.foldl (l3a_flowStepRow x 0 4) rows es,
       List.foldl (l3a_flowStepCol x 0 4) cols es) := by
  have h := l3r_eval_spec (l3a_flowLoadLoop_spec x 0 4 es rows cols)
  exact Prod.ext h.1 h.2

private lemma l3r_eval_loadLoop {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resLoad : Fin J → ℝ)
    (js : List (Fin J))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) :
    evalExact (l3a_loadLoop x 4 (1 / 4) resLoad js rows cols gc) =
      (List.foldl (l3a_loadStepRow x (1 / 4)) rows js,
       List.foldl (l3a_loadStepCol x (1 / 4)) cols js,
       List.foldl (l3a_loadStepG x 4 resLoad) gc js) := by
  have h := l3r_eval_spec (l3a_loadLoop_spec x 4 (1 / 4) resLoad js rows cols gc)
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

private noncomputable def l3r_results {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :=
  let zero : ℝ := evalExact (l3a_const 0)
  let one : ℝ := evalExact (l3a_const 1)
  let negOne : ℝ := evalExact (l3a_const (-1))
  let four : ℝ := evalExact (l3a_const 4)
  let quarter : ℝ := evalExact (l3a_const (1 / 4))
  let denomAH : ℝ := evalExact (l3a_mul x.alpha x.h)
  let resBal : Fin n → ℝ := evalExact (l3a_buildFinArray
    (fun v => l3a_resBalVertex x zero v) (fun _ => zero) (List.finRange n))
  let resCap : Fin m → ℝ := evalExact (l3a_buildFinArray
    (fun e => l3a_resCap x e) (fun _ => zero) (List.finRange m))
  let resLoad : Fin J → ℝ := evalExact (l3a_buildFinArray
    (fun j => l3a_resLoadVertex x zero j) (fun _ => zero) (List.finRange J))
  let coefs : Fin (m + (m + J)) → ℝ × ℝ × ℝ := evalExact (l3a_buildFinArray
    (fun c => l3a_coefAt x one denomAH c)
    (fun _ => (zero, zero, zero)) (List.finRange (m + (m + J))))
  let N : ℕ := m + (m + J)
  let p : ℕ := L + J
  let q : ℕ := m + (m + K)
  let f0coord : Fin N → ℝ := evalExact (l3a_buildFinArray
    (fun c => l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2)
    (fun _ => zero) (List.finRange N))
  let f0 : Fin (m + (m + K)) → ℝ := evalExact (l3a_f0Loop
    (l3a_blockOfCoord x) f0coord (List.finRange N) (fun _ => zero))
  let rows0 : Fin N → List (Fin p × ℝ × ℝ) := fun _ => []
  let cols0 : Fin p → List (Fin q × ℝ) := fun _ => []
  let gc0 : Fin p → ℝ := fun _ => zero
  let st1 := evalExact (l3a_cutLoop x resBal resCap zero (List.finRange L) rows0 cols0 gc0)
  let rows1 : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) := st1.1
  let cols1 : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) := st1.2.1
  let gc1 : Fin (L + J) → ℝ := st1.2.2
  let rc2 := evalExact (l3a_flowLoadLoop x zero four (List.finRange m) rows1 cols1)
  let rows2 : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) := rc2.1
  let cols2 : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) := rc2.2
  let st3 := evalExact (l3a_loadLoop x four quarter resLoad (List.finRange J) rows2 cols2 gc1)
  let rows3 : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) := st3.1
  let cols3 : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) := st3.2.1
  let gc3 : Fin (L + J) → ℝ := st3.2.2
  let sortedCols : Fin p → List (Fin q × ℝ) := fun j =>
    List.mergeSort (cols3 j) (fun a b : Fin q × ℝ => a.1 ≤ b.1)
  let preLists : Fin p → List ℝ := evalExact (l3a_buildFinArray
    (fun j => l3a_prefixLoopM zero ((sortedCols j).map Prod.snd))
    (fun _ => []) (List.finRange p))
  let loVal : ℝ := evalExact (l3a_div negOne x.h)
  (l3a_mkOut x zero loVal coefs f0 gc3 rows3 sortedCols preLists, rows3)

private noncomputable def l3r_rows {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :=
  (l3r_results x).2

private lemma l3r_buildVal_eq_results {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    buildVal x = (l3r_results x).1 := by
  simp only [buildVal, buildDataM, l3a_buildDataM, evalExact_bind, evalExact_ask, evalExact_pure,
    l3r_results]


/-! ### Generic update/append fold lemmas -/

private lemma l3r_applyRowUps_apply {N p : ℕ}
    (rows : Fin N → List (Fin p × ℝ × ℝ)) (col : Fin p)
    (ups : List (Fin N × ℝ)) (c : Fin N) :
    (l3a_applyRowUps rows col ups) c =
      rows c ++ ((ups.filter (fun u => u.1 = c)).map (fun u => (col, u.2, |u.2|))) := by
  unfold l3a_applyRowUps
  induction ups generalizing rows with
  | nil => simp
  | cons u us ih =>
      simp only [List.foldl_cons]
      rw [ih (Function.update rows u.1 (rows u.1 ++ [(col, u.2, |u.2|)]))]
      by_cases hu : u.1 = c
      · subst hu
        simp [Function.update_self, List.filter_cons, List.map_cons]
      · have hupd : Function.update rows u.1 (rows u.1 ++ [(col, u.2, |u.2|)]) c = rows c :=
          Function.update_of_ne (fun h => hu h.symm) _ _
        rw [hupd]
        simp [List.filter_cons, List.map_cons, hu]

private lemma l3r_foldl_update_append_ne {N : ℕ} {A B : Type}
    (f : A → Fin N) (g : A → List B)
    (init : Fin N → List B) (l : List A) (c : Fin N)
    (hc : ∀ a ∈ l, f a ≠ c) :
    (List.foldl (fun rows a => Function.update rows (f a) (rows (f a) ++ g a)) init l) c =
      init c := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons]
      have hfa : f a ≠ c := hc a (by simp)
      have ha : ∀ b ∈ as, f b ≠ c := by
        intro b hb
        exact hc b (by simp [hb])
      rw [ih (Function.update init (f a) (init (f a) ++ g a)) ha]
      exact Function.update_of_ne hfa.symm _ _

private lemma l3r_foldl_update_append_same {N : ℕ} {A B : Type}
    (f : A → Fin N) (hf : Function.Injective f) (g : A → List B)
    (init : Fin N → List B) (l : List A) (hl : l.Nodup) (a : A) (ha : a ∈ l) :
    (List.foldl (fun rows b => Function.update rows (f b) (rows (f b) ++ g b)) init l) (f a) =
      init (f a) ++ g a := by
  induction l generalizing init with
  | nil => simp at ha
  | cons b bs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      by_cases hba : b = a
      · subst b
        have hne : ∀ x ∈ bs, f x ≠ f a := by
          intro x hx heq
          exact hl.1 (hf heq ▸ hx)
        rw [l3r_foldl_update_append_ne f g
          (Function.update init (f a) (init (f a) ++ g a)) bs (f a) hne]
        exact Function.update_self (f a) (init (f a) ++ g a) init
      · have ha' : a ∈ bs := by
          rcases List.mem_cons.mp ha with h | h
          · exact absurd h (Ne.symm hba)
          · exact h
        have hfb : f b ≠ f a := fun heq => hba (hf heq)
        rw [ih (init := Function.update init (f b) (init (f b) ++ g b)) hl.2 ha']
        rw [Function.update_of_ne (fun h => hfb h.symm)]

/-! ### Cut-row fold -/

private noncomputable def l3r_cutContrib {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (c : Fin (m + (m + J))) :
    List (Fin (L + J) × ℝ × ℝ) :=
  ((l3a_scan2Ups x k (l3a_cutW x k) (-(l3a_cutW x k)) (x.cuts k)).filter
      (fun u => u.1 = c)).map (fun u => (l3a_pCut k, u.2, |u.2|))

private noncomputable def l3r_cutRowStep {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) (k : Fin L) :
    Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) :=
  l3a_applyRowUps rows (l3a_pCut k)
    (l3a_scan2Ups x k (l3a_cutW x k) (-(l3a_cutW x k)) (x.cuts k))

private lemma l3r_foldl_cutStep_rows {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (ks : List (Fin L))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) :
    (List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks).1 =
      List.foldl (l3r_cutRowStep x) rows ks := by
  induction ks generalizing rows cols gc with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldl_cons]
      have hcut := ih (l3a_cutStep x resBal resCap (rows, (cols, gc)) k).1
        (l3a_cutStep x resBal resCap (rows, (cols, gc)) k).2.1
        (l3a_cutStep x resBal resCap (rows, (cols, gc)) k).2.2
      rw [hcut]
      have hstep : (l3a_cutStep x resBal resCap (rows, (cols, gc)) k).1 =
          l3r_cutRowStep x rows k := by
        simp only [l3a_cutStep, l3r_cutRowStep]
      rw [hstep]

private lemma l3r_foldl_cutRowStep_apply {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (ks : List (Fin L))
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (c : Fin (m + (m + J))) :
    (List.foldl (l3r_cutRowStep x) rows ks) c =
      List.foldl (fun acc k => acc ++ l3r_cutContrib x k c) (rows c) ks := by
  induction ks generalizing rows with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldl_cons]
      have hstep : (l3r_cutRowStep x rows k) c = rows c ++ l3r_cutContrib x k c := by
        simp [l3r_cutRowStep, l3r_cutContrib, l3r_applyRowUps_apply]
      rw [ih (l3r_cutRowStep x rows k), hstep]




/-! ### Coordinate map injectivity and distinctness -/

private lemma l3r_cFlow_inj {m J : ℕ} : Function.Injective (fun e : Fin m => l3a_cFlow (J := J) e) := by
  intro a b h
  simpa [l3a_cFlow] using (Fin.castAdd_inj.mp h)

private lemma l3r_cSlack_inj {m J : ℕ} :
    Function.Injective (fun e : Fin m => l3a_cSlack (m := m) (J := J) e) := by
  intro a b h
  have h1 : Fin.castAdd J a = Fin.castAdd J b := by
    simpa [l3a_cSlack] using (Fin.natAdd_inj m).mp h
  exact Fin.castAdd_inj.mp h1

private lemma l3r_cLoad_inj {m J : ℕ} :
    Function.Injective (fun j : Fin J => l3a_cLoad (m := m) j) := by
  intro a b h
  have h1 : Fin.natAdd m a = Fin.natAdd m b := by
    simpa [l3a_cLoad] using (Fin.natAdd_inj m).mp h
  exact (Fin.natAdd_inj m).mp h1

private lemma l3r_cFlow_ne_cSlack {m J : ℕ} (e f : Fin m) :
    l3a_cFlow (J := J) e ≠ l3a_cSlack (m := m) (J := J) f := by
  intro h
  have hv := congrArg Fin.val h
  simp [l3a_cFlow, l3a_cSlack] at hv
  omega

private lemma l3r_cFlow_ne_cLoad {m J : ℕ} (e : Fin m) (j : Fin J) :
    l3a_cFlow (J := J) e ≠ l3a_cLoad (m := m) j := by
  intro h
  have hv := congrArg Fin.val h
  simp [l3a_cFlow, l3a_cLoad] at hv
  omega

private lemma l3r_cSlack_ne_cLoad {m J : ℕ} (e : Fin m) (j : Fin J) :
    l3a_cSlack (m := m) (J := J) e ≠ l3a_cLoad (m := m) j := by
  intro h
  have hv := congrArg Fin.val h
  simp [l3a_cSlack, l3a_cLoad] at hv
  omega

private lemma l3r_cSlack_ne_cFlow {m J : ℕ} (e f : Fin m) :
    l3a_cSlack (m := m) (J := J) e ≠ l3a_cFlow (J := J) f :=
  (l3r_cFlow_ne_cSlack f e).symm

private lemma l3r_cLoad_ne_cFlow {m J : ℕ} (j : Fin J) (e : Fin m) :
    l3a_cLoad (m := m) j ≠ l3a_cFlow (J := J) e :=
  (l3r_cFlow_ne_cLoad e j).symm

private lemma l3r_cLoad_ne_cSlack {m J : ℕ} (j : Fin J) (e : Fin m) :
    l3a_cLoad (m := m) j ≠ l3a_cSlack (m := m) (J := J) e :=
  (l3r_cSlack_ne_cLoad e j).symm

private lemma l3r_pCut_inj {L J : ℕ} :
    Function.Injective (fun k : Fin L => l3a_pCut (J := J) k) := by
  intro a b h
  simpa [l3a_pCut] using (Fin.castAdd_inj.mp h)

private lemma l3r_pCut_ne_pLoad {L J : ℕ} (k : Fin L) (j : Fin J) :
    l3a_pCut (J := J) k ≠ l3a_pLoad (L := L) j := by
  intro h
  have hv := congrArg Fin.val h
  simp [l3a_pCut, l3a_pLoad] at hv
  omega

private lemma l3r_pLoad_ne_pCut {L J : ℕ} (j : Fin J) (k : Fin L) :
    l3a_pLoad (L := L) (J := J) j ≠ l3a_pCut (J := J) k :=
  (l3r_pCut_ne_pLoad k j).symm

private lemma l3r_origIdx_inj {n m : ℕ} :
    Function.Injective (fun v : Fin n => l3a_origIdx (m := m) v) := by
  intro a b h
  simpa [l3a_origIdx] using h

private lemma l3r_midIdx_inj {n m : ℕ} :
    Function.Injective (fun e : Fin m => l3a_midIdx (n := n) e) := by
  intro a b h
  simpa [l3a_midIdx] using h

private lemma l3r_origIdx_ne_midIdx {n m : ℕ} (v : Fin n) (e : Fin m) :
    l3a_origIdx (m := m) v ≠ l3a_midIdx (n := n) e := by
  intro h
  have := congrArg finSumFinEquiv.symm h
  simp [l3a_origIdx, l3a_midIdx] at this

private lemma l3r_midIdx_ne_origIdx {n m : ℕ} (e : Fin m) (v : Fin n) :
    l3a_midIdx (n := n) e ≠ l3a_origIdx (m := m) v :=
  (l3r_origIdx_ne_midIdx v e).symm


private lemma l3r_vUps_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (e : Fin m) :
    ∀ es : List (Fin m), es.Nodup →
      ((l3a_vUps x k denom v es).filter
          (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
        if x.tail e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k ∧ e ∈ es
        then [x.flow e / denom] else [] := by
  intro es
  induction es with
  | nil =>
      intro _
      rw [l3a_vUps]
      simp
  | cons h hs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hmem : h ∉ hs := hnd.1
      have ih' := ih hnd.2
      rw [l3a_vUps]
      rw [List.filter_append, List.map_append]
      rw [List.filter_append, List.map_append]
      have hp1 :
          ((if x.tail h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k then
              [(l3a_cFlow (J := J) h, x.flow h / denom)] else []).filter
              (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
            if h = e ∧ x.tail e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k
            then [x.flow e / denom] else [] := by
        by_cases he : h = e
        · subst h
          by_cases ht : x.tail e = v <;> by_cases hm : l3a_midIdx (n := n) e ∉ x.cuts k <;>
            simp [ht, hm]
        · have hne : l3a_cFlow (J := J) h ≠ l3a_cFlow (J := J) e :=
            fun hh => he (l3r_cFlow_inj hh)
          by_cases hc : x.tail h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k <;>
            simp [hc, he, hne]
      have hp2 :
          ((if x.head h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k then
              [(l3a_cSlack (m := m) (J := J) h, x.slack h / denom)] else []).filter
              (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd = [] := by
        by_cases hc : x.head h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k <;>
          simp [hc, l3r_cSlack_ne_cFlow (m := m) (J := J) h e]
      rw [hp1, hp2, ih']
      split_ifs with h1 h2 h3 <;> simp_all [List.mem_cons]

private lemma l3r_vUps_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (e : Fin m) :
    ∀ es : List (Fin m), es.Nodup →
      ((l3a_vUps x k denom v es).filter
          (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
        if x.head e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k ∧ e ∈ es
        then [x.slack e / denom] else [] := by
  intro es
  induction es with
  | nil =>
      intro _
      rw [l3a_vUps]
      simp
  | cons h hs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hmem : h ∉ hs := hnd.1
      have ih' := ih hnd.2
      rw [l3a_vUps]
      rw [List.filter_append, List.map_append]
      rw [List.filter_append, List.map_append]
      have hp1 :
          ((if x.tail h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k then
              [(l3a_cFlow (J := J) h, x.flow h / denom)] else []).filter
              (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd = [] := by
        by_cases hc : x.tail h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k <;>
          simp [hc, l3r_cFlow_ne_cSlack (m := m) (J := J) h e]
      have hp2 :
          ((if x.head h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k then
              [(l3a_cSlack (m := m) (J := J) h, x.slack h / denom)] else []).filter
              (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
            if h = e ∧ x.head e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k
            then [x.slack e / denom] else [] := by
        by_cases he : h = e
        · subst h
          by_cases ht : x.head e = v <;> by_cases hm : l3a_midIdx (n := n) e ∉ x.cuts k <;>
            simp [ht, hm]
        · have hne : l3a_cSlack (m := m) (J := J) h ≠ l3a_cSlack (m := m) (J := J) e :=
            fun hh => he (l3r_cSlack_inj hh)
          by_cases hc : x.head h = v ∧ l3a_midIdx (n := n) h ∉ x.cuts k <;>
            simp [hc, he, hne]
      rw [hp1, hp2, ih']
      split_ifs with h1 h2 h3 <;> simp_all [List.mem_cons]

private lemma l3r_midUps_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (e : Fin m) :
    ((l3a_midUps x k denom e).filter
        (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
      if l3a_origIdx (x.tail e) ∉ x.cuts k then [x.flow e / denom] else [] := by
  rw [l3a_midUps, List.filter_append, List.map_append]
  by_cases h1 : l3a_origIdx (x.tail e) ∉ x.cuts k <;>
    by_cases h2 : l3a_origIdx (x.head e) ∉ x.cuts k <;>
    simp [h1, h2, l3r_cSlack_ne_cFlow (m := m) (J := J) e]

private lemma l3r_midUps_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (e : Fin m) :
    ((l3a_midUps x k denom e).filter
        (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
      if l3a_origIdx (x.head e) ∉ x.cuts k then [x.slack e / denom] else [] := by
  rw [l3a_midUps, List.filter_append, List.map_append]
  by_cases h1 : l3a_origIdx (x.tail e) ∉ x.cuts k <;>
    by_cases h2 : l3a_origIdx (x.head e) ∉ x.cuts k <;>
    simp [h1, h2, l3r_cFlow_ne_cSlack (m := m) (J := J) e]


private lemma l3r_midUps_flow_any {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (e' e : Fin m) :
    ((l3a_midUps x k denom e').filter
        (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
      if e' = e ∧ l3a_origIdx (x.tail e) ∉ x.cuts k then [x.flow e / denom] else [] := by
  by_cases he : e' = e
  · subst e'
    rw [l3r_midUps_flow x k denom e]
    simp
  · have hne : l3a_cFlow (J := J) e' ≠ l3a_cFlow (J := J) e :=
      fun hh => he (l3r_cFlow_inj hh)
    rw [l3a_midUps, List.filter_append, List.map_append]
    by_cases h1 : l3a_origIdx (x.tail e') ∉ x.cuts k <;>
      by_cases h2 : l3a_origIdx (x.head e') ∉ x.cuts k <;>
      simp [h1, h2, he, hne, l3r_cSlack_ne_cFlow (m := m) (J := J) e' e]

private lemma l3r_midUps_slack_any {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (e' e : Fin m) :
    ((l3a_midUps x k denom e').filter
        (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
      if e' = e ∧ l3a_origIdx (x.head e) ∉ x.cuts k then [x.slack e / denom] else [] := by
  by_cases he : e' = e
  · subst e'
    rw [l3r_midUps_slack x k denom e]
    simp
  · have hne : l3a_cSlack (m := m) (J := J) e' ≠ l3a_cSlack (m := m) (J := J) e :=
      fun hh => he (l3r_cSlack_inj hh)
    rw [l3a_midUps, List.filter_append, List.map_append]
    by_cases h1 : l3a_origIdx (x.tail e') ∉ x.cuts k <;>
      by_cases h2 : l3a_origIdx (x.head e') ∉ x.cuts k <;>
      simp [h1, h2, he, hne, l3r_cFlow_ne_cSlack (m := m) (J := J) e' e]

private lemma l3r_scan2Ups_filter_flow {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (W negW : ℝ) (e : Fin m)
    (hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v))
    (hincnd : ∀ v, (x.inc v).Nodup) :
    ∀ us : List (Fin (n + m)),
      ((l3a_scan2Ups x k W negW us).filter
          (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
        us.filterMap (fun u =>
          if u = l3a_origIdx (x.tail e) ∧ l3a_midIdx (n := n) e ∉ x.cuts k then
            some (x.flow e / negW)
          else if u = l3a_midIdx (n := n) e ∧ l3a_origIdx (x.tail e) ∉ x.cuts k then
            some (x.flow e / W)
          else none) := by
  intro us
  induction us with
  | nil =>
      rw [l3a_scan2Ups]
      simp
  | cons u us ih =>
      rw [l3a_scan2Ups]
      cases hsym : finSumFinEquiv.symm u with
      | inl v =>
          have hu : u = l3a_origIdx (m := m) v := by
            simpa [l3a_origIdx] using congrArg finSumFinEquiv hsym
          simp only [hsym]
          rw [List.filter_append, List.map_append, ih]
          have hv := l3r_vUps_flow x k negW v e (x.inc v) (hincnd v)
          have hcond : (x.tail e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k ∧ e ∈ x.inc v) ↔
              (x.tail e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k) := by
            constructor
            · intro h; exact ⟨h.1, h.2.1⟩
            · intro h; refine ⟨h.1, h.2, ?_⟩
              rw [hinc v e]; exact Or.inl h.1
          have hv' : ((l3a_vUps x k negW v (x.inc v)).filter
                (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
              if x.tail e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k
              then [x.flow e / negW] else [] := by
            rw [hv]
            exact if_congr hcond rfl rfl
          rw [hv']
          rw [List.filterMap_cons]
          by_cases hc : x.tail e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k
          · have hfirst : u = l3a_origIdx (x.tail e) ∧ l3a_midIdx (n := n) e ∉ x.cuts k := by
              constructor
              · rw [hu, hc.1]
              · exact hc.2
            have hsecond : ¬ (u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.tail e) ∉ x.cuts k) := by
              intro h2
              exact l3r_origIdx_ne_midIdx v e (hu.symm.trans h2.1)
            simp [hc, hfirst, hsecond]
          · have hfirst : ¬ (u = l3a_origIdx (x.tail e) ∧
                l3a_midIdx (n := n) e ∉ x.cuts k) := by
              rintro ⟨h1, h2⟩
              apply hc
              constructor
              · rw [hu] at h1
                exact (l3r_origIdx_inj h1).symm
              · exact h2
            have hsecond : ¬ (u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.tail e) ∉ x.cuts k) := by
              rintro ⟨h1, _⟩
              exact l3r_origIdx_ne_midIdx v e (hu.symm.trans h1)
            simp [hc, hfirst, hsecond]
      | inr e' =>
          have hu : u = l3a_midIdx (n := n) e' := by
            simpa [l3a_midIdx] using congrArg finSumFinEquiv hsym
          simp only [hsym]
          rw [List.filter_append, List.map_append, ih]
          rw [l3r_midUps_flow_any x k W e' e]
          rw [List.filterMap_cons]
          by_cases hc : e' = e ∧ l3a_origIdx (x.tail e) ∉ x.cuts k
          · have hfirst : ¬ (u = l3a_origIdx (x.tail e) ∧
                l3a_midIdx (n := n) e ∉ x.cuts k) := by
              rintro ⟨h1, _⟩
              exact l3r_midIdx_ne_origIdx e' (x.tail e) (hu.symm.trans h1)
            have hsecond : u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.tail e) ∉ x.cuts k := by
              constructor
              · rw [hu, hc.1]
              · exact hc.2
            rw [if_pos hc, if_neg hfirst, if_pos hsecond]
            simp
          · have hfirst : ¬ (u = l3a_origIdx (x.tail e) ∧
                l3a_midIdx (n := n) e ∉ x.cuts k) := by
              rintro ⟨h1, _⟩
              exact l3r_midIdx_ne_origIdx e' (x.tail e) (hu.symm.trans h1)
            have hsecond : ¬ (u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.tail e) ∉ x.cuts k) := by
              rintro ⟨h1, h2⟩
              apply hc
              constructor
              · rw [hu] at h1
                exact l3r_midIdx_inj h1
              · exact h2
            rw [if_neg hc, if_neg hfirst, if_neg hsecond]
            simp

private lemma l3r_scan2Ups_filter_slack {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (W negW : ℝ) (e : Fin m)
    (hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v))
    (hincnd : ∀ v, (x.inc v).Nodup) :
    ∀ us : List (Fin (n + m)),
      ((l3a_scan2Ups x k W negW us).filter
          (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
        us.filterMap (fun u =>
          if u = l3a_origIdx (x.head e) ∧ l3a_midIdx (n := n) e ∉ x.cuts k then
            some (x.slack e / negW)
          else if u = l3a_midIdx (n := n) e ∧ l3a_origIdx (x.head e) ∉ x.cuts k then
            some (x.slack e / W)
          else none) := by
  intro us
  induction us with
  | nil =>
      rw [l3a_scan2Ups]
      simp
  | cons u us ih =>
      rw [l3a_scan2Ups]
      cases hsym : finSumFinEquiv.symm u with
      | inl v =>
          have hu : u = l3a_origIdx (m := m) v := by
            simpa [l3a_origIdx] using congrArg finSumFinEquiv hsym
          simp only [hsym]
          rw [List.filter_append, List.map_append, ih]
          have hv := l3r_vUps_slack x k negW v e (x.inc v) (hincnd v)
          have hcond : (x.head e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k ∧ e ∈ x.inc v) ↔
              (x.head e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k) := by
            constructor
            · intro h; exact ⟨h.1, h.2.1⟩
            · intro h; refine ⟨h.1, h.2, ?_⟩
              rw [hinc v e]; exact Or.inr h.1
          have hv' : ((l3a_vUps x k negW v (x.inc v)).filter
                (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
              if x.head e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k
              then [x.slack e / negW] else [] := by
            rw [hv]
            exact if_congr hcond rfl rfl
          rw [hv']
          rw [List.filterMap_cons]
          by_cases hc : x.head e = v ∧ l3a_midIdx (n := n) e ∉ x.cuts k
          · have hfirst : u = l3a_origIdx (x.head e) ∧ l3a_midIdx (n := n) e ∉ x.cuts k := by
              constructor
              · rw [hu, hc.1]
              · exact hc.2
            have hsecond : ¬ (u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.head e) ∉ x.cuts k) := by
              intro h2
              exact l3r_origIdx_ne_midIdx v e (hu.symm.trans h2.1)
            simp [hc, hfirst, hsecond]
          · have hfirst : ¬ (u = l3a_origIdx (x.head e) ∧
                l3a_midIdx (n := n) e ∉ x.cuts k) := by
              rintro ⟨h1, h2⟩
              apply hc
              constructor
              · rw [hu] at h1
                exact (l3r_origIdx_inj h1).symm
              · exact h2
            have hsecond : ¬ (u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.head e) ∉ x.cuts k) := by
              rintro ⟨h1, _⟩
              exact l3r_origIdx_ne_midIdx v e (hu.symm.trans h1)
            simp [hc, hfirst, hsecond]
      | inr e' =>
          have hu : u = l3a_midIdx (n := n) e' := by
            simpa [l3a_midIdx] using congrArg finSumFinEquiv hsym
          simp only [hsym]
          rw [List.filter_append, List.map_append, ih]
          rw [l3r_midUps_slack_any x k W e' e]
          rw [List.filterMap_cons]
          by_cases hc : e' = e ∧ l3a_origIdx (x.head e) ∉ x.cuts k
          · have hfirst : ¬ (u = l3a_origIdx (x.head e) ∧
                l3a_midIdx (n := n) e ∉ x.cuts k) := by
              rintro ⟨h1, _⟩
              exact l3r_midIdx_ne_origIdx e' (x.head e) (hu.symm.trans h1)
            have hsecond : u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.head e) ∉ x.cuts k := by
              constructor
              · rw [hu, hc.1]
              · exact hc.2
            rw [if_pos hc, if_neg hfirst, if_pos hsecond]
            simp
          · have hfirst : ¬ (u = l3a_origIdx (x.head e) ∧
                l3a_midIdx (n := n) e ∉ x.cuts k) := by
              rintro ⟨h1, _⟩
              exact l3r_midIdx_ne_origIdx e' (x.head e) (hu.symm.trans h1)
            have hsecond : ¬ (u = l3a_midIdx (n := n) e ∧
                l3a_origIdx (x.head e) ∉ x.cuts k) := by
              rintro ⟨h1, h2⟩
              apply hc
              constructor
              · rw [hu] at h1
                exact l3r_midIdx_inj h1
              · exact h2
            rw [if_neg hc, if_neg hfirst, if_neg hsecond]
            simp


private lemma l3r_filterMap_crossing {α β : Type} [DecidableEq α]
    (C : List α) (hC : C.Nodup) (a b : α) (hab : a ≠ b) (x y : β) :
    C.filterMap (fun u =>
      if u = a ∧ b ∉ C then some x
      else if u = b ∧ a ∉ C then some y else none) =
    if a ∈ C ∧ b ∉ C then [x]
    else if b ∈ C ∧ a ∉ C then [y]
    else [] := by
  let f : α → Option β := fun u =>
    if u = a ∧ b ∉ C then some x
    else if u = b ∧ a ∉ C then some y else none
  change List.filterMap f C = _
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · have h1 : ¬ (a ∈ C ∧ b ∉ C) := by simp [hb]
    have h2 : ¬ (b ∈ C ∧ a ∉ C) := by simp [ha]
    rw [if_neg h1, if_neg h2]
    apply List.filterMap_eq_nil_iff.mpr
    intro u hu
    simp [f, ha, hb]
  · have h2 : ¬ (b ∈ C ∧ a ∉ C) := by simp [hb]
    rw [if_pos ⟨ha, hb⟩]
    have hmain : List.filterMap f C = [x] := by
      rcases List.append_of_mem ha with ⟨l1, l2, rfl⟩
      rw [List.nodup_append] at hC
      obtain ⟨hl1, hlr, hdisj⟩ := hC
      rw [List.nodup_cons] at hlr
      obtain ⟨hal2, hl2⟩ := hlr
      rw [List.filterMap_append]
      have hnone1 : List.filterMap f l1 = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro u hu
        have hua : u ≠ a := hdisj u hu a (by simp)
        have hub : u ≠ b := fun h => hb (h ▸ (show u ∈ l1 ++ a :: l2 from by simp [hu]))
        simp [f, hua, hub, hb]
      have hnone2 : List.filterMap f l2 = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro u hu
        have hua : u ≠ a := fun h => hal2 (h ▸ hu)
        have hub : u ≠ b := fun h => hb (h ▸ (show u ∈ l1 ++ a :: l2 from by simp [hu]))
        simp [f, hua, hub, hb]
      rw [hnone1, List.filterMap_cons]
      have hfa : f a = some x := by simp [f, hb]
      rw [hfa, hnone2]
      simp
    rw [hmain]
  · have h1 : ¬ (a ∈ C ∧ b ∉ C) := by simp [ha]
    rw [if_neg h1, if_pos ⟨hb, ha⟩]
    have hmain : List.filterMap f C = [y] := by
      rcases List.append_of_mem hb with ⟨l1, l2, rfl⟩
      rw [List.nodup_append] at hC
      obtain ⟨hl1, hlr, hdisj⟩ := hC
      rw [List.nodup_cons] at hlr
      obtain ⟨hbl2, hl2⟩ := hlr
      rw [List.filterMap_append]
      have hnone1 : List.filterMap f l1 = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro u hu
        have hub : u ≠ b := hdisj u hu b (by simp)
        have hua : u ≠ a := fun h => ha (h ▸ (show u ∈ l1 ++ b :: l2 from by simp [hu]))
        simp [f, hub, hua, ha]
      have hnone2 : List.filterMap f l2 = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro u hu
        have hub : u ≠ b := fun h => hbl2 (h ▸ hu)
        have hua : u ≠ a := fun h => ha (h ▸ (show u ∈ l1 ++ b :: l2 from by simp [hu]))
        simp [f, hub, hua, ha]
      rw [hnone1, List.filterMap_cons]
      have hfb : f b = some y := by
        have hba : b ≠ a := hab.symm
        simp [f, hba, ha]
      rw [hfb, hnone2]
      simp
    rw [hmain]
  · have h1 : ¬ (a ∈ C ∧ b ∉ C) := by simp [ha]
    have h2 : ¬ (b ∈ C ∧ a ∉ C) := by simp [hb]
    rw [if_neg h1, if_neg h2]
    apply List.filterMap_eq_nil_iff.mpr
    intro u hu
    have hua : u ≠ a := fun h => ha (h ▸ hu)
    have hub : u ≠ b := fun h => hb (h ▸ hu)
    simp [f, hua, hub, ha, hb]

private lemma l3r_scan2_filter_map_flow {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (W negW : ℝ) (e : Fin m)
    (hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v))
    (hincnd : ∀ v, (x.inc v).Nodup) (hnd : (x.cuts k).Nodup) :
    ((l3a_scan2Ups x k W negW (x.cuts k)).filter
        (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
      if l3a_origIdx (x.tail e) ∈ x.cuts k ∧ l3a_midIdx (n := n) e ∉ x.cuts k
      then [x.flow e / negW]
      else if l3a_midIdx (n := n) e ∈ x.cuts k ∧
          l3a_origIdx (x.tail e) ∉ x.cuts k then [x.flow e / W] else [] := by
  let a : Fin (n + m) := l3a_origIdx (m := m) (x.tail e)
  let b : Fin (n + m) := l3a_midIdx (n := n) e
  let f : Fin (n + m) → Option ℝ := fun u =>
    if u = a ∧ b ∉ x.cuts k then some (x.flow e / negW)
    else if u = b ∧ a ∉ x.cuts k then some (x.flow e / W) else none
  have hmap := l3r_scan2Ups_filter_flow x k W negW e hinc hincnd (x.cuts k)
  change ((l3a_scan2Ups x k W negW (x.cuts k)).filter
      (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd =
    if a ∈ x.cuts k ∧ b ∉ x.cuts k then [x.flow e / negW]
    else if b ∈ x.cuts k ∧ a ∉ x.cuts k then [x.flow e / W] else []
  rw [hmap]
  have hcross := l3r_filterMap_crossing (x.cuts k) hnd a b
    (l3r_origIdx_ne_midIdx (x.tail e) e) (x.flow e / negW) (x.flow e / W)
  exact hcross

private lemma l3r_scan2_filter_map_slack {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (W negW : ℝ) (e : Fin m)
    (hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v))
    (hincnd : ∀ v, (x.inc v).Nodup) (hnd : (x.cuts k).Nodup) :
    ((l3a_scan2Ups x k W negW (x.cuts k)).filter
        (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
      if l3a_origIdx (x.head e) ∈ x.cuts k ∧ l3a_midIdx (n := n) e ∉ x.cuts k
      then [x.slack e / negW]
      else if l3a_midIdx (n := n) e ∈ x.cuts k ∧
          l3a_origIdx (x.head e) ∉ x.cuts k then [x.slack e / W] else [] := by
  let a : Fin (n + m) := l3a_origIdx (m := m) (x.head e)
  let b : Fin (n + m) := l3a_midIdx (n := n) e
  let f : Fin (n + m) → Option ℝ := fun u =>
    if u = a ∧ b ∉ x.cuts k then some (x.slack e / negW)
    else if u = b ∧ a ∉ x.cuts k then some (x.slack e / W) else none
  have hmap := l3r_scan2Ups_filter_slack x k W negW e hinc hincnd (x.cuts k)
  change ((l3a_scan2Ups x k W negW (x.cuts k)).filter
      (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd =
    if a ∈ x.cuts k ∧ b ∉ x.cuts k then [x.slack e / negW]
    else if b ∈ x.cuts k ∧ a ∉ x.cuts k then [x.slack e / W] else []
  rw [hmap]
  have hcross := l3r_filterMap_crossing (x.cuts k) hnd a b
    (l3r_origIdx_ne_midIdx (x.head e) e) (x.slack e / negW) (x.slack e / W)
  exact hcross

private lemma l3r_cutContrib_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (e : Fin m)
    (hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v))
    (hincnd : ∀ v, (x.inc v).Nodup) (hnd : (x.cuts k).Nodup) :
    l3r_cutContrib x k (l3a_cFlow (J := J) e) =
      if l3a_origIdx (m := m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := n) e ∉ x.cuts k then
        [(l3a_pCut k, x.flow e / (-(l3a_cutW x k)), |x.flow e / (-(l3a_cutW x k))|)]
      else if l3a_midIdx (n := n) e ∈ x.cuts k ∧
          l3a_origIdx (m := m) (x.tail e) ∉ x.cuts k then
        [(l3a_pCut k, x.flow e / (l3a_cutW x k), |x.flow e / (l3a_cutW x k)|)]
      else [] := by
  unfold l3r_cutContrib
  rw [show ((l3a_scan2Ups x k (l3a_cutW x k) (-(l3a_cutW x k)) (x.cuts k)).filter
        (fun u => u.1 = l3a_cFlow (J := J) e)).map
        (fun u => (l3a_pCut k, u.2, |u.2|)) =
      (((l3a_scan2Ups x k (l3a_cutW x k) (-(l3a_cutW x k)) (x.cuts k)).filter
        (fun u => u.1 = l3a_cFlow (J := J) e)).map Prod.snd).map
        (fun v => (l3a_pCut k, v, |v|)) by
    rw [List.map_map]; rfl]
  rw [l3r_scan2_filter_map_flow x k (l3a_cutW x k) (-(l3a_cutW x k)) e hinc hincnd hnd]
  by_cases h1 : l3a_origIdx (m := m) (x.tail e) ∈ x.cuts k ∧
      l3a_midIdx (n := n) e ∉ x.cuts k
  · have h2f : ¬ (l3a_midIdx (n := n) e ∈ x.cuts k ∧
        l3a_origIdx (m := m) (x.tail e) ∉ x.cuts k) := by
      intro h2; exact h2.2 h1.1
    simp only [if_pos h1, if_neg h2f, List.map_cons, List.map_nil]
  · by_cases h2 : l3a_midIdx (n := n) e ∈ x.cuts k ∧
        l3a_origIdx (m := m) (x.tail e) ∉ x.cuts k
    · simp only [if_neg h1, if_pos h2, List.map_cons, List.map_nil]
    · simp only [if_neg h1, if_neg h2, List.map_cons, List.map_nil]

private lemma l3r_cutContrib_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (e : Fin m)
    (hinc : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v))
    (hincnd : ∀ v, (x.inc v).Nodup) (hnd : (x.cuts k).Nodup) :
    l3r_cutContrib x k (l3a_cSlack (m := m) (J := J) e) =
      if l3a_origIdx (m := m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := n) e ∉ x.cuts k then
        [(l3a_pCut k, x.slack e / (-(l3a_cutW x k)), |x.slack e / (-(l3a_cutW x k))|)]
      else if l3a_midIdx (n := n) e ∈ x.cuts k ∧
          l3a_origIdx (m := m) (x.head e) ∉ x.cuts k then
        [(l3a_pCut k, x.slack e / (l3a_cutW x k), |x.slack e / (l3a_cutW x k)|)]
      else [] := by
  unfold l3r_cutContrib
  rw [show ((l3a_scan2Ups x k (l3a_cutW x k) (-(l3a_cutW x k)) (x.cuts k)).filter
        (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map
        (fun u => (l3a_pCut k, u.2, |u.2|)) =
      (((l3a_scan2Ups x k (l3a_cutW x k) (-(l3a_cutW x k)) (x.cuts k)).filter
        (fun u => u.1 = l3a_cSlack (m := m) (J := J) e)).map Prod.snd).map
        (fun v => (l3a_pCut k, v, |v|)) by
    rw [List.map_map]; rfl]
  rw [l3r_scan2_filter_map_slack x k (l3a_cutW x k) (-(l3a_cutW x k)) e hinc hincnd hnd]
  by_cases h1 : l3a_origIdx (m := m) (x.head e) ∈ x.cuts k ∧
      l3a_midIdx (n := n) e ∉ x.cuts k
  · have h2f : ¬ (l3a_midIdx (n := n) e ∈ x.cuts k ∧
        l3a_origIdx (m := m) (x.head e) ∉ x.cuts k) := by
      intro h2; exact h2.2 h1.1
    simp only [if_pos h1, if_neg h2f, List.map_cons, List.map_nil]
  · by_cases h2 : l3a_midIdx (n := n) e ∈ x.cuts k ∧
        l3a_origIdx (m := m) (x.head e) ∉ x.cuts k
    · simp only [if_neg h1, if_pos h2, List.map_cons, List.map_nil]
    · simp only [if_neg h1, if_neg h2, List.map_cons, List.map_nil]

/-! ### Evaluation of the entries of `M` -/

private lemma l3r_sysE_M {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (c : Fin (I.m + (I.m + I.J))) (k : Fin (𝒞.length + I.J)) :
    (sysE I X y st w 𝒞 hyp hτ).M c k =
      X ((numC I).symm c) *
        I.AT (colQ I X 𝒞 ((numP I 𝒞.length).symm k)) ((numC I).symm c) := by
  change (system X y st (fun _ => w) 𝒞 hyp hτ).M
      (((Fintype.equivFin I.Coord).symm.trans (numC I)).symm c)
      (((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length)).symm k) = _
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  simp only [Equiv.symm_symm]
  rw [l3a_system_M]

private lemma l3r_W_eq_boundary {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 (fun _ => w) h α mu)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) :
    l3a_cutW x k = (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  unfold l3a_cutW
  exact l3a_WTerm_sum_eq_boundary I X y st w 𝒞 x hx k

private lemma l3r_AT_cut_flow {I : BlockInstance} (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (k : Fin 𝒞.length) (e : Fin I.m) :
    I.AT (colQ I X 𝒞 (.inl k)) (.inl e) =
      (ind I (𝒞.get k) (l3a_midIdx e) - ind I (𝒞.get k) (l3a_origIdx (I.G.tail e))) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  unfold colQ
  simp only [BlockInstance.AT, priceOf, ind, l3a_origIdx, l3a_midIdx,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, splitGraph,
    Fin.addCases_left, Fin.addCases_right]
  ring

private lemma l3r_AT_cut_slack {I : BlockInstance} (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (k : Fin 𝒞.length) (e : Fin I.m) :
    I.AT (colQ I X 𝒞 (.inl k)) (.inr (.inl e)) =
      (ind I (𝒞.get k) (l3a_midIdx e) - ind I (𝒞.get k) (l3a_origIdx (I.G.head e))) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  unfold colQ
  simp only [BlockInstance.AT, priceOf, ind, l3a_origIdx, l3a_midIdx,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, splitGraph,
    Fin.addCases_left, Fin.addCases_right]
  ring

private lemma l3r_AT_cut_load {I : BlockInstance} (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (k : Fin 𝒞.length) (j : Fin I.J) :
    I.AT (colQ I X 𝒞 (.inl k)) (.inr (.inr j)) = 0 := by
  unfold colQ
  exact (AT_priceOf (I := I)
    (fun u => ind I (𝒞.get k) u /
      (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)) 0).2.2.1 j

private lemma l3r_AT_load_flow {I : BlockInstance} (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (j : Fin I.J) (e : Fin I.m) :
    I.AT (colQ I X 𝒞 (.inr j)) (.inl e) =
      -I.coeff e * (if I.group e = j then 1 / (4 * I.loadOf X j) else 0) := by
  unfold colQ
  simp only [BlockInstance.AT, loadPrice]
  ring

private lemma l3r_AT_load_slack {I : BlockInstance} (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (j : Fin I.J) (e : Fin I.m) :
    I.AT (colQ I X 𝒞 (.inr j)) (.inr (.inl e)) = 0 := by
  unfold colQ
  simp only [BlockInstance.AT, loadPrice]

private lemma l3r_AT_load_load {I : BlockInstance} (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (j j' : Fin I.J) :
    I.AT (colQ I X 𝒞 (.inr j)) (.inr (.inr j')) =
      if j' = j then 1 / (4 * I.loadOf X j) else 0 := by
  unfold colQ
  simp only [BlockInstance.AT, loadPrice]

private lemma l3r_numP_symm_cut {I : BlockInstance} {L : ℕ} (k : Fin L) :
    (numP I L).symm (l3a_pCut (J := I.J) k) = Sum.inl k := by
  rw [← l3a_numP_cut (I := I) (L := L) k]
  exact Equiv.symm_apply_apply _ _

private lemma l3r_numP_symm_load {I : BlockInstance} {L : ℕ} (j : Fin I.J) :
    (numP I L).symm (l3a_pLoad (L := L) j) = Sum.inr j := by
  rw [← l3a_numP_load (I := I) (L := L) j]
  exact Equiv.symm_apply_apply _ _

private lemma l3r_M_cut_flow {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (k : Fin 𝒞.length) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow e) (l3a_pCut k) =
      if l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k then
        x.flow e / (-(l3a_cutW x k))
      else if l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k then
        x.flow e / l3a_cutW x k
      else 0 := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [l3r_sysE_M, l3a_numC_symm_flow, l3r_numP_symm_cut]
  rw [l3r_AT_cut_flow]
  have hW := l3r_W_eq_boundary hyp x
    ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd, hxmembers, hxmemnd,
      hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad, hxcFlow, hxcSlack,
      hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩ k
  rw [← hW]
  have hflowX : X (.inl e) = x.flow e := (congrFun hxflow e).symm
  have htail' : I.G.tail e = x.tail e := (congrFun hxtail e).symm
  have hmid : l3a_midIdx (n := I.n) e ∈ 𝒞.get k ↔ l3a_midIdx (n := I.n) e ∈ x.cuts k := by
    rw [← (hxcuts k).1, List.mem_toFinset]
  have htailm : l3a_origIdx (m := I.m) (I.G.tail e) ∈ 𝒞.get k ↔
      l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k := by
    rw [htail', ← (hxcuts k).1, List.mem_toFinset]
  rw [hflowX]
  simp only [ind]
  rw [if_congr hmid rfl rfl, if_congr htailm rfl rfl]
  by_cases htm : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k <;>
    by_cases hmm : l3a_midIdx (n := I.n) e ∈ x.cuts k
  · have hc1 : ¬ (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) := by simp [hmm]
    have hc2 : ¬ (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k) := by simp [htm]
    rw [if_pos htm, if_pos hmm, if_neg hc1, if_neg hc2]
    ring
  · have hc1 : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k := ⟨htm, hmm⟩
    have hc2 : ¬ (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k) := by simp [hmm]
    rw [if_pos htm, if_neg hmm, if_pos hc1]
    ring_nf
  · have hc1 : ¬ (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) := by simp [htm]
    have hc2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k := ⟨hmm, htm⟩
    rw [if_neg htm, if_pos hmm, if_neg hc1, if_pos hc2]
    ring_nf
  · have hc1 : ¬ (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) := by simp [htm]
    have hc2 : ¬ (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k) := by simp [hmm]
    rw [if_neg htm, if_neg hmm, if_neg hc1, if_neg hc2]
    ring

private lemma l3r_M_cut_slack {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (k : Fin 𝒞.length) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack e) (l3a_pCut k) =
      if l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k then
        x.slack e / (-(l3a_cutW x k))
      else if l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k then
        x.slack e / l3a_cutW x k
      else 0 := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [l3r_sysE_M, l3a_numC_symm_slack, l3r_numP_symm_cut]
  rw [l3r_AT_cut_slack]
  have hW := l3r_W_eq_boundary hyp x
    ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd, hxmembers, hxmemnd,
      hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad, hxcFlow, hxcSlack,
      hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩ k
  rw [← hW]
  have hslackX : X (.inr (.inl e)) = x.slack e := (congrFun hxslack e).symm
  have hhead' : I.G.head e = x.head e := (congrFun hxhead e).symm
  have hmid : l3a_midIdx (n := I.n) e ∈ 𝒞.get k ↔ l3a_midIdx (n := I.n) e ∈ x.cuts k := by
    rw [← (hxcuts k).1, List.mem_toFinset]
  have hheadm : l3a_origIdx (m := I.m) (I.G.head e) ∈ 𝒞.get k ↔
      l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k := by
    rw [hhead', ← (hxcuts k).1, List.mem_toFinset]
  rw [hslackX]
  simp only [ind]
  rw [if_congr hmid rfl rfl, if_congr hheadm rfl rfl]
  by_cases htm : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k <;>
    by_cases hmm : l3a_midIdx (n := I.n) e ∈ x.cuts k
  · have hc1 : ¬ (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) := by simp [hmm]
    have hc2 : ¬ (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k) := by simp [htm]
    rw [if_pos htm, if_pos hmm, if_neg hc1, if_neg hc2]
    ring
  · have hc1 : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k := ⟨htm, hmm⟩
    have hc2 : ¬ (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k) := by simp [hmm]
    rw [if_pos htm, if_neg hmm, if_pos hc1]
    ring_nf
  · have hc1 : ¬ (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) := by simp [htm]
    have hc2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k := ⟨hmm, htm⟩
    rw [if_neg htm, if_pos hmm, if_neg hc1, if_pos hc2]
    ring_nf
  · have hc1 : ¬ (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) := by simp [htm]
    have hc2 : ¬ (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k) := by simp [hmm]
    rw [if_neg htm, if_neg hmm, if_neg hc1, if_neg hc2]
    ring

private lemma l3r_M_cut_load {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (j : Fin I.J) (k : Fin 𝒞.length) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cLoad j) (l3a_pCut k) = 0 := by
  rw [l3r_sysE_M, l3a_numC_symm_load, l3r_numP_symm_cut, l3r_AT_cut_load, mul_zero]

private lemma l3r_M_load_flow {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow e) (l3a_pLoad j) =
      if x.group e = j then
        0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))
      else 0 := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [l3r_sysE_M, l3a_numC_symm_flow, l3r_numP_symm_load]
  rw [l3r_AT_load_flow]
  have hflowX : X (.inl e) = x.flow e := (congrFun hxflow e).symm
  have hcoeff : x.coeff e = I.coeff e := congrFun hxcoeff e
  have hgroup : x.group e = I.group e := congrFun hxgrp e
  rw [hflowX, hgroup]
  have hloadj : I.loadOf X (I.group e) = x.load (I.group e) :=
    (congrFun hxload (I.group e)).symm
  by_cases hgj : I.group e = j
  · simp only [if_pos hgj]
    rw [← hgj, hloadj, ← hcoeff]
    ring
  · simp only [if_neg hgj]
    ring

private lemma l3r_M_load_slack {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (e : Fin I.m) (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack e) (l3a_pLoad j) = 0 := by
  rw [l3r_sysE_M, l3a_numC_symm_slack, l3r_numP_symm_load, l3r_AT_load_slack, mul_zero]

private lemma l3r_M_load_load {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j j' : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cLoad j) (l3a_pLoad j') =
      if j = j' then 1 / 4 else 0 := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [l3r_sysE_M, l3a_numC_symm_load, l3r_numP_symm_load, l3r_AT_load_load]
  have hloadX : X (.inr (.inr j)) = x.load j := (congrFun hxload j).symm
  have hloadO : I.loadOf X j' = x.load j' := (congrFun hxload j').symm
  rw [hloadX, hloadO]
  by_cases hjj : j = j'
  · have hpos : x.load j ≠ 0 := by
      have := hyp.pos (.inr (.inr j))
      rw [hloadX] at this
      exact ne_of_gt this
    rw [if_pos hjj, if_pos hjj]
    rw [hjj] at hpos ⊢
    field_simp
  · rw [if_neg hjj, if_neg hjj]
    ring

/-! ### Shape of the rows after the three loops -/

private noncomputable def l3r_flowVal {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (e : Fin m) : ℝ :=
  0 - (x.flow e * x.coeff e) / (4 * x.load (x.group e))

private lemma l3r_flowFold_same {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) (e : Fin m) :
    List.foldl (l3a_flowStepRow x 0 4) rows (List.finRange m) (l3a_cFlow e) =
      rows (l3a_cFlow e) ++
        [(l3a_pLoad (x.group e), l3r_flowVal x e, |l3r_flowVal x e|)] := by
  have h := l3r_foldl_update_append_same
    (fun e : Fin m => l3a_cFlow (J := J) e) (l3r_cFlow_inj (m := m) (J := J))
    (fun e => [(l3a_pLoad (x.group e), l3r_flowVal x e, |l3r_flowVal x e|)])
    rows (List.finRange m) (List.nodup_finRange m) e (List.mem_finRange e)
  unfold l3r_flowVal at h ⊢
  unfold l3a_flowStepRow at ⊢
  exact h

private lemma l3r_flowFold_of_ne {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (c : Fin (m + (m + J))) (hc : ∀ e : Fin m, l3a_cFlow (J := J) e ≠ c) :
    List.foldl (l3a_flowStepRow x 0 4) rows (List.finRange m) c = rows c := by
  have h := l3r_foldl_update_append_ne
    (fun e : Fin m => l3a_cFlow (J := J) e)
    (fun e => [(l3a_pLoad (x.group e), l3r_flowVal x e, |l3r_flowVal x e|)])
    rows (List.finRange m) c (fun a _ => hc a)
  unfold l3r_flowVal at h
  unfold l3a_flowStepRow at ⊢
  exact h

private lemma l3r_loadFold_same {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) (j : Fin J) :
    List.foldl (l3a_loadStepRow x (1 / 4)) rows (List.finRange J) (l3a_cLoad j) =
      rows (l3a_cLoad j) ++
        [(l3a_pLoad j, (1 / 4 : ℝ), |(1 / 4 : ℝ)|)] := by
  have h := l3r_foldl_update_append_same
    (fun j : Fin J => l3a_cLoad (m := m) j) (l3r_cLoad_inj (m := m) (J := J))
    (fun j => [(l3a_pLoad (L := L) j, (1 / 4 : ℝ), |(1 / 4 : ℝ)|)])
    rows (List.finRange J) (List.nodup_finRange J) j (List.mem_finRange j)
  unfold l3a_loadStepRow at ⊢
  exact h

private lemma l3r_loadFold_of_ne {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (c : Fin (m + (m + J))) (hc : ∀ j : Fin J, l3a_cLoad (m := m) j ≠ c) :
    List.foldl (l3a_loadStepRow x (1 / 4)) rows (List.finRange J) c = rows c := by
  have h := l3r_foldl_update_append_ne
    (fun j : Fin J => l3a_cLoad (m := m) j)
    (fun j => [(l3a_pLoad (L := L) j, (1 / 4 : ℝ), |(1 / 4 : ℝ)|)])
    rows (List.finRange J) c (fun a _ => hc a)
  unfold l3a_loadStepRow at ⊢
  exact h

private lemma l3r_rows_eq_folds {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :
    l3r_rows x =
      List.foldl (l3a_loadStepRow x (1 / 4))
        (List.foldl (l3a_flowStepRow x 0 4)
          (List.foldl (l3r_cutRowStep x) (fun _ : Fin (m + (m + J)) => []) (List.finRange L))
          (List.finRange m))
        (List.finRange J) := by
  unfold l3r_rows l3r_results
  simp only [l3r_eval_zero, l3r_eval_four, l3r_eval_quarter,
    l3r_eval_cutLoop, l3r_eval_flowLoadLoop, l3r_eval_loadLoop,
    l3r_foldl_cutStep_rows]

private lemma l3r_vUps_filter_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) (j : Fin J) :
    ∀ es : List (Fin m),
      (l3a_vUps x k denom v es).filter (fun u => u.1 = l3a_cLoad (m := m) j) = [] := by
  intro es
  induction es with
  | nil => simp [l3a_vUps]
  | cons e es ih =>
      rw [l3a_vUps]
      simp only [List.filter_append, ih, List.append_nil]
      split_ifs <;>
        simp [l3r_cFlow_ne_cLoad, l3r_cSlack_ne_cLoad]

private lemma l3r_midUps_filter_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (e : Fin m) (j : Fin J) :
    (l3a_midUps x k denom e).filter (fun u => u.1 = l3a_cLoad (m := m) j) = [] := by
  rw [l3a_midUps, List.filter_append]
  split_ifs <;>
    simp [l3r_cFlow_ne_cLoad, l3r_cSlack_ne_cLoad]

private lemma l3r_scan2Ups_filter_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ) (j : Fin J) :
    ∀ us : List (Fin (n + m)),
      (l3a_scan2Ups x k W negW us).filter (fun u => u.1 = l3a_cLoad (m := m) j) = [] := by
  intro us
  induction us with
  | nil => simp [l3a_scan2Ups]
  | cons u us ih =>
      rw [l3a_scan2Ups]
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          rw [List.filter_append, l3r_vUps_filter_load x k negW v j (x.inc v), ih]
          simp
      | inr e =>
          simp only [h]
          rw [List.filter_append, l3r_midUps_filter_load x k W e j, ih]
          simp

private lemma l3r_cutContrib_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (j : Fin J) :
    l3r_cutContrib x k (l3a_cLoad (m := m) j) = [] := by
  unfold l3r_cutContrib
  rw [l3r_scan2Ups_filter_load x k (l3a_cutW x k) (-(l3a_cutW x k)) j (x.cuts k)]
  simp

private lemma l3r_rows_flow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (e : Fin m) :
    l3r_rows x (l3a_cFlow (J := J) e) =
      List.foldl (fun acc k => acc ++ l3r_cutContrib x k (l3a_cFlow (J := J) e))
        [] (List.finRange L) ++
        [(l3a_pLoad (x.group e), l3r_flowVal x e, |l3r_flowVal x e|)] := by
  rw [l3r_rows_eq_folds]
  rw [l3r_loadFold_of_ne x _ _ (fun j => l3r_cLoad_ne_cFlow (m := m) j e)]
  rw [l3r_flowFold_same]
  rw [l3r_foldl_cutRowStep_apply]

private lemma l3r_rows_slack {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (e : Fin m) :
    l3r_rows x (l3a_cSlack (m := m) (J := J) e) =
      List.foldl (fun acc k => acc ++ l3r_cutContrib x k (l3a_cSlack (m := m) (J := J) e))
        [] (List.finRange L) := by
  rw [l3r_rows_eq_folds]
  rw [l3r_loadFold_of_ne x _ _ (fun j => l3r_cLoad_ne_cSlack (m := m) (J := J) j e)]
  rw [l3r_flowFold_of_ne x _ _ (fun e' => l3r_cFlow_ne_cSlack (m := m) (J := J) e' e)]
  rw [l3r_foldl_cutRowStep_apply]

private lemma l3r_rows_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (j : Fin J) :
    l3r_rows x (l3a_cLoad (m := m) (J := J) j) =
      [(l3a_pLoad (L := L) j, (1 / 4 : ℝ), |(1 / 4 : ℝ)|)] := by
  rw [l3r_rows_eq_folds]
  rw [l3r_loadFold_same]
  rw [l3r_flowFold_of_ne x _ _ (fun e => l3r_cFlow_ne_cLoad (m := m) (J := J) e j)]
  rw [l3r_foldl_cutRowStep_apply]
  have hfold : List.foldl (fun acc k => acc ++ l3r_cutContrib x k (l3a_cLoad j))
      (((fun _ : Fin (m + (m + J)) => []) : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
        (l3a_cLoad (m := m) (J := J) j)) (List.finRange L) = [] := by
    have hgen : ∀ (l : List (Fin L)) (acc : List (Fin (L + J) × ℝ × ℝ)),
        (∀ k ∈ l, l3r_cutContrib x k (l3a_cLoad (m := m) j) = []) →
        List.foldl (fun acc k => acc ++ l3r_cutContrib x k (l3a_cLoad j)) acc l = acc := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons k ks ih =>
          intro acc hk
          simp only [List.foldl_cons]
          rw [hk k (by simp), List.append_nil, ih acc (fun k' hk' => hk k' (by simp [hk']))]
    rw [hgen (List.finRange L) _ (fun k _ => l3r_cutContrib_load x k j)]
  rw [hfold]
  rfl

/-! ### Helpers for the main theorem -/

private lemma l3r_foldl_append_flatMap {α β : Type} (f : α → List β) :
    ∀ (l : List α) (acc : List β),
      List.foldl (fun acc a => acc ++ f a) acc l = acc ++ l.flatMap f := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a as ih =>
      intro acc
      rw [List.foldl_cons, ih (acc ++ f a), List.flatMap_cons]
      simp only [List.append_assoc]

private lemma l3r_rows_flow_flatMap {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (e : Fin m) :
    l3r_rows x (l3a_cFlow (J := J) e) =
      (List.finRange L).flatMap (fun k => l3r_cutContrib x k (l3a_cFlow (J := J) e)) ++
        [(l3a_pLoad (L := L) (J := J) (x.group e), l3r_flowVal x e, |l3r_flowVal x e|)] := by
  rw [l3r_rows_flow, l3r_foldl_append_flatMap]
  simp

private lemma l3r_rows_slack_flatMap {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (e : Fin m) :
    l3r_rows x (l3a_cSlack (m := m) (J := J) e) =
      (List.finRange L).flatMap
        (fun k => l3r_cutContrib x k (l3a_cSlack (m := m) (J := J) e)) := by
  rw [l3r_rows_slack, l3r_foldl_append_flatMap]
  simp

private lemma l3r_cutContrib_flow_M {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    l3r_cutContrib x k (l3a_cFlow (J := I.J) e) =
      (if l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k then
        [(l3a_pCut (J := I.J) k,
          (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k),
          |(sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k)|)]
      else if l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k then
        [(l3a_pCut (J := I.J) k,
          (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k),
          |(sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k)|)]
      else []) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  have hincx : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v) := by
    intro v e'
    simpa [hxtail, hxhead] using hxinc v e'
  rw [l3r_cutContrib_flow x k e hincx hxincnd (hxcuts k).2]
  rw [l3r_M_cut_flow x ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩ e k]
  by_cases h1 : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k
  · simp only [if_pos h1]
  · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2]

private lemma l3r_cutContrib_slack_M {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e) =
      (if l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k then
        [(l3a_pCut (J := I.J) k,
          (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
            (l3a_pCut (J := I.J) k),
          |(sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
            (l3a_pCut (J := I.J) k)|)]
      else if l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k then
        [(l3a_pCut (J := I.J) k,
          (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
            (l3a_pCut (J := I.J) k),
          |(sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
            (l3a_pCut (J := I.J) k)|)]
      else []) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  have hincx : ∀ v e', e' ∈ x.inc v ↔ (x.tail e' = v ∨ x.head e' = v) := by
    intro v e'
    simpa [hxtail, hxhead] using hxinc v e'
  rw [l3r_cutContrib_slack x k e hincx hxincnd (hxcuts k).2]
  rw [l3r_M_cut_slack x ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩ e k]
  by_cases h1 : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k
  · simp only [if_pos h1]
  · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2]

private lemma l3r_splitWeights_pos {I : BlockInstance} {X : I.Coord → ℝ}
    (hyp : Hyp I X ([] : List (Finset (Fin (I.n + I.m)))) (fun _ => fun _ => (0 : ℝ))
      (1 : ℝ) (1 : ℝ) (1 : ℝ)) :
    True := trivial

private lemma l3r_boundary_pos {I : BlockInstance} {X : I.Coord → ℝ}
    {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 (fun _ => w) h α mu)
    (S : Finset (Fin (I.n + I.m))) (e : Fin (I.m + I.m))
    (hcross : (splitGraph I.G).Crosses S e) :
    0 < (splitGraph I.G).boundary (splitWeights I X) S := by
  have hpos : ∀ f : Fin (I.m + I.m), 0 < splitWeights I X f := by
    intro f
    refine Fin.addCases (motive := fun f => 0 < splitWeights I X f) ?_ ?_ f
    · intro i
      simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
      exact hyp.pos (.inl i)
    · intro i
      simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
      exact hyp.pos (.inr (.inl i))
  unfold Digraph.boundary
  have hnonneg : ∀ f ∈ (Finset.univ : Finset (Fin (I.m + I.m))),
      0 ≤ (if (splitGraph I.G).Crosses S f then splitWeights I X f else 0) := by
    intro f _
    split_ifs
    · exact le_of_lt (hpos f)
    · exact le_refl 0
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ e)
  simp only [if_pos hcross] at hle
  exact lt_of_lt_of_le (hpos e) hle

private lemma l3r_cutW_pos_flow {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (hcond : (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
      (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k)) :
    0 < l3a_cutW x k := by
  rw [l3r_W_eq_boundary hyp x hx k]
  refine l3r_boundary_pos hyp (𝒞.get k) (Fin.castAdd I.m e) ?_
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  set S := 𝒞.get k
  have hmem : ∀ u : Fin (I.n + I.m), u ∈ S ↔ u ∈ x.cuts k := by
    intro u
    change u ∈ 𝒞.get k ↔ u ∈ x.cuts k
    rw [← (hxcuts k).1, List.mem_toFinset]
  have htail : l3a_origIdx (m := I.m) (I.G.tail e) =
      Fin.castAdd I.m (I.G.tail e) := by simp [l3a_origIdx]
  have hmid : l3a_midIdx (n := I.n) e = Fin.natAdd I.n e := by simp [l3a_midIdx]
  have hcond' : (Fin.castAdd I.m (I.G.tail e) ∈ S ∧ Fin.natAdd I.n e ∉ S) ∨
      (Fin.castAdd I.m (I.G.tail e) ∉ S ∧ Fin.natAdd I.n e ∈ S) := by
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      constructor
      · rw [hmem]; simpa [hxtail, htail] using h1
      · rw [hmem]; simpa [hmid] using h2
    · right
      constructor
      · rw [hmem]; simpa [hxtail, htail] using h2
      · rw [hmem]; simpa [hmid] using h1
  show (splitGraph I.G).Crosses S (Fin.castAdd I.m e)
  simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
  exact hcond'

private lemma l3r_cutW_pos_slack {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m)
    (hcond : (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
      (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k)) :
    0 < l3a_cutW x k := by
  rw [l3r_W_eq_boundary hyp x hx k]
  refine l3r_boundary_pos hyp (𝒞.get k) (Fin.natAdd I.m e) ?_
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  set S := 𝒞.get k
  have hmem : ∀ u : Fin (I.n + I.m), u ∈ S ↔ u ∈ x.cuts k := by
    intro u
    change u ∈ 𝒞.get k ↔ u ∈ x.cuts k
    rw [← (hxcuts k).1, List.mem_toFinset]
  have hhead : l3a_origIdx (m := I.m) (I.G.head e) =
      Fin.castAdd I.m (I.G.head e) := by simp [l3a_origIdx]
  have hmid : l3a_midIdx (n := I.n) e = Fin.natAdd I.n e := by simp [l3a_midIdx]
  have hcond' : (Fin.castAdd I.m (I.G.head e) ∈ S ∧ Fin.natAdd I.n e ∉ S) ∨
      (Fin.castAdd I.m (I.G.head e) ∉ S ∧ Fin.natAdd I.n e ∈ S) := by
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      constructor
      · rw [hmem]; simpa [hxhead, hhead] using h1
      · rw [hmem]; simpa [hmid] using h2
    · right
      constructor
      · rw [hmem]; simpa [hxhead, hhead] using h2
      · rw [hmem]; simpa [hmid] using h1
  show (splitGraph I.G).Crosses S (Fin.natAdd I.m e)
  simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
  exact hcond'

private lemma l3r_flowVal_ne_zero {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) : l3r_flowVal x e ≠ 0 := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  unfold l3r_flowVal
  have hflow : x.flow e = X (.inl e) := congrFun hxflow e
  have hcoeff : x.coeff e = I.coeff e := congrFun hxcoeff e
  have hgrp : x.group e = I.group e := congrFun hxgrp e
  have hload : x.load (x.group e) = X (.inr (.inr (I.group e))) := by
    rw [hgrp]; exact congrFun hxload (I.group e)
  rw [hflow, hcoeff, hload]
  have hnum : 0 < X (.inl e) * I.coeff e :=
    mul_pos (hyp.pos (.inl e)) (I.coeff_pos e)
  have hden : 0 < 4 * X (.inr (.inr (I.group e))) :=
    mul_pos (by norm_num) (hyp.pos (.inr (.inr (I.group e))))
  have hq : 0 < (X (.inl e) * I.coeff e) / (4 * X (.inr (.inr (I.group e)))) :=
    div_pos hnum hden
  have hzero : (0 : ℝ) - (X (.inl e) * I.coeff e) / (4 * X (.inr (.inr (I.group e)))) =
      -((X (.inl e) * I.coeff e) / (4 * X (.inr (.inr (I.group e))))) := by ring
  rw [hzero]
  exact neg_ne_zero.mpr (ne_of_gt hq)


private lemma l3r_xflow_pos {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) : 0 < x.flow e := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [congrFun hxflow e]
  exact hyp.pos (.inl e)

private lemma l3r_xslack_pos {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) : 0 < x.slack e := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [congrFun hxslack e]
  exact hyp.pos (.inr (.inl e))

private lemma l3r_xload_pos {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin I.J) : 0 < x.load j := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblk1, hxblk2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [congrFun hxload j]
  exact hyp.pos (.inr (.inr j))

private lemma l3r_M_cut_flow_ne_zero {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (k : Fin 𝒞.length) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pCut (J := I.J) k) ≠ 0 ↔
      (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k) := by
  rw [l3r_M_cut_flow x hx e k]
  by_cases h1 : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k
  · rw [if_pos h1]
    constructor
    · intro _; exact Or.inl h1
    · intro _
      have hW := l3r_cutW_pos_flow (hyp := hyp) (hτ := hτ) x hx k e (Or.inl h1)
      exact div_ne_zero (ne_of_gt (l3r_xflow_pos (hyp := hyp) (hτ := hτ) x hx e))
        (neg_ne_zero.mpr (ne_of_gt hW))
  · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k
    · rw [if_neg h1, if_pos h2]
      constructor
      · intro _; exact Or.inr h2
      · intro _
        have hW := l3r_cutW_pos_flow (hyp := hyp) (hτ := hτ) x hx k e (Or.inr h2)
        exact div_ne_zero (ne_of_gt (l3r_xflow_pos (hyp := hyp) (hτ := hτ) x hx e)) (ne_of_gt hW)
    · rw [if_neg h1, if_neg h2]
      constructor
      · intro hzero; exact absurd rfl hzero
      · intro h; rcases h with h | h
        · exact absurd h h1
        · exact absurd h h2

private lemma l3r_M_cut_slack_ne_zero {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (k : Fin 𝒞.length) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
        (l3a_pCut (J := I.J) k) ≠ 0 ↔
      (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k) := by
  rw [l3r_M_cut_slack x hx e k]
  by_cases h1 : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k
  · rw [if_pos h1]
    constructor
    · intro _; exact Or.inl h1
    · intro _
      have hW := l3r_cutW_pos_slack (hyp := hyp) (hτ := hτ) x hx k e (Or.inl h1)
      exact div_ne_zero (ne_of_gt (l3r_xslack_pos (hyp := hyp) (hτ := hτ) x hx e))
        (neg_ne_zero.mpr (ne_of_gt hW))
  · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k
    · rw [if_neg h1, if_pos h2]
      constructor
      · intro _; exact Or.inr h2
      · intro _
        have hW := l3r_cutW_pos_slack (hyp := hyp) (hτ := hτ) x hx k e (Or.inr h2)
        exact div_ne_zero (ne_of_gt (l3r_xslack_pos (hyp := hyp) (hτ := hτ) x hx e)) (ne_of_gt hW)
    · rw [if_neg h1, if_neg h2]
      constructor
      · intro hzero; exact absurd rfl hzero
      · intro h; rcases h with h | h
        · exact absurd h h1
        · exact absurd h h2

private lemma l3r_M_load_flow_ne_zero {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) (l3a_pLoad (L := 𝒞.length) j) ≠ 0 ↔
      x.group e = j := by
  rw [l3r_M_load_flow x hx e j]
  by_cases h : x.group e = j
  · rw [if_pos h]
    constructor
    · intro _; exact h
    · intro _
      have hv : (0 : ℝ) - (x.flow e * x.coeff e) / (4 * x.load (x.group e)) =
          l3r_flowVal x e := rfl
      rw [hv]
      exact l3r_flowVal_ne_zero (hyp := hyp) (hτ := hτ) x hx e
  · rw [if_neg h]
    constructor
    · intro hzero; exact absurd rfl hzero
    · intro hc; exact absurd hc h

private lemma l3r_M_load_slack_ne_zero {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (e : Fin I.m) (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cSlack (m := I.m) (J := I.J) e)
        (l3a_pLoad (L := 𝒞.length) j) ≠ 0 ↔ False := by
  rw [l3r_M_load_slack]
  simp

private lemma l3r_M_load_load_ne_zero {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
    {h α mu : ℝ} {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j j' : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).M (l3a_cLoad (m := I.m) (J := I.J) j)
        (l3a_pLoad (L := 𝒞.length) j') ≠ 0 ↔ j = j' := by
  rw [l3r_M_load_load x hx j j']
  by_cases h : j = j'
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

private lemma l3r_pLoad_inj {L J : ℕ} :
    Function.Injective (fun j : Fin J => l3a_pLoad (L := L) j) := by
  intro a b h
  simpa [l3a_pLoad] using (Fin.natAdd_inj L).mp h

private lemma l3r_col_cases {L J : ℕ} (j : Fin (L + J)) :
    (∃ k : Fin L, j = l3a_pCut (J := J) k) ∨
      (∃ j' : Fin J, j = l3a_pLoad (L := L) j') := by
  rcases h : finSumFinEquiv.symm j with k | j'
  · left
    refine ⟨k, ?_⟩
    rw [← Equiv.apply_symm_apply finSumFinEquiv j, h]
    simp [l3a_pCut]
  · right
    refine ⟨j', ?_⟩
    rw [← Equiv.apply_symm_apply finSumFinEquiv j, h]
    simp [l3a_pLoad]

private lemma l3r_mem_flatMap_pCut_iff {L J : ℕ}
    (g : Fin L → List (Fin (L + J) × ℝ × ℝ))
    (hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := J) k, v, |v|)])
    (k0 : Fin L) :
    (∃ p ∈ (List.finRange L).flatMap g, p.1 = l3a_pCut (J := J) k0) ↔
      ∃ v : ℝ, g k0 = [(l3a_pCut (J := J) k0, v, |v|)] := by
  constructor
  · rintro ⟨p, hp, hcol⟩
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨k, _, hpk⟩
    rcases hg k with hnil | ⟨v, hv⟩
    · rw [hnil] at hpk; simp at hpk
    · rw [hv] at hpk
      have hp : p = (l3a_pCut (J := J) k, v, |v|) := by simpa using hpk
      have hp1 : p.1 = l3a_pCut (J := J) k := by rw [hp]
      have hk : k = k0 := l3r_pCut_inj (J := J) (hp1.symm.trans hcol)
      subst hk
      exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨(l3a_pCut (J := J) k0, v, |v|), ?_, rfl⟩
    rw [List.mem_flatMap]
    exact ⟨k0, List.mem_finRange k0, by rw [hv]; simp⟩

private lemma l3r_nodup_flatMap_pCut_gen {L J : ℕ}
    (l : List (Fin L)) (hl : l.Nodup)
    (g : Fin L → List (Fin (L + J) × ℝ × ℝ))
    (hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := J) k, v, |v|)]) :
    (l.flatMap (fun k => (g k).map Prod.fst)).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, ih hl.2, ?_⟩
      · rcases hg a with hnil | ⟨v, hv⟩
        · simp [hnil]
        · simp [hv]
      · intro x hx y hy
        rcases hg a with hnil | ⟨v, hv⟩
        · simp [hnil] at hx
        · rw [hv] at hx
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
          subst hx
          rw [List.mem_flatMap] at hy
          rcases hy with ⟨b, hb, hyb⟩
          rcases hg b with hbnil | ⟨w, hbw⟩
          · rw [hbnil] at hyb; simp at hyb
          · rw [hbw] at hyb
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hyb
            intro heq
            have hpq : l3a_pCut (J := J) a = l3a_pCut (J := J) b :=
              heq.trans hyb
            have hab : a = b := l3r_pCut_inj (J := J) hpq
            exact hl.1 (by simpa [hab] using hb)

private lemma l3r_pLoad_not_mem_flatMap {L J : ℕ}
    (l : List (Fin L))
    (g : Fin L → List (Fin (L + J) × ℝ × ℝ))
    (hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := J) k, v, |v|)])
    (j : Fin J) :
    l3a_pLoad (L := L) j ∉ l.flatMap (fun k => (g k).map Prod.fst) := by
  intro h
  rw [List.mem_flatMap] at h
  rcases h with ⟨k, _, hk⟩
  rcases hg k with hnil | ⟨v, hv⟩
  · rw [hnil] at hk; simp at hk
  · simp only [hv, List.map_cons, List.map_nil, List.mem_singleton] at hk
    exact l3r_pCut_ne_pLoad k j hk.symm

private lemma l3r_cutContrib_flow_singleton_iff {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    (∃ v : ℝ, l3r_cutContrib x k (l3a_cFlow (J := I.J) e) =
        [(l3a_pCut (J := I.J) k, v, |v|)]) ↔
      (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k) := by
  rw [l3r_cutContrib_flow_M (hyp := hyp) (hτ := hτ) x hx k e]
  by_cases h1 : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k
  · rw [if_pos h1]
    constructor
    · intro _; exact Or.inl h1
    · intro _; exact ⟨_, rfl⟩
  · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k
    · rw [if_neg h1, if_pos h2]
      constructor
      · intro _; exact Or.inr h2
      · intro _; exact ⟨_, rfl⟩
    · rw [if_neg h1, if_neg h2]
      constructor
      · rintro ⟨v, hv⟩; simp at hv
      · intro h; rcases h with h | h
        · exact absurd h h1
        · exact absurd h h2

private lemma l3r_cutContrib_slack_singleton_iff {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    (∃ v : ℝ, l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e) =
        [(l3a_pCut (J := I.J) k, v, |v|)]) ↔
      (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k) := by
  rw [l3r_cutContrib_slack_M (hyp := hyp) (hτ := hτ) x hx k e]
  by_cases h1 : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k
  · rw [if_pos h1]
    constructor
    · intro _; exact Or.inl h1
    · intro _; exact ⟨_, rfl⟩
  · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k
    · rw [if_neg h1, if_pos h2]
      constructor
      · intro _; exact Or.inr h2
      · intro _; exact ⟨_, rfl⟩
    · rw [if_neg h1, if_neg h2]
      constructor
      · rintro ⟨v, hv⟩; simp at hv
      · intro h; rcases h with h | h
        · exact absurd h h1
        · exact absurd h h2

private lemma l3r_cutContrib_flow_cases {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    l3r_cutContrib x k (l3a_cFlow (J := I.J) e) = [] ∨
      ∃ v : ℝ, l3r_cutContrib x k (l3a_cFlow (J := I.J) e) =
        [(l3a_pCut (J := I.J) k, v, |v|)] := by
  by_cases hc : (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
      (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k)
  · exact Or.inr ((l3r_cutContrib_flow_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mpr hc)
  · left
    rw [l3r_cutContrib_flow_M (hyp := hyp) (hτ := hτ) x hx k e]
    by_cases h1 : l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k
    · exact absurd (Or.inl h1) hc
    · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k
      · exact absurd (Or.inr h2) hc
      · rw [if_neg h1, if_neg h2]

private lemma l3r_cutContrib_slack_cases {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e) = [] ∨
      ∃ v : ℝ, l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e) =
        [(l3a_pCut (J := I.J) k, v, |v|)] := by
  by_cases hc : (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
      l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
      (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
        l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k)
  · exact Or.inr ((l3r_cutContrib_slack_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mpr hc)
  · left
    rw [l3r_cutContrib_slack_M (hyp := hyp) (hτ := hτ) x hx k e]
    by_cases h1 : l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
        l3a_midIdx (n := I.n) e ∉ x.cuts k
    · exact absurd (Or.inl h1) hc
    · by_cases h2 : l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k
      · exact absurd (Or.inr h2) hc
      · rw [if_neg h1, if_neg h2]

private lemma l3r_flowRow_cut_mem_iff {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (k : Fin 𝒞.length) :
    (∃ p ∈ l3r_rows x (l3a_cFlow (J := I.J) e),
        p.1 = l3a_pCut (J := I.J) k) ↔
      (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.tail e) ∉ x.cuts k) := by
  let g : Fin 𝒞.length → List (Fin (𝒞.length + I.J) × ℝ × ℝ) :=
    fun k => l3r_cutContrib x k (l3a_cFlow (J := I.J) e)
  have hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := I.J) k, v, |v|)] :=
    fun k => l3r_cutContrib_flow_cases (hyp := hyp) (hτ := hτ) x hx k e
  constructor
  · rintro ⟨p, hp, hcol⟩
    rw [l3r_rows_flow_flatMap] at hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact (l3r_cutContrib_flow_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mp
        ((l3r_mem_flatMap_pCut_iff g hg k).mp ⟨p, hp, hcol⟩)
    · simp only [List.mem_singleton] at hp
      subst hp
      exact absurd hcol (l3r_pLoad_ne_pCut (x.group e) k)
  · intro hc
    rcases (l3r_mem_flatMap_pCut_iff g hg k).mpr
        ((l3r_cutContrib_flow_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mpr hc) with ⟨p, hp, hcol⟩
    refine ⟨p, ?_, hcol⟩
    rw [l3r_rows_flow_flatMap]
    exact List.mem_append_left _ hp

private lemma l3r_slackRow_cut_mem_iff {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (k : Fin 𝒞.length) :
    (∃ p ∈ l3r_rows x (l3a_cSlack (m := I.m) (J := I.J) e),
        p.1 = l3a_pCut (J := I.J) k) ↔
      (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) ∨
        (l3a_midIdx (n := I.n) e ∈ x.cuts k ∧
          l3a_origIdx (m := I.m) (x.head e) ∉ x.cuts k) := by
  let g : Fin 𝒞.length → List (Fin (𝒞.length + I.J) × ℝ × ℝ) :=
    fun k => l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e)
  have hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := I.J) k, v, |v|)] :=
    fun k => l3r_cutContrib_slack_cases (hyp := hyp) (hτ := hτ) x hx k e
  constructor
  · rintro ⟨p, hp, hcol⟩
    rw [l3r_rows_slack_flatMap] at hp
    exact (l3r_cutContrib_slack_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mp
      ((l3r_mem_flatMap_pCut_iff g hg k).mp ⟨p, hp, hcol⟩)
  · intro hc
    rcases (l3r_mem_flatMap_pCut_iff g hg k).mpr
        ((l3r_cutContrib_slack_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mpr hc) with ⟨p, hp, hcol⟩
    refine ⟨p, ?_, hcol⟩
    rw [l3r_rows_slack_flatMap]
    exact hp

private lemma l3r_flowRow_load_mem_iff {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (j : Fin I.J) :
    (∃ p ∈ l3r_rows x (l3a_cFlow (J := I.J) e),
        p.1 = l3a_pLoad (L := 𝒞.length) j) ↔ j = x.group e := by
  let g : Fin 𝒞.length → List (Fin (𝒞.length + I.J) × ℝ × ℝ) :=
    fun k => l3r_cutContrib x k (l3a_cFlow (J := I.J) e)
  have hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := I.J) k, v, |v|)] :=
    fun k => l3r_cutContrib_flow_cases (hyp := hyp) (hτ := hτ) x hx k e
  constructor
  · rintro ⟨p, hp, hcol⟩
    rw [l3r_rows_flow_flatMap] at hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · have hmem : l3a_pLoad (L := 𝒞.length) j ∈
          (List.finRange 𝒞.length).flatMap (fun k => (g k).map Prod.fst) := by
        rw [← List.map_flatMap]
        exact List.mem_map.mpr ⟨p, hp, hcol⟩
      exact absurd hmem (l3r_pLoad_not_mem_flatMap _ g hg j)
    · simp only [List.mem_singleton] at hp
      subst hp
      have hcol' : l3a_pLoad (L := 𝒞.length) j = l3a_pLoad (L := 𝒞.length) (x.group e) := by
        simpa using hcol.symm
      exact l3r_pLoad_inj hcol'
  · intro hj
    refine ⟨(l3a_pLoad (L := 𝒞.length) (x.group e),
      l3r_flowVal x e, |l3r_flowVal x e|), ?_, ?_⟩
    · rw [l3r_rows_flow_flatMap]
      exact List.mem_append_right _ (by simp)
    · rw [hj]

private lemma l3r_slackRow_load_mem_false {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) (j : Fin I.J) :
    ¬ (∃ p ∈ l3r_rows x (l3a_cSlack (m := I.m) (J := I.J) e),
        p.1 = l3a_pLoad (L := 𝒞.length) j) := by
  rintro ⟨p, hp, hcol⟩
  let g : Fin 𝒞.length → List (Fin (𝒞.length + I.J) × ℝ × ℝ) :=
    fun k => l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e)
  have hg : ∀ k, g k = [] ∨ ∃ v : ℝ, g k = [(l3a_pCut (J := I.J) k, v, |v|)] :=
    fun k => l3r_cutContrib_slack_cases (hyp := hyp) (hτ := hτ) x hx k e
  rw [l3r_rows_slack_flatMap] at hp
  have hmem : l3a_pLoad (L := 𝒞.length) j ∈
      (List.finRange 𝒞.length).flatMap (fun k => (g k).map Prod.fst) := by
    rw [← List.map_flatMap]
    exact List.mem_map.mpr ⟨p, hp, hcol⟩
  exact absurd hmem (l3r_pLoad_not_mem_flatMap _ g hg j)

private lemma l3r_loadRow_cut_mem_false {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin J) (k : Fin L) :
    ¬ (∃ p ∈ l3r_rows x (l3a_cLoad (m := m) (J := J) j),
        p.1 = l3a_pCut (J := J) k) := by
  rintro ⟨p, hp, hcol⟩
  rw [l3r_rows_load] at hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact l3r_pLoad_ne_pCut j k hcol

private lemma l3r_loadRow_load_mem_iff {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j j' : Fin J) :
    (∃ p ∈ l3r_rows x (l3a_cLoad (m := m) (J := J) j),
        p.1 = l3a_pLoad (L := L) j') ↔ j' = j := by
  rw [l3r_rows_load]
  constructor
  · rintro ⟨p, hp, hcol⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact (l3r_pLoad_inj (by simpa using hcol)).symm
  · intro h
    refine ⟨(l3a_pLoad (L := L) j, (1 / 4 : ℝ), |(1 / 4 : ℝ)|), by simp, ?_⟩
    rw [h]

/-! ### Assembly of the main theorem -/

private lemma l3r_c_cases {m J : ℕ} (c : Fin (m + (m + J))) :
    (∃ e : Fin m, c = l3a_cFlow (J := J) e) ∨
      (∃ e : Fin m, c = l3a_cSlack (m := m) (J := J) e) ∨
      (∃ j : Fin J, c = l3a_cLoad (m := m) j) := by
  rcases h : finSumFinEquiv.symm c with e | rest
  · left
    refine ⟨e, ?_⟩
    rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
    simp [l3a_cFlow]
  · rcases h2 : finSumFinEquiv.symm rest with e | j
    · right; left
      refine ⟨e, ?_⟩
      have hrest : rest = Fin.castAdd J e := by
        simpa using congrArg finSumFinEquiv h2
      rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
      simp [hrest, l3a_cSlack]
    · right; right
      refine ⟨j, ?_⟩
      have hrest : rest = Fin.natAdd m j := by
        simpa using congrArg finSumFinEquiv h2
      rw [← Equiv.apply_symm_apply finSumFinEquiv c, h]
      simp [hrest, l3a_cLoad]

private lemma l3r_exists_get_iff_mem {p α : Type} (l : List (p × α)) (j : p) :
    (∃ k : Fin l.length, (l.get k).1 = j) ↔ ∃ y ∈ l, y.1 = j := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨l.get k, List.get_mem l k, hk⟩
  · rintro ⟨y, hy, hyt⟩
    rw [List.mem_iff_get] at hy
    rcases hy with ⟨k, rfl⟩
    exact ⟨k, hyt⟩

private lemma l3r_buildVal_rowLen {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (c : Fin (m + (m + J))) :
    ((l3r_results x).1.1).rowLen c = (l3r_rows x c).length := by
  unfold l3r_results l3a_mkOut l3r_rows
  rfl

private lemma l3r_buildVal_rowCol {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (c : Fin (m + (m + J))) (k : Fin ((l3r_rows x c).length)) :
    ((l3r_results x).1.1).rowCol c (Fin.cast (l3r_buildVal_rowLen x c).symm k) =
      ((l3r_rows x c).get k).1 := by
  unfold l3r_results l3a_mkOut l3r_rows
  rfl

private lemma l3r_buildVal_rowVal {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (c : Fin (m + (m + J))) (k : Fin ((l3r_rows x c).length)) :
    ((l3r_results x).1.1).rowVal c (Fin.cast (l3r_buildVal_rowLen x c).symm k) =
      ((l3r_rows x c).get k).2.1 := by
  unfold l3r_results l3a_mkOut l3r_rows
  rfl

private lemma l3r_buildVal_rowAbs {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (c : Fin (m + (m + J))) (k : Fin ((l3r_rows x c).length)) :
    ((l3r_results x).1.1).rowAbs c (Fin.cast (l3r_buildVal_rowLen x c).symm k) =
      ((l3r_rows x c).get k).2.2 := by
  unfold l3r_results l3a_mkOut l3r_rows
  rfl

private lemma l3r_exists_rowCol_iff {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (c : Fin (m + (m + J))) (j : Fin (L + J)) :
    (∃ k : Fin (((l3r_results x).1.1).rowLen c), ((l3r_results x).1.1).rowCol c k = j) ↔
      ∃ y ∈ l3r_rows x c, y.1 = j := by
  constructor
  · rintro ⟨k, hk⟩
    let k' : Fin ((l3r_rows x c).length) :=
      Fin.cast (l3r_buildVal_rowLen x c) k
    have hkc : ((l3r_results x).1.1).rowCol c k =
        ((l3r_rows x c).get k').1 := by
      have h := l3r_buildVal_rowCol x c k'
      have hcast : Fin.cast (l3r_buildVal_rowLen x c).symm k' = k := by
        simp [k']
      rw [hcast] at h
      exact h
    rw [hkc] at hk
    exact (l3r_exists_get_iff_mem (l3r_rows x c) j).mp ⟨k', hk⟩
  · intro h
    rcases (l3r_exists_get_iff_mem (l3r_rows x c) j).mpr h with ⟨k', hk'⟩
    refine ⟨Fin.cast (l3r_buildVal_rowLen x c).symm k', ?_⟩
    rw [l3r_buildVal_rowCol x c k']
    exact hk'

private lemma l3r_rows_nodup_flow {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) :
    ((l3r_rows x (l3a_cFlow (J := I.J) e)).map Prod.fst).Nodup := by
  rw [l3r_rows_flow_flatMap]
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · exact l3r_nodup_flatMap_pCut_gen (List.finRange 𝒞.length)
      (List.nodup_finRange 𝒞.length)
      (fun k => l3r_cutContrib x k (l3a_cFlow (J := I.J) e))
      (fun k => l3r_cutContrib_flow_cases (hyp := hyp) (hτ := hτ) x hx k e)
  · intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    have hbL : b ∈ (List.finRange 𝒞.length).flatMap
        (fun k => (l3r_cutContrib x k (l3a_cFlow (J := I.J) e)).map Prod.fst) := by
      rw [← hab]
      exact ha
    rw [hb] at hbL
    exact l3r_pLoad_not_mem_flatMap (List.finRange 𝒞.length)
      (fun k => l3r_cutContrib x k (l3a_cFlow (J := I.J) e))
      (fun k => l3r_cutContrib_flow_cases (hyp := hyp) (hτ := hτ) x hx k e)
      (x.group e) hbL

private lemma l3r_rows_nodup_slack {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) :
    ((l3r_rows x (l3a_cSlack (m := I.m) (J := I.J) e)).map Prod.fst).Nodup := by
  rw [l3r_rows_slack_flatMap]
  simp only [List.map_flatMap]
  exact l3r_nodup_flatMap_pCut_gen (List.finRange 𝒞.length)
    (List.nodup_finRange 𝒞.length)
    (fun k => l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e))
    (fun k => l3r_cutContrib_slack_cases (hyp := hyp) (hτ := hτ) x hx k e)

private lemma l3r_rows_nodup_load {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (j : Fin J) :
    ((l3r_rows x (l3a_cLoad (m := m) (J := J) j)).map Prod.fst).Nodup := by
  rw [l3r_rows_load]
  simp

private lemma l3r_rows_nodup {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) :
    ((l3r_rows x c).map Prod.fst).Nodup := by
  rcases l3r_c_cases (m := I.m) (J := I.J) c with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, rfl⟩
  · exact l3r_rows_nodup_flow (hyp := hyp) (hτ := hτ) x hx e
  · exact l3r_rows_nodup_slack (hyp := hyp) (hτ := hτ) x hx e
  · exact l3r_rows_nodup_load x j

private lemma l3r_rowCol_injective_of_nodup {p α : Type} (l : List (p × α))
    (h : (l.map Prod.fst).Nodup) :
    Function.Injective (fun k : Fin l.length => (l.get k).1) := by
  intro a b hab
  have hmap : (List.map Prod.fst l).get ⟨a.val, by simpa using a.2⟩ =
      (List.map Prod.fst l).get ⟨b.val, by simpa using b.2⟩ := by
    simpa using hab
  have hget := h.injective_get hmap
  have hv : (⟨a.val, by simpa using a.2⟩ : Fin (List.map Prod.fst l).length).val =
      (⟨b.val, by simpa using b.2⟩ : Fin (List.map Prod.fst l).length).val := by
    rw [hget]
  exact Fin.ext (by simpa using hv)

private lemma l3r_flowVal_eq_M {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) :
    l3r_flowVal x e =
      (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e)
        (l3a_pLoad (L := 𝒞.length) (x.group e)) := by
  have hM := l3r_M_load_flow (hyp := hyp) (hτ := hτ) x hx e (x.group e)
  simp only [if_true] at hM
  rw [hM]
  rfl

private lemma l3r_cutContrib_flow_entry {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    ∀ p ∈ l3r_cutContrib x k (l3a_cFlow (J := I.J) e),
      p.2.1 = (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) p.1 ∧
        p.2.2 = |(sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) p.1| := by
  intro p hp
  rcases l3r_cutContrib_flow_cases (hyp := hyp) (hτ := hτ) x hx k e with hnil | ⟨v, hv⟩
  · rw [hnil] at hp
    simp at hp
  · rcases (l3r_cutContrib_flow_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mp ⟨v, hv⟩ with
      hc | hc
    · have hM := l3r_cutContrib_flow_M (hyp := hyp) (hτ := hτ) x hx k e
      rw [if_pos hc] at hM
      rw [hv] at hM
      injection hM with hhead _
      injection hhead with _ htail
      injection htail with hvM hva
      rw [hv] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simpa using hvM, by simpa using hva⟩
    · have hM := l3r_cutContrib_flow_M (hyp := hyp) (hτ := hτ) x hx k e
      have hnot : ¬ (l3a_origIdx (m := I.m) (x.tail e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) := by
        intro h1
        exact h1.2 hc.1
      rw [if_neg hnot, if_pos hc] at hM
      rw [hv] at hM
      injection hM with hhead _
      injection hhead with _ htail
      injection htail with hvM hva
      rw [hv] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simpa using hvM, by simpa using hva⟩

private lemma l3r_cutContrib_slack_entry {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (k : Fin 𝒞.length) (e : Fin I.m) :
    ∀ p ∈ l3r_cutContrib x k (l3a_cSlack (m := I.m) (J := I.J) e),
      p.2.1 = (sysE I X y st w 𝒞 hyp hτ).M
          (l3a_cSlack (m := I.m) (J := I.J) e) p.1 ∧
        p.2.2 = |(sysE I X y st w 𝒞 hyp hτ).M
          (l3a_cSlack (m := I.m) (J := I.J) e) p.1| := by
  intro p hp
  rcases l3r_cutContrib_slack_cases (hyp := hyp) (hτ := hτ) x hx k e with hnil | ⟨v, hv⟩
  · rw [hnil] at hp
    simp at hp
  · rcases (l3r_cutContrib_slack_singleton_iff (hyp := hyp) (hτ := hτ) x hx k e).mp ⟨v, hv⟩ with
      hc | hc
    · have hM := l3r_cutContrib_slack_M (hyp := hyp) (hτ := hτ) x hx k e
      rw [if_pos hc] at hM
      rw [hv] at hM
      injection hM with hhead _
      injection hhead with _ htail
      injection htail with hvM hva
      rw [hv] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simpa using hvM, by simpa using hva⟩
    · have hM := l3r_cutContrib_slack_M (hyp := hyp) (hτ := hτ) x hx k e
      have hnot : ¬ (l3a_origIdx (m := I.m) (x.head e) ∈ x.cuts k ∧
          l3a_midIdx (n := I.n) e ∉ x.cuts k) := by
        intro h1
        exact h1.2 hc.1
      rw [if_neg hnot, if_pos hc] at hM
      rw [hv] at hM
      injection hM with hhead _
      injection hhead with _ htail
      injection htail with hvM hva
      rw [hv] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simpa using hvM, by simpa using hva⟩

private lemma l3r_rows_flow_entry {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) :
    ∀ p ∈ l3r_rows x (l3a_cFlow (J := I.J) e),
      p.2.1 = (sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) p.1 ∧
        p.2.2 = |(sysE I X y st w 𝒞 hyp hτ).M (l3a_cFlow (J := I.J) e) p.1| := by
  intro p hp
  rw [l3r_rows_flow_flatMap] at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · rw [List.mem_flatMap] at hp
    rcases hp with ⟨k, _, hpk⟩
    exact l3r_cutContrib_flow_entry (hyp := hyp) (hτ := hτ) x hx k e p hpk
  · simp only [List.mem_singleton] at hp
    subst hp
    have hM := l3r_flowVal_eq_M (hyp := hyp) (hτ := hτ) x hx e
    constructor <;> rw [hM]

private lemma l3r_rows_slack_entry {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) :
    ∀ p ∈ l3r_rows x (l3a_cSlack (m := I.m) (J := I.J) e),
      p.2.1 = (sysE I X y st w 𝒞 hyp hτ).M
          (l3a_cSlack (m := I.m) (J := I.J) e) p.1 ∧
        p.2.2 = |(sysE I X y st w 𝒞 hyp hτ).M
          (l3a_cSlack (m := I.m) (J := I.J) e) p.1| := by
  intro p hp
  rw [l3r_rows_slack_flatMap] at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨k, _, hpk⟩
  exact l3r_cutContrib_slack_entry (hyp := hyp) (hτ := hτ) x hx k e p hpk

private lemma l3r_rows_load_entry {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin I.J) :
    ∀ p ∈ l3r_rows x (l3a_cLoad (m := I.m) (J := I.J) j),
      p.2.1 = (sysE I X y st w 𝒞 hyp hτ).M
          (l3a_cLoad (m := I.m) (J := I.J) j) p.1 ∧
        p.2.2 = |(sysE I X y st w 𝒞 hyp hτ).M
          (l3a_cLoad (m := I.m) (J := I.J) j) p.1| := by
  intro p hp
  rw [l3r_rows_load] at hp
  simp only [List.mem_singleton] at hp
  subst hp
  have hM := l3r_M_load_load (hyp := hyp) (hτ := hτ) x hx j j
  simp only [if_true] at hM
  constructor <;> rw [hM]

private lemma l3r_rows_entry {I : BlockInstance} {X : I.Coord → ℝ}
    {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) :
    ∀ p ∈ l3r_rows x c,
      p.2.1 = (sysE I X y st w 𝒞 hyp hτ).M c p.1 ∧
        p.2.2 = |(sysE I X y st w 𝒞 hyp hτ).M c p.1| := by
  rcases l3r_c_cases (m := I.m) (J := I.J) c with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, rfl⟩
  · exact l3r_rows_flow_entry (hyp := hyp) (hτ := hτ) x hx e
  · exact l3r_rows_slack_entry (hyp := hyp) (hτ := hτ) x hx e
  · exact l3r_rows_load_entry (hyp := hyp) (hτ := hτ) x hx j

-- Sketch: Entries (module docstring of Impl/BuildData.lean): flow e: cut columns crossing tail→mid with X·(P(mid)−P(tail)) and its load column; slack e: cuts crossing head→mid; load j: own load column. Work with `buildVal x = evalExact (buildDataM x)` (`evalExact_bind`,
-- `evalExact_ask`, `evalExact_pure` simp lemmas, Spec/Eval.lean) and the helper lemmas already
-- proved in Impl/BuildData.lean; the system's fields via `sysE`, `reindexE`, `system`, `colQ`,
-- `priceOf`, `loadPrice`, `AT` (`Equiv.symm_apply_apply` cancels `Fintype.equivFin`).
theorem buildRep_rows (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := sysE I X y st w 𝒞 hyp hτ
    let d := (buildVal x).1
    (∀ c, Function.Injective (d.rowCol c)) ∧
      (∀ c j, S.M c j ≠ 0 ↔ ∃ k, d.rowCol c k = j) ∧
      (∀ c k, d.rowVal c k = S.M c (d.rowCol c k) ∧ d.rowAbs c k = |S.M c (d.rowCol c k)|) := by
  dsimp only
  rw [show (buildVal x).1 = (l3r_results x).1.1 from
    congrArg Prod.fst (l3r_buildVal_eq_results x)]
  constructor
  · intro c
    have hnod := l3r_rows_nodup (hyp := hyp) (hτ := hτ) x hx c
    intro a b hab
    let ka : Fin ((l3r_rows x c).length) := Fin.cast (l3r_buildVal_rowLen x c) a
    let kb : Fin ((l3r_rows x c).length) := Fin.cast (l3r_buildVal_rowLen x c) b
    have hka : Fin.cast (l3r_buildVal_rowLen x c).symm ka = a := by simp [ka]
    have hkb : Fin.cast (l3r_buildVal_rowLen x c).symm kb = b := by simp [kb]
    have hab' : ((l3r_rows x c).get ka).1 = ((l3r_rows x c).get kb).1 := by
      have ha := l3r_buildVal_rowCol x c ka
      have hb := l3r_buildVal_rowCol x c kb
      rw [hka] at ha
      rw [hkb] at hb
      rw [← ha, hab, hb]
    have hinj : Function.Injective (fun k : Fin ((l3r_rows x c).length) =>
        ((l3r_rows x c).get k).1) := l3r_rowCol_injective_of_nodup (l3r_rows x c) hnod
    have hkab : ka = kb := hinj hab'
    have hv := congrArg Fin.val hkab
    apply Fin.ext
    have ha_v : a.val = ka.val := by simp [ka]
    have hb_v : b.val = kb.val := by simp [kb]
    rw [ha_v, hb_v]
    exact hv
  constructor
  · intro c j
    rcases l3r_c_cases (m := I.m) (J := I.J) c with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j0, rfl⟩
    · rcases l3r_col_cases (L := 𝒞.length) (J := I.J) j with ⟨k, rfl⟩ | ⟨j', rfl⟩
      · rw [l3r_exists_rowCol_iff]
        exact (l3r_M_cut_flow_ne_zero (hyp := hyp) (hτ := hτ) x hx e k).trans
          (l3r_flowRow_cut_mem_iff (hyp := hyp) (hτ := hτ) x hx e k).symm
      · rw [l3r_exists_rowCol_iff,
          l3r_flowRow_load_mem_iff (hyp := hyp) (hτ := hτ) x hx e j']
        exact (l3r_M_load_flow_ne_zero (hyp := hyp) (hτ := hτ) x hx e j').trans eq_comm
    · rcases l3r_col_cases (L := 𝒞.length) (J := I.J) j with ⟨k, rfl⟩ | ⟨j', rfl⟩
      · rw [l3r_exists_rowCol_iff]
        exact (l3r_M_cut_slack_ne_zero (hyp := hyp) (hτ := hτ) x hx e k).trans
          (l3r_slackRow_cut_mem_iff (hyp := hyp) (hτ := hτ) x hx e k).symm
      · rw [l3r_exists_rowCol_iff]
        constructor
        · intro hne
          exact False.elim (hne (l3r_M_load_slack (hyp := hyp) (hτ := hτ) e j'))
        · intro hmem
          exact False.elim (l3r_slackRow_load_mem_false (hyp := hyp) (hτ := hτ) x hx e j' hmem)
    · rcases l3r_col_cases (L := 𝒞.length) (J := I.J) j with ⟨k, rfl⟩ | ⟨j', rfl⟩
      · rw [l3r_exists_rowCol_iff]
        constructor
        · intro hne
          exact False.elim (hne (l3r_M_cut_load (hyp := hyp) (hτ := hτ) j0 k))
        · intro hmem
          exact False.elim (l3r_loadRow_cut_mem_false x j0 k hmem)
      · rw [l3r_exists_rowCol_iff,
          l3r_M_load_load_ne_zero (hyp := hyp) (hτ := hτ) x hx j0 j',
          l3r_loadRow_load_mem_iff x j0 j']
        exact eq_comm
  · intro c k
    let k' : Fin ((l3r_rows x c).length) :=
      Fin.cast (l3r_buildVal_rowLen x c) k
    have hk' : Fin.cast (l3r_buildVal_rowLen x c).symm k' = k := by simp [k']
    have hspec := l3r_rows_entry (hyp := hyp) (hτ := hτ) x hx c
      ((l3r_rows x c).get k') (List.get_mem _ _)
    constructor
    · rw [← hk', l3r_buildVal_rowVal x c k', l3r_buildVal_rowCol x c k']
      exact hspec.1
    · rw [← hk', l3r_buildVal_rowAbs x c k', l3r_buildVal_rowCol x c k']
      exact hspec.2

end BlockFlow.Impl
