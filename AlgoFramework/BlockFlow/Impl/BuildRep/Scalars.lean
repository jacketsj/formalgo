import BlockFlow.Impl.BuildSpec

/-!
# Correctness of `buildDataM`: g, F0, lo, mu (task L3r-Scalars)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep Finset

private lemma l3s_eval_eq_of_spec {A : Type} {p : Method (OpRet ℝ) A} {v : A}
    (hp : (p.link exact).Ensures (fun z => z = v)) : evalExact p = v :=
  evalExact_of_link hp

@[simp] private lemma l3s_eval_const (q : ℚ) :
    evalExact (l3a_const (V := ℝ) q) = (q : ℝ) := by
  unfold l3a_const
  simp [evalExact_bind, evalExact_ask, evalOp]

@[simp] private lemma l3s_eval_add (a b : ℝ) :
    evalExact (l3a_add (V := ℝ) a b) = a + b := by
  unfold l3a_add
  simp [evalExact_bind, evalExact_ask, evalOp]

@[simp] private lemma l3s_eval_sub (a b : ℝ) :
    evalExact (l3a_sub (V := ℝ) a b) = a - b := by
  unfold l3a_sub
  simp [evalExact_bind, evalExact_ask, evalOp]

@[simp] private lemma l3s_eval_mul (a b : ℝ) :
    evalExact (l3a_mul (V := ℝ) a b) = a * b := by
  unfold l3a_mul
  simp [evalExact_bind, evalExact_ask, evalOp]

@[simp] private lemma l3s_eval_div (a b : ℝ) :
    evalExact (l3a_div (V := ℝ) a b) = a / b := by
  unfold l3a_div
  simp [evalExact_bind, evalExact_ask, evalOp]

@[simp] private lemma l3s_eval_abs (a : ℝ) :
    evalExact (l3a_abs (V := ℝ) a) = |a| := by
  unfold l3a_abs
  simp [evalExact_bind, evalExact_ask, evalOp]

@[simp] private lemma l3s_eval_const_zero :
    evalExact (l3a_const (V := ℝ) 0) = (0 : ℝ) := by
  norm_num [l3s_eval_const]

@[simp] private lemma l3s_eval_const_one :
    evalExact (l3a_const (V := ℝ) 1) = (1 : ℝ) := by
  norm_num [l3s_eval_const]

@[simp] private lemma l3s_eval_const_negOne :
    evalExact (l3a_const (V := ℝ) (-1)) = (-1 : ℝ) := by
  norm_num [l3s_eval_const]

@[simp] private lemma l3s_eval_const_four :
    evalExact (l3a_const (V := ℝ) 4) = (4 : ℝ) := by
  norm_num [l3s_eval_const]

@[simp] private lemma l3s_eval_const_quarter :
    evalExact (l3a_const (V := ℝ) (1 / 4)) = (1 / 4 : ℝ) := by
  norm_num [l3s_eval_const]

private lemma l3s_buildFinArray_eval_generic {N : ℕ} {A : Type}
    (f : Fin N → Method (OpRet ℝ) A) (init : Fin N → A) (F : Fin N → A)
    (hf : ∀ i, evalExact (f i) = F i) :
    ∀ l : List (Fin N), l.Nodup →
      ((∀ i ∈ l, evalExact (l3a_buildFinArray f init l) i = F i) ∧
       (∀ i ∉ l, evalExact (l3a_buildFinArray f init l) i = init i)) := by
  intro l
  induction l generalizing init with
  | nil =>
      intro _
      simp [l3a_buildFinArray]
  | cons a as ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      unfold l3a_buildFinArray
      simp only [evalExact_bind]
      rw [hf a]
      have hres := ih (Function.update init a (F a)) hnd.2
      constructor
      · intro i hi
        rcases List.mem_cons.mp hi with heq | hmem
        · have hoff := hres.2 a hnd.1
          rw [heq]
          rw [hoff]
          simp
        · exact hres.1 i hmem
      · intro i hi
        simp only [List.mem_cons, not_or] at hi
        have hne : i ≠ a := fun h => hi.1 h
        rw [hres.2 i hi.2]
        exact Function.update_of_ne hne (F a) init

private lemma l3s_buildFinArray_finRange {N : ℕ} {A : Type}
    (f : Fin N → Method (OpRet ℝ) A) (init : Fin N → A) (F : Fin N → A)
    (hf : ∀ i, evalExact (f i) = F i) (i : Fin N) :
    evalExact (l3a_buildFinArray f init (List.finRange N)) i = F i :=
  (l3s_buildFinArray_eval_generic f init F hf (List.finRange N)
    (List.nodup_finRange N)).1 i (by simp)

@[simp] private lemma l3s_eval_f0Coord (a b k : ℝ) :
    evalExact (l3a_f0Coord a b k) = |a * (b - k)| := by
  unfold l3a_f0Coord
  simp [evalExact_bind]

private lemma l3s_eval_f0Loop {N q : ℕ} (blockOf : Fin N → Fin q) (vals : Fin N → ℝ) :
    ∀ (cs : List (Fin N)) (arr : Fin q → ℝ) (i : Fin q),
      evalExact (l3a_f0Loop blockOf vals cs arr) i =
        arr i + ((cs.filter (fun c => blockOf c = i)).map vals).sum := by
  intro cs
  induction cs with
  | nil =>
      intro arr i
      simp [l3a_f0Loop]
  | cons c cs ih =>
      intro arr i
      simp only [l3a_f0Loop, evalExact_bind, l3s_eval_add]
      rw [ih (Function.update arr (blockOf c) (arr (blockOf c) + vals c)) i]
      by_cases hc : blockOf c = i
      · subst i
        simp [List.filter_cons]
        ring
      · simp [List.filter_cons, hc, Function.update_of_ne (Ne.symm hc)]

private lemma l3s_eval_f0Loop_fun {N q : ℕ}
    (blockOf : Fin N → Fin q) (vals : Fin N → ℝ) :
    ∀ (cs : List (Fin N)) (arr : Fin q → ℝ),
      evalExact (l3a_f0Loop blockOf vals cs arr) =
        fun i => arr i + ((cs.filter (fun c => blockOf c = i)).map vals).sum := by
  intro cs arr
  funext i
  exact l3s_eval_f0Loop blockOf vals cs arr i

private lemma l3s_foldl_update_not_mem {α β : Type} [DecidableEq α]
    (f : α → β) (l : List α) (a : α)
    (h : ∀ x ∈ l, x ≠ a) (init : α → β) :
    List.foldl (fun g x => Function.update g x (f x)) init l a = init a := by
  induction l generalizing init with
  | nil => rfl
  | cons b bs ih =>
      rw [List.foldl_cons]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        (Function.update init b (f b))]
      exact Function.update_of_ne (Ne.symm (h b (List.mem_cons_self ..))) (f b) init

private lemma l3s_foldl_update_mem {α β : Type} [DecidableEq α]
    (f : α → β) (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l)
    (init : α → β) :
    List.foldl (fun g x => Function.update g x (f x)) init l a = f a := by
  induction l generalizing init with
  | nil => cases ha
  | cons b bs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hnot : ∀ x ∈ bs, x ≠ a := by
          intro x hx hxa
          exact hnd.1 (hxa ▸ hx)
        rw [l3s_foldl_update_not_mem f bs a hnot (Function.update init a (f a))]
        simp
      · exact ih hnd.2 hmem (Function.update init b (f b))

private lemma l3s_pCut_injective {L J : ℕ} : Function.Injective (@l3a_pCut L J) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [l3a_pCut] using this

private lemma l3s_pLoad_injective {L J : ℕ} : Function.Injective (@l3a_pLoad L J) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [l3a_pLoad] using this

private lemma l3s_pCut_ne_pLoad {L J : ℕ} (k : Fin L) (j : Fin J) :
    l3a_pCut (J := J) k ≠ l3a_pLoad (L := L) j := by
  intro h
  have hv := congrArg Fin.val h
  simp [l3a_pCut, l3a_pLoad] at hv
  omega


private lemma l3s_eval_resBalVertex_I (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (v : Fin I.n) :
    evalExact (l3a_resBalVertex x 0 v) = I.A X (.inl v) - I.rhs (.inl v) := by
  refine l3s_eval_eq_of_spec ?_
  refine (l3a_resBalVertex_spec' I X y st w 𝒞 x hx v 0).weaken ?_
  intro r hr
  rw [hr]; ring

private lemma l3s_eval_resCap_I (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (e : Fin I.m) :
    evalExact (l3a_resCap x e) =
      I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)) :=
  l3s_eval_eq_of_spec (l3a_resCap_spec' I X y st w 𝒞 x hx e)

private lemma l3s_eval_resLoad_I (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (j : Fin I.J) :
    evalExact (l3a_resLoadVertex x 0 j) =
      I.A X (.inr (.inr j)) - I.rhs (.inr (.inr j)) := by
  refine l3s_eval_eq_of_spec ?_
  refine (l3a_resLoadVertex_spec' I X y st w 𝒞 x hx j 0).weaken ?_
  intro r hr
  rw [hr]; ring

private lemma l3s_eval_coefAt_I (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu)
    (one denomAH : ℝ) (hone : one = 1) (hden : denomAH = α * h)
    (c : Fin (I.m + (I.m + I.J))) :
    evalExact (l3a_coefAt x one denomAH c) =
      (coefA X α h ((numC I).symm c),
       coefB y st w ((numC I).symm c),
       coefK X ((numC I).symm c)) := by
  refine l3s_eval_eq_of_spec ?_
  refine (l3a_coefAt_spec' I X y st w 𝒞 x hx one denomAH hone hden c).weaken ?_
  intro t ht
  rcases t with ⟨a, b, k⟩
  exact Prod.ext ht.1 (Prod.ext ht.2.1 ht.2.2)

private lemma l3s_eval_f0CoordBuild {N : ℕ} (f : Fin N → ℝ × ℝ × ℝ) :
    evalExact (l3a_buildFinArray
      (fun c => l3a_f0Coord (f c).1 (f c).2.1 (f c).2.2)
      (fun _ => (0 : ℝ)) (List.finRange N)) =
      fun c => |(f c).1 * ((f c).2.1 - ((f c).2.2))| := by
  funext c
  exact l3s_buildFinArray_finRange
    (fun c => l3a_f0Coord (f c).1 (f c).2.1 (f c).2.2)
    (fun _ => (0 : ℝ))
    (fun c => |(f c).1 * ((f c).2.1 - ((f c).2.2))|)
    (fun c => l3s_eval_f0Coord (f c).1 (f c).2.1 (f c).2.2) c

private lemma l3s_eval_f0CoordBuild' {N : ℕ} (A B K : Fin N → ℝ) :
    evalExact (l3a_buildFinArray
      (fun c => l3a_f0Coord (A c) (B c) (K c))
      (fun _ => (0 : ℝ)) (List.finRange N)) =
      fun c => |A c * (B c - K c)| := by
  funext c
  exact l3s_buildFinArray_finRange
    (fun c => l3a_f0Coord (A c) (B c) (K c))
    (fun _ => (0 : ℝ))
    (fun c => |A c * (B c - K c)|)
    (fun c => l3s_eval_f0Coord (A c) (B c) (K c)) c

private lemma l3s_eval_cutLoop_eq {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (zero : ℝ) (hzero : zero = 0) :
    ∀ (ks : List (Fin L))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      evalExact (l3a_cutLoop x resBal resCap zero ks rows cols gc) =
        List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks := by
  intro ks rows cols gc
  refine l3s_eval_eq_of_spec ?_
  refine (l3a_cutLoop_spec x resBal resCap zero hzero ks rows cols gc).weaken ?_
  intro out hout
  exact hout

private lemma l3s_eval_flowLoadLoop_eq {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (zero four : ℝ) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)),
      evalExact (l3a_flowLoadLoop x zero four es rows cols) =
        (List.foldl (l3a_flowStepRow x zero four) rows es,
         List.foldl (l3a_flowStepCol x zero four) cols es) := by
  intro es rows cols
  refine l3s_eval_eq_of_spec ?_
  refine (l3a_flowLoadLoop_spec x zero four es rows cols).weaken ?_
  intro out hout
  exact Prod.ext hout.1 hout.2

private lemma l3s_eval_loadLoop_eq {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four quarter : ℝ) (resLoad : Fin J → ℝ) :
    ∀ (js : List (Fin J))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      evalExact (l3a_loadLoop x four quarter resLoad js rows cols gc) =
        (List.foldl (l3a_loadStepRow x quarter) rows js,
         (List.foldl (l3a_loadStepCol x quarter) cols js,
          List.foldl (l3a_loadStepG x four resLoad) gc js)) := by
  intro js rows cols gc
  refine l3s_eval_eq_of_spec ?_
  refine (l3a_loadLoop_spec x four quarter resLoad js rows cols gc).weaken ?_
  intro out hout
  exact Prod.ext hout.1 (Prod.ext hout.2.1 hout.2.2)

private lemma l3s_foldl_cutStep_gc {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) :
    ∀ (ks : List (Fin L))
      (st : (Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) ×
        ((Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) × (Fin (L + J) → ℝ)))
      (hnd : ks.Nodup) (k : Fin L),
      (List.foldl (l3a_cutStep x resBal resCap) st ks).2.2 (l3a_pCut k) =
        if k ∈ ks then l3a_cutG x resBal resCap k else st.2.2 (l3a_pCut k) := by
  intro ks
  induction ks with
  | nil => intro st hnd k; simp
  | cons a as ih =>
      intro st hnd k
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      by_cases hka : a = k
      · have hnot : k ∉ as := by simpa [hka] using hnd.1
        have hghost := ih (l3a_cutStep x resBal resCap st a) hnd.2 k
        rw [if_neg hnot] at hghost
        rw [hghost]
        have hstep : (l3a_cutStep x resBal resCap st a).2.2 (l3a_pCut k) =
            l3a_cutG x resBal resCap k := by
          unfold l3a_cutStep
          show Function.update st.2.2 (l3a_pCut a)
            (l3a_cutG x resBal resCap a) (l3a_pCut k) = l3a_cutG x resBal resCap k
          rw [hka]
          simp
        rw [hstep]
        have hmem : k ∈ a :: as := by simp [hka]
        rw [if_pos hmem]
      · have hghost := ih (l3a_cutStep x resBal resCap st a) hnd.2 k
        rw [hghost]
        have hstep : (l3a_cutStep x resBal resCap st a).2.2 (l3a_pCut k) =
            st.2.2 (l3a_pCut k) := by
          unfold l3a_cutStep
          show Function.update st.2.2 (l3a_pCut a)
            (l3a_cutG x resBal resCap a) (l3a_pCut k) = st.2.2 (l3a_pCut k)
          exact Function.update_of_ne
            (fun h => hka (l3s_pCut_injective h).symm) _ _
        by_cases hk : k ∈ as
        · rw [if_pos hk, if_pos (List.mem_cons_of_mem a hk)]
        · have hmem : k ∉ a :: as := by
            rw [List.mem_cons]
            exact fun h => h.elim (fun h' => hka h'.symm) hk
          rw [if_neg hk, hstep, if_neg hmem]

private lemma l3s_foldl_loadStepG_not_pLoad {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four : ℝ) (resLoad : Fin J → ℝ) :
    ∀ (js : List (Fin J)) (gc : Fin (L + J) → ℝ) (z : Fin (L + J)),
      (∀ j, l3a_pLoad j ≠ z) →
      (List.foldl (l3a_loadStepG x four resLoad) gc js) z = gc z := by
  intro js
  induction js with
  | nil => intro gc z hz; simp
  | cons a as ih =>
      intro gc z hz
      rw [List.foldl_cons]
      rw [ih (l3a_loadStepG x four resLoad gc a) z hz]
      unfold l3a_loadStepG
      exact Function.update_of_ne (Ne.symm (hz a)) _ _

private lemma l3s_foldl_loadStepG_gc {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four : ℝ) (resLoad : Fin J → ℝ) :
    ∀ (js : List (Fin J)), js.Nodup →
      ∀ (gc : Fin (L + J) → ℝ) (j : Fin J),
      (List.foldl (l3a_loadStepG x four resLoad) gc js) (l3a_pLoad j) =
        if j ∈ js then (resLoad j / (four * x.load j)) / x.h else gc (l3a_pLoad j) := by
  intro js
  induction js with
  | nil => intro hnd gc j; simp
  | cons a as ih =>
      intro hnd gc j
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      by_cases hja : j = a
      · have hnot : j ∉ as := by simpa [hja] using hnd.1
        have hghost := ih hnd.2 (l3a_loadStepG x four resLoad gc a) j
        rw [if_neg hnot] at hghost
        rw [hghost]
        have hstep : (l3a_loadStepG x four resLoad gc a) (l3a_pLoad j) =
            (resLoad j / (four * x.load j)) / x.h := by
          unfold l3a_loadStepG
          show Function.update gc (l3a_pLoad a)
            ((resLoad a / (four * x.load a)) / x.h) (l3a_pLoad j) =
            (resLoad j / (four * x.load j)) / x.h
          rw [hja]
          simp
        rw [hstep]
        have hmem : j ∈ a :: as := by simp [hja]
        rw [if_pos hmem]
      · have hghost := ih hnd.2 (l3a_loadStepG x four resLoad gc a) j
        rw [hghost]
        have hstep : (l3a_loadStepG x four resLoad gc a) (l3a_pLoad j) =
            gc (l3a_pLoad j) := by
          unfold l3a_loadStepG
          show Function.update gc (l3a_pLoad a)
            ((resLoad a / (four * x.load a)) / x.h) (l3a_pLoad j) =
            gc (l3a_pLoad j)
          exact Function.update_of_ne
            (fun h => hja (l3s_pLoad_injective h)) _ _
        by_cases hj : j ∈ as
        · rw [if_pos hj, if_pos (List.mem_cons_of_mem a hj)]
        · rw [if_neg hj, hstep, if_neg (by simp [hja, hj])]

private lemma l3s_sysE_blk_numB (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).blk c = numB I (blkOf I ((numC I).symm c)) := by
  unfold sysE
  simp only [system, systemWith]
  simp only [Rbcd.SaddleSystem.reindexE]
  have heN : (((Fintype.equivFin I.Coord).symm.trans (numC I)).symm c) =
      Fintype.equivFin I.Coord ((numC I).symm c) := by
    rw [Equiv.symm_trans_apply]
    simp
  rw [heN]
  simp [Equiv.trans_apply]

private lemma l3s_blockOfCoord_eq_numB (I : BlockInstance) {L : ℕ}
    (x : IpmIn ℝ I.n I.m I.J L I.K) (hxblk : x.blockOf = I.block)
    (c : Fin (I.m + (I.m + I.J))) :
    l3a_blockOfCoord x c = numB I (blkOf I ((numC I).symm c)) := by
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      have hc : c = l3a_cFlow e := by
        apply finSumFinEquiv.symm.injective
        rw [h, l3a_finSum_symm_cFlow]
      subst hc
      simp [l3a_blockOfCoord, l3a_finSum_symm_cFlow, l3a_numC_symm_flow,
        blkOf, numB, l3a_numB_flow, l3a_bFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc : c = l3a_cSlack e := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.castAdd I.J e := by simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cSlack]
          subst hc
          simp [l3a_blockOfCoord, l3a_finSum_symm_cSlack, l3a_finSum_symm_cSlack',
            l3a_numC_symm_slack, blkOf, numB, l3a_numB_slack, l3a_bSlack]
      | inr j =>
          have hc : c = l3a_cLoad j := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.natAdd I.m j := by simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cLoad]
          subst hc
          simp [l3a_blockOfCoord, l3a_finSum_symm_cLoad, l3a_numC_symm_load,
            blkOf, numB, l3a_numB_load, l3a_bLoad, hxblk]

private lemma l3s_sysE_blk_eq_blockOfCoord (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).blk c = l3a_blockOfCoord x c := by
  obtain ⟨_, _, _, _, hxblk, _⟩ := hx
  rw [l3s_sysE_blk_numB I X y st w 𝒞 hyp hτ c,
    ← l3s_blockOfCoord_eq_numB I x hxblk c]

private lemma l3s_sysE_g_cut (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (k : Fin 𝒞.length) :
    (sysE I X y st w 𝒞 hyp hτ).g (l3a_pCut k) =
      (∑ r, colQ I X 𝒞 (.inl k) r * (I.A X r - I.rhs r)) / h := by
  unfold sysE
  simp only [system, systemWith]
  simp only [Rbcd.SaddleSystem.reindexE]
  have hep : (((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans
      (numP I 𝒞.length)).symm (l3a_pCut k)) =
      Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J) (.inl k) := by
    rw [Equiv.symm_trans_apply]
    simp
    congr 1
    rw [← l3a_numP_cut, Equiv.symm_apply_apply]
  rw [hep]
  simp only [Equiv.symm_apply_apply]

private lemma l3s_sysE_g_load (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (j : Fin I.J) :
    (sysE I X y st w 𝒞 hyp hτ).g (l3a_pLoad j) =
      (((I.A X (.inr (.inr j)) - I.rhs (.inr (.inr j))) /
        (4 * I.loadOf X j)) / h) := by
  unfold sysE
  simp only [system, systemWith]
  simp only [Rbcd.SaddleSystem.reindexE]
  have hep : (((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans
      (numP I 𝒞.length)).symm (l3a_pLoad j)) =
      Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J) (.inr j) := by
    rw [Equiv.symm_trans_apply]
    simp
    congr 1
    rw [← l3a_numP_load, Equiv.symm_apply_apply]
  rw [hep]
  simp only [Equiv.symm_apply_apply]
  unfold colQ loadPrice
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp
  ring

private lemma l3s_priceOf_div (I : BlockInstance) (P : Fin (I.n + I.m) → ℝ) (B : ℝ) :
    priceOf I (fun u => P u / B) = fun row => priceOf I P row / B := by
  funext row
  rcases row with v | e | j
  · simp [priceOf]
  · simp only [priceOf]
    rw [← sub_div]
  · simp [priceOf]

private lemma l3s_cutG_eq_sysE (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (hxh : x.h = h) (k : Fin 𝒞.length) :
    l3a_cutG x (fun v => I.A X (.inl v) - I.rhs (.inl v))
        (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k =
      (∑ r, colQ I X 𝒞 (.inl k) r * (I.A X r - I.rhs r)) / h := by
  unfold l3a_cutG l3a_cutN l3a_cutW
  have hW := l3a_WTerm_sum_eq_boundary I X y st w 𝒞 x hx k
  have hN := l3a_NumTerm_sum_eq I X y st w 𝒞 x hx k
  rw [hW, hN]
  have hcol : (∑ r : I.Row, colQ I X 𝒞 (.inl k) r * (I.A X r - I.rhs r)) =
      (∑ r : I.Row, priceOf I (ind I (𝒞.get k)) r * (I.A X r - I.rhs r)) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
    have hp : ∀ r : I.Row, colQ I X 𝒞 (.inl k) r * (I.A X r - I.rhs r) =
        (priceOf I (ind I (𝒞.get k)) r * (I.A X r - I.rhs r)) /
          (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
      intro r
      unfold colQ
      change priceOf I (fun u => ind I (𝒞.get k) u /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)) r *
        (I.A X r - I.rhs r) = _
      rw [l3s_priceOf_div]
      ring
    simp_rw [hp]
    rw [Finset.sum_div]
  rw [hcol, hxh]

private lemma l3s_sysE_F_eq_closed (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).F 0 c =
      coefA X α h ((numC I).symm c) *
        (coefB y st w ((numC I).symm c) -
          coefK X ((numC I).symm c) / fac h 0) := by
  unfold sysE
  rw [l3a_reindexE_F]
  let eN : Fin (Fintype.card I.Coord) ≃ Fin (I.m + (I.m + I.J)) :=
    (Fintype.equivFin I.Coord).symm.trans (numC I)
  have hc : eN.symm c = Fintype.equivFin I.Coord ((numC I).symm c) := by
    dsimp [eN]
  have hr : (fun d : Fin (Fintype.card I.Coord) =>
      (0 : Fin (I.m + (I.m + I.J)) → ℝ) (eN d)) =
      (fun _ : Fin (Fintype.card I.Coord) => (0 : ℝ)) := by
    funext d
    simp only [Pi.zero_apply]
  change (system X y st (fun _ => w) 𝒞 hyp hτ).F
    (fun d : Fin (Fintype.card I.Coord) => (0 : Fin (I.m + (I.m + I.J)) → ℝ) (eN d))
    (eN.symm c) = _
  have hEq := congrArg₂ (fun (r : Fin (Fintype.card I.Coord) → ℝ)
      (cc : Fin (Fintype.card I.Coord)) =>
      (system X y st (fun _ => w) 𝒞 hyp hτ).F r cc) hr hc
  refine hEq.trans ?_
  simpa only [system, systemWith, Equiv.symm_apply_apply, Pi.zero_apply] using
    F_closed X y st w 𝒞 hyp hτ (Fintype.equivFin I.Coord ((numC I).symm c)) 0

private lemma l3s_F_zero_abs (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (c : Fin (I.m + (I.m + I.J))) :
    |coefA X α h ((numC I).symm c) *
        (coefB y st w ((numC I).symm c) - coefK X ((numC I).symm c))| =
      |(sysE I X y st w 𝒞 hyp hτ).F 0 c| := by
  rw [l3s_sysE_F_eq_closed I X y st w 𝒞 hyp hτ c]
  have hfac : fac h 0 = 1 := by simp [fac]
  rw [hfac, div_one]

private lemma l3s_sum_filter_finRange {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (f : Fin N → ℝ) :
    (List.map f (List.filter (fun c => decide (p c)) (List.finRange N))).sum =
      ∑ c : Fin N, if p c then f c else 0 := by
  classical
  have hnd : (List.filter (fun c => decide (p c)) (List.finRange N)).Nodup :=
    (List.nodup_finRange N).filter _
  rw [l3a_list_sum_toFinset _ hnd]
  have hset : (List.filter (fun c => decide (p c)) (List.finRange N)).toFinset =
      Finset.univ.filter p := by
    ext c
    simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]
  rw [hset, Finset.sum_filter]

-- Sketch: `g_k = Σ_r colQ_k r (A X − rhs)_r / h`; `F0` via `F_closed` at t = 0; `lo = −1/h`. Work with `buildVal x = evalExact (buildDataM x)` (`evalExact_bind`,
-- `evalExact_ask`, `evalExact_pure` simp lemmas, Spec/Eval.lean) and the helper lemmas already
-- proved in Impl/BuildData.lean; the system's fields via `sysE`, `reindexE`, `system`, `colQ`,
-- `priceOf`, `loadPrice`, `AT` (`Equiv.symm_apply_apply` cancels `Fintype.equivFin`).
theorem buildRep_scalars (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := sysE I X y st w 𝒞 hyp hτ
    let d := (buildVal x).1
    (∀ j, d.g j = S.g j) ∧ (∀ i, d.F0 i = ∑ c with S.blk c = i, |S.F 0 c|) ∧
      (∀ c, d.lo c = S.lo c) ∧ d.mu = S.mu := by
  classical
  have hxRep := hx
  obtain ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc,
    hxincnd, hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal,
    hxyCap, hxyLoad, hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem,
    hxcap⟩ := hx
  have hresBal : evalExact (l3a_buildFinArray (fun v => l3a_resBalVertex x 0 v)
      (fun _ => (0 : ℝ)) (List.finRange I.n)) =
      fun v => I.A X (.inl v) - I.rhs (.inl v) := by
    funext v
    exact l3s_buildFinArray_finRange (fun v => l3a_resBalVertex x 0 v)
      (fun _ => (0 : ℝ)) (fun v => I.A X (.inl v) - I.rhs (.inl v))
      (fun v => l3s_eval_resBalVertex_I I X y st w 𝒞 x hxRep v) v
  have hresCap : evalExact (l3a_buildFinArray (fun e => l3a_resCap x e)
      (fun _ => (0 : ℝ)) (List.finRange I.m)) =
      fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)) := by
    funext e
    exact l3s_buildFinArray_finRange (fun e => l3a_resCap x e)
      (fun _ => (0 : ℝ)) (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)))
      (fun e => l3s_eval_resCap_I I X y st w 𝒞 x hxRep e) e
  have hresLoad : evalExact (l3a_buildFinArray (fun j => l3a_resLoadVertex x 0 j)
      (fun _ => (0 : ℝ)) (List.finRange I.J)) =
      fun j => I.A X (.inr (.inr j)) - I.rhs (.inr (.inr j)) := by
    funext j
    exact l3s_buildFinArray_finRange (fun j => l3a_resLoadVertex x 0 j)
      (fun _ => (0 : ℝ)) (fun j => I.A X (.inr (.inr j)) - I.rhs (.inr (.inr j)))
      (fun j => l3s_eval_resLoad_I I X y st w 𝒞 x hxRep j) j
  have hcoefs : evalExact (l3a_buildFinArray
      (fun c => l3a_coefAt x 1 (x.alpha * x.h) c)
      (fun _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (List.finRange (I.m + (I.m + I.J)))) =
      fun c => (coefA X α h ((numC I).symm c),
        coefB y st w ((numC I).symm c), coefK X ((numC I).symm c)) := by
    funext c
    exact l3s_buildFinArray_finRange (fun c => l3a_coefAt x 1 (x.alpha * x.h) c)
      (fun _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (fun c => (coefA X α h ((numC I).symm c),
        coefB y st w ((numC I).symm c), coefK X ((numC I).symm c)))
      (fun c => l3s_eval_coefAt_I I X y st w 𝒞 x hxRep 1 (x.alpha * x.h) rfl
        (by rw [hxalpha, hxh]) c) c
  unfold buildVal
  simp only [buildDataM, l3a_buildDataM, evalExact_bind, evalExact_pure,
    l3s_eval_const_zero, l3s_eval_const_one, l3s_eval_const_negOne,
    l3s_eval_const_four, l3s_eval_const_quarter,
    l3s_eval_mul, l3s_eval_div, hresBal, hresCap, hresLoad, hcoefs,
    l3s_eval_f0CoordBuild', l3s_eval_f0Loop_fun, l3s_eval_cutLoop_eq,
    l3s_eval_flowLoadLoop_eq, l3s_eval_loadLoop_eq]
  dsimp only [l3a_mkOut]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    let k' := (numP I 𝒞.length).symm j
    have hj : j = numP I 𝒞.length k' := (Equiv.apply_symm_apply (numP I 𝒞.length) j).symm
    rw [hj]
    cases k' with
    | inl k =>
        simp only [l3a_numP_cut]
        rw [l3s_sysE_g_cut I X y st w 𝒞 hyp hτ k]
        have hloadnot := l3s_foldl_loadStepG_not_pLoad x 4
          (fun j' => I.A X (.inr (.inr j')) - I.rhs (.inr (.inr j')))
          (List.finRange I.J)
          (List.foldl
            (l3a_cutStep x (fun v => I.A X (.inl v) - I.rhs (.inl v))
              (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))))
            (fun x => [], fun x => [], fun x => 0) (List.finRange 𝒞.length)).2.2
          (l3a_pCut k) (fun j' => Ne.symm (l3s_pCut_ne_pLoad k j'))
        rw [hloadnot]
        have hcut := l3s_foldl_cutStep_gc x
          (fun v => I.A X (.inl v) - I.rhs (.inl v))
          (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)))
          (List.finRange 𝒞.length)
          (fun x => [], fun x => [], fun x => 0) (List.nodup_finRange 𝒞.length) k
        rw [hcut]
        have hmem : k ∈ List.finRange 𝒞.length := by simp
        rw [if_pos hmem]
        exact l3s_cutG_eq_sysE I X y st w 𝒞 x hxRep hxh k
    | inr jj =>
        simp only [l3a_numP_load]
        rw [l3s_sysE_g_load I X y st w 𝒞 hyp hτ jj]
        have hload := l3s_foldl_loadStepG_gc x 4
          (fun j' => I.A X (.inr (.inr j')) - I.rhs (.inr (.inr j')))
          (List.finRange I.J) (List.nodup_finRange I.J)
          (List.foldl
            (l3a_cutStep x (fun v => I.A X (.inl v) - I.rhs (.inl v))
              (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))))
            (fun x => [], fun x => [], fun x => 0) (List.finRange 𝒞.length)).2.2 jj
        rw [hload]
        have hmem : jj ∈ List.finRange I.J := by simp
        rw [if_pos hmem]
        rw [hxload, hxh]
  · with_unfolding_all
      intro i
      rw [l3s_sum_filter_finRange (fun c => l3a_blockOfCoord x c = i)
        (fun c => |coefA X α h ((numC I).symm c) *
          (coefB y st w ((numC I).symm c) - coefK X ((numC I).symm c))|)]
      simp only [zero_add]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      have hbc := l3s_sysE_blk_eq_blockOfCoord I X y st w 𝒞 hyp hτ x hxRep c
      have hfc := l3s_F_zero_abs I X y st w 𝒞 hyp hτ c
      by_cases hci : l3a_blockOfCoord x c = i
      · have hci' : (sysE I X y st w 𝒞 hyp hτ).blk c = i := by
          rw [hbc]; exact hci
        simp only [if_pos hci, if_pos hci', hfc]
      · have hci' : ¬ (sysE I X y st w 𝒞 hyp hτ).blk c = i := by
          rwa [hbc]
        simp only [if_neg hci, if_neg hci']
  · intro c
    rw [hxh]
    unfold sysE
    simp only [system, systemWith]
    simp only [Rbcd.SaddleSystem.reindexE]
  · rw [hxmu]
    unfold sysE
    simp only [system, systemWith]
    simp only [Rbcd.SaddleSystem.reindexE]

end BlockFlow.Impl
