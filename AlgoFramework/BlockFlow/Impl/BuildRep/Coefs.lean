import BlockFlow.Impl.BuildSpec

/-!
# Correctness of `buildDataM`: F coefficients (task L3r-Coefs)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle Finset


private lemma l3c_eval_const (q : ℚ) :
    evalExact (l3a_const (V := ℝ) q) = (q : ℝ) := by
  unfold l3a_const
  simp [evalExact_bind, evalExact_pure, evalExact_ask, evalOp]

private lemma l3c_eval_mul (a b : ℝ) :
    evalExact (l3a_mul (V := ℝ) a b) = a * b := by
  unfold l3a_mul
  simp [evalExact_bind, evalExact_pure, evalExact_ask, evalOp]

private lemma l3c_eval_buildFinArray {A : Type} {N : ℕ}
    (f : Fin N → Method (OpRet ℝ) A) (F : Fin N → A) (init : Fin N → A)
    (hf : ∀ i, evalExact (f i) = F i) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ i, i ∈ l → evalExact (l3a_buildFinArray f init l) i = F i) ∧
      (∀ i, i ∉ l → evalExact (l3a_buildFinArray f init l) i = init i) := by
  intro l
  induction l generalizing init with
  | nil =>
      intro _
      constructor
      · intro i hi; simp at hi
      · intro i _; rfl
  | cons a as ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      unfold l3a_buildFinArray
      simp only [evalExact_bind]
      rw [hf a]
      have hrec := ih (Function.update init a (F a)) hnd.2
      constructor
      · intro i hi
        rcases List.mem_cons.mp hi with heq | hmem
        · subst i
          simpa using hrec.2 a hnd.1
        · exact hrec.1 i hmem
      · intro i hi
        simp only [List.mem_cons, not_or] at hi
        have hne : i ≠ a := fun h => hi.1 h
        rw [hrec.2 i hi.2]
        exact Function.update_of_ne hne (F a) init

-- Sketch: Direct from the definitions of `coefA/coefB/coefK` along `numC`. Work with `buildVal x = evalExact (buildDataM x)` (`evalExact_bind`,
-- `evalExact_ask`, `evalExact_pure` simp lemmas, Spec/Eval.lean) and the helper lemmas already
-- proved in Impl/BuildData.lean; the system's fields via `sysE`, `reindexE`, `system`, `colQ`,
-- `priceOf`, `loadPrice`, `AT` (`Equiv.symm_apply_apply` cancels `Fintype.equivFin`).
theorem buildRep_coefs (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := sysE I X y st w 𝒞 hyp hτ
    let d := (buildVal x).1
    ∀ c, (buildVal x).2.1 c = coefA X α h ((numC I).symm c) ∧
      (buildVal x).2.2.1 c = coefB y st w ((numC I).symm c) ∧
      (buildVal x).2.2.2 c = coefK X ((numC I).symm c) := by
  intro S d c
  have hx' := hx
  rcases hx' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hxalpha, hxh, _, _, _⟩
  dsimp only [buildVal, buildDataM]
  simp only [l3a_buildDataM, evalExact_bind, evalExact_pure, l3a_mkOut]
  have hone : evalExact (l3a_const (V := ℝ) 1) = (1 : ℝ) := by
    simpa using l3c_eval_const 1
  rw [hone, l3c_eval_mul, hxalpha, hxh]
  let F : Fin (I.m + (I.m + I.J)) → ℝ × ℝ × ℝ := fun i =>
    (coefA X α h ((numC I).symm i), coefB y st w ((numC I).symm i),
      coefK X ((numC I).symm i))
  have hf : ∀ i, evalExact (l3a_coefAt x 1 (α * h) i) = F i := by
    intro i
    have hspec := l3a_coefAt_spec' I X y st w 𝒞 x hx 1 (α * h) rfl rfl i
    have hres := evalExact_of_link hspec
    rcases hres with ⟨ha, hb, hk⟩
    simp only [F]
    exact Prod.ext ha (Prod.ext hb hk)
  have harr := (l3c_eval_buildFinArray
    (fun i => l3a_coefAt x 1 (α * h) i) F
    (fun _ => (evalExact (l3a_const 0), evalExact (l3a_const 0),
      evalExact (l3a_const 0))) hf
    (List.finRange (I.m + (I.m + I.J))) (List.nodup_finRange _)).1
  have hc := harr c (List.mem_finRange c)
  have hc' : evalExact (l3a_buildFinArray (fun i => l3a_coefAt x 1 (α * h) i)
      (fun _ => (evalExact (l3a_const 0), evalExact (l3a_const 0),
        evalExact (l3a_const 0))) (List.finRange (I.m + (I.m + I.J)))) c = F c := hc
  rw [hc']
  simp [F]

end BlockFlow.Impl
