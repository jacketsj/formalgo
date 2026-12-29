import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Spec.EvalGather
import BlockFlow.Spec.EvalRatGather

/-! The rational run of the generic search and scalar routines is the exact
real run of the same routines, up to the cast. -/

namespace BlockFlow.Word.BlockStep

open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Ipm.Nonlinear.Parameters BlockFlow.Applications.Power.Arithmetic
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer

/-- `p` succeeds on rationals with a value whose image under `φ` is the exact
value of `q`. -/
def Lifts {A B : Type} (φ : A → B) (p : Method (OpRet ℚ) A) (q : Method (OpRet ℝ) B) : Prop :=
  ∃ a, evalRat p = some a ∧ evalExact q = φ a

namespace Lifts

variable {A B C D : Type} {φ : A → B} {ψ : C → D}

theorem pure {a : A} {b : B} (h : b = φ a) : Lifts φ (Pure.pure a) (Pure.pure b) :=
  ⟨a, rfl, h⟩

theorem bind {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) B} (h : Lifts φ p q)
    {f : A → Method (OpRet ℚ) C} {g : B → Method (OpRet ℝ) D}
    (hk : ∀ a, evalRat p = some a → Lifts ψ (f a) (g (φ a))) :
    Lifts ψ (p >>= f) (q >>= g) := by
  obtain ⟨a, he, ha⟩ := h
  obtain ⟨c, hc, hd⟩ := hk a he
  exact ⟨c, by rw [evalRat_bind, he]; exact hc, by rw [evalExact_bind, ha]; exact hd⟩

theorem ask (x : OpQ ℚ) (y : OpQ ℝ) (φ : OpRet ℚ x → OpRet ℝ y) (a : OpRet ℚ x)
    (ha : replyRat x = some a) (hb : evalOp y = φ a) :
    Lifts φ (Method.ask (R := OpRet ℚ) x) (Method.ask (R := OpRet ℝ) y) :=
  ⟨a, by rw [evalRat_ask, ha], by rw [evalExact_ask, hb]⟩

theorem const (c : ℚ) : Lifts (A := ℚ) (B := ℝ) (fun a => (a : ℝ))
    (Method.ask (R := OpRet ℚ) (OpQ.const (V := ℚ) c))
    (Method.ask (R := OpRet ℝ) (OpQ.const (V := ℝ) c)) :=
  ⟨c, evalRat_ask _, rfl⟩

theorem add (a b : ℚ) : Lifts (A := ℚ) (B := ℝ) (fun a => (a : ℝ))
    (Method.ask (R := OpRet ℚ) (OpQ.add a b))
    (Method.ask (R := OpRet ℝ) (OpQ.add (a : ℝ) (b : ℝ))) :=
  ⟨a + b, evalRat_ask _, (Rat.cast_add a b).symm⟩

theorem sub (a b : ℚ) : Lifts (A := ℚ) (B := ℝ) (fun a => (a : ℝ))
    (Method.ask (R := OpRet ℚ) (OpQ.sub a b))
    (Method.ask (R := OpRet ℝ) (OpQ.sub (a : ℝ) (b : ℝ))) :=
  ⟨a - b, evalRat_ask _, (Rat.cast_sub a b).symm⟩

theorem mul (a b : ℚ) : Lifts (A := ℚ) (B := ℝ) (fun a => (a : ℝ))
    (Method.ask (R := OpRet ℚ) (OpQ.mul a b))
    (Method.ask (R := OpRet ℝ) (OpQ.mul (a : ℝ) (b : ℝ))) :=
  ⟨a * b, evalRat_ask _, (Rat.cast_mul a b).symm⟩

theorem div (a b : ℚ) : Lifts (A := ℚ) (B := ℝ) (fun a => (a : ℝ))
    (Method.ask (R := OpRet ℚ) (OpQ.div a b))
    (Method.ask (R := OpRet ℝ) (OpQ.div (a : ℝ) (b : ℝ))) :=
  ⟨a / b, evalRat_ask _, (Rat.cast_div a b).symm⟩

theorem abs (a : ℚ) : Lifts (A := ℚ) (B := ℝ) (fun a => (a : ℝ))
    (Method.ask (R := OpRet ℚ) (OpQ.abs a))
    (Method.ask (R := OpRet ℝ) (OpQ.abs (a : ℝ))) :=
  ⟨|a|, evalRat_ask _, (Rat.cast_abs a).symm⟩

theorem le (a b : ℚ) : Lifts (A := Bool) (B := Bool) id
    (Method.ask (R := OpRet ℚ) (OpQ.le a b))
    (Method.ask (R := OpRet ℝ) (OpQ.le (a : ℝ) (b : ℝ))) := by
  refine ⟨decide (a ≤ b), evalRat_ask _, ?_⟩
  change decide ((a : ℝ) ≤ (b : ℝ)) = decide (a ≤ b)
  simp [Rat.cast_le]

theorem gather [Inhabited A] [Inhabited B] {n : ℕ} {f : Fin n → Method (OpRet ℚ) A}
    {g : Fin n → Method (OpRet ℝ) B} (h : ∀ i, Lifts φ (f i) (g i)) :
    Lifts (fun a i => φ (a i)) (Method.gather f) (Method.gather g) := by
  choose a ha hb using h
  refine ⟨a, evalRat_gather ha, ?_⟩
  rw [eval_gather]
  exact funext hb

theorem foldlM {ι : Type} {s : A → ι → Method (OpRet ℚ) A}
    {t : B → ι → Method (OpRet ℝ) B} (h : ∀ a i, Lifts φ (s a i) (t (φ a) i))
    (xs : List ι) (a : A) : Lifts φ (xs.foldlM s a) (xs.foldlM t (φ a)) := by
  induction xs generalizing a with
  | nil => exact pure rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact bind (h a x) fun a _ => ih a

end Lifts

/-- The entrywise cast of a vector. -/
abbrev castV {n : ℕ} (a : Fin n → ℚ) : Fin n → ℝ := fun i => (a i : ℝ)

/-- The entrywise cast of a matrix. -/
abbrev castM {n : ℕ} (a : Fin n → Fin n → ℚ) : Fin n → Fin n → ℝ := fun i j => (a i j : ℝ)

abbrev castF {n : ℕ} (s : Dense.Frame ℚ n) : Dense.Frame ℝ n := (castV s.1, castM s.2)

theorem lifts_dot {n : ℕ} (a b : Fin n → ℚ) :
    Lifts (fun a : ℚ => (a : ℝ)) (Dense.dotM 0 a b) (Dense.dotM 0 (castV a) (castV b)) := by
  unfold Dense.dotM
  have h := Lifts.foldlM (φ := fun a : ℚ => (a : ℝ)) (s := Dense.dotStep a b)
    (t := Dense.dotStep (castV a) (castV b)) (fun s i => by
      unfold Dense.dotStep
      exact (Lifts.mul _ _).bind fun v _ => Lifts.add _ _) (List.finRange n) 0
  rw [Rat.cast_zero] at h
  exact h

theorem evalRat_dot {n : ℕ} (a b : Fin n → ℚ) :
    evalRat (Dense.dotM 0 a b) = some (∑ i, a i * b i) := by
  obtain ⟨z, hz, he⟩ := lifts_dot a b
  rw [Dense.dotM_eval] at he
  have he : ∑ i, (a i : ℝ) * (b i : ℝ) = (z : ℝ) := he
  have : z = ∑ i, a i * b i := by
    have h : ((z : ℚ) : ℝ) = ((∑ i, a i * b i : ℚ) : ℝ) := by
      rw [← he]; push_cast; rfl
    exact_mod_cast h
  rw [hz, this]

theorem lifts_matVec {n : ℕ} (P : Fin n → Fin n → ℚ) (a : Fin n → ℚ) :
    Lifts castV (Dense.matVecM 0 P a) (Dense.matVecM 0 (castM P) (castV a)) := by
  unfold Dense.matVecM
  exact Lifts.gather fun i => lifts_dot (P i) a

theorem lifts_step (t two : ℚ) (s : ℚ × ℚ) :
    Lifts (Prod.map (fun a : ℚ => (a : ℝ)) (fun a : ℚ => (a : ℝ)))
      (Root.stepM t two s) (Root.stepM (t : ℝ) (two : ℝ) ((s.1 : ℝ), (s.2 : ℝ))) := by
  unfold Root.stepM
  refine (Lifts.add _ _).bind fun x _ => ?_
  refine (Lifts.div _ _).bind fun mid _ => ?_
  refine (Lifts.mul _ _).bind fun q _ => ?_
  refine (Lifts.le _ _).bind fun below _ => Lifts.pure ?_
  cases below <;> rfl

theorem lifts_bisect (t two : ℚ) (k : ℕ) (s : ℚ × ℚ) :
    Lifts (Prod.map (fun a : ℚ => (a : ℝ)) (fun a : ℚ => (a : ℝ)))
      (Root.bisectM t two k s) (Root.bisectM (t : ℝ) (two : ℝ) k ((s.1 : ℝ), (s.2 : ℝ))) := by
  induction k generalizing s with
  | zero => exact Lifts.pure rfl
  | succ k ih =>
    unfold Root.bisectM
    exact (lifts_step t two s).bind fun s' _ => ih s'

theorem lifts_root (n M : ℕ) (t : ℚ) :
    Lifts (fun a : ℚ => (a : ℝ)) (Root.rootM n M t) (Root.rootM n M (t : ℝ)) := by
  unfold Root.rootM
  refine (Lifts.const _).bind fun lo _ => ?_
  refine (Lifts.const _).bind fun hi _ => ?_
  refine (Lifts.const _).bind fun two _ => ?_
  refine (lifts_bisect t two _ (lo, hi)).bind fun s _ => Lifts.pure rfl

theorem lifts_normalize {n : ℕ} (a : Fin n → ℚ) :
    Lifts castV (Dense.normalizeM a) (Dense.normalizeM (castV a)) := by
  unfold Dense.normalizeM
  refine (Lifts.const 0).bind fun z _ => ?_
  have hm : Lifts (fun a : ℚ => (a : ℝ)) (Dense.maxAbsM z a)
      (Dense.maxAbsM (z : ℝ) (castV a)) := by
    unfold Dense.maxAbsM
    refine Lifts.foldlM (φ := fun a : ℚ => (a : ℝ)) (fun s i => ?_) _ _
    unfold Dense.maxStep
    refine (Lifts.abs _).bind fun w _ => ?_
    refine (Lifts.le _ _).bind fun l _ => Lifts.pure ?_
    cases l <;> rfl
  exact hm.bind fun m _ => Lifts.gather fun i => Lifts.div _ _

theorem lifts_cut {n : ℕ} (root : ℚ → Method (OpRet ℚ) ℚ) (root' : ℝ → Method (OpRet ℝ) ℝ)
    (hroot : ∀ t : ℚ, Lifts (fun a : ℚ => (a : ℝ)) (root t) (root' t))
    (s : Dense.Frame ℚ n) (a : Fin n → ℚ) :
    Lifts castF (Dense.cutM root s a) (Dense.cutM root' (castF s) (castV a)) := by
  unfold Dense.cutM
  refine (Lifts.const 0).bind fun z h => ?_
  have hz : (0 : ℚ) = z := Option.some.inj h
  subst hz
  rw [Rat.cast_zero]
  refine (lifts_matVec s.2 a).bind fun u _ => ?_
  refine (lifts_dot a u).bind fun t _ => ?_
  have hco : Lifts (fun c : Dense.Coeff ℚ => (⟨c.centerDen, c.rankCoeff, c.shapeScale⟩ :
      Dense.Coeff ℝ)) (Dense.coeffM root n t) (Dense.coeffM root' n (t : ℝ)) := by
    unfold Dense.coeffM
    refine (Lifts.const _).bind fun d _ => ?_
    refine (Lifts.const _).bind fun two _ => ?_
    refine (Lifts.const _).bind fun σ _ => ?_
    refine (hroot t).bind fun rt _ => ?_
    refine (Lifts.mul _ _).bind fun cd _ => ?_
    refine (Lifts.mul _ _).bind fun pd _ => ?_
    exact (Lifts.div _ _).bind fun rank _ => Lifts.pure rfl
  refine hco.bind fun co _ => ?_
  have hc : Lifts castV (Dense.centerM s.1 u co.centerDen)
      (Dense.centerM (castV s.1) (castV u) (co.centerDen : ℝ)) := by
    unfold Dense.centerM
    exact Lifts.gather fun i => (Lifts.div _ _).bind fun dx _ => Lifts.sub _ _
  refine hc.bind fun c _ => ?_
  have hp : Lifts castM (Dense.shapeM s.2 u co.rankCoeff co.shapeScale)
      (Dense.shapeM (castM s.2) (castV u) (co.rankCoeff : ℝ) (co.shapeScale : ℝ)) := by
    unfold Dense.shapeM
    refine Lifts.gather (φ := castV) fun i =>
      Lifts.gather (φ := fun a : ℚ => (a : ℝ)) fun j => ?_
    refine (Lifts.mul _ _).bind fun w _ => ?_
    refine (Lifts.mul _ _).bind fun v _ => ?_
    exact (Lifts.sub _ _).bind fun p _ => Lifts.mul _ _
  exact hp.bind fun P _ => Lifts.pure rfl

theorem lifts_inflate {n : ℕ} (s : Dense.Frame ℚ n) :
    Lifts castF (Dense.inflateM s) (Dense.inflateM (castF s)) := by
  unfold Dense.inflateM
  refine (Lifts.const _).bind fun sc _ => ?_
  have hp : Lifts castM
      (Method.gather fun i : Fin n => Method.gather fun j : Fin n =>
        Method.ask (R := OpRet ℚ) (.mul sc (s.2 i j)))
      (Method.gather fun i : Fin n => Method.gather fun j : Fin n =>
        Method.ask (R := OpRet ℝ) (.mul (sc : ℝ) (castM s.2 i j))) :=
    Lifts.gather (φ := castV) fun i =>
      Lifts.gather (φ := fun a : ℚ => (a : ℝ)) fun j => Lifts.mul _ _
  exact hp.bind fun P _ => Lifts.pure rfl

theorem lifts_tightCut {n : ℕ} (M : ℕ) (s : Dense.Frame ℚ n) (a : Fin n → ℚ) :
    Lifts castF (tightCutM M s a) (tightCutM M (castF s) (castV a)) := by
  unfold tightCutM
  refine (lifts_normalize a).bind fun a' _ => ?_
  refine (lifts_cut _ _ (fun t => ?_) s a').bind fun s' _ => lifts_inflate s'
  exact lifts_root _ _ t

theorem lifts_powM (one x : ℚ) (e : ℕ) :
    Lifts (fun a : ℚ => (a : ℝ)) (powM one x e) (powM (one : ℝ) (x : ℝ) e) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [powM.eq_def (one : ℚ), powM.eq_def (one : ℝ)]
    by_cases h : e = 0
    · rw [dif_pos h, dif_pos h]; exact Lifts.pure rfl
    · rw [dif_neg h, dif_neg h]
      refine (ih (e/2) (by omega)).bind fun z _ => ?_
      refine (Lifts.mul _ _).bind fun q _ => ?_
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, if_pos h2]; exact Lifts.pure rfl
      · rw [if_neg h2, if_neg h2]; exact Lifts.mul _ _

theorem lifts_powerTwo (e : ℕ) :
    Lifts (fun a : ℚ => (a : ℝ)) (powerTwoM (V := ℚ) e) (powerTwoM (V := ℝ) e) := by
  unfold powerTwoM
  refine (Lifts.const _).bind fun one _ => ?_
  exact (Lifts.const _).bind fun two _ => lifts_powM _ _ _

theorem lifts_ceilingSearch (t : ℕ → Method (OpRet ℚ) Bool) (t' : ℕ → Method (OpRet ℝ) Bool)
    (h : ∀ j, Lifts id (t j) (t' j)) (f lo : ℕ) :
    Lifts id (ceilingSearchM t f lo) (ceilingSearchM t' f lo) := by
  induction f generalizing lo with
  | zero =>
    unfold ceilingSearchM
    refine (h _).bind fun b _ => ?_
    cases b <;> exact Lifts.pure rfl
  | succ f ih =>
    unfold ceilingSearchM
    refine (h _).bind fun b _ => ?_
    cases b <;> exact ih _

theorem lifts_ceiling (t : ℕ → Method (OpRet ℚ) Bool) (t' : ℕ → Method (OpRet ℝ) Bool)
    (h : ∀ j, Lifts id (t j) (t' j)) (f : ℕ) :
    Lifts id (ceilingM t f) (ceilingM t' f) := by
  unfold ceilingM
  refine (h _).bind fun b _ => ?_
  cases b
  · exact Lifts.pure rfl
  · exact (lifts_ceilingSearch t t' h _ _).bind fun k _ => Lifts.pure rfl

theorem lifts_dyadic (x : ℚ) (f : ℕ) : Lifts id (dyadicM x f) (dyadicM (x : ℝ) f) := by
  unfold dyadicM
  refine lifts_ceiling _ _ (fun j => ?_) f
  unfold powerTestM
  exact (lifts_powerTwo _).bind fun p _ => Lifts.le _ _

theorem lifts_expr (e : Expr ℚ) (e' : Expr ℝ)
    (h : Lifts (fun a : ℚ => (a : ℝ)) e.run e'.run) :
    Lifts (fun a : ℚ => (a : ℝ)) e.run e'.run := h

theorem lifts_hPositive (x : ℚ) (f : ℕ) :
    Lifts (fun a : ℚ => (a : ℝ)) (hPositiveM x f) (hPositiveM (x : ℝ) f) := by
  unfold hPositiveM
  have h1 : Lifts (fun a : ℚ => (a : ℝ)) (Expr.val x + 1 : Expr ℚ).run
      (Expr.val (x : ℝ) + 1 : Expr ℝ).run := by
    change Lifts _ (Expr.add (.val x) (.lit ((1 : ℕ) : ℚ))).run
      (Expr.add (.val (x : ℝ)) (.lit ((1 : ℕ) : ℚ))).run
    simp only [Expr.run]
    refine (Lifts.pure rfl).bind fun a _ => ?_
    exact (Lifts.const _).bind fun b _ => Lifts.add _ _
  refine h1.bind fun t _ => ?_
  refine (lifts_dyadic t f).bind fun k _ => ?_
  cases k with
  | none => exact Lifts.const 0
  | some k =>
    refine (lifts_powerTwo _).bind fun p _ => ?_
    change Lifts _ (Expr.sub (.add (.div (.val t) (.val p))
        (.lit ((min (k-1) (exponentCap f) : ℕ) : ℚ))) (.lit ((1 : ℕ) : ℚ))).run
      (Expr.sub (.add (.div (.val (t : ℝ)) (.val (p : ℝ)))
        (.lit ((min (k-1) (exponentCap f) : ℕ) : ℚ))) (.lit ((1 : ℕ) : ℚ))).run
    simp only [Expr.run]
    refine Lifts.bind (φ := fun a : ℚ => (a : ℝ)) ?_ fun a _ =>
      (Lifts.const _).bind fun b _ => Lifts.sub _ _
    refine Lifts.bind (φ := fun a : ℚ => (a : ℝ)) ?_ fun a _ =>
      (Lifts.const _).bind fun b _ => Lifts.add _ _
    refine (Lifts.pure rfl).bind fun a _ => ?_
    exact (Lifts.pure rfl).bind fun b _ => Lifts.div _ _

theorem lifts_h (x : ℚ) (f : ℕ) :
    Lifts (fun a : ℚ => (a : ℝ)) (hM x f) (hM (x : ℝ) f) := by
  unfold hM signedM
  refine (Lifts.const 0).bind fun z _ => ?_
  refine (Lifts.le _ _).bind fun a _ => ?_
  refine (Lifts.abs _).bind fun t _ => ?_
  refine (lifts_hPositive t f).bind fun y _ => ?_
  cases a
  · exact Lifts.sub _ _
  · exact Lifts.pure rfl

/-- The rational `H` kernel is total, and exact below its cap. -/
theorem evalRat_h (x : ℚ) (f : ℕ) (h : |(x : ℝ)| + 1 ≤ (2 : ℝ) ^ exponentCap f) :
    ∃ a : ℚ, evalRat (hM x f) = some a ∧ (a : ℝ) = H (x : ℝ) := by
  obtain ⟨a, ha, he⟩ := lifts_h x f
  have he : evalExact (hM (x : ℝ) f) = (a : ℝ) := he
  exact ⟨a, ha, by rw [← he, hM_eval _ _ h]⟩

end BlockFlow.Word.BlockStep
