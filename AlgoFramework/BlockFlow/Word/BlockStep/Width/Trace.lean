import BlockFlow.Spec.RationalWidthTrace
import BlockFlow.Spec.EvalRatGather
import BlockFlow.Gen.RatWidthLinear

/-! A width trace that carries its postcondition, and the common-denominator
width of a dot product. -/

namespace BlockFlow.Word.BlockStep.Width

open Engine BlockFlow.Spec BlockFlow.Gen

variable {A B : Type} {W : ℕ}

/-- `RatWidthTrace` together with a postcondition on the result. -/
def Tr (W : ℕ) (Q : A → Prop) : Method (OpRet ℚ) A → Prop
  | .done a => Q a
  | .call q k => OpWidth W q ∧ ∃ x, replyRat q = some x ∧ Tr W Q (k x)

theorem Tr.pure {Q : A → Prop} {a : A} (h : Q a) :
    Tr W Q (Pure.pure a : Method (OpRet ℚ) A) := h

theorem Tr.bind {Q : A → Prop} {R : B → Prop} {p : Method (OpRet ℚ) A}
    {f : A → Method (OpRet ℚ) B} (h : Tr W Q p) (hf : ∀ a, Q a → Tr W R (f a)) :
    Tr W R (p >>= f) := by
  induction p with
  | done a => exact hf a h
  | call q k ih =>
    obtain ⟨hq, x, hx, hr⟩ := h
    exact ⟨hq, x, hx, ih x hr⟩

theorem Tr.mono {Q R : A → Prop} {p : Method (OpRet ℚ) A} (h : Tr W Q p)
    (hQ : ∀ a, Q a → R a) : Tr W R p := by
  induction p with
  | done a => exact hQ a h
  | call q k ih =>
    obtain ⟨hq, x, hx, hr⟩ := h
    exact ⟨hq, x, hx, ih x hr⟩

theorem Tr.trace {Q : A → Prop} {p : Method (OpRet ℚ) A} (h : Tr W Q p) :
    RatWidthTrace W p := by
  induction p with
  | done a => exact trivial
  | call q k ih =>
    obtain ⟨hq, x, hx, hr⟩ := h
    exact ⟨hq, x, hx, ih x hr⟩

theorem Tr.eval {Q : A → Prop} {p : Method (OpRet ℚ) A} (h : Tr W Q p) :
    ∃ a, evalRat p = some a ∧ Q a := by
  induction p with
  | done a => exact ⟨a, rfl, h⟩
  | call q k ih =>
    obtain ⟨_, x, hx, hr⟩ := h
    obtain ⟨a, ha, hQ⟩ := ih x hr
    exact ⟨a, by change (replyRat q >>= fun y => evalRat (k y)) = _; rw [hx]; exact ha, hQ⟩

/-- One supported query followed by its continuation. -/
theorem Tr.ask {R : B → Prop} {q : OpQ ℚ} {x : OpRet ℚ q} {f : OpRet ℚ q → Method (OpRet ℚ) B}
    (hq : OpWidth W q) (hx : replyRat q = some x) (h : Tr W R (f x)) :
    Tr W R (Method.ask (R := OpRet ℚ) q >>= f) := ⟨hq, x, hx, h⟩

/-- A final query. -/
theorem Tr.last {q : OpQ ℚ} {x : OpRet ℚ q} {R : OpRet ℚ q → Prop}
    (hq : OpWidth W q) (hx : replyRat q = some x) (h : R x) :
    Tr W R (Method.ask (R := OpRet ℚ) q) := ⟨hq, x, hx, h⟩

theorem Tr.gather [Inhabited A] {n : ℕ} {f : Fin n → Method (OpRet ℚ) A}
    {Q : Fin n → A → Prop} (h : ∀ i, Tr W (Q i) (f i)) :
    Tr W (fun out => ∀ i, Q i (out i)) (Method.gather f) := by
  have htr : RatWidthTrace W (Method.gather f) := RatTrace.gather fun i => (h i).trace
  choose a ha hQ using fun i => (h i).eval
  have he := evalRat_gather ha
  have aux : ∀ (p : Method (OpRet ℚ) (Fin n → A)), RatWidthTrace W p → evalRat p = some a →
      Tr W (fun out => ∀ i, Q i (out i)) p := by
    intro p
    induction p with
    | done b =>
      intro _ hb
      have : b = a := Option.some.inj hb
      subst this
      exact hQ
    | call q k ih =>
      intro ht hb
      obtain ⟨hq, x, hx, hr⟩ := ht
      refine ⟨hq, x, hx, ih x hr ?_⟩
      change (replyRat q >>= fun y => evalRat (k y)) = _ at hb
      rw [hx] at hb
      exact hb
  exact aux _ htr he

/-! ## Operand widths -/

theorem mw {a : ℚ} {k l : ℕ} (h : RatWidth k a) (hk : k ≤ l) : RatWidth l a := h.mono hk

theorem w_zero : RatWidth 1 0 := by unfold RatWidth; decide
theorem w_neg_one : RatWidth 1 (-1) := by unfold RatWidth; decide
theorem w_two : RatWidth 2 2 := by unfold RatWidth; decide

theorem w_abs {a : ℚ} {k : ℕ} (h : RatWidth k a) : RatWidth k |a| := by
  rcases abs_choice a with e | e <;> rw [e]
  exacts [h, h.neg]

theorem w_sub {a b : ℚ} {k l : ℕ} (ha : RatWidth k a) (hb : RatWidth l b) :
    RatWidth (k + l + 1) (a - b) := by
  rw [sub_eq_add_neg]
  exact RatWidth.add_tight ha hb.neg

theorem w_div {a b : ℚ} {k l : ℕ} (ha : RatWidth k a) (hb : RatWidth l b) :
    RatWidth (k + l) (a / b) := by
  rw [div_eq_mul_inv]
  exact RatWidth.mul_tight ha hb.inv

/-! ## Common denominators -/

/-- All entries share one denominator of at most `d` bits. -/
def Common {ι : Type*} (d : ℕ) (a : ι → ℚ) : Prop :=
  ∃ D, 0 < D ∧ D ≤ 2 ^ d ∧ ∀ i, Denom D (a i)

theorem Common.mono {ι : Type*} {d e : ℕ} {a : ι → ℚ} (h : Common d a) (hde : d ≤ e) :
    Common e a := by
  obtain ⟨D, h0, h1, h2⟩ := h
  exact ⟨D, h0, h1.trans (Nat.pow_le_pow_right two_pos hde), h2⟩

theorem denom_int_div (z : ℤ) (N : ℕ) : Denom (max N 1) ((z : ℚ) / N) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp [Denom]
  · rw [max_eq_left (by omega : 1 ≤ N)]
    have := Rat.den_dvd z (N : ℤ)
    rw [Rat.divInt_eq_div] at this
    push_cast at this
    exact_mod_cast this

/-! ## Dot products -/

theorem dot_fold {n D k u ℓ : ℕ} (a b : Fin n → ℚ) (hn : n ≤ 2 ^ ℓ)
    (hW : k + u + ℓ + 1 ≤ W) (hD : 0 < D) (hDb : D ≤ 2 ^ k)
    (ha : ∀ i, RatWidth W (a i)) (hb : ∀ i, RatWidth W (b i))
    (ht : ∀ i, RatWidth u (a i * b i)) (hd : ∀ i, Denom D (a i * b i))
    (xs : List (Fin n)) (c : ℕ) (hc : c + xs.length ≤ n) (s : ℚ) (hs : Denom D s)
    (hm : |s| ≤ (c * 2 ^ u : ℕ)) :
    Tr W (fun r => RatWidth (k + u + ℓ + 1) r ∧ Denom D r)
      (xs.foldlM (fun s i => do
        let v ← Method.ask (R := OpRet ℚ) (.mul (a i) (b i))
        Method.ask (R := OpRet ℚ) (.add s v)) s) := by
  have width : ∀ (s : ℚ) (c : ℕ), c ≤ n → Denom D s → |s| ≤ (c * 2 ^ u : ℕ) →
      RatWidth (k + u + ℓ + 1) s := by
    intro s c hc hs hm
    have hM : c * 2 ^ u ≤ 2 ^ (ℓ + u) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hc.trans hn)
    exact (hs.width hD (hm.trans (by exact_mod_cast hM)) hDb le_rfl).mono (by omega)
  induction xs generalizing c s with
  | nil => exact Tr.pure ⟨width s c (by simpa using hc) hs hm, hs⟩
  | cons i xs ih =>
    rw [List.foldlM_cons, bind_assoc]
    rw [List.length_cons] at hc
    refine Tr.ask ⟨ha i, hb i⟩ rfl ?_
    refine Tr.ask ⟨mw (width s c (by omega) hs hm) hW, mw (ht i) (by omega)⟩ rfl ?_
    refine ih (c + 1) (by omega) _ (hs.add (hd i)) ?_
    refine (abs_add_le _ _).trans ?_
    have := (ht i).abs_le
    push_cast at hm this ⊢
    linarith

/-- A dot-product loop over operands with common denominators `Da` and `Db`.
The dimension contributes only its logarithm `ℓ`. -/
theorem dot_tr {n u v da db Da Db ℓ : ℕ} (a b : Fin n → ℚ) (hn : n ≤ 2 ^ ℓ)
    (hDa : 0 < Da) (hDa' : Da ≤ 2 ^ da) (hDb : 0 < Db) (hDb' : Db ≤ 2 ^ db)
    (had : ∀ i, Denom Da (a i)) (hbd : ∀ i, Denom Db (b i))
    (ha : ∀ i, RatWidth u (a i)) (hb : ∀ i, RatWidth v (b i))
    (hW : da + db + (u + v) + ℓ + 1 ≤ W) :
    Tr W (fun r => RatWidth (da + db + (u + v) + ℓ + 1) r ∧ Denom (Da * Db) r)
      ((List.finRange n).foldlM (fun s i => do
        let t ← Method.ask (R := OpRet ℚ) (.mul (a i) (b i))
        Method.ask (R := OpRet ℚ) (.add s t)) 0) := by
  refine dot_fold (D := Da * Db) a b hn hW (Nat.mul_pos hDa hDb) ?_
    (fun i => mw (ha i) (by omega)) (fun i => mw (hb i) (by omega))
    (fun i => RatWidth.mul_tight (ha i) (hb i)) (fun i => (had i).mul (hbd i))
    _ 0 (by simp) 0 (by simp [Denom]) (by simp)
  rw [pow_add]
  exact Nat.mul_le_mul hDa' hDb'

end BlockFlow.Word.BlockStep.Width
