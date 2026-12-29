import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Weights

open scoped BigOperators

variable {m n : ℕ}

def weight (A : Fin m → Fin n → ℝ) (η : ℝ) (pick : ℕ → Fin n) :
    ℕ → Fin m → ℝ
  | 0, _ => 1
  | t+1, i => weight A η pick t i * (1 + η * A i (pick t))

def load (A : Fin m → Fin n → ℝ) (pick : ℕ → Fin n) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | t+1, i => load A pick t i + A i (pick t)

def score (A : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, w i * A i j

theorem score_le (A : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (p : Fin n → ℝ)
    (ρ : ℝ) (j : Fin n) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1)
    (hload : ∀ i, ∑ k, p k * A i k ≤ ρ)
    (hpick : ∀ k, score A w j ≤ score A w k) :
    score A w j ≤ ρ * ∑ i, w i := by
  calc
    score A w j = ∑ k, p k * score A w j := by
      rw [← Finset.sum_mul, hp₁, one_mul]
    _ ≤ ∑ k, p k * score A w k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpick k) (hp k)
    _ = ∑ i, w i * (∑ k, p k * A i k) := by
      unfold score
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ρ * ∑ i, w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm ρ]
        exact mul_le_mul_of_nonneg_left (hload i) (hw i)

theorem log_growth {η a : ℝ} (he : 0 ≤ η) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    η / (1 + η) * a ≤ Real.log (1 + η * a) := by
  have hx : 0 < 1 + η * a := by positivity
  have he₁ : 0 < 1 + η := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  calc
    η / (1 + η) * a = (η * a) / (1 + η) := by ring
    _ ≤ (η * a) / (1 + η * a) := by
      apply div_le_div_of_nonneg_left (mul_nonneg he ha) hx
      linarith [mul_le_mul_of_nonneg_left ha₁ he]
    _ = 1 - (1 + η * a)⁻¹ := by field_simp; ring
    _ ≤ _ := by linarith

/-- A finite run of multiplicative weights with minimum-score column choices.
The comparison column distribution may be any distribution with row loads at most ρ. -/
theorem convergence (A : Fin m → Fin n → ℝ) (η ρ : ℝ) (pick : ℕ → Fin n)
    (p : Fin n → ℝ) (T : ℕ) (hm : 0 < m)
    (he : 0 ≤ η) (hρ : 0 ≤ ρ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    (hload : ∀ i, ∑ j, p j * A i j ≤ ρ)
    (hmin : ∀ t < T, ∀ j, score A (weight A η pick t) (pick t) ≤
      score A (weight A η pick t) j) :
    (∑ i, weight A η pick T i) ≤ (m : ℝ) * (1 + η * ρ)^T ∧
    ∀ i, η / (1 + η) * load A pick T i ≤ Real.log m + η * ρ * T := by
  let w := weight A η pick
  have pos : ∀ t i, 0 < w t i := by
    intro t i
    induction t with
    | zero => exact one_pos
    | succ t ih =>
      change 0 < w t i * (1 + η * A i (pick t))
      exact mul_pos ih (by have := (hA i (pick t)).1; positivity)
  have upper : ∀ t ≤ T, (∑ i, w t i) ≤ (m : ℝ) * (1 + η * ρ)^t := by
    intro t ht
    induction t with
    | zero => simp [w, weight]
    | succ t ih =>
      have h := score_le A (w t) p ρ (pick t) (fun i => (pos t i).le)
        hp hp₁ hload (hmin t (by omega))
      calc
        (∑ i, w (t+1) i) = (∑ i, w t i) + η * score A (w t) (pick t) := by
          change (∑ i, w t i * (1 + η * A i (pick t))) = _
          unfold score
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (∑ i, w t i) * (1 + η * ρ) := by
          nlinarith [mul_le_mul_of_nonneg_left h he]
        _ ≤ _ := by
          rw [pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
  have lower : ∀ t i, η / (1 + η) * load A pick t i ≤ Real.log (w t i) := by
    intro t i
    induction t with
    | zero => simp [load, w, weight]
    | succ t ih =>
      change _ * (load A pick t i + A i (pick t)) ≤
        Real.log (w t i * (1 + η * A i (pick t)))
      have ha := hA i (pick t)
      have hf : 0 < 1 + η * A i (pick t) := by have := ha.1; positivity
      rw [Real.log_mul (pos t i).ne' hf.ne', mul_add]
      exact add_le_add ih (log_growth he ha.1 ha.2)
  refine ⟨upper T le_rfl, ?_⟩
  intro i
  have hrow : w T i ≤ ∑ k, w T k :=
    Finset.single_le_sum (f := w T) (fun k _ => (pos T k).le) (Finset.mem_univ i)
  have hmℝ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hf : 0 < 1 + η * ρ := by positivity
  have hlog := (Real.log_le_log_iff (pos T i) (mul_pos hmℝ (pow_pos hf T))).2
    (hrow.trans (upper T le_rfl))
  rw [Real.log_mul hmℝ.ne' (pow_pos hf T).ne', Real.log_pow] at hlog
  have hstep : Real.log (1 + η * ρ) ≤ η * ρ := by
    linarith [Real.log_le_sub_one_of_pos hf]
  have hT : 0 ≤ (T : ℝ) := by positivity
  nlinarith [lower T i, mul_le_mul_of_nonneg_left hstep hT]

theorem load_eq_sum (A : Fin m → Fin n → ℝ) (pick : ℕ → Fin n) (T : ℕ)
    (i : Fin m) : load A pick T i = ∑ t ∈ Finset.range T, A i (pick t) := by
  induction T with
  | zero => simp [load]
  | succ t ih => rw [load, Finset.sum_range_succ, ih]

noncomputable def packing (pick : ℕ → Fin n) (T : ℕ) (B : ℝ) (j : Fin n) : ℝ :=
  (∑ t ∈ Finset.range T, if pick t = j then (1 : ℝ) else 0) / B

/-- Rescale the empirical column counts by any positive upper bound on cumulative row load. -/
theorem packing_spec (A : Fin m → Fin n → ℝ) (pick : ℕ → Fin n) (T : ℕ) (B : ℝ)
    (hB : 0 < B) (hload : ∀ i, load A pick T i ≤ B) :
    (∀ j, 0 ≤ packing pick T B j) ∧
    (∀ i, ∑ j, packing pick T B j * A i j ≤ 1) ∧
    (∑ j, packing pick T B j) = T / B := by
  refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) hB.le,
    ?_, ?_⟩
  · intro i
    have h : (∑ j, packing pick T B j * A i j) = load A pick T i / B := by
      simp only [packing, div_mul_eq_mul_div, ← Finset.sum_div, load_eq_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      simp [ite_mul]
    rw [h, div_le_iff₀ hB, one_mul]
    exact hload i
  · simp only [packing, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp

/-- Explicit packing mass after a finite number of updates, with a unit of
slack in the denominator so that the bound also applies when all loads vanish. -/
theorem packing_convergence (A : Fin m → Fin n → ℝ) (η ρ : ℝ)
    (pick : ℕ → Fin n) (p : Fin n → ℝ) (T : ℕ) (hm : 0 < m)
    (he : 0 < η) (hρ : 0 ≤ ρ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    (hload : ∀ i, ∑ j, p j * A i j ≤ ρ)
    (hmin : ∀ t < T, ∀ j, score A (weight A η pick t) (pick t) ≤
      score A (weight A η pick t) j) :
    let B := (1 + η) * ρ * T + (Real.log m + 1) / (η / (1 + η))
    (∀ j, 0 ≤ packing pick T B j) ∧
    (∀ i, ∑ j, packing pick T B j * A i j ≤ 1) ∧
    (∑ j, packing pick T B j) = T / B := by
  let c := η / (1 + η)
  have hc : 0 < c := div_pos he (by positivity)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_nonneg hm₁
  have hη : 1 + η ≠ 0 := by positivity
  have cancel : c * (1 + η) = η := by
    dsimp [c]
    exact div_mul_cancel₀ η hη
  dsimp only
  apply packing_spec
  · change 0 < (1 + η) * ρ * (T : ℝ) + (Real.log m + 1) / c
    positivity
  · intro i
    have h := (convergence A η ρ pick p T hm he.le hρ hA hp hp₁ hload hmin).2 i
    change c * load A pick T i ≤ _ at h
    apply le_of_mul_le_mul_left _ hc
    rw [mul_add, ← mul_assoc c, ← mul_assoc c, cancel,
      mul_div_cancel₀ _ hc.ne']
    linarith

def bestColumn {k : ℕ} (f : Fin k → ℚ) (best : Fin k) : List (Fin k) → Fin k
  | [] => best
  | j :: js => bestColumn f (if f j ≤ f best then j else best) js

theorem bestColumn_spec {k : ℕ} (f : Fin k → ℚ) (best : Fin k) (js : List (Fin k)) :
    f (bestColumn f best js) ≤ f best ∧ ∀ j ∈ js, f (bestColumn f best js) ≤ f j := by
  induction js generalizing best with
  | nil => simp [bestColumn]
  | cons j js ih =>
    rw [bestColumn]
    split
    · rename_i h
      exact ⟨(ih j).1.trans h, fun k hk => by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (ih k).1
        · exact (ih j).2 k hk⟩
    · rename_i h
      exact ⟨(ih best).1, fun k hk => by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (ih best).1.trans (le_of_not_ge h)
        · exact (ih best).2 k hk⟩

def rationalScore (A : Fin m → Fin (n+1) → ℚ) (w : Fin m → ℚ)
    (j : Fin (n+1)) : ℚ :=
  ∑ i, w i * A i j

def chooseColumn (A : Fin m → Fin (n+1) → ℚ) (w : Fin m → ℚ) : Fin (n+1) :=
  bestColumn (rationalScore A w) 0 (List.finRange (n+1))

def rationalWeight (A : Fin m → Fin (n+1) → ℚ) (η : ℚ) : ℕ → Fin m → ℚ
  | 0 => fun _ => 1
  | t+1 =>
    let w := rationalWeight A η t
    let j := chooseColumn A w
    fun i => w i * (1 + η * A i j)

def rationalPick (A : Fin m → Fin (n+1) → ℚ) (η : ℚ) (t : ℕ) : Fin (n+1) :=
  chooseColumn A (rationalWeight A η t)

theorem rationalWeight_cast (A : Fin m → Fin (n+1) → ℚ) (η : ℚ) (t : ℕ) (i : Fin m) :
    (rationalWeight A η t i : ℝ) =
      weight (fun i j => (A i j : ℝ)) η (rationalPick A η) t i := by
  induction t with
  | zero => simp [rationalWeight, weight]
  | succ t ih =>
    rw [weight]
    simp only [rationalWeight, Rat.cast_mul, Rat.cast_add, Rat.cast_one, ih]
    rfl

theorem rationalPick_min (A : Fin m → Fin (n+1) → ℚ) (η : ℚ) (t : ℕ)
    (j : Fin (n+1)) :
    let M := fun i j => (A i j : ℝ)
    let w := weight M η (rationalPick A η) t
    score M w (rationalPick A η t) ≤ score M w j := by
  change score _ _ (rationalPick A η t) ≤ score _ _ j
  simp only [score, ← rationalWeight_cast, ← Rat.cast_mul, ← Rat.cast_sum]
  exact_mod_cast (bestColumn_spec (rationalScore A (rationalWeight A η t))
    0 (List.finRange (n+1))).2 j (by simp)

def rationalLoad (A : Fin m → Fin (n+1) → ℚ) (η : ℚ) (T : ℕ) (i : Fin m) : ℚ :=
  ∑ t ∈ Finset.range T, A i (rationalPick A η t)

theorem rationalLoad_cast (A : Fin m → Fin (n+1) → ℚ) (η : ℚ) (T : ℕ) (i : Fin m) :
    (rationalLoad A η T i : ℝ) =
      load (fun i j => (A i j : ℝ)) (rationalPick A η) T i := by
  simp [rationalLoad, load_eq_sum]

def denominator (A : Fin (m+1) → Fin (n+1) → ℚ) (η : ℚ) (T : ℕ) : ℚ :=
  let f := rationalLoad A η T
  max 1 (f (bestColumn (fun i => -f i) 0 (List.finRange (m+1))))

def rationalPacking (A : Fin (m+1) → Fin (n+1) → ℚ) (η : ℚ) (T : ℕ)
    (j : Fin (n+1)) : ℚ :=
  (∑ t ∈ Finset.range T, if rationalPick A η t = j then (1 : ℚ) else 0) /
    denominator A η T

theorem rationalPacking_cast (A : Fin (m+1) → Fin (n+1) → ℚ) (η : ℚ) (T : ℕ)
    (j : Fin (n+1)) :
    (rationalPacking A η T j : ℝ) = packing (rationalPick A η) T (denominator A η T) j := by
  simp only [rationalPacking, packing, Rat.cast_div, Rat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp_all

/-- Exact rational output against any real comparison distribution. The objective
is at least T/B, where B is the analytical upper bound on the normalization. -/
theorem rationalPacking_spec (A : Fin (m+1) → Fin (n+1) → ℚ) (η : ℚ)
    (ρ : ℝ) (p : Fin (n+1) → ℝ) (T : ℕ)
    (he : 0 < η) (hρ : 0 ≤ ρ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    (hload : ∀ i, ∑ j, p j * (A i j : ℝ) ≤ ρ) :
    let B := (1 + (η : ℝ)) * ρ * T +
      (Real.log ((m+1 : ℕ) : ℝ) + 1) / ((η : ℝ) / (1 + (η : ℝ)))
    (∀ j, 0 ≤ rationalPacking A η T j) ∧
    (∀ i, ∑ j, rationalPacking A η T j * A i j ≤ 1) ∧
    T / B ≤ (∑ j, rationalPacking A η T j : ℚ) := by
  let f := rationalLoad A η T
  let k := bestColumn (fun i => -f i) 0 (List.finRange (m+1))
  have hd : 1 ≤ denominator A η T := le_max_left _ _
  have hdpos : 0 < (denominator A η T : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
  have hdk : f k ≤ denominator A η T := le_max_right _ _
  have hf : ∀ i, f i ≤ f k := by
    intro i
    exact neg_le_neg_iff.mp ((bestColumn_spec (fun i => -f i) 0 _).2 i (by simp))
  let M := fun i j => (A i j : ℝ)
  obtain ⟨nonneg, feasible, mass⟩ := packing_spec M (rationalPick A η) T
    (denominator A η T) hdpos (fun i => by
      rw [← rationalLoad_cast]
      exact_mod_cast (hf i).trans hdk)
  have heR : 0 < (η : ℝ) := by exact_mod_cast he
  have hAR : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1 := by
    intro i j
    change 0 ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hA i j).1, by exact_mod_cast (hA i j).2⟩
  have row := (convergence M η ρ (rationalPick A η) p T (by omega)
    heR.le hρ hAR hp hp₁ hload (fun t _ => rationalPick_min A η t)).2 k
  rw [← rationalLoad_cast] at row
  let c := (η : ℝ) / (1 + (η : ℝ))
  let B := (1 + (η : ℝ)) * ρ * T + (Real.log ((m+1 : ℕ) : ℝ) + 1) / c
  have hc : 0 < c := div_pos heR (by positivity)
  have hc₁ : c ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have cancel : c * (1 + (η : ℝ)) = η := div_mul_cancel₀ _ (by positivity)
  have hlog : 0 ≤ Real.log ((m+1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have hB₁ : 1 ≤ B := by
    have hdiv : 1 ≤ (Real.log ((m+1 : ℕ) : ℝ) + 1) / c :=
      (le_div_iff₀ hc).2 (by linarith)
    have hpos : 0 ≤ (1 + (η : ℝ)) * ρ * (T : ℝ) := by positivity
    change 1 ≤ (1 + (η : ℝ)) * ρ * T + _
    linarith
  have hfB : (f k : ℝ) ≤ B := by
    apply le_of_mul_le_mul_left _ hc
    change c * (f k : ℝ) ≤ c * ((1 + (η : ℝ)) * ρ * T + _)
    rw [mul_add, ← mul_assoc c, ← mul_assoc c, cancel, mul_div_cancel₀ _ hc.ne']
    exact row.trans (by linarith)
  have hdB : (denominator A η T : ℝ) ≤ B := by
    change ((max (1 : ℚ) (f k) : ℚ) : ℝ) ≤ B
    rw [Rat.cast_max]
    exact max_le (by simpa using hB₁) hfB
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have h := nonneg j
    rw [← rationalPacking_cast] at h
    exact_mod_cast h
  · intro i
    have h := feasible i
    simp only [M, ← rationalPacking_cast, ← Rat.cast_mul, ← Rat.cast_sum] at h
    exact_mod_cast h
  · change (T : ℝ) / B ≤ _
    rw [Rat.cast_sum]
    simp_rw [rationalPacking_cast]
    rw [mass]
    exact div_le_div_of_nonneg_left (by positivity) hdpos hdB

end Weights
