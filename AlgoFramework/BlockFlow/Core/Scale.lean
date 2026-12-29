import Mathlib

/-!
# Polynomial bookkeeping (PLAN D5)

The paper states bounds as "polynomial in `R`", "inverse polynomial" and
"polylogarithmic", where `R` is an instance-dependent scale. Here such a
bound is a family of real numbers indexed by an arbitrary type `ι` of
instances, with a scale `R : ι → ℝ`. **The exponent is uniform over the
family** and is quantified existentially, once, outside the family.

We always use `max 2 (R i)` so that the base is at least two and its binary
logarithm is at least one, so no positivity side conditions are needed.

Frozen (manager-written). The closure lemmas are task `C0`.
-/

namespace BlockFlow

open Real

variable {ι : Type*}

/-- The base used for every scale bound: never below two. -/
noncomputable def base (R : ι → ℝ) (i : ι) : ℝ := max 2 (R i)

/-- `f` is bounded above by a fixed power of the scale. -/
def PolyIn (R : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∃ c : ℕ, ∀ i, f i ≤ base R i ^ c

/-- `f` is bounded below by a fixed negative power of the scale. -/
def InvPolyIn (R : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∃ c : ℕ, ∀ i, 1 ≤ f i * base R i ^ c

/-- `f` is bounded above by a constant times a fixed power of the binary logarithm of the scale.
(The constant is needed: `logb 2 (base R i)` may equal one.) -/
def PolylogIn (R : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∃ C c : ℕ, ∀ i, f i ≤ C * logb 2 (base R i) ^ c

/-- A work bound `work i ≤ C · size i · (log₂ R)^c`, uniform in the instance. -/
def NearLinearIn (R : ι → ℝ) (size : ι → ℕ) (work : ι → ℕ) : Prop :=
  ∃ C c : ℕ, ∀ i, (work i : ℝ) ≤ C * (size i + 1) * logb 2 (base R i) ^ c

/-! ## Closure lemmas (task C0) -/

theorem two_le_base (R : ι → ℝ) (i : ι) : 2 ≤ base R i := le_max_left _ _

private lemma base_ge_one (R : ι → ℝ) (i : ι) : 1 ≤ base R i :=
  le_trans (by norm_num : (1 : ℝ) ≤ 2) (two_le_base R i)

private lemma base_pos (R : ι → ℝ) (i : ι) : 0 < base R i :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_base R i)

private lemma base_nonneg (R : ι → ℝ) (i : ι) : 0 ≤ base R i := le_of_lt (base_pos R i)

theorem one_le_logb_base (R : ι → ℝ) (i : ι) : 1 ≤ logb 2 (base R i) := by
  rw [← logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (two_le_base R i)

private lemma logb_base_nonneg (R : ι → ℝ) (i : ι) : 0 ≤ logb 2 (base R i) :=
  le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_logb_base R i)

theorem PolyIn.mono {R f g : ι → ℝ} (h : PolyIn R g) (hfg : ∀ i, f i ≤ g i) :
    PolyIn R f := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun i => le_trans (hfg i) (hc i)⟩

theorem PolyIn.const (R : ι → ℝ) (a : ℝ) : PolyIn R (fun _ => a) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, fun i => ?_⟩
  calc
    a ≤ (2 : ℝ) ^ n := le_of_lt hn
    _ ≤ base R i ^ n :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (two_le_base R i) n

theorem PolyIn.self (R : ι → ℝ) : PolyIn R R := by
  refine ⟨1, fun i => ?_⟩
  simpa [base] using le_max_right (2 : ℝ) (R i)

theorem PolyIn.add {R f g : ι → ℝ} (hf : PolyIn R f) (hg : PolyIn R g) :
    PolyIn R (fun i => f i + g i) := by
  rcases hf with ⟨cf, hf⟩
  rcases hg with ⟨cg, hg⟩
  refine ⟨cf + cg + 1, fun i => ?_⟩
  have hb₁ : 1 ≤ base R i := base_ge_one R i
  have hf' : f i ≤ base R i ^ (cf + cg) :=
    le_trans (hf i) (pow_le_pow_right₀ hb₁ (Nat.le_add_right cf cg))
  have hg' : g i ≤ base R i ^ (cf + cg) :=
    le_trans (hg i) (pow_le_pow_right₀ hb₁ (Nat.le_add_left cg cf))
  calc
    f i + g i ≤ base R i ^ (cf + cg) + base R i ^ (cf + cg) := add_le_add hf' hg'
    _ = 2 * base R i ^ (cf + cg) := by ring
    _ ≤ base R i * base R i ^ (cf + cg) :=
        mul_le_mul_of_nonneg_right (two_le_base R i) (pow_nonneg (base_nonneg R i) (cf + cg))
    _ = base R i ^ (cf + cg + 1) := by rw [pow_succ]; ring

theorem PolyIn.mul {R f g : ι → ℝ} (hf : PolyIn R f) (hg : PolyIn R g)
    (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) :
    PolyIn R (fun i => f i * g i) := by
  rcases hf with ⟨cf, hf⟩
  rcases hg with ⟨cg, hg⟩
  refine ⟨cf + cg, fun i => ?_⟩
  calc
    f i * g i ≤ (base R i ^ cf) * (base R i ^ cg) :=
        mul_le_mul (hf i) (hg i) (g0 i) (pow_nonneg (base_nonneg R i) cf)
    _ = base R i ^ (cf + cg) := (pow_add _ _ _).symm

theorem PolyIn.pow {R f : ι → ℝ} (hf : PolyIn R f) (f0 : ∀ i, 0 ≤ f i) (k : ℕ) :
    PolyIn R (fun i => f i ^ k) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨c * k, fun i => ?_⟩
  calc
    f i ^ k ≤ (base R i ^ c) ^ k := pow_le_pow_left₀ (f0 i) (hc i) k
    _ = base R i ^ (c * k) := (pow_mul _ _ _).symm

/-- A polynomially bounded scale can replace the scale itself. -/
theorem PolyIn.rescale {R S f : ι → ℝ} (hS : PolyIn R S) (hf : PolyIn S f)
    (S2 : ∀ i, 2 ≤ S i) : PolyIn R f := by
  rcases hS with ⟨cs, hS⟩
  rcases hf with ⟨cf, hf⟩
  refine ⟨cs * cf, fun i => ?_⟩
  have hSbase : base S i = S i := by
    rw [base, max_eq_right (S2 i)]
  have hS0 : 0 ≤ S i := le_trans (by norm_num : (0 : ℝ) ≤ 2) (S2 i)
  calc
    f i ≤ base S i ^ cf := hf i
    _ = S i ^ cf := by rw [hSbase]
    _ ≤ (base R i ^ cs) ^ cf := pow_le_pow_left₀ hS0 (hS i) cf
    _ = base R i ^ (cs * cf) := (pow_mul _ _ _).symm

theorem InvPolyIn.mono {R f g : ι → ℝ} (h : InvPolyIn R g) (hfg : ∀ i, g i ≤ f i) :
    InvPolyIn R f := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun i => ?_⟩
  exact le_trans (hc i) (mul_le_mul_of_nonneg_right (hfg i) (pow_nonneg (base_nonneg R i) c))

theorem InvPolyIn.mul {R f g : ι → ℝ} (hf : InvPolyIn R f) (hg : InvPolyIn R g)
    (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) :
    InvPolyIn R (fun i => f i * g i) := by
  rcases hf with ⟨cf, hf⟩
  rcases hg with ⟨cg, hg⟩
  refine ⟨cf + cg, fun i => ?_⟩
  have hf_nonneg : 0 ≤ f i * base R i ^ cf := le_trans (by norm_num : (0 : ℝ) ≤ 1) (hf i)
  calc
    1 ≤ (f i * base R i ^ cf) * (g i * base R i ^ cg) := by
        simpa using (mul_le_mul (hf i) (hg i) (by norm_num : (0 : ℝ) ≤ 1) hf_nonneg)
    _ = (f i * g i) * (base R i ^ cf * base R i ^ cg) := by ring
    _ = (f i * g i) * base R i ^ (cf + cg) := by rw [pow_add]

theorem InvPolyIn.of_inv {R f : ι → ℝ} (h : PolyIn R (fun i => (f i)⁻¹))
    (f0 : ∀ i, 0 < f i) : InvPolyIn R f := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun i => ?_⟩
  have h1 : (f i)⁻¹ * f i ≤ (base R i ^ c) * f i :=
    mul_le_mul_of_nonneg_right (hc i) (le_of_lt (f0 i))
  rwa [inv_mul_cancel₀ (ne_of_gt (f0 i)), mul_comm] at h1

theorem InvPolyIn.inv {R f : ι → ℝ} (h : InvPolyIn R f) (f0 : ∀ i, 0 < f i) :
    PolyIn R (fun i => (f i)⁻¹) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun i => ?_⟩
  have hpos : 0 ≤ (f i)⁻¹ := inv_nonneg.mpr (le_of_lt (f0 i))
  show (f i)⁻¹ ≤ base R i ^ c
  calc
    (f i)⁻¹ = (f i)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (f i)⁻¹ * (f i * base R i ^ c) := mul_le_mul_of_nonneg_left (hc i) hpos
    _ = base R i ^ c := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (f0 i)), one_mul]

theorem PolylogIn.mono {R f g : ι → ℝ} (h : PolylogIn R g) (hfg : ∀ i, f i ≤ g i) :
    PolylogIn R f := by
  rcases h with ⟨C, c, hC⟩
  exact ⟨C, c, fun i => le_trans (hfg i) (hC i)⟩

theorem PolylogIn.add {R f g : ι → ℝ} (hf : PolylogIn R f) (hg : PolylogIn R g) :
    PolylogIn R (fun i => f i + g i) := by
  rcases hf with ⟨Cf, cf, hf⟩
  rcases hg with ⟨Cg, cg, hg⟩
  refine ⟨Cf + Cg, max cf cg, fun i => ?_⟩
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hL0 : 0 ≤ logb 2 (base R i) := le_trans (by norm_num : (0 : ℝ) ≤ 1) hL
  have hf' : f i ≤ (Cf : ℝ) * logb 2 (base R i) ^ max cf cg :=
    le_trans (hf i) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_left _ _)) (Nat.cast_nonneg _))
  have hg' : g i ≤ (Cg : ℝ) * logb 2 (base R i) ^ max cf cg :=
    le_trans (hg i) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_right _ _)) (Nat.cast_nonneg _))
  calc
    f i + g i ≤ (Cf : ℝ) * logb 2 (base R i) ^ max cf cg +
        (Cg : ℝ) * logb 2 (base R i) ^ max cf cg := add_le_add hf' hg'
    _ = ((Cf + Cg : ℕ) : ℝ) * logb 2 (base R i) ^ max cf cg := by
        push_cast; ring

theorem PolylogIn.mul {R f g : ι → ℝ} (hf : PolylogIn R f) (hg : PolylogIn R g)
    (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) :
    PolylogIn R (fun i => f i * g i) := by
  rcases hf with ⟨Cf, cf, hf⟩
  rcases hg with ⟨Cg, cg, hg⟩
  refine ⟨Cf * Cg, cf + cg, fun i => ?_⟩
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hL0 : 0 ≤ logb 2 (base R i) := le_trans (by norm_num : (0 : ℝ) ≤ 1) hL
  calc
    f i * g i ≤ ((Cf : ℝ) * logb 2 (base R i) ^ cf) *
        ((Cg : ℝ) * logb 2 (base R i) ^ cg) :=
        mul_le_mul (hf i) (hg i) (g0 i) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL0 cf))
    _ = ((Cf * Cg : ℕ) : ℝ) * logb 2 (base R i) ^ (cf + cg) := by
        push_cast; rw [pow_add]; ring

/-- The logarithm of a polynomial bound is polylogarithmic (degree one). -/
theorem PolylogIn.logb_of_poly {R f : ι → ℝ} (hf : PolyIn R f) (f1 : ∀ i, 1 ≤ f i) :
    PolylogIn R (fun i => logb 2 (f i)) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨c, 1, fun i => ?_⟩
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hfpos : 0 < f i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (f1 i)
  have hbasepos : 0 < base R i := base_pos R i
  have hpowpos : 0 < base R i ^ c := pow_pos hbasepos c
  calc
    logb 2 (f i) ≤ logb 2 (base R i ^ c) :=
        logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfpos (hc i)
    _ = c * logb 2 (base R i) := logb_pow 2 (base R i) c
    _ = (c : ℝ) * logb 2 (base R i) ^ 1 := by ring

/-- Products of a near-linear work bound with a polylogarithmic factor stay near-linear. -/
theorem NearLinearIn.mul_polylog {R : ι → ℝ} {size work : ι → ℕ} (k : ι → ℕ)
    (hw : NearLinearIn R size work) (hk : PolylogIn R (fun i => (k i : ℝ))) :
    NearLinearIn R size (fun i => work i * k i) := by
  rcases hw with ⟨Cw, cw, hw⟩
  rcases hk with ⟨Ck, ck, hk⟩
  refine ⟨Cw * Ck, cw + ck, fun i => ?_⟩
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hL0 : 0 ≤ logb 2 (base R i) := le_trans (by norm_num : (0 : ℝ) ≤ 1) hL
  have hsize : 0 ≤ ((size i : ℝ) + 1) := by positivity
  have hk0 : 0 ≤ (k i : ℝ) := Nat.cast_nonneg _
  have hw' : (work i : ℝ) ≤ (Cw : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ cw := hw i
  have hprod : (work i : ℝ) * (k i : ℝ) ≤
      ((Cw : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ cw) *
        ((Ck : ℝ) * logb 2 (base R i) ^ ck) :=
    mul_le_mul hw' (hk i) hk0
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hsize) (pow_nonneg hL0 cw))
  have hcast : ((work i * k i : ℕ) : ℝ) = (work i : ℝ) * (k i : ℝ) := by push_cast; ring
  rw [hcast]
  calc
    (work i : ℝ) * (k i : ℝ)
      ≤ ((Cw : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ cw) *
        ((Ck : ℝ) * logb 2 (base R i) ^ ck) := hprod
    _ = ((Cw * Ck : ℕ) : ℝ) * ((size i : ℝ) + 1) *
          (logb 2 (base R i) ^ (cw + ck)) := by
        push_cast; rw [pow_add]; ring

theorem NearLinearIn.add {R : ι → ℝ} {size w₁ w₂ : ι → ℕ}
    (h₁ : NearLinearIn R size w₁) (h₂ : NearLinearIn R size w₂) :
    NearLinearIn R size (fun i => w₁ i + w₂ i) := by
  rcases h₁ with ⟨C₁, c₁, h₁⟩
  rcases h₂ with ⟨C₂, c₂, h₂⟩
  refine ⟨C₁ + C₂, max c₁ c₂, fun i => ?_⟩
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hpow₁ : logb 2 (base R i) ^ c₁ ≤ logb 2 (base R i) ^ max c₁ c₂ :=
    pow_le_pow_right₀ hL (le_max_left _ _)
  have hpow₂ : logb 2 (base R i) ^ c₂ ≤ logb 2 (base R i) ^ max c₁ c₂ :=
    pow_le_pow_right₀ hL (le_max_right _ _)
  have hsize : 0 ≤ ((size i : ℝ) + 1) := by positivity
  have h₁' : (w₁ i : ℝ) ≤ (C₁ : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ max c₁ c₂ := by
    refine le_trans (h₁ i) ?_
    exact mul_le_mul_of_nonneg_left hpow₁ (mul_nonneg (Nat.cast_nonneg _) hsize)
  have h₂' : (w₂ i : ℝ) ≤ (C₂ : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ max c₁ c₂ := by
    refine le_trans (h₂ i) ?_
    exact mul_le_mul_of_nonneg_left hpow₂ (mul_nonneg (Nat.cast_nonneg _) hsize)
  have hcast : ((w₁ i + w₂ i : ℕ) : ℝ) = (w₁ i : ℝ) + (w₂ i : ℝ) := by push_cast; ring
  rw [hcast]
  calc
    (w₁ i : ℝ) + (w₂ i : ℝ)
      ≤ (C₁ : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ max c₁ c₂ +
        (C₂ : ℝ) * ((size i : ℝ) + 1) * logb 2 (base R i) ^ max c₁ c₂ :=
        add_le_add h₁' h₂'
    _ = ((C₁ + C₂ : ℕ) : ℝ) * ((size i : ℝ) + 1) *
          logb 2 (base R i) ^ max c₁ c₂ := by
        push_cast; ring

theorem NearLinearIn.mono {R : ι → ℝ} {size w₁ w₂ : ι → ℕ}
    (h : NearLinearIn R size w₂) (hle : ∀ i, w₁ i ≤ w₂ i) :
    NearLinearIn R size w₁ := by
  rcases h with ⟨C, c, h⟩
  refine ⟨C, c, fun i => ?_⟩
  calc
    (w₁ i : ℝ) ≤ (w₂ i : ℝ) := by exact_mod_cast (hle i)
    _ ≤ (C : ℝ) * (size i + 1 : ℝ) * logb 2 (base R i) ^ c := by
        simpa [Nat.cast_add, Nat.cast_mul] using h i

end BlockFlow
