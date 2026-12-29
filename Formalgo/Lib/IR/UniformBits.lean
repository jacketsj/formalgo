import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Extracting i.i.d. uniform bits from `uniformWordStream`

LLM-generated; not checked by a human.

Isolates the measure-theoretic bridge between `Formalgo.uniformWordStream` /
`Formalgo.tdWordRAM.withChannel` and finite uniform bit vectors `Fin r → Fin 2`.
-/

set_option autoImplicit false

namespace Formalgo.Lib.IR.UniformBits

open Formalgo MeasureTheory

/-- The `w`-bit word decoded from a bit sequence by `tdWordRAM.withChannel`. -/
def channelWord (w : ℕ) (bits : ℕ → Bool) : BitVec w :=
  BitVec.ofNat w (Fin.foldr w (fun i acc => 2 * acc + if bits i then 1 else 0) 0)

theorem foldr_bits_lt (w : ℕ) (bits : ℕ → Bool) :
    Fin.foldr w (fun i acc => 2 * acc + if bits i then 1 else 0) 0 < 2 ^ w := by
  induction w generalizing bits with
  | zero => simp
  | succ w ih =>
    rw [Fin.foldr_succ, Nat.pow_succ]
    have h := ih (fun i => bits (i + 1))
    change 2 * Fin.foldr w (fun (i : Fin w) acc => 2 * acc + if bits (i.val + 1) then 1 else 0) 0 +
      (if bits 0 then 1 else 0) < 2 ^ w * 2
    change Fin.foldr w (fun (i : Fin w) acc => 2 * acc + if bits (i.val + 1) then 1 else 0) 0 <
      2 ^ w at h
    split_ifs <;> omega

theorem channelWord_lsb {w : ℕ} (hw : 1 ≤ w) (bits : ℕ → Bool) :
    let x := channelWord w bits
    x - BitVec.ofNat w 2 * (x / BitVec.ofNat w 2) = BitVec.ofNat w (if bits 0 then 1 else 0) := by
  cases w with
  | zero => omega
  | succ w =>
    intro x
    have hlt : Fin.foldr (w + 1) (fun i acc => 2 * acc + if bits i then 1 else 0) 0 <
        2 ^ (w + 1) := foldr_bits_lt (w + 1) bits
    by_cases hw1 : w = 0
    · subst hw1
      apply BitVec.eq_of_toNat_eq
      cases h0 : bits 0 <;> simp [x, channelWord, Fin.foldr_succ, h0]
    · have h2lt : 2 < 2 ^ (w + 1) := by
        have h1 : 2 ≤ 2 ^ w := by
          have : 1 ≤ w := by omega
          exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
        rw [Nat.pow_succ]; omega
      have hfold : Fin.foldr (w + 1) (fun i acc => 2 * acc + if bits i then 1 else 0) 0 =
          2 * Fin.foldr w (fun i acc => 2 * acc + if bits (i + 1) then 1 else 0) 0 +
            if bits 0 then 1 else 0 := by
        rw [Fin.foldr_succ]; rfl
      set q := Fin.foldr w (fun i acc => 2 * acc + if bits (i + 1) then 1 else 0) 0
      set b := if bits 0 then 1 else 0
      have hb : b < 2 := by dsimp only [b]; split_ifs <;> omega
      have hq : q < 2 ^ w := foldr_bits_lt w (fun i => bits (i + 1))
      have hqb_lt : 2 * q + b < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
      have hxt : x.toNat = 2 * q + b := by
        simp only [x, channelWord, BitVec.toNat_ofNat, hfold, Nat.mod_eq_of_lt hqb_lt]
      have hdiv : (x / BitVec.ofNat (w + 1) 2).toNat = q := by
        rw [BitVec.toNat_udiv, hxt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt]
        omega
      have hmul : (BitVec.ofNat (w + 1) 2 * (x / BitVec.ofNat (w + 1) 2)).toNat = 2 * q := by
        rw [BitVec.toNat_mul, hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
          Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hxt, hmul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ (w + 1))]
      have hsum : 2 ^ (w + 1) - 2 * q + (2 * q + b) = 2 ^ (w + 1) + b := by
        rw [Nat.pow_succ]; omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : b < 2 ^ (w + 1))]

/-- Extract the first `r` independent fair bits (`Fin 2`) from `ω : ℕ → ℕ → Bool`. -/
def extractBits (r : ℕ) (ω : ℕ → ℕ → Bool) : Fin r → Fin 2 :=
  fun i => if ω i.val 0 then 1 else 0

private def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private def evalZero (s : ℕ → Bool) : Fin 2 := boolToFin2 (s 0)

private theorem measurable_evalZero : Measurable evalZero :=
  (measurable_of_countable boolToFin2).comp (measurable_pi_apply 0)

theorem measurable_extractBits (r : ℕ) : Measurable (extractBits r) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_evalZero.comp (measurable_pi_apply i.val)

theorem measurableSet_extractBits (r : ℕ) (P : (Fin r → Fin 2) → Prop) :
    MeasurableSet {ω : ℕ → ℕ → Bool | P (extractBits r ω)} :=
  (measurable_extractBits r) (DiscreteMeasurableSpace.forall_measurableSet _)

private theorem map_evalZero_uniformStream :
    (uniformStream Bool).map evalZero = (PMF.uniformOfFintype (Fin 2)).toMeasure := by
  have h1 : (uniformStream Bool).map (fun s : ℕ → Bool => s 0) =
      (PMF.uniformOfFintype Bool).toMeasure :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure) 0
  have heq : evalZero = boolToFin2 ∘ (fun s : ℕ → Bool => s 0) := rfl
  rw [heq, ← Measure.map_map (measurable_of_countable boolToFin2) (measurable_pi_apply 0), h1]
  ext s _
  rw [Measure.map_apply (measurable_of_countable boolToFin2)
    (DiscreteMeasurableSpace.forall_measurableSet _)]
  simp only [PMF.toMeasure_apply_fintype, Fintype.sum_bool, Fin.sum_univ_two,
    Set.indicator, PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_ofNat]
  rw [add_comm]
  rfl

theorem map_extractBits_uniformWordStream (r : ℕ) :
    uniformWordStream.map (extractBits r) =
      Measure.pi (fun _ : Fin r => (PMF.uniformOfFintype (Fin 2)).toMeasure) := by
  let proj : (ℕ → ℕ → Bool) → (Fin r → ℕ → Bool) := fun ω i => ω i.val
  let toFin : (Fin r → ℕ → Bool) → (Fin r → Fin 2) := fun f i => evalZero (f i)
  have hproj_meas : Measurable proj := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have htoFin_meas : Measurable toFin :=
    measurable_pi_lambda _ fun i => measurable_evalZero.comp (measurable_pi_apply i)
  have hcomp : extractBits r = toFin ∘ proj := rfl
  rw [hcomp, ← Measure.map_map htoFin_meas hproj_meas]
  have hproj_map : uniformWordStream.map proj =
      Measure.pi (fun _ : Fin r => uniformStream Bool) := by
    let S := Finset.range r
    have hres : uniformWordStream.map (Finset.restrict S) =
        Measure.pi (fun _ : S => uniformStream Bool) :=
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ => uniformStream Bool)
    let e : Fin r ≃ S :=
      { toFun := fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩
        invFun := fun j => ⟨j.1, Finset.mem_range.mp j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hpe : proj = (fun g (i : Fin r) => g (e i)) ∘ Finset.restrict S := rfl
    have hmeas_re : Measurable (fun g : S → ℕ → Bool => fun i : Fin r => g (e i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
    have hmeas_res : Measurable (Finset.restrict (π := fun _ : ℕ => ℕ → Bool) S) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.1
    rw [hpe, ← Measure.map_map hmeas_re hmeas_res, hres]
    have hmp := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin r =>
      uniformStream Bool) e.symm).map_eq
    have hfun : (fun (g : S → ℕ → Bool) (i : Fin r) => g (e i)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℕ → Bool) e.symm) := by
      funext g i
      have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin r => ℕ → Bool) e.symm g (e i)
      simpa [MeasurableEquiv.piCongrLeft] using h1.symm
    rw [hfun]
    exact hmp
  rw [hproj_map]
  have hmap_pi := Measure.pi_map_pi (μ := fun _ : Fin r => uniformStream Bool)
    (f := fun _ : Fin r => evalZero) (fun _ => measurable_evalZero.aemeasurable)
  change Measure.map (fun x i => evalZero (x i)) (Measure.pi fun _ => uniformStream Bool) = _
  rw [hmap_pi]
  congr 1
  funext _
  exact map_evalZero_uniformStream

theorem uniformWordStream_extractBits_measure (r : ℕ) (P : (Fin r → Fin 2) → Prop)
    [DecidablePred P] :
    uniformWordStream {ω : ℕ → ℕ → Bool | P (extractBits r ω)} =
      ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ r) := by
  have hmeas : MeasurableSet {b : Fin r → Fin 2 | P b} :=
    DiscreteMeasurableSpace.forall_measurableSet _
  have hmap := congrArg (fun m => m {b : Fin r → Fin 2 | P b})
    (map_extractBits_uniformWordStream r)
  rw [Measure.map_apply (measurable_extractBits r) hmeas] at hmap
  change uniformWordStream {ω : ℕ → ℕ → Bool | P (extractBits r ω)} = _ at hmap
  rw [hmap]
  have hset : {b : Fin r → Fin 2 | P b} =
      ⋃ b ∈ (Finset.univ.filter P : Finset (Fin r → Fin 2)), ({b} : Set (Fin r → Fin 2)) := by
    ext b; simp
  rw [hset, measure_biUnion_finset (fun a _ b _ h => Set.disjoint_singleton.mpr h)
    (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _)]
  have hpt : ∀ b : Fin r → Fin 2,
      Measure.pi (fun _ : Fin r => (PMF.uniformOfFintype (Fin 2)).toMeasure) {b} =
        ((2 : ENNReal) ^ r)⁻¹ := by
    intro b
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]
  simp_rw [hpt, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, div_eq_mul_inv]

/-- Lower bound form directly matching `ExecutionTrace.SolvesMonteCarlo` / `SolvesZeroError`. -/
theorem uniformWordStream_good_ge {r : ℕ} {bad : (Fin r → Fin 2) → Prop} [DecidablePred bad]
    {p : ℚ}
    (hfail : ((Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card : ℚ) / 2 ^ r ≤ p) :
    ENNReal.ofReal (1 - (p : ℝ)) ≤
      uniformWordStream {ω : ℕ → ℕ → Bool | ¬ bad (extractBits r ω)} := by
  rw [uniformWordStream_extractBits_measure r (fun b => ¬ bad b)]
  apply ENNReal.ofReal_le_ofReal
  have hcompl : (Finset.univ.filter (fun b : Fin r → Fin 2 => ¬ bad b)).card +
      (Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card = 2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → Fin 2)))
      (p := bad)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    rw [add_comm]
    exact h
  have hfailR : ((Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card : ℝ) / (2 : ℝ) ^ r ≤
      (p : ℝ) := by
    have hq : (((Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card : ℚ) / 2 ^ r : ℝ) ≤
        (p : ℝ) := by exact_mod_cast hfail
    push_cast at hq
    exact hq
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hsum : ((Finset.univ.filter (fun b : Fin r → Fin 2 => ¬ bad b)).card : ℝ) / (2 : ℝ) ^ r +
      ((Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card : ℝ) / (2 : ℝ) ^ r = 1 := by
    rw [← add_div]
    have hcast : ((Finset.univ.filter (fun b : Fin r → Fin 2 => ¬ bad b)).card : ℝ) +
        ((Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast hcompl
    rw [hcast, div_self (ne_of_gt hpow)]
  linarith

/-- Extract `r` independent fair bits starting at stream position `pos`. -/
def extractBitsAt (pos r : ℕ) (ω : ℕ → ℕ → Bool) : Fin r → Fin 2 :=
  fun i => if ω (pos + i.val) 0 then 1 else 0

theorem extractBitsAt_eq_shift (pos r : ℕ) (ω : ℕ → ℕ → Bool) :
    extractBitsAt pos r ω = extractBits r (fun k => ω (pos + k)) := rfl

/-- Any event depending only on the first `k` words (each truncated to `w` bits) is measurable. -/
theorem measurableSet_of_dependsOn_prefix (k w : ℕ) (P : (ℕ → ℕ → Bool) → Prop)
    (hdep : ∀ ω₁ ω₂ : ℕ → ℕ → Bool,
      (∀ i < k, ∀ j < w, ω₁ i j = ω₂ i j) → (P ω₁ ↔ P ω₂)) :
    MeasurableSet {ω : ℕ → ℕ → Bool | P ω} := by
  let proj : (ℕ → ℕ → Bool) → (Fin k → Fin w → Bool) := fun ω i j => ω i.val j.val
  have hproj : Measurable proj :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (measurable_pi_apply j.val).comp (measurable_pi_apply i.val)
  let ext : (Fin k → Fin w → Bool) → (ℕ → ℕ → Bool) := fun f i j =>
    if hi : i < k then if hj : j < w then f ⟨i, hi⟩ ⟨j, hj⟩ else false else false
  have hEq : {ω : ℕ → ℕ → Bool | P ω} = proj ⁻¹' {f | P (ext f)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    exact hdep ω (ext (proj ω)) fun i hi j hj => by simp [ext, proj, hi, hj]
  rw [hEq]
  exact hproj (DiscreteMeasurableSpace.forall_measurableSet _)

/-- Probability that `n` disjoint blocks of `r` bits are all bad is at most `p ^ n`. -/
theorem uniformWordStream_allBad_le {n r : ℕ} {bad : (Fin r → Fin 2) → Prop} [DecidablePred bad]
    {p : ℚ} (_hp0 : 0 ≤ p)
    (hfail : ((Finset.univ.filter (fun b : Fin r → Fin 2 => bad b)).card : ℚ) / 2 ^ r ≤ p) :
    uniformWordStream {ω : ℕ → ℕ → Bool | ∀ j : Fin n, bad (extractBitsAt (j.val * r) r ω)} ≤
      ENNReal.ofReal ((p : ℝ) ^ n) := by
  let slice : (Fin (n * r) → Fin 2) → Fin n → (Fin r → Fin 2) :=
    fun B j i => B (finProdFinEquiv (j, i))
  let P : (Fin (n * r) → Fin 2) → Prop := fun B => ∀ j : Fin n, bad (slice B j)
  haveI : DecidablePred P := inferInstance
  have hEq : {ω : ℕ → ℕ → Bool | ∀ j : Fin n, bad (extractBitsAt (j.val * r) r ω)} =
      {ω : ℕ → ℕ → Bool | P (extractBits (n * r) ω)} := by
    ext ω
    have hval : ∀ (j : Fin n) (i : Fin r), (finProdFinEquiv (j, i)).val = j.val * r + i.val := by
      intro j i; simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    simp only [Set.mem_setOf_eq, P, slice, extractBits, hval]
    rfl
  rw [hEq, uniformWordStream_extractBits_measure (n * r) P]
  apply ENNReal.ofReal_le_ofReal
  -- Bijection between `Finset.univ.filter P` and `Fin n → {b // bad b}`
  let e : (Fin (n * r) → Fin 2) ≃ (Fin n → (Fin r → Fin 2)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.curry (Fin n) (Fin r) (Fin 2))
  have he_apply : ∀ B j i, e B j i = slice B j i := fun _ _ _ => rfl
  let eSub : {B : Fin (n * r) → Fin 2 // P B} ≃ (Fin n → {b : Fin r → Fin 2 // bad b}) :=
    { toFun := fun ⟨B, hB⟩ j => ⟨slice B j, hB j⟩
      invFun := fun f => ⟨e.symm (fun j => (f j).1), fun j => by
        have h1 : slice (e.symm (fun j => (f j).1)) j = (f j).1 := by
          funext i; rw [← he_apply, Equiv.apply_symm_apply]
        rw [h1]; exact (f j).2⟩
      left_inv := fun ⟨B, _⟩ => Subtype.ext (e.symm_apply_apply B)
      right_inv := fun f => funext fun j => Subtype.ext (by
        change slice (e.symm (fun j => (f j).1)) j = (f j).1
        funext i; rw [← he_apply, Equiv.apply_symm_apply]) }
  have hcard : (Finset.univ.filter P).card = (Finset.univ.filter bad).card ^ n := by
    rw [← Fintype.card_subtype, Fintype.card_congr eSub, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype]
  rw [hcard, Nat.cast_pow, Nat.mul_comm n r, pow_mul, ← div_pow]
  have hfailR : ((Finset.univ.filter bad).card : ℝ) / (2 : ℝ) ^ r ≤ (p : ℝ) := by
    have hq : (((Finset.univ.filter bad).card : ℚ) / 2 ^ r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hfail
    simpa using hq
  exact pow_le_pow_left₀ (by positivity) hfailR n

end Formalgo.Lib.IR.UniformBits
