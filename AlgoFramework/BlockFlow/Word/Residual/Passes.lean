import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.Exit.Passes
import Engine.RationalArithmeticWord
import Engine.FlagRetryAdapter.Wire
import MachineKit.KernelRegion
import MachineKit.VerifiedCountdown

/-! # Store-free passes and exact ratio arithmetic for the compiled residual estimator (WP4c)

Every rational formula (`factor`, `floatQ`, `memberF`, margin and value tests) is
computed on unreduced `SignedRatio.Ratio` pairs without `ℚ` or `gcd`, except for
the evaluator request vector which reduces each coordinate via the precompiled
`Engine.RationalWords.reduceCode`. A single clipped power-of-two table of length
`log2 (max M T) + 2` turns every float exponent check and scaling into `O(1)` work. -/

namespace BlockFlow.Word.Residual.Passes

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.Coordinates
open Engine.SignedRatio Engine.RationalWords
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.BlockStep

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Exact unreduced `Ratio` arithmetic -/

/-- Branch-free guard: ensures positive denominator without changing rational value. -/
def safeRatio (a : Ratio) : Ratio :=
  let k := 1 - (1 - a.2)
  ((k * a.1.1, k * a.1.2), a.2 + (1 - a.2))

theorem safeRatio_valid (a : Ratio) : SignedRatio.valid (safeRatio a) := by
  unfold safeRatio SignedRatio.valid
  dsimp only
  omega

theorem decode_safeRatio (a : Ratio) : decode (safeRatio a) = decode a := by
  unfold safeRatio
  dsimp only
  by_cases h : a.2 = 0
  · simp [h, decode_eq, MachineKit.Signed.domain_decode]
  · have h1 : 1 - a.2 = 0 := by omega
    simp [h1]

theorem model_safeRatio (a : Ratio) : SignedRatio.model (safeRatio a) = (decode a : ℝ) := by
  rw [← model_decode, decode_safeRatio]

theorem safeRatio_fits {a : Ratio} {w : ℕ} (ha : SignedRatio.Fits a w) :
    SignedRatio.Fits (safeRatio a) w := by
  unfold safeRatio
  dsimp only
  by_cases h : a.2 = 0
  · refine ⟨?_, ?_⟩
    · simp [h, magnitude]
    · simp [h, Nat.one_le_two_pow]
  · have h1 : 1 - a.2 = 0 := by omega
    simpa [h1] using ha

/-- Branch-free raw arithmetic on already-valid ratios. -/
def aAdd (a b : Ratio) : Ratio := addRaw (a, b)
def aSub (a b : Ratio) : Ratio := subRaw (a, b)
def aMul (a b : Ratio) : Ratio := mulRaw (a, b)
def aDiv (a b : Ratio) : Ratio :=
  let bn := FixedGrid.normalize b.1
  let p := FixedGrid.scale b.2 a.1
  let pos := 1 - (1 - bn.1)
  let neg := 1 - (1 - bn.2)
  let num : Parts := (pos * p.1 + neg * p.2, pos * p.2 + neg * p.1)
  let den := a.2 * (bn.1 + bn.2)
  safeRatio (num, den)

theorem aAdd_valid {a b : Ratio} (ha : SignedRatio.valid a) (hb : SignedRatio.valid b) :
    SignedRatio.valid (aAdd a b) := Nat.mul_pos ha hb

theorem aSub_valid {a b : Ratio} (ha : SignedRatio.valid a) (hb : SignedRatio.valid b) :
    SignedRatio.valid (aSub a b) := Nat.mul_pos ha hb

theorem aMul_valid {a b : Ratio} (ha : SignedRatio.valid a) (hb : SignedRatio.valid b) :
    SignedRatio.valid (aMul a b) := Nat.mul_pos ha hb

theorem aDiv_valid (a b : Ratio) : SignedRatio.valid (aDiv a b) := safeRatio_valid _

theorem decode_aAdd {a b : Ratio} (ha : SignedRatio.valid a) (hb : SignedRatio.valid b) :
    decode (aAdd a b) = decode a + decode b := by
  apply Rat.cast_injective (α := ℝ)
  rw [model_decode, aAdd, model_addRaw _ ha hb, ← model_decode, ← model_decode, Rat.cast_add]

theorem decode_aSub {a b : Ratio} (ha : SignedRatio.valid a) (hb : SignedRatio.valid b) :
    decode (aSub a b) = decode a - decode b := by
  apply Rat.cast_injective (α := ℝ)
  rw [model_decode, aSub, subRaw, SignedRatio.model_sub ha hb,
    ← model_decode, ← model_decode, Rat.cast_sub]

theorem decode_aMul (a b : Ratio) : decode (aMul a b) = decode a * decode b := by
  apply Rat.cast_injective (α := ℝ)
  rw [model_decode, aMul, mulRaw, SignedRatio.model_mul,
    ← model_decode, ← model_decode, Rat.cast_mul]

theorem decode_aDiv {a b : Ratio} (ha : SignedRatio.valid a) (hb : SignedRatio.valid b) :
    decode (aDiv a b) = decode a / decode b := by
  have heq : decode (aDiv a b) = decode (divRaw (a, b)) := by
    unfold aDiv divRaw
    rw [decode_safeRatio]
    set bn := FixedGrid.normalize b.1
    have hcan : FixedGrid.canonical bn := FixedGrid.normalize_canonical b.1
    change decode (((1 - (1 - bn.1)) * (FixedGrid.scale b.2 a.1).1 +
        (1 - (1 - bn.2)) * (FixedGrid.scale b.2 a.1).2,
      (1 - (1 - bn.1)) * (FixedGrid.scale b.2 a.1).2 +
        (1 - (1 - bn.2)) * (FixedGrid.scale b.2 a.1).1), a.2 * (bn.1 + bn.2)) =
      decode (if bn.2 = 0 then FixedGrid.scale b.2 a.1 else negate (FixedGrid.scale b.2 a.1),
        a.2 * magnitude bn)
    rcases hcan with h1 | h2
    · change bn.1 = 0 at h1
      by_cases hb2 : bn.2 = 0
      · simp [h1, hb2, magnitude, decode_eq]
      · have h2' : 1 - bn.2 = 0 := by omega
        simp [h1, hb2, h2', magnitude, negate]
    · change bn.2 = 0 at h2
      by_cases hb1 : bn.1 = 0
      · simp [hb1, h2, magnitude, decode_eq]
      · have h1' : 1 - bn.1 = 0 := by omega
        simp [h2, h1', magnitude]
  rw [heq]
  apply Rat.cast_injective (α := ℝ)
  rw [model_decode, model_divRaw _ ha hb, ← model_decode, ← model_decode, Rat.cast_div]

theorem convert_eq_encode (n : ℕ) (a : Ratio) :
    SignedRatio.convert n a = SignedRatio.convert n (encode (decode a)) := by
  rw [SignedRatio.convert_eq, SignedRatio.convert_eq, model_encode, model_decode]

/-! ## Scalar factor and member `F` on words -/

/-- Unreduced ratio for `1 + decode hR * gridVal n p`. Takes scalar `p : Parts`. -/
def factorR (n : ℕ) (hR : Ratio) (p : Parts) : Ratio :=
  aAdd ((1, 0), 1) (aMul (safeRatio hR) (safeRatio (p, n)))

theorem factorR_valid (n : ℕ) (hR : Ratio) (p : Parts) :
    SignedRatio.valid (factorR n hR p) :=
  aAdd_valid Nat.zero_lt_one (aMul_valid (safeRatio_valid hR) (safeRatio_valid _))

theorem decode_grid (n : ℕ) (p : Parts) :
    decode (safeRatio (p, n)) = gridVal n p := by
  rw [decode_safeRatio, decode_eq]
  unfold gridVal
  simp [MachineKit.Signed.domain_decode]

theorem decode_factorR (n : ℕ) (hR : Ratio) (p : Parts) :
    decode (factorR n hR p) = 1 + decode hR * gridVal n p := by
  unfold factorR
  have h1 : SignedRatio.valid ((1, 0), 1) := Nat.zero_lt_one
  rw [decode_aAdd h1 (aMul_valid (safeRatio_valid hR) (safeRatio_valid _)),
    decode_aMul, decode_safeRatio, decode_grid, decode_eq]
  simp [MachineKit.Signed.domain_decode]

/-- Exact margin test `1 ≤ (D : ℚ) * decode f` for a valid ratio `f`. -/
abbrev marginOk (D : ℕ) (f : Ratio) : Prop :=
  f.2 + D * f.1.2 ≤ D * f.1.1

theorem marginOk_iff (D : ℕ) {f : Ratio} (hf : SignedRatio.valid f) :
    marginOk D f ↔ (1 : ℚ) ≤ (D : ℚ) * decode f := by
  unfold marginOk
  rw [decode_eq]
  have hf0 : (0 : ℚ) < f.2 := by exact_mod_cast hf
  change f.2 + D * f.1.2 ≤ D * f.1.1 ↔
    (1 : ℚ) ≤ (D : ℚ) * ((((f.1.1 : ℤ) - (f.1.2 : ℤ) : ℤ) : ℚ) / (f.2 : ℚ))
  rw [mul_div_assoc', one_le_div hf0]
  push_cast
  constructor <;> intro h
  · have hq : (f.2 : ℚ) + (D : ℚ) * (f.1.2 : ℚ) ≤ (D : ℚ) * (f.1.1 : ℚ) := by exact_mod_cast h
    linarith
  · have hq : ((f.2 + D * f.1.2 : ℕ) : ℚ) ≤ ((D * f.1.1 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq

/-- Unreduced ratio for `memberF` at a valid gradient ratio `gR`, computed in 3 small stages. -/
def memberFStage1 (n : ℕ) (hR αR τR : Ratio) (p : Parts) (m : CtxMember) (gR : Ratio) :
    Ratio × Ratio × Ratio × Ratio × Ratio × Ratio :=
  let hs := safeRatio hR
  let bs := safeRatio m.2.1
  let f := aAdd ((1, 0), 1) (aMul hs (safeRatio (p, n)))
  let z := aMul bs f
  let t1 := aAdd (aMul (safeRatio τR) (safeRatio gR)) (safeRatio m.2.2.1)
  (bs, aMul (safeRatio αR) hs, t1, safeRatio m.2.2.2.2, z, safeRatio m.2.2.2.1)

def memberFStage2 (s : Ratio × Ratio × Ratio × Ratio × Ratio × Ratio) :
    Ratio × Ratio × Ratio × Ratio :=
  (aDiv s.1 s.2.1, s.2.2.1, aDiv s.2.2.2.1 s.2.2.2.2.1, s.2.2.2.2.2)

def memberFStage3 (s : Ratio × Ratio × Ratio × Ratio) : Ratio :=
  aMul s.1 (aSub (aSub s.2.1 s.2.2.1) s.2.2.2)

def memberFRaw (n : ℕ) (hR αR τR : Ratio) (p : Parts) (m : CtxMember) (gR : Ratio) : Ratio :=
  memberFStage3 (memberFStage2 (memberFStage1 n hR αR τR p m gR))

theorem decode_memberFRaw (n : ℕ) (hR αR τR : Ratio) (p : Parts) (m : CtxMember) (gR : Ratio) :
    decode (memberFRaw n hR αR τR p m gR) =
      decode m.2.1 / (decode αR * decode hR) *
        (decode τR * decode gR + decode m.2.2.1 -
          decode m.2.2.2.2 / (decode m.2.1 * (1 + decode hR * gridVal n p)) -
          decode m.2.2.2.1) := by
  unfold memberFRaw memberFStage3 memberFStage2 memberFStage1
  have h1 := safeRatio_valid hR
  have h2 := safeRatio_valid αR
  have h3 := safeRatio_valid τR
  have h4 := safeRatio_valid m.2.1
  have h5 := safeRatio_valid m.2.2.1
  have h6 := safeRatio_valid m.2.2.2.1
  have h7 := safeRatio_valid m.2.2.2.2
  have h8 := safeRatio_valid gR
  have h9 := safeRatio_valid (p, n)
  have hf : SignedRatio.valid (aAdd ((1, 0), 1) (aMul (safeRatio hR) (safeRatio (p, n)))) :=
    aAdd_valid Nat.zero_lt_one (aMul_valid h1 h9)
  have hz : SignedRatio.valid (aMul (safeRatio m.2.1)
      (aAdd ((1, 0), 1) (aMul (safeRatio hR) (safeRatio (p, n))))) := aMul_valid h4 hf
  have ht1 : SignedRatio.valid (aAdd (aMul (safeRatio τR) (safeRatio gR)) (safeRatio m.2.2.1)) :=
    aAdd_valid (aMul_valid h3 h8) h5
  have hah : SignedRatio.valid (aMul (safeRatio αR) (safeRatio hR)) := aMul_valid h2 h1
  have hd1 := aDiv_valid (safeRatio m.2.2.2.2) (aMul (safeRatio m.2.1)
      (aAdd ((1, 0), 1) (aMul (safeRatio hR) (safeRatio (p, n)))))
  have hone : SignedRatio.valid ((1, 0), 1) := Nat.zero_lt_one
  rw [decode_aMul, decode_aDiv h4 hah, decode_aSub (aSub_valid ht1 hd1) h6,
    decode_aSub ht1 hd1, decode_aAdd (aMul_valid h3 h8) h5, decode_aMul, decode_aMul,
    decode_aDiv h7 hz, decode_aMul, decode_aAdd hone (aMul_valid h1 h9),
    decode_aMul, decode_grid n p, decode_safeRatio, decode_safeRatio, decode_safeRatio,
    decode_safeRatio, decode_safeRatio, decode_safeRatio, decode_safeRatio, decode_safeRatio,
    decode_eq (x := ((1, 0), 1))]
  simp [MachineKit.Signed.domain_decode]

/-! ## Clipped power table and float decoding -/

/-- The clipped power table `table[k] = min (2^k) (max M T + 1)` of length `log2 (max M T) + 2`. -/
def powTable (M T : ℕ) : List ℕ :=
  let cap := max M T + 1
  let sz := Nat.log2 (max M T) + 2
  (List.range sz).foldl (Exit.Pass.tableStep (sz, cap))
    ((List.range sz).map (Exit.Pass.tableEntry (sz, cap)))

private theorem foldl_tableStep_length (sz cap k : ℕ) (t : List ℕ) :
    ((List.range k).foldl (Exit.Pass.tableStep (sz, cap)) t).length = t.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (((List.range k).foldl (Exit.Pass.tableStep (sz, cap)) t).set _ _).length = t.length
    rw [List.length_set, ih]

theorem powTable_length (M T : ℕ) : (powTable M T).length = Nat.log2 (max M T) + 2 := by
  unfold powTable
  rw [foldl_tableStep_length, List.length_map, List.length_range]

theorem powTable_get (M T : ℕ) {k : ℕ} (hk : k < Nat.log2 (max M T) + 2) :
    Coordinates.read (powTable M T) k = min (2 ^ k) (max M T + 1) := by
  set cap := max M T + 1
  set sz := Nat.log2 (max M T) + 2
  have hstep : ∀ m ≤ sz, ∀ j ≤ m, j < sz →
      Coordinates.read ((List.range m).foldl (Exit.Pass.tableStep (sz, cap))
        ((List.range sz).map (Exit.Pass.tableEntry (sz, cap)))) j = min (2 ^ j) cap := by
    intro m
    induction m with
    | zero =>
      intro _ j hj hjsz
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simp [Coordinates.read, Exit.Pass.tableEntry, hjsz]
    | succ m ih =>
      intro hm j hj hjsz
      rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil]
      set t := (List.range m).foldl (Exit.Pass.tableStep (sz, cap))
        ((List.range sz).map (Exit.Pass.tableEntry (sz, cap)))
      have htlen : t.length = sz := by
        rw [foldl_tableStep_length, List.length_map, List.length_range]
      change Coordinates.read (t.set (m + 1) (min (2 * Coordinates.read t m) cap)) j = _
      by_cases hjeq : j = m + 1
      · subst hjeq
        have hlt : m + 1 < t.length := htlen.symm ▸ hjsz
        have hread : Coordinates.read (t.set (m + 1) (min (2 * Coordinates.read t m) cap)) (m + 1) =
            min (2 * Coordinates.read t m) cap := by
          simp [Coordinates.read, List.getElem?_set_self hlt]
        rw [hread, ih (by omega) m le_rfl (by omega), pow_succ']
        by_cases h1 : 2 ^ m ≤ cap
        · rw [min_eq_left h1]
        · rw [min_eq_right (le_of_not_ge h1), min_eq_right (by omega), min_eq_right (by omega)]
      · have hjle : j ≤ m := by omega
        have hread : Coordinates.read (t.set (m + 1) (min (2 * Coordinates.read t m) cap)) j =
            Coordinates.read t j := by
          simp [Coordinates.read, List.getElem?_set_ne (Ne.symm hjeq)]
        rw [hread]
        exact ih (by omega) j hjle hjsz
  exact hstep sz le_rfl k (by omega) hk

theorem powTable_lookup (M T e : ℕ) :
    let p := Coordinates.read (powTable M T) (min e ((powTable M T).length - 1))
    (p ≤ M ↔ 2 ^ e ≤ M) ∧ (p ≤ T ↔ 2 ^ e ≤ T) ∧
      (p ≤ M → p = 2 ^ e) ∧ (p ≤ T → p = 2 ^ e) ∧ p ≤ max M T + 1 := by
  intro p
  have hlen : (powTable M T).length = Nat.log2 (max M T) + 2 := powTable_length M T
  have hidx : min e ((powTable M T).length - 1) < Nat.log2 (max M T) + 2 := by omega
  have hp : p = min (2 ^ min e (Nat.log2 (max M T) + 1)) (max M T + 1) := by
    have h1 := powTable_get M T hidx
    have h2 : min e ((powTable M T).length - 1) = min e (Nat.log2 (max M T) + 1) := by omega
    rw [← h2]
    exact h1
  have hbig : max M T < 2 ^ (Nat.log2 (max M T) + 1) := Nat.lt_log2_self
  by_cases he : e ≤ Nat.log2 (max M T) + 1
  · rw [min_eq_left he] at hp
    rw [hp]
    refine ⟨?_, ?_, ?_, ?_, min_le_right _ _⟩ <;> omega
  · rw [min_eq_right (le_of_not_ge he)] at hp
    have hpow : max M T + 1 ≤ 2 ^ e :=
      hbig.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hp' : p = max M T + 1 := hp.trans (min_eq_right (by omega))
    rw [hp']
    refine ⟨?_, ?_, ?_, ?_, le_rfl⟩ <;> omega

/-- Check whether `floatQ M T scaleWord w` is `some`. -/
abbrev floatOk (M : ℕ) (table : List ℕ) (w : SignedWords) : Prop :=
  w.2.2 = 0 ∨ w.2.1.1 < w.2.1.2 ∨
    Coordinates.read table (min (w.2.1.1 - w.2.1.2) (table.length - 1)) ≤ M

/-- Decode `floatQ M T scaleWord w` as a valid `Ratio` (value `0` if flagged or floored). -/
def floatRatio (M T S : ℕ) (table : List ℕ) (w : SignedWords) : Ratio :=
  if w.2.2 = 0 then ((0, 0), 1)
  else if w.2.1.2 ≤ w.2.1.1 then
    let e := w.2.1.1 - w.2.1.2
    let p := Coordinates.read table (min e (table.length - 1))
    if p ≤ M then
      if S = 0 then ((0, 0), 1)
      else (if w.1 = 0 then (w.2.2 * p, 0) else (0, w.2.2 * p), S)
    else ((0, 0), 1)
  else
    let e := w.2.1.2 - w.2.1.1
    let p := Coordinates.read table (min e (table.length - 1))
    if p ≤ T then
      if S = 0 ∨ p = 0 then ((0, 0), 1)
      else (if w.1 = 0 then (w.2.2, 0) else (0, w.2.2), S * p)
    else ((0, 0), 1)

theorem floatRatio_valid (M T S : ℕ) (table : List ℕ) (w : SignedWords) :
    SignedRatio.valid (floatRatio M T S table w) := by
  unfold floatRatio SignedRatio.valid
  by_cases h1 : w.2.2 = 0
  · simp [h1]
  · rw [if_neg h1]
    by_cases h2 : w.2.1.2 ≤ w.2.1.1
    · rw [if_pos h2]
      dsimp only
      by_cases h3 : Coordinates.read table (min (w.2.1.1 - w.2.1.2) (table.length - 1)) ≤ M
      · rw [if_pos h3]
        by_cases h4 : S = 0
        · simp [h4]
        · rw [if_neg h4]; exact Nat.pos_of_ne_zero h4
      · simp [h3]
    · rw [if_neg h2]
      dsimp only
      by_cases h5 : Coordinates.read table (min (w.2.1.2 - w.2.1.1) (table.length - 1)) ≤ T
      · rw [if_pos h5]
        by_cases h6 : S = 0 ∨
            Coordinates.read table (min (w.2.1.2 - w.2.1.1) (table.length - 1)) = 0
        · simp [h6]
        · rw [if_neg h6]
          exact Nat.mul_pos (Nat.pos_of_ne_zero (fun h => h6 (Or.inl h)))
            (Nat.pos_of_ne_zero (fun h => h6 (Or.inr h)))
      · simp [h5]

/-- Exact comparison `decode r ≤ (C : ℚ)` for a valid ratio `r`. -/
abbrev ratioLeNat (r : Ratio) (C : ℕ) : Prop :=
  r.1.1 ≤ C * r.2 + r.1.2

theorem ratioLeNat_iff {r : Ratio} (hr : SignedRatio.valid r) (C : ℕ) :
    ratioLeNat r C ↔ decode r ≤ (C : ℚ) := by
  unfold ratioLeNat
  rw [decode_eq]
  have hr0 : (0 : ℚ) < r.2 := by exact_mod_cast hr
  change r.1.1 ≤ C * r.2 + r.1.2 ↔
    (((r.1.1 : ℤ) - (r.1.2 : ℤ) : ℤ) : ℚ) / (r.2 : ℚ) ≤ (C : ℚ)
  rw [div_le_iff₀ hr0]
  push_cast
  constructor <;> intro h
  · have hq : (r.1.1 : ℚ) ≤ (C : ℚ) * (r.2 : ℚ) + (r.1.2 : ℚ) := by exact_mod_cast h
    linarith
  · have hq : ((r.1.1 : ℕ) : ℚ) ≤ ((C * r.2 + r.1.2 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq

theorem floatOk_iff (M T S : ℕ) (w : SignedWords) :
    floatOk M (powTable M T) w ↔
      (if w.2.2 = 0 then (some (0 : ℚ))
       else if 0 ≤ integer w.2.1 then
         if 2 ^ (integer w.2.1).toNat ≤ M then some (replyValue S w) else none
       else if 2 ^ (-integer w.2.1).toNat ≤ T then some (replyValue S w) else some 0).isSome := by
  unfold floatOk
  by_cases h0 : w.2.2 = 0
  · simp [h0]
  · rw [if_neg h0]
    have hge : (0 ≤ integer w.2.1) ↔ (w.2.1.2 ≤ w.2.1.1) := by
      unfold integer; omega
    by_cases hpos : w.2.1.2 ≤ w.2.1.1
    · rw [if_pos (hge.mpr hpos)]
      have he : (integer w.2.1).toNat = w.2.1.1 - w.2.1.2 := by unfold integer; omega
      rw [he]
      have hlu := (powTable_lookup M T (w.2.1.1 - w.2.1.2)).1
      have hnotlt : ¬ w.2.1.1 < w.2.1.2 := not_lt.mpr hpos
      by_cases hM : 2 ^ (w.2.1.1 - w.2.1.2) ≤ M
      · simp [h0, hnotlt, hM, hlu.mpr hM]
      · simp [h0, hnotlt, hM, mt hlu.mp hM]
    · rw [if_neg (mt hge.mp hpos)]
      have hlt : w.2.1.1 < w.2.1.2 := not_le.mp hpos
      split_ifs <;> simp [hlt]

theorem decode_floatRatio (M T S : ℕ) (w : SignedWords) :
    decode (floatRatio M T S (powTable M T) w) =
      (if w.2.2 = 0 then (some (0 : ℚ))
       else if 0 ≤ integer w.2.1 then
         if 2 ^ (integer w.2.1).toNat ≤ M then some (replyValue S w) else none
       else if 2 ^ (-integer w.2.1).toNat ≤ T then some (replyValue S w) else some 0).getD 0 := by
  unfold floatRatio
  by_cases h0 : w.2.2 = 0
  · rw [if_pos h0, if_pos h0, Option.getD_some, decode_eq]
    simp [MachineKit.Signed.domain_decode]
  · rw [if_neg h0, if_neg h0]
    have hge : (0 ≤ integer w.2.1) ↔ (w.2.1.2 ≤ w.2.1.1) := by
      unfold integer; omega
    by_cases hpos : w.2.1.2 ≤ w.2.1.1
    · rw [if_pos hpos, if_pos (hge.mpr hpos)]
      have he : (integer w.2.1).toNat = w.2.1.1 - w.2.1.2 := by unfold integer; omega
      have hlu := powTable_lookup M T (w.2.1.1 - w.2.1.2)
      rw [he]
      by_cases hM : 2 ^ (w.2.1.1 - w.2.1.2) ≤ M
      · have hpM : Coordinates.read (powTable M T)
            (min (w.2.1.1 - w.2.1.2) ((powTable M T).length - 1)) ≤ M := hlu.1.mpr hM
        have hpeq : Coordinates.read (powTable M T)
            (min (w.2.1.1 - w.2.1.2) ((powTable M T).length - 1)) = 2 ^ (w.2.1.1 - w.2.1.2) :=
          hlu.2.2.1 hpM
        rw [if_pos hpM, if_pos hM, Option.getD_some, hpeq]
        by_cases hS : S = 0
        · rw [if_pos hS, decode_eq]
          simp [hS, replyValue, MachineKit.Signed.domain_decode]
        · rw [if_neg hS]
          unfold replyValue
          have hint : (2 : ℚ) ^ integer w.2.1 = ((2 ^ (w.2.1.1 - w.2.1.2) : ℕ) : ℚ) := by
            have h1 : integer w.2.1 = ((w.2.1.1 - w.2.1.2 : ℕ) : ℤ) := by unfold integer; omega
            rw [h1, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          rw [hint, decode_eq]
          split_ifs with hsign <;>
            simp [MachineKit.Signed.domain_decode] <;> ring
      · rw [if_neg (mt hlu.1.mp hM), if_neg hM, Option.getD_none, decode_eq]
        simp [MachineKit.Signed.domain_decode]
    · rw [if_neg hpos, if_neg (mt hge.mp hpos)]
      have he : (-integer w.2.1).toNat = w.2.1.2 - w.2.1.1 := by unfold integer; omega
      have hlu := powTable_lookup M T (w.2.1.2 - w.2.1.1)
      rw [he]
      by_cases hT : 2 ^ (w.2.1.2 - w.2.1.1) ≤ T
      · have hpT : Coordinates.read (powTable M T)
            (min (w.2.1.2 - w.2.1.1) ((powTable M T).length - 1)) ≤ T := hlu.2.1.mpr hT
        have hpeq : Coordinates.read (powTable M T)
            (min (w.2.1.2 - w.2.1.1) ((powTable M T).length - 1)) = 2 ^ (w.2.1.2 - w.2.1.1) :=
          hlu.2.2.2.1 hpT
        rw [if_pos hpT, if_pos hT, Option.getD_some, hpeq]
        have hpne : 2 ^ (w.2.1.2 - w.2.1.1) ≠ 0 := (Nat.two_pow_pos _).ne'
        by_cases hS : S = 0
        · rw [if_pos (Or.inl hS), decode_eq]
          simp [hS, replyValue, MachineKit.Signed.domain_decode]
        · rw [if_neg (not_or.mpr ⟨hS, hpne⟩)]
          unfold replyValue
          have hint : (2 : ℚ) ^ integer w.2.1 = (((2 ^ (w.2.1.2 - w.2.1.1) : ℕ) : ℚ))⁻¹ := by
            have h1 : integer w.2.1 = -((w.2.1.2 - w.2.1.1 : ℕ) : ℤ) := by unfold integer; omega
            rw [h1, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          rw [hint, decode_eq]
          split_ifs with hsign <;>
            simp [MachineKit.Signed.domain_decode] <;> ring
      · rw [if_neg (mt hlu.2.1.mp hT), if_neg hT, Option.getD_some, decode_eq]
        simp [MachineKit.Signed.domain_decode]

/-! ## Segments slice equivalence -/

theorem slice_length_eq {A : Type} (segs : List ℕ × List A) (i : ℕ) :
    (Segments.slice segs i).length =
      min (Segments.stop segs i - Segments.start segs i) (segs.2.length - Segments.start segs i) := by
  simp [Segments.slice, Segments.size]

theorem slice_getElem_eq {A : Type} [Inhabited A] (segs : List ℕ × List A) (i k : ℕ)
    (hk : k < (Segments.slice segs i).length) :
    (Segments.slice segs i)[k]'hk = Coordinates.read segs.2 (Segments.start segs i + k) := by
  have hk' : Segments.start segs i + k < segs.2.length := by
    rw [slice_length_eq] at hk; omega
  simp [Segments.slice, Coordinates.read, List.getElem?_eq_getElem hk']

/-! ## Compiled passes -/

/-- `n ↦ (n, List.replicate n (0, 0))`. -/
def zeroBankEntry (_ : ℕ) (_ : ℕ) : Parts := (0, 0)
def zeroBankWork (n : ℕ) := 3 * n + 4
instance : MachineKit.Control.Growth zeroBankWork := by unfold zeroBankWork; infer_instance
noncomputable def zeroBankRegion :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (zeroBankEntry n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) zeroBankEntry, zeroBankWork,
    Exit.Pass.fill_cost (fun n : ℕ => n) zeroBankEntry)

theorem zeroBank_eq (n : ℕ) : (List.range n).map (zeroBankEntry n) = List.replicate n (0, 0) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp [zeroBankEntry]

/-- `(M, T) ↦ (max M T, max M T + 1)`. -/
def maxCapAct (x : ℕ × ℕ) : ℕ × ℕ := (max x.1 x.2, max x.1 x.2 + 1)
noncomputable def maxCapRegion : VerifiedRegion maxCapAct := verified_action(maxCapAct)

/-- Return lengths of `(heads, mems, primals)` while retaining all three arrays. -/
abbrev LenIn := List BlockHead × List CtxMember × List Parts
def lenAct (x : LenIn) : LenIn × (ℕ × ℕ × ℕ) := (x, (x.1.length, x.2.1.length, x.2.2.length))
noncomputable def lenRegion : VerifiedRegion lenAct := verified_action(lenAct)

/-- Block descriptor: retains `(heads, offs)` and returns `(bid, loadFlag, start, len, skipFlag)`. -/
abbrev SliceIn := ℕ × List BlockHead × List ℕ × ℕ
abbrev SliceOut := ℕ × ℕ × ℕ × ℕ × ℕ

def sliceAct (x : SliceIn) : (List BlockHead × List ℕ) × SliceOut :=
  let i := x.1
  let hd := Coordinates.read x.2.1 i
  let st := if i = 0 then 0 else Coordinates.read x.2.2.1 (i - 1)
  let sp := Coordinates.read x.2.2.1 i
  let len := min (sp - st) (x.2.2.2 - st)
  let skip := if hd.2.1 = 0 ∨ len = 0 then 1 else 0
  ((x.2.1, x.2.2.1), (hd.1, hd.2.1, st, len, skip))

noncomputable def sliceRegion : VerifiedRegion sliceAct := verified_action(sliceAct)

/-- Margin check over a block slice. -/
abbrev MarginIn := ℕ × ℕ × ℕ × ℕ × Ratio × List CtxMember × List Parts

def marginStep (x : MarginIn) (ok k : ℕ) : ℕ :=
  let m := Coordinates.read x.2.2.2.2.2.1 (x.1 + k)
  let p := Coordinates.read x.2.2.2.2.2.2 m.1
  let f := factorR x.2.2.1 x.2.2.2.2.1 p
  if ok = 1 ∧ marginOk x.2.2.2.1 f then 1 else 0

def marginWork (x : MarginIn × ℕ) := 4 * x.1.2.1 + 3
instance : MachineKit.Control.Growth marginWork := by unfold marginWork; infer_instance
set_option maxHeartbeats 2000000 in
-- Reads member and primal arrays in one fold step.
noncomputable def marginRegion :
    VerifiedRegion (fun x : MarginIn × ℕ =>
      (x.1, (List.range x.1.2.1).foldl (marginStep x.1) x.2)) :=
  verified_bounded(Exit.Pass.foldPlan (fun x : MarginIn => x.2.1) marginStep, marginWork,
    Exit.Pass.foldPlan_cost (fun x : MarginIn => x.2.1) marginStep)

/-- Raw unreduced request coordinates over a block slice. -/
abbrev RawReqIn := ℕ × ℕ × ℕ × Ratio × List CtxMember × List Parts

def rawReqEntry (x : RawReqIn) (k : ℕ) : Ratio :=
  let m := Coordinates.read x.2.2.2.2.1 (x.1 + k)
  let p := Coordinates.read x.2.2.2.2.2 m.1
  aMul (safeRatio m.2.1) (factorR x.2.2.1 x.2.2.2.1 p)

def rawReqWork (x : RawReqIn) := 3 * x.2.1 + 4
instance : MachineKit.Control.Growth rawReqWork := by unfold rawReqWork; infer_instance
set_option maxHeartbeats 2000000 in
-- Reads member and primal arrays in one fill step.
noncomputable def rawReqRegion :
    VerifiedRegion (fun x : RawReqIn => (x, (List.range x.2.1).map (rawReqEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : RawReqIn => x.2.1) rawReqEntry, rawReqWork,
    Exit.Pass.fill_cost (fun x : RawReqIn => x.2.1) rawReqEntry)

/-! ### In-place batch canonical reduction using the precompiled `reduceCode` -/

noncomputable def reduceRegion : VerifiedRegion reduce :=
  VerifiedRegion.ofBound reducePlan reduceCode reduceWork reducePlan_cost

theorem reduceRegion_cost (a : Ratio) : reduceRegion.plan.cost a = reduceWork a := rfl

abbrev RedLoop := ℕ × ℕ × List Ratio

def redStep (y : RedLoop) : RedLoop :=
  (y.1 - 1, y.2.1 + 1, y.2.2.set y.2.1 (reduce (Coordinates.read y.2.2 y.2.1)))

def redRead (y : RedLoop) : Ratio × (ℕ × ℕ × List Ratio) :=
  (Coordinates.read y.2.2 y.2.1, y)

def redWrite (z : Ratio × (ℕ × ℕ × List Ratio)) : RedLoop :=
  (z.2.1 - 1, z.2.2.1 + 1, z.2.2.2.set z.2.2.1 z.1)

noncomputable def redReadRegion : VerifiedRegion redRead := verified_action(redRead)
noncomputable def redWriteRegion : VerifiedRegion redWrite := verified_action(redWrite)

noncomputable def redStepRegion : VerifiedRegion redStep :=
  ((redReadRegion.thenDo (reduceRegion.first _)).thenDo redWriteRegion).congr (fun _ => rfl)

theorem redStepRegion_cost (y : RedLoop) :
    redStepRegion.plan.cost y = reduceWork (Coordinates.read y.2.2 y.2.1) + 2 := by
  change 1 + reduceWork (Coordinates.read y.2.2 y.2.1) + 1 = _
  omega

def redRem (y : RedLoop) : ℕ := y.1
def redNever (_ : RedLoop) : ℕ := 0

instance : MachineKit.Control.Growth redRem := by unfold redRem; infer_instance

noncomputable def redProbe : CheckedProbe (Countdown.more redRem redNever) := by
  have h : Countdown.more redRem redNever = fun y : RedLoop => 0 < y.1 := by
    funext y; simp [Countdown.more, redRem, redNever]
  rw [h]
  exact compile_checked_probe(fun y : RedLoop => 0 < y.1)

private theorem sizeOK_ratios_iff (m : ℕ) (xs : List Ratio) :
    SizeOK m xs ↔ xs.length < m ∧ 3 * xs.length < m ∧
      ∀ p ∈ xs, p.1.1 < m ∧ p.1.2 < m ∧ p.2 < m := by
  have h : SizeOK m xs ↔ SizeOK m (MachineKit.Control.rows xs) :=
    ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
  rw [h]
  unfold MachineKit.Control.rows
  rw [SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff]
  have hl : (xs.flatMap words).length = 3 * xs.length := by
    clear h
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih, show (words p).length = 3 from rfl,
        List.length_cons]
      omega
  rw [hl]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun p hp => ⟨h3 p.1.1 p hp (by change p.1.1 ∈ [p.1.1, p.1.2, p.2]; simp),
      h3 p.1.2 p hp (by change p.1.2 ∈ [p.1.1, p.1.2, p.2]; simp),
      h3 p.2 p hp (by change p.2 ∈ [p.1.1, p.1.2, p.2]; simp)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun w p hp hw => ?_⟩
    have := h3 p hp
    change w ∈ [p.1.1, p.1.2, p.2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega

private theorem reduce_le_bound {a : Ratio} {m : ℕ} (hm : 1 ≤ m)
    (h1 : a.1.1 < m + 1) (h2 : a.1.2 < m + 1) (h3 : a.2 < m + 1) :
    (reduce a).1.1 < m + 1 ∧ (reduce a).1.2 < m + 1 ∧ (reduce a).2 < m + 1 := by
  unfold reduce
  by_cases hd : a.2 = 0
  · rw [if_pos hd]; simp only [zero]; omega
  · rw [if_neg hd]
    have hdiv : a.2 / ((magnitude (FixedGrid.normalize a.1)).gcd a.2) ≤ a.2 := Nat.div_le_self _ _
    have hmag1 : (FixedGrid.normalize a.1).1 ≤ a.1.1 := by unfold FixedGrid.normalize; dsimp only; omega
    have hmag2 : (FixedGrid.normalize a.1).2 ≤ a.1.2 := by unfold FixedGrid.normalize; dsimp only; omega
    have ht1 : (FixedGrid.trunc ((magnitude (FixedGrid.normalize a.1)).gcd a.2)
        (FixedGrid.normalize a.1)).1 ≤ (FixedGrid.normalize a.1).1 := Nat.div_le_self _ _
    have ht2 : (FixedGrid.trunc ((magnitude (FixedGrid.normalize a.1)).gcd a.2)
        (FixedGrid.normalize a.1)).2 ≤ (FixedGrid.normalize a.1).2 := Nat.div_le_self _ _
    dsimp only
    omega

def redCap : Envelope where
  eval m k := 2 * m + k + 2
  mono hm hk := by omega
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf; letI := hg
    letI : MachineKit.Control.Growth (fun x => 2 * f x) := Growth.mul (f := fun _ => 2) (g := f)
    letI : MachineKit.Control.Growth (fun x => 2 * f x + g x) := Growth.add (g := g)
    exact Growth.add (g := fun _ => 2)

def redInv (m k : ℕ) (y : RedLoop) : Prop :=
  1 ≤ m ∧ y.1 < m ∧ y.2.1 ≤ m + k ∧ y.2.2.length < m ∧ 3 * y.2.2.length < m ∧
    ∀ p ∈ y.2.2, p.1.1 < m + 1 ∧ p.1.2 < m + 1 ∧ p.2 < m + 1

def redBound : IterationBound (Kernel.call redStep redStepRegion.plan.cost) where
  cap := redCap
  inv := redInv
  start := by
    intro m y h
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp h
    obtain ⟨h2a, h2b⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hl, h3l, hp⟩ := (sizeOK_ratios_iff m y.2.2).mp h2b
    have h1' : y.1 < m := SizeOK.nat_iff.mp h1
    have h2a' : y.2.1 < m := SizeOK.nat_iff.mp h2a
    exact ⟨by omega, h1', by omega, hl, h3l, fun p hpm => by have := hp p hpm; omega⟩
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hm1, h1, h2, h3, h4, hp⟩ := hx
    refine ⟨hm1, by change x.1 - 1 < m; omega, by change x.2.1 + 1 ≤ m + (k + 1); omega,
      by simp [redStep, h3], by simp [redStep, h4], fun p hpm => ?_⟩
    rcases List.mem_or_eq_of_mem_set hpm with hpm | rfl
    · exact hp p hpm
    · have hread : (Coordinates.read x.2.2 x.2.1).1.1 < m + 1 ∧
          (Coordinates.read x.2.2 x.2.1).1.2 < m + 1 ∧
          (Coordinates.read x.2.2 x.2.1).2 < m + 1 := by
        unfold Coordinates.read
        cases he : x.2.2[x.2.1]? with
        | none => change 0 < m + 1 ∧ 0 < m + 1 ∧ 0 < m + 1; omega
        | some a => exact hp a (List.mem_of_getElem? he)
      exact reduce_le_bound hm1 hread.1 hread.2.1 hread.2.2
  fits := by
    intro m k y _ h
    rcases y with ⟨rem, idx, xs⟩
    obtain ⟨hm1, h1, h2, h3, h4, hp⟩ := h
    dsimp only at h1 h2 h3 h4 hp
    change SizeOK (2 * m + k + 2) (rem, idx, xs)
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        (sizeOK_ratios_iff _ _).mpr ⟨by omega, by omega,
          fun p hpm => by have := hp p hpm; omega⟩⟩⟩

theorem red_run_never (k : ℕ) (y : RedLoop) : Countdown.run redNever redStep k y = redStep^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Countdown.run, redNever, if_pos rfl, ih]; rfl

theorem red_iterate_map (xs : List Ratio) :
    (redStep^[xs.length] (xs.length, 0, xs)).2.2 = xs.map reduce := by
  have hgen : ∀ k ≤ xs.length,
      (redStep^[k] (xs.length, 0, xs)).2.1 = k ∧
      ∃ hlen : (redStep^[k] (xs.length, 0, xs)).2.2.length = xs.length,
      ∀ i (hi : i < xs.length),
        ((redStep^[k] (xs.length, 0, xs)).2.2[i]'(hlen.symm ▸ hi)) =
          if i < k then reduce (xs[i]'hi) else xs[i]'hi := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨rfl, rfl, fun i hi => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hidx, hlen, hget⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := redStep^[k] (xs.length, 0, xs)
      have hread : Coordinates.read st.2.2 st.2.1 = xs[k]'(by omega) := by
        rw [hidx]
        have hk' : k < st.2.2.length := by omega
        simp only [Coordinates.read, List.getElem?_eq_getElem hk', Option.getD_some]
        have hg := hget k (by omega)
        rw [if_neg (Nat.lt_irrefl k)] at hg
        exact hg
      refine ⟨by change st.2.1 + 1 = k + 1; omega, by simp [redStep, hlen], fun i hi => ?_⟩
      change (st.2.2.set st.2.1 (reduce (Coordinates.read st.2.2 st.2.1)))[i]'(by
        rw [List.length_set, hlen]; exact hi) = _
      rw [hread, hidx]
      by_cases hik : i = k
      · subst hik
        rw [List.getElem_set_self, if_pos (Nat.lt_succ_self _)]
      · rw [List.getElem_set_ne (Ne.symm hik), hget i hi]
        by_cases hilt : i < k
        · rw [if_pos hilt, if_pos (by omega)]
        · rw [if_neg hilt, if_neg (by omega)]
  obtain ⟨_, hlen, hget⟩ := hgen xs.length le_rfl
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < xs.length := by simpa using h2
  have hg := hget i hi
  rw [if_pos hi] at hg
  simpa using hg

noncomputable def redLoopRegion : VerifiedRegion (fun y : RedLoop => redStep^[y.1] y) :=
  (VerifiedRegion.countdown redRem redNever redStep redStepRegion redProbe (fun _ _ => rfl)
    redBound).congr (fun y => red_run_never y.1 y)

def redStart (xs : List Ratio) : RedLoop := (xs.length, 0, xs)
noncomputable def redStartRegion : VerifiedRegion redStart := verified_action(redStart)

def redFinish (y : RedLoop) : List Ratio := y.2.2
noncomputable def redFinishRegion : VerifiedRegion redFinish := verified_action(redFinish)

noncomputable def reduceListRegion : VerifiedRegion (fun xs : List Ratio => xs.map reduce) :=
  ((redStartRegion.thenDo redLoopRegion).thenDo redFinishRegion).congr red_iterate_map

theorem reduceListRegion_cost (xs : List Ratio) :
    reduceListRegion.plan.cost xs ≤ (xs.map fun a => reduceWork a + 4).sum + 3 := by
  change 1 + Countdown.charge redNever redStep redStepRegion.plan.cost xs.length
      (xs.length, 0, xs) + 1 ≤ _
  have hgen : ∀ (m start : ℕ) (y : RedLoop),
      y.2.1 = start → ∀ hlen : y.2.2.length = xs.length,
      (∀ i (hi : i < xs.length), start ≤ i →
        y.2.2[i]'(hlen.symm ▸ hi) = xs[i]'hi) →
      start + m ≤ xs.length →
      Countdown.charge redNever redStep redStepRegion.plan.cost m y ≤
        ((List.range m).map fun j => reduceWork (xs.getD (start + j) default) + 4).sum + 1 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _; simp [Countdown.charge]
    | succ m ih =>
      intro start y hst hlen hget hle
      rw [Countdown.charge, redNever, if_pos rfl]
      have hr : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        cases i <;> simp
      rw [hr, List.map_cons, List.sum_cons, List.map_map]
      have hread : Coordinates.read y.2.2 y.2.1 = xs.getD (start + 0) default := by
        rw [hst, Nat.add_zero]
        have hs : start < xs.length := by omega
        have hs' : start < y.2.2.length := by omega
        simp only [Coordinates.read, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hs', List.getElem?_eq_getElem hs, Option.getD_some]
        exact hget start hs le_rfl
      have hcost0 : redStepRegion.plan.cost y = reduceWork (xs.getD (start + 0) default) + 2 := by
        rw [redStepRegion_cost, hread]
      have hnext := ih (start + 1) (redStep y) (by change y.2.1 + 1 = _; omega)
        (by simp [redStep, hlen])
        (fun i hi hge => by
          change (y.2.2.set y.2.1 _)[i]'(by rw [List.length_set, hlen]; exact hi) = _
          rw [List.getElem_set_ne (by omega)]
          exact hget i hi (by omega))
        (by omega)
      have hmap : ((List.range m).map fun j => reduceWork (xs.getD (start + 1 + j) default) + 4) =
          ((List.range m).map ((fun j => reduceWork (xs.getD (start + j) default) + 4) ∘ (· + 1))) := by
        congr 1; funext j; simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 j]
      rw [← hmap]
      omega
  have h1 := hgen xs.length 0 (xs.length, 0, xs) rfl rfl (fun _ _ _ => rfl) (by omega)
  simp only [Nat.zero_add] at h1
  have hmap : ((List.range xs.length).map fun j => reduceWork (xs.getD j default) + 4) =
      xs.map (fun a => reduceWork a + 4) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < xs.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hmap] at h1
  omega

/-- Value-entry check of an evaluator reply: retains `table`, returns `1` iff accepted. -/
abbrev ValCheckIn := ℕ × ℕ × ℕ × ℕ × (Parts × ℕ) × List ℕ

def valCheckAct (x : ValCheckIn) : List ℕ × ℕ :=
  let M := x.1
  let T := x.2.1
  let S := x.2.2.1
  let Cmax := x.2.2.2.1
  let v := x.2.2.2.2.1
  let table := x.2.2.2.2.2
  (table, if floatOk M table (0, v) ∧
      ratioLeNat (floatRatio M T S table (0, v)) Cmax then 1 else 0)

noncomputable def valCheckRegion : VerifiedRegion valCheckAct := verified_action(valCheckAct)

/-- Gradient-entries check of an evaluator reply over `k ∈ range len`. -/
abbrev GradCheckIn := ℕ × ℕ × List ℕ × List (ℕ × (Parts × ℕ))

def gradCheckStep (x : GradCheckIn) (ok k : ℕ) : ℕ :=
  let w := Coordinates.read x.2.2.2 k
  if ok = 1 ∧ floatOk x.2.1 x.2.2.1 w then 1 else 0

def gradCheckWork (x : GradCheckIn × ℕ) := 4 * x.1.1 + 3
instance : MachineKit.Control.Growth gradCheckWork := by unfold gradCheckWork; infer_instance
noncomputable def gradCheckRegion :
    VerifiedRegion (fun x : GradCheckIn × ℕ =>
      (x.1, (List.range x.1.1).foldl (gradCheckStep x.1) x.2)) :=
  verified_bounded(Exit.Pass.foldPlan (fun x : GradCheckIn => x.1) gradCheckStep, gradCheckWork,
    Exit.Pass.foldPlan_cost (fun x : GradCheckIn => x.1) gradCheckStep)

/-! ### Polynomial value bounds for `Ratio`, `floatRatio`, and `memberFRaw` -/

/-- One-step quadratic ratio growth envelope. -/
def rb (B : ℕ) : ℕ := 2 * B * B + 2

theorem rb_mono {a b : ℕ} (h : a ≤ b) : rb a ≤ rb b := by
  unfold rb; nlinarith

theorem rb_ge (B : ℕ) : B ≤ rb B := by
  unfold rb
  cases B with
  | zero => omega
  | succ n => nlinarith

theorem rb_ge_two (B : ℕ) : 2 ≤ rb B := by
  unfold rb; omega

theorem rb_iter_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : rb^[k] a ≤ rb^[k] b := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [Function.iterate_succ_apply'] using rb_mono ih

theorem rb_iter_ge (k B : ℕ) : B ≤ rb^[k] B := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => simpa only [Function.iterate_succ_apply'] using ih.trans (rb_ge _)

theorem growth_rb {A : Type} [Formalgo.Code A ℕ] {f : A → ℕ}
    (hf : MachineKit.Control.Growth f) : MachineKit.Control.Growth (fun x => rb (f x)) := by
  letI := hf
  unfold rb
  letI : MachineKit.Control.Growth (fun x => 2 * f x) := Growth.mul (f := fun _ => 2) (g := f)
  letI : MachineKit.Control.Growth (fun x => 2 * f x * f x) := Growth.mul (g := f)
  exact Growth.add (g := fun _ => 2)

theorem growth_rb_iter (k : ℕ) {A : Type} [Formalgo.Code A ℕ] {f : A → ℕ}
    (hf : MachineKit.Control.Growth f) : MachineKit.Control.Growth (fun x => rb^[k] (f x)) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have h := growth_rb ih
    simpa only [Function.iterate_succ_apply'] using h

/-- All three words of a `Ratio` are strictly below `B`. -/
def RatioLt (B : ℕ) (r : Ratio) : Prop :=
  r.1.1 < B ∧ r.1.2 < B ∧ r.2 < B

theorem RatioLt.mono {a b : ℕ} (h : a ≤ b) {r : Ratio} (hr : RatioLt a r) : RatioLt b r :=
  ⟨lt_of_lt_of_le hr.1 h, lt_of_lt_of_le hr.2.1 h, lt_of_lt_of_le hr.2.2 h⟩

theorem safeRatio_lt {B : ℕ} (hB : 2 ≤ B) {r : Ratio} (hr : RatioLt B r) :
    RatioLt B (safeRatio r) := by
  unfold RatioLt at hr ⊢
  unfold safeRatio
  dsimp only
  by_cases h : r.2 = 0
  · simp [h]; omega
  · have h1 : 1 - r.2 = 0 := by omega
    simp [h1]; omega

theorem aAdd_lt {B : ℕ} {a b : Ratio} (ha : RatioLt B a) (hb : RatioLt B b) :
    RatioLt (rb B) (aAdd a b) := by
  unfold RatioLt at ha hb ⊢
  unfold aAdd addRaw FixedGrid.add FixedGrid.normalize FixedGrid.scale rb
  dsimp only
  have h1 : b.2 * a.1.1 < B * B := Nat.mul_lt_mul'' hb.2.2 ha.1
  have h2 : a.2 * b.1.1 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.1
  have h3 : b.2 * a.1.2 < B * B := Nat.mul_lt_mul'' hb.2.2 ha.2.1
  have h4 : a.2 * b.1.2 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.2.1
  have h5 : a.2 * b.2 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.2.2
  have hsq : 2 * B * B = 2 * (B * B) := by ring
  omega

theorem aSub_lt {B : ℕ} {a b : Ratio} (ha : RatioLt B a) (hb : RatioLt B b) :
    RatioLt (rb B) (aSub a b) := by
  unfold RatioLt at ha hb ⊢
  unfold aSub subRaw SignedRatio.sub FixedGrid.sub FixedGrid.normalize FixedGrid.scale rb
  dsimp only
  have h1 : b.2 * a.1.1 < B * B := Nat.mul_lt_mul'' hb.2.2 ha.1
  have h2 : a.2 * b.1.2 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.2.1
  have h3 : b.2 * a.1.2 < B * B := Nat.mul_lt_mul'' hb.2.2 ha.2.1
  have h4 : a.2 * b.1.1 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.1
  have h5 : a.2 * b.2 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.2.2
  have hsq : 2 * B * B = 2 * (B * B) := by ring
  omega

theorem aMul_lt {B : ℕ} {a b : Ratio} (ha : RatioLt B a) (hb : RatioLt B b) :
    RatioLt (rb B) (aMul a b) := by
  unfold RatioLt at ha hb ⊢
  unfold aMul mulRaw SignedRatio.mul FixedGrid.rawMul FixedGrid.normalize rb
  dsimp only
  have h1 : a.1.1 * b.1.1 < B * B := Nat.mul_lt_mul'' ha.1 hb.1
  have h2 : a.1.2 * b.1.2 < B * B := Nat.mul_lt_mul'' ha.2.1 hb.2.1
  have h3 : a.1.1 * b.1.2 < B * B := Nat.mul_lt_mul'' ha.1 hb.2.1
  have h4 : a.1.2 * b.1.1 < B * B := Nat.mul_lt_mul'' ha.2.1 hb.1
  have h5 : a.2 * b.2 < B * B := Nat.mul_lt_mul'' ha.2.2 hb.2.2
  have hsq : 2 * B * B = 2 * (B * B) := by ring
  omega

theorem aDiv_lt {B : ℕ} {a b : Ratio} (ha : RatioLt B a) (hb : RatioLt B b) :
    RatioLt (rb B) (aDiv a b) := by
  unfold aDiv FixedGrid.scale
  dsimp only
  apply safeRatio_lt (rb_ge_two B)
  have hbn1 : (FixedGrid.normalize b.1).1 < B := by
    unfold FixedGrid.normalize; dsimp only; have := hb.1; omega
  have hbn2 : (FixedGrid.normalize b.1).2 < B := by
    unfold FixedGrid.normalize; dsimp only; have := hb.2.1; omega
  have hp1 : b.2 * a.1.1 < B * B := Nat.mul_lt_mul'' hb.2.2 ha.1
  have hp2 : b.2 * a.1.2 < B * B := Nat.mul_lt_mul'' hb.2.2 ha.2.1
  have hpos : 1 - (1 - (FixedGrid.normalize b.1).1) ≤ 1 := by omega
  have hneg : 1 - (1 - (FixedGrid.normalize b.1).2) ≤ 1 := by omega
  have hmul1 : (1 - (1 - (FixedGrid.normalize b.1).1)) * (b.2 * a.1.1) ≤ b.2 * a.1.1 := by
    calc _ ≤ 1 * (b.2 * a.1.1) := Nat.mul_le_mul_right _ hpos
      _ = _ := Nat.one_mul _
  have hmul2 : (1 - (1 - (FixedGrid.normalize b.1).2)) * (b.2 * a.1.2) ≤ b.2 * a.1.2 := by
    calc _ ≤ 1 * (b.2 * a.1.2) := Nat.mul_le_mul_right _ hneg
      _ = _ := Nat.one_mul _
  have hmul3 : (1 - (1 - (FixedGrid.normalize b.1).1)) * (b.2 * a.1.2) ≤ b.2 * a.1.2 := by
    calc _ ≤ 1 * (b.2 * a.1.2) := Nat.mul_le_mul_right _ hpos
      _ = _ := Nat.one_mul _
  have hmul4 : (1 - (1 - (FixedGrid.normalize b.1).2)) * (b.2 * a.1.1) ≤ b.2 * a.1.1 := by
    calc _ ≤ 1 * (b.2 * a.1.1) := Nat.mul_le_mul_right _ hneg
      _ = _ := Nat.one_mul _
  have hden : a.2 * ((FixedGrid.normalize b.1).1 + (FixedGrid.normalize b.1).2) < 2 * B * B := by
    have hsum : (FixedGrid.normalize b.1).1 + (FixedGrid.normalize b.1).2 < 2 * B := by omega
    have hlt := Nat.mul_lt_mul'' ha.2.2 hsum
    have heq : B * (2 * B) = 2 * B * B := by ring
    omega
  have hsq : 2 * B * B = 2 * (B * B) := by ring
  unfold rb RatioLt
  dsimp only
  omega

theorem convert_lt {n B : ℕ} {a : Ratio} (hn : n < B) (ha : RatioLt B a) :
    (SignedRatio.convert n a).1 < B * B ∧ (SignedRatio.convert n a).2 < B * B := by
  unfold SignedRatio.convert FixedGrid.ofRatio FixedGrid.trunc FixedGrid.scale FixedGrid.normalize
  dsimp only
  have h1 : (n * (a.1.1 - a.1.2)) / a.2 ≤ n * a.1.1 :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))
  have h2 : (n * (a.1.2 - a.1.1)) / a.2 ≤ n * a.1.2 :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))
  have h3 : n * a.1.1 < B * B := Nat.mul_lt_mul'' hn ha.1
  have h4 : n * a.1.2 < B * B := Nat.mul_lt_mul'' hn ha.2.1
  omega

theorem floatRatio_lt {B M T S : ℕ} {table : List ℕ} {w : ℕ × (Parts × ℕ)}
    (hB : 2 ≤ B) (hS : S < B) (ht : ∀ v ∈ table, v < B) (hw : w.2.2 < B) :
    RatioLt (rb B) (floatRatio M T S table w) := by
  unfold floatRatio
  dsimp only
  have hread : ∀ k, Coordinates.read table k < B := by
    intro k
    unfold Coordinates.read
    cases he : table[k]? with
    | none => change 0 < B; omega
    | some v => exact ht v (List.mem_of_getElem? he)
  have h0 : RatioLt (rb B) ((0, 0), 1) := by unfold RatioLt rb; dsimp only; omega
  have hge := rb_ge B
  have hsq : B * B < rb B := by unfold rb; nlinarith
  have hprod : ∀ a b, a < B → b < B → a * b < rb B := fun a b ha hb =>
    (Nat.mul_lt_mul'' ha hb).trans hsq
  split_ifs
  all_goals first
    | exact h0
    | (unfold RatioLt; dsimp only; exact ⟨hprod _ _ hw (hread _), by omega, by omega⟩)
    | (unfold RatioLt; dsimp only; exact ⟨by omega, hprod _ _ hw (hread _), by omega⟩)
    | (unfold RatioLt; dsimp only; exact ⟨by omega, by omega, hprod _ _ hS (hread _)⟩)

theorem memberFRaw_lt {B n : ℕ} {hR αR τR gR : Ratio} {p : Parts} {m : CtxMember}
    (hB : 2 ≤ B) (hn : n < B) (hp : p.1 < B ∧ p.2 < B)
    (hh : RatioLt B hR) (hα : RatioLt B αR) (hτ : RatioLt B τR) (hg : RatioLt B gR)
    (hmq : RatioLt B m.2.1) (hmb : RatioLt B m.2.2.1)
    (hmc : RatioLt B m.2.2.2.1) (hmr : RatioLt B m.2.2.2.2) :
    RatioLt (rb^[7] B) (memberFRaw n hR αR τR p m gR) := by
  unfold memberFRaw memberFStage3 memberFStage2 memberFStage1
  dsimp only
  have hs_h := safeRatio_lt hB hh
  have hs_α := safeRatio_lt hB hα
  have hs_τ := safeRatio_lt hB hτ
  have hs_q := safeRatio_lt hB hmq
  have hs_b := safeRatio_lt hB hmb
  have hs_c := safeRatio_lt hB hmc
  have hs_r := safeRatio_lt hB hmr
  have hs_g := safeRatio_lt hB hg
  have hs_xp : RatioLt B (safeRatio (p, n)) := safeRatio_lt hB ⟨hp.1, hp.2, hn⟩
  have h1 : RatioLt (rb B) ((1, 0), 1) := by unfold RatioLt rb; dsimp only; omega
  have h_αh := aMul_lt hs_α hs_h
  have h_τg := aMul_lt hs_τ hs_g
  have h_hxp := aMul_lt hs_h hs_xp
  have h_f := aAdd_lt h1 h_hxp
  have h_t1 := aAdd_lt h_τg (hs_b.mono (rb_ge B))
  have h_z := aMul_lt (hs_q.mono ((rb_ge B).trans (rb_ge _))) h_f
  have h_d0 := aDiv_lt (hs_q.mono (rb_ge B)) h_αh
  have h_d1 := aDiv_lt (hs_r.mono ((rb_ge B).trans ((rb_ge _).trans (rb_ge _)))) h_z
  have h_s1 := aSub_lt (h_t1.mono ((rb_ge _).trans (rb_ge _))) h_d1
  have h_s2 := aSub_lt h_s1 (hs_c.mono ((rb_ge _).trans ((rb_ge _).trans
    ((rb_ge _).trans ((rb_ge _).trans (rb_ge _))))))
  have h_out := aMul_lt (h_d0.mono ((rb_ge _).trans ((rb_ge _).trans ((rb_ge _).trans (rb_ge _))))) h_s2
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using h_out

/-- Uniform polynomial cap covering `SignedRatio.convert n (memberFRaw ...)` with or without
`floatRatio`, plus sentinels. -/
def mfCap (B : ℕ) : ℕ := (rb^[8] (B + 2)) * (rb^[8] (B + 2)) + B + 2

theorem mfCap_mono {a b : ℕ} (h : a ≤ b) : mfCap a ≤ mfCap b := by
  unfold mfCap
  have h1 := rb_iter_mono 8 (show a + 2 ≤ b + 2 by omega)
  have h2 := Nat.mul_le_mul h1 h1
  omega

theorem mfCap_ge (B : ℕ) : B + 2 ≤ mfCap B := by
  unfold mfCap; omega

theorem growth_mfCap {A : Type} [Formalgo.Code A ℕ] {f : A → ℕ}
    (hf : MachineKit.Control.Growth f) : MachineKit.Control.Growth (fun x => mfCap (f x)) := by
  letI := hf
  unfold mfCap
  have hf2 : MachineKit.Control.Growth (fun x => f x + 2) := Growth.add (g := fun _ => 2)
  have hrb := growth_rb_iter 8 hf2
  letI := hrb
  letI : MachineKit.Control.Growth (fun x => rb^[8] (f x + 2) * rb^[8] (f x + 2)) :=
    Growth.mul (f := fun x => rb^[8] (f x + 2)) (g := fun x => rb^[8] (f x + 2))
  letI : MachineKit.Control.Growth (fun x => rb^[8] (f x + 2) * rb^[8] (f x + 2) + f x) :=
    Growth.add (g := f)
  exact Growth.add (g := fun _ => 2)

theorem sizeOK_parts_iff (n : ℕ) (xs : List Parts) :
    SizeOK n xs ↔ xs.length < n ∧ 2 * xs.length < n ∧ ∀ p ∈ xs, p.1 < n ∧ p.2 < n := by
  have hl : (xs.flatMap words).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih, show (words p).length = 2 from rfl,
        List.length_cons]
      omega
  have hrows : SizeOK n xs ↔ SizeOK n (MachineKit.Control.rows xs) :=
    ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
  rw [hrows]
  unfold MachineKit.Control.rows
  rw [SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff, hl]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun p hp => ⟨h3 p.1 p hp (by simp [words, Formalgo.Code.encode]),
      h3 p.2 p hp (by simp [words, Formalgo.Code.encode])⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun w p hp hw => ?_⟩
    have := h3 p hp
    change w ∈ [p.1, p.2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega

theorem sizeOK_ctxMembers_mem {n : ℕ} {xs : List CtxMember} (h : SizeOK n xs)
    {m : CtxMember} (hm : m ∈ xs) :
    m.1 < n ∧ RatioLt n m.2.1 ∧ RatioLt n m.2.2.1 ∧ RatioLt n m.2.2.2.1 ∧ RatioLt n m.2.2.2.2 := by
  have hrows : SizeOK n (MachineKit.Control.rows xs) := ⟨h.fits, h.bounded⟩
  unfold MachineKit.Control.rows at hrows
  have hall := (SizeOK.list_iff.mp (SizeOK.pair_iff.mp hrows).2).2
  have hw : ∀ w ∈ words m, w < n := fun w hw => hall w (List.mem_flatMap.mpr ⟨m, hm, hw⟩)
  have hlist : words m = [m.1, m.2.1.1.1, m.2.1.1.2, m.2.1.2,
      m.2.2.1.1.1, m.2.2.1.1.2, m.2.2.1.2,
      m.2.2.2.1.1.1, m.2.2.2.1.1.2, m.2.2.2.1.2,
      m.2.2.2.2.1.1, m.2.2.2.2.1.2, m.2.2.2.2.2] := rfl
  rw [hlist] at hw
  refine ⟨hw _ (by simp), ⟨hw _ (by simp), hw _ (by simp), hw _ (by simp)⟩,
    ⟨hw _ (by simp), hw _ (by simp), hw _ (by simp)⟩,
    ⟨hw _ (by simp), hw _ (by simp), hw _ (by simp)⟩,
    ⟨hw _ (by simp), hw _ (by simp), hw _ (by simp)⟩⟩

theorem sizeOK_floats_mem {n : ℕ} {xs : List (ℕ × (Parts × ℕ))} (h : SizeOK n xs)
    {w : ℕ × (Parts × ℕ)} (hwm : w ∈ xs) :
    w.1 < n ∧ w.2.1.1 < n ∧ w.2.1.2 < n ∧ w.2.2 < n := by
  have hrows : SizeOK n (MachineKit.Control.rows xs) := ⟨h.fits, h.bounded⟩
  unfold MachineKit.Control.rows at hrows
  have hall := (SizeOK.list_iff.mp (SizeOK.pair_iff.mp hrows).2).2
  have hw : ∀ u ∈ words w, u < n := fun u hu => hall u (List.mem_flatMap.mpr ⟨w, hwm, hu⟩)
  have hlist : words w = [w.1, w.2.1.1, w.2.1.2, w.2.2] := rfl
  rw [hlist] at hw
  exact ⟨hw _ (by simp), hw _ (by simp), hw _ (by simp), hw _ (by simp)⟩

theorem sizeOK_ratio_lt {n : ℕ} {r : Ratio} (h : SizeOK n r) : RatioLt n r := by
  obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp h
  obtain ⟨h1a, h1b⟩ := SizeOK.pair_iff.mp h1
  exact ⟨SizeOK.nat_iff.mp h1a, SizeOK.nat_iff.mp h1b, SizeOK.nat_iff.mp h2⟩

/-! ### Compiled scalar `memberF` region and countdown write passes -/

abbrev MFCalcIn := ℕ × (Ratio × Ratio × Ratio) × Parts × CtxMember × Ratio

def mfCalc (u : MFCalcIn) : Parts :=
  SignedRatio.convert u.1 (memberFRaw u.1 u.2.1.1 u.2.1.2.1 u.2.1.2.2 u.2.2.1 u.2.2.2.1 u.2.2.2.2)

private abbrev MFS1 :=
  ℕ × (Ratio × Ratio × Ratio × Ratio × Ratio × Ratio × Ratio × Ratio × Ratio)
private abbrev MFS2 := ℕ × (Ratio × Ratio × Ratio × Ratio × Ratio × Ratio × Ratio)
private abbrev MFS3 := ℕ × (Ratio × Ratio × Ratio × Ratio × Ratio × Ratio)
private abbrev MFS5 := ℕ × (Ratio × Ratio × Ratio × Ratio)
private abbrev MFS6 := ℕ × (Ratio × Ratio × Ratio)
private abbrev MFS7 := ℕ × (Ratio × Ratio)
private abbrev MFS8 := ℕ × Ratio

private def mfS1 (u : MFCalcIn) : MFS1 :=
  (u.1, safeRatio u.2.1.1, safeRatio u.2.1.2.1, safeRatio u.2.1.2.2,
    safeRatio u.2.2.2.1.2.1, safeRatio u.2.2.2.1.2.2.1, safeRatio u.2.2.2.1.2.2.2.1,
    safeRatio u.2.2.2.1.2.2.2.2, safeRatio u.2.2.2.2, safeRatio (u.2.2.1, u.1))

private def mfS2 (u : MFS1) : MFS2 :=
  let s := u.2
  (u.1, s.2.2.2.1, aMul s.2.1 s.1, aMul s.2.2.1 s.2.2.2.2.2.2.2.1,
    s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, aMul s.1 s.2.2.2.2.2.2.2.2)

private def mfS3 (u : MFS2) : MFS3 :=
  let s := u.2
  (u.1, s.1, s.2.1, aAdd s.2.2.1 s.2.2.2.1, s.2.2.2.2.2.1,
    aAdd ((1, 0), 1) s.2.2.2.2.2.2, s.2.2.2.2.1)

private def mfS4 (u : MFS3) : MFS3 :=
  let s := u.2
  (u.1, s.1, s.2.1, s.2.2.1, s.2.2.2.1, aMul s.1 s.2.2.2.2.1, s.2.2.2.2.2)

private def mfS5 (u : MFS3) : MFS5 :=
  let s := u.2
  (u.1, aDiv s.1 s.2.1, s.2.2.1, aDiv s.2.2.2.1 s.2.2.2.2.1, s.2.2.2.2.2)

private def mfS6 (u : MFS5) : MFS6 := (u.1, u.2.1, aSub u.2.2.1 u.2.2.2.1, u.2.2.2.2)
private def mfS7 (u : MFS6) : MFS7 := (u.1, u.2.1, aSub u.2.2.1 u.2.2.2)
private def mfS8 (u : MFS7) : MFS8 := (u.1, aMul u.2.1 u.2.2)
private def mfS9 (u : MFS8) : Parts := SignedRatio.convert u.1 u.2

private noncomputable def mfR1 : VerifiedRegion mfS1 := verified_action(mfS1)
private noncomputable def mfR2 : VerifiedRegion mfS2 := verified_action(mfS2)
private noncomputable def mfR3 : VerifiedRegion mfS3 := verified_action(mfS3)
private noncomputable def mfR4 : VerifiedRegion mfS4 := verified_action(mfS4)
private noncomputable def mfR5 : VerifiedRegion mfS5 := verified_action(mfS5)
private noncomputable def mfR6 : VerifiedRegion mfS6 := verified_action(mfS6)
private noncomputable def mfR7 : VerifiedRegion mfS7 := verified_action(mfS7)
private noncomputable def mfR8 : VerifiedRegion mfS8 := verified_action(mfS8)
private noncomputable def mfR9 : VerifiedRegion mfS9 := verified_action(mfS9)

noncomputable def mfRegion : VerifiedRegion mfCalc :=
  ((((((((mfR1.thenDo mfR2).thenDo mfR3).thenDo mfR4).thenDo mfR5).thenDo
    mfR6).thenDo mfR7).thenDo mfR8).thenDo mfR9).congr (fun _ => rfl)

theorem mfRegion_cost (u : MFCalcIn) : mfRegion.plan.cost u = 9 := rfl

/-- Generic helper: iterating a foldl-step loop `m` times equals `List.foldl` over `List.range m`. -/
private theorem iterate_foldl_step {X B : Type} (step : X → B → ℕ → B)
    (next : ℕ × ℕ × X × B → ℕ × ℕ × X × B)
    (hnext : ∀ y, next y = (y.1 - 1, y.2.1 + 1, y.2.2.1, step y.2.2.1 y.2.2.2 y.2.1))
    (m start : ℕ) (x : X) (b : B) :
    (next^[m] (m, start, x, b)).2.2 =
      (x, (List.range m).foldl (fun acc j => step x acc (start + j)) b) := by
  have hgen : ∀ (k r s : ℕ) (acc : B),
      (next^[k] (r, s, x, acc)).2.2 =
        (x, (List.range k).foldl (fun a j => step x a (s + j)) acc) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro r s acc
      rw [Function.iterate_succ_apply, hnext]
      have hr : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        cases i <;> simp
      rw [hr, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero]
      have hih := ih (r - 1) (s + 1) (step x acc s)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using hih
  exact hgen m m start b

/-- Write zero-gradient `memberF` estimates for a non-load block. -/
abbrev ZeroWriteIn := ℕ × ℕ × ℕ × (Ratio × Ratio × Ratio) × List CtxMember × List Parts

def zeroWriteStep (x : ZeroWriteIn) (bank : List Parts) (k : ℕ) : List Parts :=
  let m := Coordinates.read x.2.2.2.2.1 (x.1 + k)
  let p := Coordinates.read x.2.2.2.2.2 m.1
  let f := memberFRaw x.2.2.1 x.2.2.2.1.1 x.2.2.2.1.2.1 x.2.2.2.1.2.2 p m ((0, 0), 1)
  bank.set m.1 (SignedRatio.convert x.2.2.1 f)

private abbrev ZWLoop := ℕ × ℕ × ZeroWriteIn × List Parts
private def zwRem (y : ZWLoop) : ℕ := y.1
private def zwNever (_ : ZWLoop) : ℕ := 0
private instance : MachineKit.Control.Growth zwRem := by unfold zwRem; infer_instance

private def zwStep (y : ZWLoop) : ZWLoop :=
  (y.1 - 1, y.2.1 + 1, y.2.2.1, zeroWriteStep y.2.2.1 y.2.2.2 y.2.1)

private def zwRead (y : ZWLoop) : MFCalcIn × (ℕ × ℕ × ZeroWriteIn × List Parts × ℕ) :=
  let x := y.2.2.1
  let m := Coordinates.read x.2.2.2.2.1 (x.1 + y.2.1)
  let p := Coordinates.read x.2.2.2.2.2 m.1
  ((x.2.2.1, x.2.2.2.1, p, m, ((0, 0), 1)), (y.1, y.2.1, x, y.2.2.2, m.1))

private def zwWrite (z : Parts × (ℕ × ℕ × ZeroWriteIn × List Parts × ℕ)) : ZWLoop :=
  (z.2.1 - 1, z.2.2.1 + 1, z.2.2.2.1, z.2.2.2.2.1.set z.2.2.2.2.2 z.1)

private noncomputable def zwReadRegion : VerifiedRegion zwRead := verified_action(zwRead)
private noncomputable def zwWriteRegion : VerifiedRegion zwWrite := verified_action(zwWrite)

private noncomputable def zwStepRegion : VerifiedRegion zwStep :=
  ((zwReadRegion.thenDo (mfRegion.first _)).thenDo zwWriteRegion).congr (fun _ => rfl)

private theorem zwStepRegion_cost (y : ZWLoop) : zwStepRegion.plan.cost y = 11 := rfl

private noncomputable def zwProbe : CheckedProbe (Countdown.more zwRem zwNever) := by
  have h : Countdown.more zwRem zwNever = fun y : ZWLoop => 0 < y.1 := by
    funext y; simp [Countdown.more, zwRem, zwNever]
  rw [h]
  exact compile_checked_probe(fun y : ZWLoop => 0 < y.1)

private def mfCapEnv : Envelope where
  eval m k := mfCap m + k
  mono hm hk := Nat.add_le_add (mfCap_mono hm) hk
  covers m k := by have := mfCap_ge m; omega
  small := by
    intro A _ f g hf hg
    letI := growth_mfCap hf
    exact Growth.add (f := fun x => mfCap (f x)) (g := g)

private def zwInv (m k : ℕ) (y : ZWLoop) : Prop :=
  SizeOK m y.2.2.1 ∧ y.1 < m ∧ y.2.1 ≤ m + k ∧
    y.2.2.2.length < m ∧ 2 * y.2.2.2.length < m ∧
    ∀ p ∈ y.2.2.2, p.1 < mfCap m ∧ p.2 < mfCap m

private def zwBound : IterationBound (Kernel.call zwStep zwStepRegion.plan.cost) where
  cap := mfCapEnv
  inv := zwInv
  start := by
    intro m y h
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp h
    obtain ⟨h2a, h2b⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hx, hb⟩ := SizeOK.pair_iff.mp h2b
    obtain ⟨hl, h2l, hp⟩ := (sizeOK_parts_iff m y.2.2.2).mp hb
    have hge := mfCap_ge m
    exact ⟨hx, SizeOK.nat_iff.mp h1, (SizeOK.nat_iff.mp h2a).le.trans (Nat.le_add_right _ _),
      hl, h2l, fun p hpm => by have := hp p hpm; omega⟩
  step := by
    intro m k x y j hinv hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hx, hrem, hidx, hl, h2l, hp⟩ := hinv
    refine ⟨hx, by change x.1 - 1 < m; omega, by change x.2.1 + 1 ≤ m + (k + 1); omega,
      by simp [zwStep, zeroWriteStep, hl], by simp [zwStep, zeroWriteStep, h2l], fun q hqm => ?_⟩
    rcases List.mem_or_eq_of_mem_set hqm with hqm | rfl
    · exact hp q hqm
    · obtain ⟨_, hx2⟩ := SizeOK.pair_iff.mp hx
      obtain ⟨_, hx3⟩ := SizeOK.pair_iff.mp hx2
      obtain ⟨hn, hx4⟩ := SizeOK.pair_iff.mp hx3
      obtain ⟨hR3, hx5⟩ := SizeOK.pair_iff.mp hx4
      obtain ⟨hmems, hprims⟩ := SizeOK.pair_iff.mp hx5
      obtain ⟨hhR, hατ⟩ := SizeOK.pair_iff.mp hR3
      obtain ⟨hαR, hτR⟩ := SizeOK.pair_iff.mp hατ
      have hn' : x.2.2.1.2.2.1 < m + 2 := Nat.lt_trans (SizeOK.nat_iff.mp hn) (by omega)
      set mem0 := Coordinates.read x.2.2.1.2.2.2.2.1 (x.2.2.1.1 + x.2.1) with hmem0_def
      have hread_m : RatioLt (m + 2) mem0.2.1 ∧ RatioLt (m + 2) mem0.2.2.1 ∧
          RatioLt (m + 2) mem0.2.2.2.1 ∧ RatioLt (m + 2) mem0.2.2.2.2 := by
        rw [hmem0_def]
        unfold Coordinates.read
        cases he : x.2.2.1.2.2.2.2.1[x.2.2.1.1 + x.2.1]? with
        | none =>
          change RatioLt (m + 2) ((0, 0), 0) ∧ RatioLt (m + 2) ((0, 0), 0) ∧
            RatioLt (m + 2) ((0, 0), 0) ∧ RatioLt (m + 2) ((0, 0), 0)
          unfold RatioLt; dsimp only; omega
        | some mem =>
          have hmem := sizeOK_ctxMembers_mem hmems (List.mem_of_getElem? he)
          exact ⟨hmem.2.1.mono (by omega), hmem.2.2.1.mono (by omega),
            hmem.2.2.2.1.mono (by omega), hmem.2.2.2.2.mono (by omega)⟩
      have hread_p : (Coordinates.read x.2.2.1.2.2.2.2.2 mem0.1).1 < m + 2 ∧
          (Coordinates.read x.2.2.1.2.2.2.2.2 mem0.1).2 < m + 2 := by
        unfold Coordinates.read
        cases he : x.2.2.1.2.2.2.2.2[mem0.1]? with
        | none => change 0 < m + 2 ∧ 0 < m + 2; omega
        | some pt =>
          have hpt := ((sizeOK_parts_iff m _).mp hprims).2.2 pt (List.mem_of_getElem? he)
          change pt.1 < m + 2 ∧ pt.2 < m + 2; omega
      have hzero : RatioLt (m + 2) ((0, 0), 1) := by unfold RatioLt; dsimp only; omega
      have hmf := memberFRaw_lt (B := m + 2) (by omega) hn' hread_p
        ((sizeOK_ratio_lt hhR).mono (by omega))
        ((sizeOK_ratio_lt hαR).mono (by omega))
        ((sizeOK_ratio_lt hτR).mono (by omega))
        hzero hread_m.1 hread_m.2.1 hread_m.2.2.1 hread_m.2.2.2
      have h78 : rb^[7] (m + 2) ≤ rb^[8] (m + 2) := by
        simpa only [Function.iterate_succ_apply'] using rb_ge (rb^[7] (m + 2))
      have hcv := convert_lt (B := rb^[8] (m + 2))
        (lt_of_lt_of_le hn' (rb_iter_ge 8 (m + 2))) (hmf.mono h78)
      exact ⟨hcv.1.trans_le (by unfold mfCap; omega), hcv.2.trans_le (by unfold mfCap; omega)⟩
  fits := by
    intro m k y _ hinv
    rcases y with ⟨rem, idx, x, bank⟩
    obtain ⟨hx, hrem, hidx, hl, h2l, hp⟩ := hinv
    dsimp only at hx hrem hidx hl h2l hp
    have hge := mfCap_ge m
    change SizeOK (mfCap m + k) (rem, idx, x, bank)
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨hx.widen (by omega),
          (sizeOK_parts_iff _ _).mpr ⟨by omega, by omega,
            fun p hpm => by have := hp p hpm; omega⟩⟩⟩⟩

private theorem zw_run_never (k : ℕ) (y : ZWLoop) :
    Countdown.run zwNever zwStep k y = zwStep^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Countdown.run, zwNever, if_pos rfl, ih]; rfl

private noncomputable def zwLoopRegion : VerifiedRegion (fun y : ZWLoop => zwStep^[y.1] y) :=
  (VerifiedRegion.countdown zwRem zwNever zwStep zwStepRegion zwProbe (fun _ _ => rfl)
    zwBound).congr (fun y => zw_run_never y.1 y)

private def zwStart (x : ZeroWriteIn × List Parts) : ZWLoop := (x.1.2.1, 0, x.1, x.2)
private def zwFinish (y : ZWLoop) : ZeroWriteIn × List Parts := y.2.2
private noncomputable def zwStartRegion : VerifiedRegion zwStart := verified_action(zwStart)
private noncomputable def zwFinishRegion : VerifiedRegion zwFinish := verified_action(zwFinish)

def zeroWriteWork (x : ZeroWriteIn × List Parts) := 13 * x.1.2.1 + 3
instance : MachineKit.Control.Growth zeroWriteWork := by unfold zeroWriteWork; infer_instance

noncomputable def zeroWriteRegion :
    VerifiedRegion (fun x : ZeroWriteIn × List Parts =>
      (x.1, (List.range x.1.2.1).foldl (zeroWriteStep x.1) x.2)) :=
  ((zwStartRegion.thenDo zwLoopRegion).thenDo zwFinishRegion).congr (fun x => by
    have h := iterate_foldl_step zeroWriteStep zwStep (fun _ => rfl) x.1.2.1 0 x.1 x.2
    simp only [Nat.zero_add] at h
    exact h)

theorem zeroWriteRegion_cost (x : ZeroWriteIn × List Parts) :
    zeroWriteRegion.plan.cost x = zeroWriteWork x := by
  have hcharge : ∀ (k : ℕ) (y : ZWLoop),
      Countdown.charge zwNever zwStep zwStepRegion.plan.cost k y = 13 * k + 1 := by
    intro k
    induction k with
    | zero => intro _; simp [Countdown.charge]
    | succ k ih =>
      intro y
      rw [Countdown.charge, zwNever, if_pos rfl, zwStepRegion_cost, ih]
      omega
  change 1 + Countdown.charge zwNever zwStep zwStepRegion.plan.cost x.1.2.1 (zwStart x) + 1 = _
  rw [hcharge]
  unfold zeroWriteWork
  omega

/-- Write decoded-gradient `memberF` estimates for a passing load block. -/
abbrev GradWriteIn :=
  ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ) × (Ratio × Ratio × Ratio) ×
    List ℕ × List CtxMember × List Parts × List (ℕ × (Parts × ℕ))

def gradWriteStep (x : GradWriteIn) (bank : List Parts) (k : ℕ) : List Parts :=
  let m := Coordinates.read x.2.2.2.2.2.2.1 (x.1 + k)
  let p := Coordinates.read x.2.2.2.2.2.2.2.1 m.1
  let gw := Coordinates.read x.2.2.2.2.2.2.2.2 k
  let g := floatRatio x.2.2.2.1.1 x.2.2.2.1.2.1 x.2.2.2.1.2.2 x.2.2.2.2.2.1 gw
  let f := memberFRaw x.2.2.1 x.2.2.2.2.1.1 x.2.2.2.2.1.2.1 x.2.2.2.2.1.2.2 p m g
  bank.set m.1 (SignedRatio.convert x.2.2.1 f)

private abbrev GWLoop := ℕ × ℕ × GradWriteIn × List Parts
private def gwRem (y : GWLoop) : ℕ := y.1
private def gwNever (_ : GWLoop) : ℕ := 0
private instance : MachineKit.Control.Growth gwRem := by unfold gwRem; infer_instance

private def gwStep (y : GWLoop) : GWLoop :=
  (y.1 - 1, y.2.1 + 1, y.2.2.1, gradWriteStep y.2.2.1 y.2.2.2 y.2.1)

private def gwRead (y : GWLoop) : MFCalcIn × (ℕ × ℕ × GradWriteIn × List Parts × ℕ) :=
  let x := y.2.2.1
  let m := Coordinates.read x.2.2.2.2.2.2.1 (x.1 + y.2.1)
  let p := Coordinates.read x.2.2.2.2.2.2.2.1 m.1
  let gw := Coordinates.read x.2.2.2.2.2.2.2.2 y.2.1
  let g := floatRatio x.2.2.2.1.1 x.2.2.2.1.2.1 x.2.2.2.1.2.2 x.2.2.2.2.2.1 gw
  ((x.2.2.1, x.2.2.2.2.1, p, m, g), (y.1, y.2.1, x, y.2.2.2, m.1))

private def gwWrite (z : Parts × (ℕ × ℕ × GradWriteIn × List Parts × ℕ)) : GWLoop :=
  (z.2.1 - 1, z.2.2.1 + 1, z.2.2.2.1, z.2.2.2.2.1.set z.2.2.2.2.2 z.1)

private noncomputable def gwReadRegion : VerifiedRegion gwRead := verified_action(gwRead)
private noncomputable def gwWriteRegion : VerifiedRegion gwWrite := verified_action(gwWrite)

private noncomputable def gwStepRegion : VerifiedRegion gwStep :=
  ((gwReadRegion.thenDo (mfRegion.first _)).thenDo gwWriteRegion).congr (fun _ => rfl)

private theorem gwStepRegion_cost (y : GWLoop) : gwStepRegion.plan.cost y = 11 := rfl

private noncomputable def gwProbe : CheckedProbe (Countdown.more gwRem gwNever) := by
  have h : Countdown.more gwRem gwNever = fun y : GWLoop => 0 < y.1 := by
    funext y; simp [Countdown.more, gwRem, gwNever]
  rw [h]
  exact compile_checked_probe(fun y : GWLoop => 0 < y.1)

private def gwInv (m k : ℕ) (y : GWLoop) : Prop :=
  SizeOK m y.2.2.1 ∧ y.1 < m ∧ y.2.1 ≤ m + k ∧
    y.2.2.2.length < m ∧ 2 * y.2.2.2.length < m ∧
    ∀ p ∈ y.2.2.2, p.1 < mfCap m ∧ p.2 < mfCap m

private def gwBound : IterationBound (Kernel.call gwStep gwStepRegion.plan.cost) where
  cap := mfCapEnv
  inv := gwInv
  start := by
    intro m y h
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp h
    obtain ⟨h2a, h2b⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hx, hb⟩ := SizeOK.pair_iff.mp h2b
    obtain ⟨hl, h2l, hp⟩ := (sizeOK_parts_iff m y.2.2.2).mp hb
    have hge := mfCap_ge m
    exact ⟨hx, SizeOK.nat_iff.mp h1, (SizeOK.nat_iff.mp h2a).le.trans (Nat.le_add_right _ _),
      hl, h2l, fun p hpm => by have := hp p hpm; omega⟩
  step := by
    intro m k x y j hinv hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hx, hrem, hidx, hl, h2l, hp⟩ := hinv
    refine ⟨hx, by change x.1 - 1 < m; omega, by change x.2.1 + 1 ≤ m + (k + 1); omega,
      by simp [gwStep, gradWriteStep, hl], by simp [gwStep, gradWriteStep, h2l], fun q hqm => ?_⟩
    rcases List.mem_or_eq_of_mem_set hqm with hqm | rfl
    · exact hp q hqm
    · obtain ⟨_, hx2⟩ := SizeOK.pair_iff.mp hx
      obtain ⟨_, hx3⟩ := SizeOK.pair_iff.mp hx2
      obtain ⟨hn, hx4⟩ := SizeOK.pair_iff.mp hx3
      obtain ⟨hMTS, hx5⟩ := SizeOK.pair_iff.mp hx4
      obtain ⟨hR3, hx6⟩ := SizeOK.pair_iff.mp hx5
      obtain ⟨htable, hx7⟩ := SizeOK.pair_iff.mp hx6
      obtain ⟨hmems, hx8⟩ := SizeOK.pair_iff.mp hx7
      obtain ⟨hprims, hgrads⟩ := SizeOK.pair_iff.mp hx8
      obtain ⟨_, hTS⟩ := SizeOK.pair_iff.mp hMTS
      obtain ⟨_, hS⟩ := SizeOK.pair_iff.mp hTS
      obtain ⟨hhR, hατ⟩ := SizeOK.pair_iff.mp hR3
      obtain ⟨hαR, hτR⟩ := SizeOK.pair_iff.mp hατ
      have hn' : x.2.2.1.2.2.1 < m + 2 := Nat.lt_trans (SizeOK.nat_iff.mp hn) (by omega)
      have hS' : x.2.2.1.2.2.2.1.2.2 < m + 2 := Nat.lt_trans (SizeOK.nat_iff.mp hS) (by omega)
      have htab : ∀ v ∈ x.2.2.1.2.2.2.2.2.1, v < m + 2 := fun v hv => by
        have := (SizeOK.list_iff.mp htable).2 v hv; omega
      have hgw_lt : (Coordinates.read x.2.2.1.2.2.2.2.2.2.2.2 x.2.1).2.2 < m + 2 := by
        unfold Coordinates.read
        cases he : x.2.2.1.2.2.2.2.2.2.2.2[x.2.1]? with
        | none => change 0 < m + 2; omega
        | some w =>
          have h := (sizeOK_floats_mem hgrads (List.mem_of_getElem? he)).2.2.2
          change w.2.2 < m + 2; omega
      have hg : RatioLt (rb (m + 2)) (floatRatio x.2.2.1.2.2.2.1.1 x.2.2.1.2.2.2.1.2.1
          x.2.2.1.2.2.2.1.2.2 x.2.2.1.2.2.2.2.2.1
          (Coordinates.read x.2.2.1.2.2.2.2.2.2.2.2 x.2.1)) :=
        floatRatio_lt (by omega) hS' htab hgw_lt
      have hge1 : m + 2 ≤ rb (m + 2) := rb_ge (m + 2)
      set mem0 := Coordinates.read x.2.2.1.2.2.2.2.2.2.1 (x.2.2.1.1 + x.2.1) with hmem0_def
      have hread_m : RatioLt (rb (m + 2)) mem0.2.1 ∧ RatioLt (rb (m + 2)) mem0.2.2.1 ∧
          RatioLt (rb (m + 2)) mem0.2.2.2.1 ∧ RatioLt (rb (m + 2)) mem0.2.2.2.2 := by
        rw [hmem0_def]
        unfold Coordinates.read
        cases he : x.2.2.1.2.2.2.2.2.2.1[x.2.2.1.1 + x.2.1]? with
        | none =>
          change RatioLt (rb (m + 2)) ((0, 0), 0) ∧ RatioLt (rb (m + 2)) ((0, 0), 0) ∧
            RatioLt (rb (m + 2)) ((0, 0), 0) ∧ RatioLt (rb (m + 2)) ((0, 0), 0)
          unfold RatioLt; dsimp only; omega
        | some mem =>
          have hmem := sizeOK_ctxMembers_mem hmems (List.mem_of_getElem? he)
          exact ⟨hmem.2.1.mono (by omega), hmem.2.2.1.mono (by omega),
            hmem.2.2.2.1.mono (by omega), hmem.2.2.2.2.mono (by omega)⟩
      have hread_p : (Coordinates.read x.2.2.1.2.2.2.2.2.2.2.1 mem0.1).1 < rb (m + 2) ∧
          (Coordinates.read x.2.2.1.2.2.2.2.2.2.2.1 mem0.1).2 < rb (m + 2) := by
        unfold Coordinates.read
        cases he : x.2.2.1.2.2.2.2.2.2.2.1[mem0.1]? with
        | none => change 0 < rb (m + 2) ∧ 0 < rb (m + 2); omega
        | some pt =>
          have hpt := ((sizeOK_parts_iff m _).mp hprims).2.2 pt (List.mem_of_getElem? he)
          change pt.1 < rb (m + 2) ∧ pt.2 < rb (m + 2); omega
      have hmf := memberFRaw_lt (B := rb (m + 2)) (rb_ge_two _) (lt_of_lt_of_le hn' hge1) hread_p
        ((sizeOK_ratio_lt hhR).mono (by omega))
        ((sizeOK_ratio_lt hαR).mono (by omega))
        ((sizeOK_ratio_lt hτR).mono (by omega))
        hg hread_m.1 hread_m.2.1 hread_m.2.2.1 hread_m.2.2.2
      have h8eq : rb^[7] (rb (m + 2)) = rb^[8] (m + 2) := by
        rw [← Function.iterate_succ_apply]
      rw [h8eq] at hmf
      have hcv := convert_lt (B := rb^[8] (m + 2))
        (lt_of_lt_of_le hn' (rb_iter_ge 8 (m + 2))) hmf
      exact ⟨hcv.1.trans_le (by unfold mfCap; omega), hcv.2.trans_le (by unfold mfCap; omega)⟩
  fits := by
    intro m k y _ hinv
    rcases y with ⟨rem, idx, x, bank⟩
    obtain ⟨hx, hrem, hidx, hl, h2l, hp⟩ := hinv
    dsimp only at hx hrem hidx hl h2l hp
    have hge := mfCap_ge m
    change SizeOK (mfCap m + k) (rem, idx, x, bank)
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨hx.widen (by omega),
          (sizeOK_parts_iff _ _).mpr ⟨by omega, by omega,
            fun p hpm => by have := hp p hpm; omega⟩⟩⟩⟩

private theorem gw_run_never (k : ℕ) (y : GWLoop) :
    Countdown.run gwNever gwStep k y = gwStep^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Countdown.run, gwNever, if_pos rfl, ih]; rfl

private noncomputable def gwLoopRegion : VerifiedRegion (fun y : GWLoop => gwStep^[y.1] y) :=
  (VerifiedRegion.countdown gwRem gwNever gwStep gwStepRegion gwProbe (fun _ _ => rfl)
    gwBound).congr (fun y => gw_run_never y.1 y)

private def gwStart (x : GradWriteIn × List Parts) : GWLoop := (x.1.2.1, 0, x.1, x.2)
private def gwFinish (y : GWLoop) : GradWriteIn × List Parts := y.2.2
private noncomputable def gwStartRegion : VerifiedRegion gwStart := verified_action(gwStart)
private noncomputable def gwFinishRegion : VerifiedRegion gwFinish := verified_action(gwFinish)

def gradWriteWork (x : GradWriteIn × List Parts) := 13 * x.1.2.1 + 3
instance : MachineKit.Control.Growth gradWriteWork := by unfold gradWriteWork; infer_instance

noncomputable def gradWriteRegion :
    VerifiedRegion (fun x : GradWriteIn × List Parts =>
      (x.1, (List.range x.1.2.1).foldl (gradWriteStep x.1) x.2)) :=
  ((gwStartRegion.thenDo gwLoopRegion).thenDo gwFinishRegion).congr (fun x => by
    have h := iterate_foldl_step gradWriteStep gwStep (fun _ => rfl) x.1.2.1 0 x.1 x.2
    simp only [Nat.zero_add] at h
    exact h)

theorem gradWriteRegion_cost (x : GradWriteIn × List Parts) :
    gradWriteRegion.plan.cost x = gradWriteWork x := by
  have hcharge : ∀ (k : ℕ) (y : GWLoop),
      Countdown.charge gwNever gwStep gwStepRegion.plan.cost k y = 13 * k + 1 := by
    intro k
    induction k with
    | zero => intro _; simp [Countdown.charge]
    | succ k ih =>
      intro y
      rw [Countdown.charge, gwNever, if_pos rfl, gwStepRegion_cost, ih]
      omega
  change 1 + Countdown.charge gwNever gwStep gwStepRegion.plan.cost x.1.2.1 (gwStart x) + 1 = _
  rw [hcharge]
  unfold gradWriteWork
  omega

/-- Write sentinel `(V, 0)` for a flagged block. -/
abbrev SentinelIn := ℕ × ℕ × ℕ × List CtxMember

def sentinelStep (x : SentinelIn) (bank : List Parts) (k : ℕ) : List Parts :=
  let m := Coordinates.read x.2.2.2 (x.1 + k)
  bank.set m.1 (x.2.2.1, 0)

def sentinelWork (x : SentinelIn × List Parts) := 4 * x.1.2.1 + 3
instance : MachineKit.Control.Growth sentinelWork := by unfold sentinelWork; infer_instance
noncomputable def sentinelRegion :
    VerifiedRegion (fun x : SentinelIn × List Parts =>
      (x.1, (List.range x.1.2.1).foldl (sentinelStep x.1) x.2)) :=
  verified_bounded(Exit.Pass.foldPlan (fun x : SentinelIn => x.2.1) sentinelStep, sentinelWork,
    Exit.Pass.foldPlan_cost (fun x : SentinelIn => x.2.1) sentinelStep)

/-! ## Source charges -/

@[simp] theorem zeroBankRegion_cost (x) : zeroBankRegion.plan.cost x = zeroBankWork x := rfl
@[simp] theorem maxCapRegion_cost (x) : maxCapRegion.plan.cost x = 1 := rfl
@[simp] theorem lenRegion_cost (x) : lenRegion.plan.cost x = 1 := rfl
@[simp] theorem sliceRegion_cost (x) : sliceRegion.plan.cost x = 1 := rfl
@[simp] theorem marginRegion_cost (x) : marginRegion.plan.cost x = marginWork x := rfl
@[simp] theorem rawReqRegion_cost (x) : rawReqRegion.plan.cost x = rawReqWork x := rfl
@[simp] theorem valCheckRegion_cost (x) : valCheckRegion.plan.cost x = 1 := rfl
@[simp] theorem gradCheckRegion_cost (x) : gradCheckRegion.plan.cost x = gradCheckWork x := rfl
@[simp] theorem sentinelRegion_cost (x) : sentinelRegion.plan.cost x = sentinelWork x := rfl

end BlockFlow.Word.Residual.Passes
