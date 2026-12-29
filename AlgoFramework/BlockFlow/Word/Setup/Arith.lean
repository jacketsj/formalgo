import BlockFlow.Word.Exit.Passes
import Engine.FixedGridRound
import Engine.SignedRatio
import Engine.RationalWords
import MachineKit.VerifiedCountdown

/-! # Arithmetic, power-of-two, power-table and radix-sort primitives for WP4d -/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Arith

open Engine Engine.FixedGrid Engine.SignedRatio Engine.Coordinates
open Engine.RationalWords (encode decode)
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Word.Exit.Pass

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-! ## `Nat.clog 2` and `2 ^ Nat.clog 2` by doubling -/

def clogStep (n : ℕ) (acc : ℕ × ℕ) (_ : ℕ) : ℕ × ℕ :=
  if acc.2 < n then (acc.1 + 1, min (2 * acc.2) (2 * n)) else acc

def clogAndPow2 (n : ℕ) : ℕ × ℕ :=
  (List.range (Nat.log2 n + 1)).foldl (clogStep n) (0, 1)

private theorem clogStep_foldl (n k c : ℕ) :
    (List.range k).foldl (clogStep n) (c, 2 ^ c) =
      (min (c + k) (max c (Nat.clog 2 n)),
       2 ^ min (c + k) (max c (Nat.clog 2 n))) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map, List.foldl_cons]
    have hmap : ∀ (l : List ℕ) (init : ℕ × ℕ),
        (l.map Nat.succ).foldl (clogStep n) init = l.foldl (clogStep n) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ _ ih' => intro _; simp [clogStep, ih']
    rw [hmap]
    have hstep : clogStep n (c, 2 ^ c) 0 =
        if 2 ^ c < n then (c + 1, 2 ^ (c + 1)) else (c, 2 ^ c) := by
      unfold clogStep
      dsimp only
      by_cases h : 2 ^ c < n
      · rw [if_pos h, if_pos h, Nat.min_eq_left (by omega), pow_succ, Nat.mul_comm]
      · rw [if_neg h, if_neg h]
    rw [hstep]
    by_cases h : 2 ^ c < n
    · rw [if_pos h]
      have hclog : c < Nat.clog 2 n := by
        rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
        exact h
      rw [ih (c + 1)]
      have heq : min (c + 1 + k) (max (c + 1) (Nat.clog 2 n)) =
          min (c + (k + 1)) (max c (Nat.clog 2 n)) := by omega
      rw [heq]
    · rw [if_neg h]
      have hclog : Nat.clog 2 n ≤ c := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
        omega
      rw [ih c]
      have heq : min (c + k) (max c (Nat.clog 2 n)) =
          min (c + (k + 1)) (max c (Nat.clog 2 n)) := by omega
      rw [heq]

theorem clogAndPow2_eq (n : ℕ) : clogAndPow2 n = (Nat.clog 2 n, 2 ^ Nat.clog 2 n) := by
  unfold clogAndPow2
  have h := clogStep_foldl n (Nat.log2 n + 1) 0
  simp only [pow_zero, Nat.zero_add, Nat.zero_max] at h
  rw [h]
  have hle : Nat.clog 2 n ≤ Nat.log2 n + 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      exact le_of_lt Nat.lt_log2_self
  simp [Nat.min_eq_right hle]

theorem clogAndPow2_fst (n : ℕ) : (clogAndPow2 n).1 = Nat.clog 2 n := by
  rw [clogAndPow2_eq]

theorem clogAndPow2_snd (n : ℕ) : (clogAndPow2 n).2 = 2 ^ Nat.clog 2 n := by
  rw [clogAndPow2_eq]

def ceilPow2 (n : ℕ) : ℕ := (clogAndPow2 n).2

theorem ceilPow2_eq (n : ℕ) : ceilPow2 n = 2 ^ Nat.clog 2 n := clogAndPow2_snd n

/-! ## Compiled region for `clogAndPow2` -/

def clogFoldStep (x : ℕ × ℕ) (acc : ℕ × ℕ) (i : ℕ) : ℕ × ℕ := clogStep x.1 acc i

def clogFoldWork (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := 4 * x.1.2 + 3
instance : Growth clogFoldWork := by unfold clogFoldWork; infer_instance

noncomputable def clogFoldRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      (x.1, (List.range x.1.2).foldl (clogFoldStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : ℕ × ℕ => x.2) clogFoldStep, clogFoldWork,
    foldPlan_cost (fun x : ℕ × ℕ => x.2) clogFoldStep)

noncomputable def clogPrepRegion :
    VerifiedRegion (fun n : ℕ => (n, n)) :=
  verified_action(fun n : ℕ => (n, n))

noncomputable def clogPackRegion :
    VerifiedRegion (fun x : ℕ × ℕ => ((x.1, x.2 + 1), (0, 1))) :=
  verified_action(fun x : ℕ × ℕ => ((x.1, x.2 + 1), (0, 1)))

noncomputable def clogOutRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2) :=
  verified_action(fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2)

noncomputable def clogAndPow2Region : VerifiedRegion clogAndPow2 :=
  (((clogPrepRegion.thenDo (logRegion.first ℕ)).thenDo
    (verified_action(fun x : ℕ × ℕ => (x.2, x.1)))).thenDo
    (clogPackRegion.thenDo (clogFoldRegion.thenDo clogOutRegion))).congr (fun n => by
      change (List.range (Nat.log2 n + 1)).foldl (clogStep n) (0, 1) = clogAndPow2 n
      rfl)

theorem clogAndPow2Region_cost (n : ℕ) :
    clogAndPow2Region.plan.cost n ≤ 6 * Nat.log2 n + 14 := by
  change 1 + (2 * Nat.log2 n + 3) + 1 + (1 + ((4 * (Nat.log2 n + 1) + 3) + 1)) ≤ _
  omega

/-! ## Exact signed truncation and rational normalization -/

/-- Exact signed truncation of `raw p / d` on the grid `1 / nG`. -/
def truncSigned (nG : ℕ) (p : Parts) (d : ℕ) : Parts :=
  if p.2 ≤ p.1 then (nG * (p.1 - p.2) / d, 0)
  else (0, nG * (p.2 - p.1) / d)

theorem truncSigned_eq (nG : ℕ) (p : Parts) (d : ℕ) :
    truncSigned nG p d = truncateReal nG ((raw p : ℝ) / (d : ℝ)) := by
  unfold truncSigned truncateReal raw
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases h : p.2 ≤ p.1
  · rw [if_pos h]
    have hnonneg : (0 : ℝ) ≤ ((p.1 : ℝ) - (p.2 : ℝ)) / (d : ℝ) := by
      apply div_nonneg _ hdr.le
      have : (p.2 : ℝ) ≤ p.1 := by exact_mod_cast h
      linarith
    rw [if_pos hnonneg, abs_of_nonneg hnonneg]
    refine Prod.ext ?_ rfl
    have heq : (nG : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) / (d : ℝ)) =
        ((nG * (p.1 - p.2) : ℕ) : ℝ) / (d : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub h]
      ring
    rw [heq, Nat.floor_div_eq_div]
  · rw [if_neg h]
    have hlt : p.1 < p.2 := Nat.lt_of_not_ge h
    have hneg : ¬ (0 : ℝ) ≤ ((p.1 : ℝ) - (p.2 : ℝ)) / (d : ℝ) := by
      have : (p.1 : ℝ) < p.2 := by exact_mod_cast hlt
      exact not_le.mpr (div_neg_of_neg_of_pos (by linarith) hdr)
    rw [if_neg hneg]
    have habs : |((p.1 : ℝ) - (p.2 : ℝ)) / (d : ℝ)| =
        ((p.2 - p.1 : ℕ) : ℝ) / (d : ℝ) := by
      rw [abs_of_neg (lt_of_not_ge hneg), Nat.cast_sub hlt.le]
      ring
    rw [habs]
    refine Prod.ext rfl ?_
    have heq : (nG : ℝ) * (((p.2 - p.1 : ℕ) : ℝ) / (d : ℝ)) =
        ((nG * (p.2 - p.1) : ℕ) : ℝ) / (d : ℝ) := by
      rw [Nat.cast_mul]; ring
    rw [heq, Nat.floor_div_eq_div]

theorem truncSigned_canonical (nG : ℕ) (p : Parts) (d : ℕ) :
    canonical (truncSigned nG p d) := by
  rw [truncSigned_eq]
  exact truncateReal_canonical nG _

def normRatio (p : Parts) (d : ℕ) : Ratio := (FixedGrid.normalize p, d)

theorem decode_normRatio (p : Parts) (d : ℕ) :
    (decode (normRatio p d) : ℝ) = (raw p : ℝ) / (d : ℝ) := by
  unfold normRatio decode
  rw [Rat.mkRat_eq_div]
  push_cast
  have h1 : (MachineKit.Signed.domain.decode (FixedGrid.normalize p) : ℝ) =
      (raw (FixedGrid.normalize p) : ℝ) := by
    simp [MachineKit.Signed.domain, raw]
  change (MachineKit.Signed.domain.decode (FixedGrid.normalize p) : ℝ) / (d : ℝ) = _
  rw [h1, raw_normalize]

theorem fits_normRatio (p : Parts) (d w : ℕ) (hp : magnitude p ≤ 2 ^ w) (hd : d ≤ 2 ^ w) :
    SignedRatio.Fits (normRatio p d) w := by
  refine ⟨?_, hd⟩
  unfold normRatio
  dsimp only
  have hm : magnitude (FixedGrid.normalize p) ≤ magnitude p := by
    unfold FixedGrid.normalize magnitude
    omega
  exact hm.trans hp

/-! ## Power table `2 ^ i` up to `Nat.log2 Z + 1` -/

def powTableInit (len : ℕ) : List ℕ := (List.range len).map fun _ => 1

def powTableStep (Z : ℕ) (t : List ℕ) (i : ℕ) : List ℕ :=
  t.set (i + 1) (min (2 * Coordinates.read t i) (2 * Z + 2))

def powTable (Z : ℕ) : List ℕ :=
  let len := Nat.log2 Z + 2
  (List.range (len - 1)).foldl (powTableStep Z) (powTableInit len)

theorem powTable_length (Z : ℕ) : (powTable Z).length = Nat.log2 Z + 2 := by
  unfold powTable powTableInit
  have h : ∀ (l : List ℕ) (t : List ℕ), (l.foldl (powTableStep Z) t).length = t.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih => intro t; rw [List.foldl_cons, ih]; simp [powTableStep]
  rw [h]
  simp

private theorem two_pow_le_cap (Z j : ℕ) (hj : j ≤ Nat.log2 Z + 1) :
    2 ^ j ≤ 2 * Z + 2 := by
  rcases Nat.eq_zero_or_pos Z with rfl | hZ
  · simp only [Nat.log2_zero, zero_add] at hj
    have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hj
    omega
  · have h1 : 2 ^ j ≤ 2 ^ (Nat.log2 Z + 1) := Nat.pow_le_pow_right (by decide) hj
    have h2 : 2 ^ Nat.log2 Z ≤ Z := Nat.log2_self_le hZ.ne'
    rw [pow_succ, Nat.mul_comm] at h1
    omega

private theorem powTable_foldl (Z k len : ℕ) (hk : k < len) (hkZ : k ≤ Nat.log2 Z + 1)
    (t : List ℕ) (hlen : t.length = len) (h0 : Coordinates.read t 0 = 1) :
    ∀ j ≤ k, Coordinates.read ((List.range k).foldl (powTableStep Z) t) j = 2 ^ j := by
  induction k with
  | zero =>
    intro j hj
    have rflj : j = 0 := by omega
    subst rflj
    simpa using h0
  | succ k ih =>
    intro j hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set t' := (List.range k).foldl (powTableStep Z) t
    have hlen' : t'.length = len := by
      have aux : ∀ (l : List ℕ) (u : List ℕ), (l.foldl (powTableStep Z) u).length = u.length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih' => intro _; rw [List.foldl_cons, ih']; simp [powTableStep]
      exact (aux _ _).trans hlen
    unfold powTableStep
    have hprev := ih (by omega) (by omega)
    by_cases hjk : j = k + 1
    · subst hjk
      have hlt : k + 1 < t'.length := by omega
      simp only [Coordinates.read, List.getElem?_set_self hlt, Option.getD_some]
      have hp := hprev k le_rfl
      simp only [Coordinates.read] at hp
      rw [hp]
      have h2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      rw [h2, Nat.min_eq_left (two_pow_le_cap Z (k + 1) hkZ)]
    · have hne : k + 1 ≠ j := by omega
      have hle : j ≤ k := by omega
      simp only [Coordinates.read, List.getElem?_set_ne hne]
      exact hprev j hle

theorem powTable_read (Z j : ℕ) (hj : j ≤ Nat.log2 Z + 1) :
    Coordinates.read (powTable Z) j = 2 ^ j := by
  unfold powTable
  refine powTable_foldl Z (Nat.log2 Z + 1) (Nat.log2 Z + 2) (by omega) le_rfl
    (powTableInit (Nat.log2 Z + 2)) (by simp [powTableInit]) ?_ j hj
  simp [powTableInit, Coordinates.read]

theorem powTable_gt (Z : ℕ) : Z < 2 ^ (Nat.log2 Z + 1) := by
  by_cases hZ : Z = 0
  · subst hZ; norm_num
  · exact Nat.lt_log2_self

theorem powTable_entry_le (Z j : ℕ) (hj : j < (powTable Z).length) :
    Coordinates.read (powTable Z) j ≤ 2 * Z + 2 := by
  rw [powTable_length] at hj
  rw [powTable_read Z j (by omega)]
  exact two_pow_le_cap Z j (by omega)

/-! ## Compiled region for `powTable` -/

def powInitWork (len : ℕ) : ℕ := 3 * len + 4
instance : Growth powInitWork := by unfold powInitWork; infer_instance

noncomputable def powInitRegion :
    VerifiedRegion (fun len : ℕ => (len, powTableInit len)) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun (_ _ : ℕ) => (1 : ℕ)),
    powInitWork, fill_cost (fun len : ℕ => len) (fun (_ _ : ℕ) => (1 : ℕ)))

def powFoldWork (x : (ℕ × ℕ) × List ℕ) : ℕ := 4 * x.1.2 + 3
instance : Growth powFoldWork := by unfold powFoldWork; infer_instance

noncomputable def powFoldRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × List ℕ =>
      (x.1, (List.range x.1.2).foldl (fun t i => powTableStep x.1.1 t i) x.2)) :=
  verified_bounded(foldPlan (fun x : ℕ × ℕ => x.2) (fun x t i => powTableStep x.1 t i),
    powFoldWork, foldPlan_cost (fun x : ℕ × ℕ => x.2) (fun x t i => powTableStep x.1 t i))

noncomputable def powTableRegion : VerifiedRegion powTable :=
  ((((verified_action(fun Z : ℕ => (Z, Z))).thenDo (logRegion.first ℕ)).thenDo
    (verified_action(fun x : ℕ × ℕ => (x.1 + 2, (x.2, x.1 + 1))))).thenDo
    ((powInitRegion.first (ℕ × ℕ)).thenDo
      ((verified_action(fun x : (ℕ × List ℕ) × (ℕ × ℕ) => (x.2, x.1.2))).thenDo
        (powFoldRegion.thenDo
          (verified_action(fun x : (ℕ × ℕ) × List ℕ => x.2)))))).congr (fun _ => rfl)

theorem powTableRegion_cost (Z : ℕ) :
    powTableRegion.plan.cost Z ≤ 9 * Nat.log2 Z + 24 := by
  change 1 + (2 * Nat.log2 Z + 3) + 1 +
    ((3 * (Nat.log2 Z + 2) + 4) + (1 + ((4 * (Nat.log2 Z + 1) + 3) + 1))) ≤ _
  omega

/-! ## Stable LSD radix sort on `List (ℕ × Parts)` -/

abbrev Entry := ℕ × Parts

/-- Count entries whose bit at `pow2` is 0. -/
def zeroCountStep (x : ℕ × List Entry) (acc i : ℕ) : ℕ :=
  if ((Coordinates.read x.2 i).1 / x.1) % 2 = 0 then acc + 1 else acc

def zeroCount (pow2 : ℕ) (xs : List Entry) : ℕ :=
  (List.range xs.length).foldl (zeroCountStep (pow2, xs)) 0

/-- Scatter entries stably into `[0..n0)` (bit 0) and `[n0..len)` (bit 1). -/
def scatterBitStep (x : ℕ × List Entry) (st : List Entry × ℕ × ℕ) (i : ℕ) :
    List Entry × ℕ × ℕ :=
  let e := Coordinates.read x.2 i
  if (e.1 / x.1) % 2 = 0 then (st.1.set st.2.1 e, st.2.1 + 1, st.2.2)
  else (st.1.set st.2.2 e, st.2.1, st.2.2 + 1)

def radixPass (pow2 : ℕ) (xs : List Entry) : List Entry :=
  let n0 := zeroCount pow2 xs
  let buf := (List.range xs.length).map fun _ => ((0, (0, 0)) : Entry)
  ((List.range xs.length).foldl (scatterBitStep (pow2, xs)) (buf, 0, n0)).1

private def bit0 (pow2 : ℕ) (e : Entry) : Bool := decide ((e.1 / pow2) % 2 = 0)

private theorem perm_filter_append_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun a => !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact (List.perm_middle).trans (List.Perm.cons a ih)
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact List.Perm.cons a ih

private theorem length_filter_sum {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  have h := (perm_filter_append_not p l).length_eq
  simpa [List.length_append] using h

private theorem zeroCount_eq_filter (pow2 : ℕ) (xs : List Entry) :
    zeroCount pow2 xs = (xs.filter (bit0 pow2)).length := by
  unfold zeroCount
  have aux : ∀ k ≤ xs.length,
      (List.range k).foldl (zeroCountStep (pow2, xs)) 0 =
        ((xs.take k).filter (bit0 pow2)).length := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk)]
      rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hk), List.filter_append,
        List.length_append]
      unfold zeroCountStep bit0
      dsimp only
      have hread : Coordinates.read xs k = xs[k]'(Nat.lt_of_succ_le hk) := by
        simp [Coordinates.read, List.getElem?_eq_getElem (Nat.lt_of_succ_le hk)]
      rw [hread]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
      split_ifs <;> simp
  simpa using aux xs.length le_rfl

theorem radixPass_eq_filter (pow2 : ℕ) (xs : List Entry) :
    radixPass pow2 xs = xs.filter (bit0 pow2) ++ xs.filter (fun e => !bit0 pow2 e) := by
  unfold radixPass
  set n0 := zeroCount pow2 xs
  have hn0 : n0 = (xs.filter (bit0 pow2)).length := zeroCount_eq_filter pow2 xs
  set buf0 : List Entry := (List.range xs.length).map fun _ => (0, (0, 0))
  have aux : ∀ k ≤ xs.length,
      let st := (List.range k).foldl (scatterBitStep (pow2, xs)) (buf0, 0, n0)
      let f0 := (xs.take k).filter (bit0 pow2)
      let f1 := (xs.take k).filter (fun e => !bit0 pow2 e)
      st.1.length = xs.length ∧ st.2.1 = f0.length ∧ st.2.2 = n0 + f1.length ∧
      (∀ j < f0.length, st.1.getD j default = f0.getD j default) ∧
      (∀ j < f1.length, st.1.getD (n0 + j) default = f1.getD j default) := by
    intro k hk
    induction k with
    | zero => simp [buf0]
    | succ k ih =>
      have hk' : k < xs.length := Nat.lt_of_succ_le hk
      obtain ⟨hlen, hi0, hi1, hf0, hf1⟩ := ih hk'.le
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (scatterBitStep (pow2, xs)) (buf0, 0, n0)
      set f0 := (xs.take k).filter (bit0 pow2)
      set f1 := (xs.take k).filter (fun e => !bit0 pow2 e)
      have hread : Coordinates.read xs k = xs[k]'hk' := by
        simp [Coordinates.read, List.getElem?_eq_getElem hk']
      have hsum : f0.length + f1.length = k := by
        have h1 := length_filter_sum (bit0 pow2) (xs.take k)
        rw [List.length_take, Nat.min_eq_left hk'.le] at h1
        exact h1
      have htot := length_filter_sum (bit0 pow2) xs
      have htake1 : xs.take (k + 1) = xs.take k ++ [xs[k]'hk'] :=
        List.take_succ_eq_append_getElem hk'
      unfold scatterBitStep
      dsimp only
      rw [hread, htake1, List.filter_append, List.filter_append]
      by_cases h : (xs[k].1 / pow2) % 2 = 0
      · rw [if_pos h]
        have hb : bit0 pow2 (xs[k]'hk') = true := by simp [bit0, h]
        have hflt0 : [xs[k]'hk'].filter (bit0 pow2) = [xs[k]'hk'] := by simp [hb]
        have hflt1 : [xs[k]'hk'].filter (fun e => !bit0 pow2 e) = [] := by simp [hb]
        rw [hflt0, hflt1, List.append_nil]
        have hf0_lt : f0.length < n0 := by
          rw [hn0]
          obtain ⟨t, ht⟩ := List.take_prefix (k + 1) xs
          have : xs.filter (bit0 pow2) =
              (xs.take (k + 1)).filter (bit0 pow2) ++ t.filter (bit0 pow2) := by
            conv_lhs => rw [← ht]; rw [List.filter_append]
          rw [this, List.length_append, htake1, List.filter_append, hflt0,
            List.length_append, List.length_singleton]
          change f0.length < f0.length + 1 + (t.filter (bit0 pow2)).length
          omega
        have hlt_len : st.2.1 < st.1.length := by omega
        refine ⟨by simp [hlen], ?_, hi1, ?_, ?_⟩
        · change st.2.1 + 1 = (f0 ++ [xs[k]'hk']).length
          rw [List.length_append, List.length_singleton]; omega
        · intro j hj
          change j < (f0 ++ [xs[k]'hk']).length at hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hje : j = f0.length
          · subst hje
            rw [← hi0]
            have hset : (st.1.set st.2.1 (xs[k]'hk'))[st.2.1]?.getD default = xs[k]'hk' := by
              rw [List.getElem?_set_self hlt_len, Option.getD_some]
            rw [List.getD_eq_getElem?_getD, hset, List.getD_eq_getElem?_getD, hi0,
              List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
          · have hjlt : j < f0.length := by omega
            have hne : st.2.1 ≠ j := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
              List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
            simpa [List.getD_eq_getElem?_getD] using hf0 j hjlt
        · intro j hj
          have hne : st.2.1 ≠ n0 + j := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          simpa [List.getD_eq_getElem?_getD] using hf1 j hj
      · rw [if_neg h]
        have hb : bit0 pow2 (xs[k]'hk') = false := by simp [bit0, h]
        have hflt0 : [xs[k]'hk'].filter (bit0 pow2) = [] := by simp [hb]
        have hflt1 : [xs[k]'hk'].filter (fun e => !bit0 pow2 e) = [xs[k]'hk'] := by simp [hb]
        rw [hflt0, hflt1, List.append_nil]
        have hf1_lt : n0 + f1.length < xs.length := by
          obtain ⟨t, ht⟩ := List.take_prefix (k + 1) xs
          have : xs.filter (fun e => !bit0 pow2 e) =
              (xs.take (k + 1)).filter (fun e => !bit0 pow2 e) ++
                t.filter (fun e => !bit0 pow2 e) := by
            conv_lhs => rw [← ht]; rw [List.filter_append]
          rw [hn0]
          rw [this, List.length_append, htake1, List.filter_append, hflt1,
            List.length_append, List.length_singleton] at htot
          change (xs.filter (bit0 pow2)).length + f1.length < xs.length
          change (xs.filter (bit0 pow2)).length +
            (f1.length + 1 + (t.filter (fun e => !bit0 pow2 e)).length) = xs.length at htot
          omega
        have hlt_len : st.2.2 < st.1.length := by omega
        refine ⟨by simp [hlen], hi0, ?_, ?_, ?_⟩
        · change st.2.2 + 1 = n0 + (f1 ++ [xs[k]'hk']).length
          rw [List.length_append, List.length_singleton]; omega
        · intro j hj
          change j < f0.length at hj
          have hf0_le : f0.length ≤ n0 := by
            rw [hn0]
            obtain ⟨t, ht⟩ := List.take_prefix k xs
            have : xs.filter (bit0 pow2) = f0 ++ t.filter (bit0 pow2) := by
              conv_lhs => rw [← ht]; rw [List.filter_append]
            rw [this, List.length_append]
            omega
          have hne : st.2.2 ≠ j := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          simpa [List.getD_eq_getElem?_getD] using hf0 j hj
        · intro j hj
          change j < (f1 ++ [xs[k]'hk']).length at hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hje : j = f1.length
          · subst hje
            rw [← hi1]
            have hset : (st.1.set st.2.2 (xs[k]'hk'))[st.2.2]?.getD default = xs[k]'hk' := by
              rw [List.getElem?_set_self hlt_len, Option.getD_some]
            rw [List.getD_eq_getElem?_getD, hset, List.getD_eq_getElem?_getD,
              List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
          · have hjlt : j < f1.length := by omega
            have hne : st.2.2 ≠ n0 + j := by omega
            have hml : j < ((xs.take k).filter fun e => !bit0 pow2 e).length := hjlt
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
              List.getD_eq_getElem?_getD, List.getElem?_append_left hml]
            simpa [List.getD_eq_getElem?_getD] using hf1 j hjlt
  obtain ⟨hlen, -, -, hf0, hf1⟩ := aux xs.length le_rfl
  simp only [List.take_length] at hf0 hf1
  have htot := length_filter_sum (bit0 pow2) xs
  apply List.ext_getElem
  · rw [hlen, List.length_append, htot]
  · intro i h1 h2
    have h1' : i < xs.length := hlen ▸ h1
    have hget : ((List.range xs.length).foldl (scatterBitStep (pow2, xs)) (buf0, 0, n0)).1[i]'h1 =
        ((List.range xs.length).foldl (scatterBitStep (pow2, xs))
          (buf0, 0, n0)).1.getD i default := by
      simp [List.getD_eq_getElem?_getD, h1]
    rw [hget]
    by_cases hi : i < (xs.filter (bit0 pow2)).length
    · rw [hf0 i hi, List.getElem_append_left hi]
      simp [List.getD_eq_getElem?_getD, hi]
    · have hj : i - n0 < (xs.filter (fun e => !bit0 pow2 e)).length := by omega
      have he : n0 + (i - n0) = i := by omega
      have hhf := hf1 (i - n0) hj
      rw [he] at hhf
      rw [hhf, List.getElem_append_right (by omega)]
      simp only [List.getD_eq_getElem?_getD, hn0]
      have hj' : i - (xs.filter (bit0 pow2)).length <
          (xs.filter (fun e => !bit0 pow2 e)).length := hn0 ▸ hj
      rw [List.getElem?_eq_getElem hj', Option.getD_some]

theorem radixPass_perm (pow2 : ℕ) (xs : List Entry) :
    (radixPass pow2 xs).Perm xs := by
  rw [radixPass_eq_filter]
  exact perm_filter_append_not (bit0 pow2) xs

private theorem radixPass_sorted_mod (b : ℕ) (xs : List Entry)
    (h : xs.Pairwise fun x y => x.1 % 2 ^ b ≤ y.1 % 2 ^ b) :
    (radixPass (2 ^ b) xs).Pairwise fun x y => x.1 % 2 ^ (b + 1) ≤ y.1 % 2 ^ (b + 1) := by
  rw [radixPass_eq_filter, List.pairwise_append]
  have mod_split : ∀ a : ℕ, a % 2 ^ (b + 1) = a % 2 ^ b + 2 ^ b * ((a / 2 ^ b) % 2) := by
    intro a
    rw [pow_succ, Nat.mod_mul, Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · refine (h.filter (bit0 (2 ^ b))).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [List.mem_filter, bit0, decide_eq_true_eq] at hx hy
    rw [mod_split x.1, mod_split y.1, hx.2, hy.2]
    omega
  · refine (h.filter (fun e => !bit0 (2 ^ b) e)).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [List.mem_filter, bit0, Bool.not_eq_true', decide_eq_false_iff_not] at hx hy
    have h1 : (x.1 / 2 ^ b) % 2 = 1 := by omega
    have h2 : (y.1 / 2 ^ b) % 2 = 1 := by omega
    rw [mod_split x.1, mod_split y.1, h1, h2]
    omega
  · intro x hx y hy
    simp only [List.mem_filter, bit0, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hx hy
    have h2 : (y.1 / 2 ^ b) % 2 = 1 := by omega
    rw [mod_split x.1, mod_split y.1, hx.2, h2]
    have hlt : x.1 % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    omega

/-- Run `bits` LSD radix passes starting from `pow2 = 1`, capping `pow2` at `cap`. -/
abbrev RadixState := ℕ × ℕ × ℕ × List Entry

def radixStep (st : RadixState) : RadixState :=
  (st.1 - 1, min (2 * st.2.1) st.2.2.1, st.2.2.1, radixPass st.2.1 st.2.2.2)

def radixSort (M : ℕ) (xs : List Entry) : List Entry :=
  ((radixStep)^[Nat.log2 M + 1] (Nat.log2 M + 1, 1, 2 * M + 2, xs)).2.2.2

private theorem radixStep_iter (k rem b cap : ℕ) (xs : List Entry)
    (hcap : ∀ t < k, 2 ^ (b + t) ≤ cap)
    (h : xs.Pairwise fun x y => x.1 % 2 ^ b ≤ y.1 % 2 ^ b) :
    let out := (radixStep)^[k] (rem, 2 ^ b, cap, xs)
    out.1 = rem - k ∧ out.2.2.2.Perm xs ∧
      out.2.2.2.Pairwise fun x y => x.1 % 2 ^ (b + k) ≤ y.1 % 2 ^ (b + k) := by
  induction k generalizing rem b xs with
  | zero => simp [h]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : radixStep (rem, 2 ^ b, cap, xs) =
        (rem - 1, min (2 * 2 ^ b) cap, cap, radixPass (2 ^ b) xs) := rfl
    rw [hstep]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Function.iterate_zero_apply]
      exact ⟨trivial, radixPass_perm _ _, radixPass_sorted_mod b xs h⟩
    · have h2 : 2 * 2 ^ b = 2 ^ (b + 1) := by rw [pow_succ, Nat.mul_comm]
      have hle : 2 ^ (b + 1) ≤ cap := hcap 1 (by omega)
      rw [h2, Nat.min_eq_left hle]
      have hcap' : ∀ t < k, 2 ^ (b + 1 + t) ≤ cap := fun t ht => by
        have := hcap (t + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
      obtain ⟨h1, hperm, hpw⟩ := ih (rem - 1) (b + 1) (radixPass (2 ^ b) xs) hcap'
        (radixPass_sorted_mod b xs h)
      refine ⟨by omega, hperm.trans (radixPass_perm _ _), ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hpw

private theorem pow_le_two_mul_add_two (M t : ℕ) (ht : t < Nat.log2 M + 1) :
    2 ^ t ≤ 2 * M + 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have ht0 : t = 0 := by simp at ht; omega
    subst ht0; norm_num
  · have h1 : 2 ^ t ≤ 2 ^ Nat.log2 M := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le hM.ne'
    omega

private theorem pairwise_mod_one (xs : List Entry) :
    xs.Pairwise fun x y => x.1 % 2 ^ 0 ≤ y.1 % 2 ^ 0 := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    refine List.Pairwise.cons (fun b _ => by simp [Nat.mod_one]) ih

theorem radixSort_perm (M : ℕ) (xs : List Entry) : (radixSort M xs).Perm xs := by
  unfold radixSort
  exact (radixStep_iter (Nat.log2 M + 1) (Nat.log2 M + 1) 0 (2 * M + 2) xs
    (fun t ht => by simpa using pow_le_two_mul_add_two M t ht) (pairwise_mod_one xs)).2.1

theorem radixSort_sorted (M : ℕ) (xs : List Entry) (hM : ∀ e ∈ xs, e.1 ≤ M) :
    (radixSort M xs).Pairwise fun x y => x.1 ≤ y.1 := by
  unfold radixSort
  have hst := radixStep_iter (Nat.log2 M + 1) (Nat.log2 M + 1) 0 (2 * M + 2) xs
    (fun t ht => by simpa using pow_le_two_mul_add_two M t ht) (pairwise_mod_one xs)
  have hpw := hst.2.2
  have hperm := hst.2.1
  simp only [Nat.zero_add] at hpw
  refine hpw.imp_of_mem fun {x y} hx hy hxy => ?_
  have hlt : M < 2 ^ (Nat.log2 M + 1) := powTable_gt M
  have hx' : x.1 < 2 ^ (Nat.log2 M + 1) := lt_of_le_of_lt (hM x (hperm.subset hx)) hlt
  have hy' : y.1 < 2 ^ (Nat.log2 M + 1) := lt_of_le_of_lt (hM y (hperm.subset hy)) hlt
  rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hxy

theorem radixSort_strict (M : ℕ) (xs : List Entry) (hM : ∀ e ∈ xs, e.1 ≤ M)
    (hnd : (xs.map Prod.fst).Nodup) :
    (radixSort M xs).Pairwise fun x y => x.1 < y.1 := by
  have hs := radixSort_sorted M xs hM
  have hp := (radixSort_perm M xs).map Prod.fst
  have hnd' : ((radixSort M xs).map Prod.fst).Nodup := hp.nodup_iff.mpr hnd
  have hpw : (radixSort M xs).Pairwise fun x y => x.1 ≠ y.1 := by
    rw [List.Nodup, List.pairwise_map] at hnd'
    exact hnd'
  exact (hs.and hpw).imp fun h => lt_of_le_of_ne h.1 h.2

/-! ## Compiled region for `radixSort` -/

def zeroCountWork (x : (ℕ × List Entry) × ℕ) : ℕ := 4 * x.1.2.length + 3
instance : Growth zeroCountWork := by unfold zeroCountWork; infer_instance

noncomputable def zeroCountRegion :
    VerifiedRegion (fun x : (ℕ × List Entry) × ℕ =>
      (x.1, (List.range x.1.2.length).foldl (zeroCountStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : ℕ × List Entry => x.2.length) zeroCountStep,
    zeroCountWork, foldPlan_cost (fun x : ℕ × List Entry => x.2.length) zeroCountStep)

def bufInitWork (len : ℕ) : ℕ := 3 * len + 4
instance : Growth bufInitWork := by unfold bufInitWork; infer_instance

noncomputable def bufInitRegion :
    VerifiedRegion (fun len : ℕ =>
      (len, (List.range len).map fun _ => ((0, (0, 0)) : Entry))) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun _ _ => ((0, (0, 0)) : Entry)),
    bufInitWork, fill_cost (fun len : ℕ => len) (fun _ _ => ((0, (0, 0)) : Entry)))

def scatterBitWork (x : (ℕ × List Entry) × (List Entry × ℕ × ℕ)) : ℕ :=
  4 * x.1.2.length + 3
instance : Growth scatterBitWork := by unfold scatterBitWork; infer_instance

noncomputable def scatterBitRegion :
    VerifiedRegion (fun x : (ℕ × List Entry) × (List Entry × ℕ × ℕ) =>
      (x.1, (List.range x.1.2.length).foldl (scatterBitStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : ℕ × List Entry => x.2.length) scatterBitStep,
    scatterBitWork, foldPlan_cost (fun x : ℕ × List Entry => x.2.length) scatterBitStep)

noncomputable def radixPassRegion : VerifiedRegion (fun x : ℕ × List Entry => radixPass x.1 x.2) :=
  let s1 := (verified_action(fun x : ℕ × List Entry => (x, (0 : ℕ)))).thenDo zeroCountRegion
  let s2 := s1.thenDo (verified_action(fun x : (ℕ × List Entry) × ℕ =>
    (x.1.2.length, (x.1, x.2))))
  let s3 := s2.thenDo (bufInitRegion.first ((ℕ × List Entry) × ℕ))
  let s4 := s3.thenDo (verified_action(fun x : (ℕ × List Entry) × ((ℕ × List Entry) × ℕ) =>
    (x.2.1, (x.1.2, 0, x.2.2))))
  let s5 := s4.thenDo scatterBitRegion
  (s5.thenDo (verified_action(fun x : (ℕ × List Entry) × (List Entry × ℕ × ℕ) => x.2.1))).congr
    (fun _ => rfl)

theorem radixPassRegion_cost (x : ℕ × List Entry) :
    radixPassRegion.plan.cost x ≤ 11 * x.2.length + 14 := by
  change 1 + (4 * x.2.length + 3) + 1 + (3 * x.2.length + 4) + 1 +
    (4 * x.2.length + 3) + 1 ≤ _
  omega

noncomputable def radixStepRegion : VerifiedRegion radixStep :=
  (((verified_action(fun st : RadixState => ((st.2.1, st.2.2.2), (st.1, st.2.1, st.2.2.1)))).thenDo
    (radixPassRegion.first (ℕ × ℕ × ℕ))).thenDo
    (verified_action(fun x : List Entry × (ℕ × ℕ × ℕ) =>
      (x.2.1 - 1, min (2 * x.2.2.1) x.2.2.2, x.2.2.2, x.1)))).congr (fun _ => rfl)

theorem radixStepRegion_cost (st : RadixState) :
    radixStepRegion.plan.cost st ≤ 11 * st.2.2.2.length + 16 := by
  have h : radixPassRegion.plan.cost (st.2.1, st.2.2.2) ≤ 11 * st.2.2.2.length + 14 :=
    radixPassRegion_cost (st.2.1, st.2.2.2)
  change 1 + radixPassRegion.plan.cost (st.2.1, st.2.2.2) + 1 ≤ _
  omega

private def rRem (st : RadixState) : ℕ := st.1
private def rNever (_ : RadixState) : ℕ := 0

instance : Growth rRem := by unfold rRem; infer_instance

private theorem rRun_never (k : ℕ) (st : RadixState) :
    Countdown.run rNever radixStep k st = radixStep^[k] st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [Countdown.run, rNever, if_pos rfl, ih]
    rfl

private noncomputable def radixProbe :
    CheckedProbe (Countdown.more rRem rNever) := by
  have h : Countdown.more rRem rNever = fun st => 0 < st.1 := by
    funext st; simp [Countdown.more, rRem, rNever]
  rw [h]
  exact compile_checked_probe(fun st : RadixState => 0 < st.1)

private theorem entries_flatMap_length (xs : List Entry) :
    (xs.flatMap words).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih, show (words p).length = 3 from rfl,
      List.length_cons]
    omega

private theorem sizeOK_entries (n : ℕ) (xs : List Entry) :
    SizeOK n xs ↔ xs.length < n ∧ 3 * xs.length < n ∧
      ∀ p ∈ xs, p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n := by
  have h1 : SizeOK n xs ↔ SizeOK n (MachineKit.Control.rows xs) :=
    ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
  have hw : ∀ p : Entry, (∀ w ∈ words p, w < n) ↔ p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n := by
    intro p
    change (∀ w ∈ [p.1, p.2.1, p.2.2], w < n) ↔ _
    simp
  rw [h1]
  unfold MachineKit.Control.rows
  rw [SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff, entries_flatMap_length]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun p hp => (hw p).mp fun w hwp => c w p hp hwp⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun w p hp hwp => (hw p).mpr (c p hp) w hwp⟩⟩

private theorem sizeOK_radixPass (n pow2 : ℕ) (xs : List Entry) (h : SizeOK n xs) :
    SizeOK n (radixPass pow2 xs) := by
  rw [sizeOK_entries] at h ⊢
  have hperm := radixPass_perm pow2 xs
  refine ⟨hperm.length_eq ▸ h.1, hperm.length_eq ▸ h.2.1,
    fun p hp => h.2.2 p (hperm.subset hp)⟩

private def radixInv : IterationBound (Kernel.call radixStep radixStepRegion.plan.cost) where
  cap := Envelope.linear 0
  inv m _ st := SizeOK m st
  start h := h
  step := by
    intro m k st y j hst hrun
    obtain ⟨rfl, -⟩ := hrun
    unfold radixStep
    rw [SizeOK.pair_iff, SizeOK.pair_iff, SizeOK.pair_iff] at hst ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hst
    rw [SizeOK.nat_iff] at h1 h2 h3 ⊢
    refine ⟨by omega, ?_, ?_, sizeOK_radixPass m st.2.1 st.2.2.2 h4⟩
    · rw [SizeOK.nat_iff]
      exact lt_of_le_of_lt (Nat.min_le_right _ _) h3
    · rw [SizeOK.nat_iff]
      exact h3
  fits := by
    intro m k x _ h
    change SizeOK (m + 0 * k) x
    simpa using h

noncomputable def radixLoopRegion :
    VerifiedRegion (fun st : RadixState => radixStep^[st.1] st) :=
  (VerifiedRegion.countdown rRem rNever radixStep radixStepRegion radixProbe
    (fun _ _ => rfl) radixInv).congr (fun st => by
      unfold Countdown.output
      exact rRun_never st.1 st)

private theorem radixLoop_charge (k : ℕ) (st : RadixState) :
    Countdown.charge rNever radixStep radixStepRegion.plan.cost k st ≤
      k * (11 * st.2.2.2.length + 18) + 1 := by
  induction k generalizing st with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge, rNever, if_pos rfl]
    have hlen : (radixStep st).2.2.2.length = st.2.2.2.length :=
      (radixPass_perm st.2.1 st.2.2.2).length_eq
    have h1 := radixStepRegion_cost st
    have h2 := ih (radixStep st)
    rw [hlen] at h2
    have hmul : (k + 1) * (11 * st.2.2.2.length + 18) =
        k * (11 * st.2.2.2.length + 18) + (11 * st.2.2.2.length + 18) := Nat.succ_mul _ _
    omega

noncomputable def radixSortRegion :
    VerifiedRegion (fun x : ℕ × List Entry => radixSort x.1 x.2) :=
  ((((verified_action(fun x : ℕ × List Entry => (x.1, x))).thenDo
    (logRegion.first (ℕ × List Entry))).thenDo
    (verified_action(fun x : ℕ × (ℕ × List Entry) =>
      (x.1 + 1, 1, 2 * x.2.1 + 2, x.2.2)))).thenDo
    (radixLoopRegion.thenDo
      (verified_action(fun st : RadixState => st.2.2.2)))).congr (fun _ => rfl)

theorem radixSortRegion_cost (M : ℕ) (xs : List Entry) :
    radixSortRegion.plan.cost (M, xs) ≤
      (Nat.log2 M + 1) * (11 * xs.length + 20) + 10 := by
  have h1 : Countdown.charge rNever radixStep radixStepRegion.plan.cost (Nat.log2 M + 1)
      (Nat.log2 M + 1, 1, 2 * M + 2, xs) ≤ (Nat.log2 M + 1) * (11 * xs.length + 18) + 1 :=
    radixLoop_charge (Nat.log2 M + 1) (Nat.log2 M + 1, 1, 2 * M + 2, xs)
  change 1 + (2 * Nat.log2 M + 3) + 1 +
    (Countdown.charge rNever radixStep radixStepRegion.plan.cost (Nat.log2 M + 1)
      (Nat.log2 M + 1, 1, 2 * M + 2, xs) + 1) ≤ _
  have hmul : (Nat.log2 M + 1) * (11 * xs.length + 18) + 2 * (Nat.log2 M + 1) =
      (Nat.log2 M + 1) * (11 * xs.length + 20) := by ring
  omega

end BlockFlow.Word.Setup.Arith
