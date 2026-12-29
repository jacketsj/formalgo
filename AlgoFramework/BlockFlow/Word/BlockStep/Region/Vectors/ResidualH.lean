import BlockFlow.Word.BlockStep.Region.Vectors.Gate

/-! Evaluating the regularizer `hClosed` on every axis via `mapCLog` and
`mapPow`, without forming `2 ^ fuelH`. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio Engine.Library MachineKit.Control
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Arithmetic helpers -/

theorem natCeil_div_eq (m d : ℕ) (hd : 0 < d) :
    ⌈(m : ℚ) / d⌉₊ = (m + d - 1) / d := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ hdq]
  have h1 : (m : ℚ) ≤ (k : ℚ) * d ↔ m ≤ k * d := by exact_mod_cast Iff.rfl
  rw [h1]
  have hlt : (m + d - 1) / d ≤ k ↔ (m + d - 1) / d < k + 1 := by omega
  rw [hlt, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem two_pow_pred_clog_le (c : ℕ) (hc : 0 < c) : 2 ^ (Nat.clog 2 c - 1) ≤ c := by
  by_cases h1 : c ≤ 1
  · have hc1 : c = 1 := by omega
    subst hc1
    simp
  · have hpos : 0 < Nat.clog 2 c := by
      by_contra h0
      have hz : Nat.clog 2 c = 0 := by omega
      have hle : c ≤ 2 ^ 0 := by rw [← hz]; exact Nat.le_pow_clog one_lt_two c
      omega
    by_contra hgt
    have hle : c ≤ 2 ^ (Nat.clog 2 c - 1) := by omega
    have hcl := Nat.clog_le_of_le_pow (b := 2) hle
    omega

theorem add_two_le_two_pow_succ (L : ℕ) : L + 2 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    omega

/-! ## Regularizer passes -/

/-- `(fuelH, n, y)`. -/
abbrev HIn := ℕ × ℕ × IVec
/-- With `cList = [⌈|y a| + 1⌉₊]`. -/
abbrev HC := HIn × List ℕ
/-- With `kList = [clog 2 c_a]`. -/
abbrev HK := HC × List ℕ
/-- With `ckList = [clog 2 k_a]`. -/
abbrev HCK := HK × List ℕ
/-- With `hpList = [2 ^ (k_a - 1)]`. -/
abbrev HP := HCK × List ℕ

def cAt (z : HIn) (a : ℕ) : ℕ :=
  let ya := normR (z.2.2.2.getD a (0, 0), z.2.2.1)
  (absP ya.1 + 2 * ya.2 - 1) / ya.2

def cCopyAt (z : HC) (a : ℕ) : ℕ := z.2.getD a 0
def swapCCopy (z : HC × List ℕ) : List ℕ × HC := (z.2, z.1)
def unswapK (z : List ℕ × HC) : HK := (z.2, z.1)

def kCopyAt (z : HK) (a : ℕ) : ℕ := z.2.getD a 0
def swapKCopy (z : HK × List ℕ) : List ℕ × HK := (z.2, z.1)
def unswapCK (z : List ℕ × HK) : HCK := (z.2, z.1)

def hpReqAt (z : HCK) (a : ℕ) : ℕ × ℕ :=
  (z.1.2.getD a 0 - 1, z.1.1.2.getD a 0)

def swapHPReq (z : HCK × List (ℕ × ℕ)) : List (ℕ × ℕ) × HCK := (z.2, z.1)
def unswapHP (z : List ℕ × HCK) : HP := (z.2, z.1)

def hEntryAt (z : HP) (a : ℕ) : Rat2 :=
  let y := z.1.1.1.1.2.2
  let fuelH := z.1.1.1.1.1
  let ya := normR (y.2.getD a (0, 0), y.1)
  let k := z.1.1.2.getD a 0
  let ck := z.1.2.getD a 0
  let hp := z.2.getD a 0
  let ok := ck ≤ fuelH ∧ 0 < hp
  let dp := ya.2 * hp
  let numPos := absP ya.1 + ya.2 + dp * (k - 1)
  let numNeg := dp
  ((if ok then (if ya.1.2 ≤ ya.1.1 then numPos else numNeg) else 0,
    if ok then (if ya.1.2 ≤ ya.1.1 then numNeg else numPos) else 0),
   if ok then dp else 1)

def hOut (z : HP × List Rat2) : HIn × List Rat2 := (z.1.1.1.1.1, z.2)

def hCSt (z : HIn) : HC := (z, (List.range z.2.1).map (cAt z))
def hCCopy (z : HIn) : List ℕ := (List.range z.2.1).map (cCopyAt (hCSt z))
def hKSt (z : HIn) : HK := (hCSt z, (hCCopy z).map (Nat.clog 2))
def hKCopy (z : HIn) : List ℕ := (List.range z.2.1).map (kCopyAt (hKSt z))
def hCKSt (z : HIn) : HCK := (hKSt z, (hKCopy z).map (Nat.clog 2))
def hHPReqs (z : HIn) : List (ℕ × ℕ) := (List.range z.2.1).map (hpReqAt (hCKSt z))
def hPSt (z : HIn) : HP := (hCKSt z, (hHPReqs z).map powOne)
def hRun (z : HIn) : List Rat2 := (List.range z.2.1).map (hEntryAt (hPSt z))

def cWork (z : HIn) := 3 * z.2.1 + 4
instance : Growth cWork := by unfold cWork; infer_instance
noncomputable def cPass : VerifiedRegion (fun z : HIn => (z, (List.range z.2.1).map (cAt z))) :=
  verified_bounded(Algorithm.fillRows (fun z : HIn => z.2.1) cAt, cWork,
    fill_cost (fun z : HIn => z.2.1) cAt)

def cCopyWork (z : HC) := 3 * z.1.2.1 + 4
instance : Growth cCopyWork := by unfold cCopyWork; infer_instance
noncomputable def cCopyPass :
    VerifiedRegion (fun z : HC => (z, (List.range z.1.2.1).map (cCopyAt z))) :=
  verified_bounded(Algorithm.fillRows (fun z : HC => z.1.2.1) cCopyAt, cCopyWork,
    fill_cost (fun z : HC => z.1.2.1) cCopyAt)

def kCopyWork (z : HK) := 3 * z.1.1.2.1 + 4
instance : Growth kCopyWork := by unfold kCopyWork; infer_instance
noncomputable def kCopyPass :
    VerifiedRegion (fun z : HK => (z, (List.range z.1.1.2.1).map (kCopyAt z))) :=
  verified_bounded(Algorithm.fillRows (fun z : HK => z.1.1.2.1) kCopyAt, kCopyWork,
    fill_cost (fun z : HK => z.1.1.2.1) kCopyAt)

def hpReqWork (z : HCK) := 3 * z.1.1.1.2.1 + 4
instance : Growth hpReqWork := by unfold hpReqWork; infer_instance
noncomputable def hpReqPass :
    VerifiedRegion (fun z : HCK => (z, (List.range z.1.1.1.2.1).map (hpReqAt z))) :=
  verified_bounded(Algorithm.fillRows (fun z : HCK => z.1.1.1.2.1) hpReqAt, hpReqWork,
    fill_cost (fun z : HCK => z.1.1.1.2.1) hpReqAt)

def hEntryWork (z : HP) := 3 * z.1.1.1.1.2.1 + 4
instance : Growth hEntryWork := by unfold hEntryWork; infer_instance
noncomputable def hEntryPass :
    VerifiedRegion (fun z : HP => (z, (List.range z.1.1.1.1.2.1).map (hEntryAt z))) :=
  verified_bounded(Algorithm.fillRows (fun z : HP => z.1.1.1.1.2.1) hEntryAt, hEntryWork,
    fill_cost (fun z : HP => z.1.1.1.1.2.1) hEntryAt)

noncomputable def hRegion : VerifiedRegion (fun z : HIn => (z, hRun z)) :=
  ((((((((((((cPass.thenDo cCopyPass).thenDo (verified_action(swapCCopy))).thenDo
    (mapCLog.first HC)).thenDo (verified_action(unswapK))).thenDo kCopyPass).thenDo
    (verified_action(swapKCopy))).thenDo (mapCLog.first HK)).thenDo
    (verified_action(unswapCK))).thenDo hpReqPass).thenDo (verified_action(swapHPReq))).thenDo
    (mapPow.first HCK)).thenDo (verified_action(unswapHP))).thenDo hEntryPass |>.thenDo
    (verified_action(hOut)) |>.congr (fun _ => rfl)

theorem hRegion_cost (z : HIn) :
    hRegion.plan.cost z =
      cWork z + cCopyWork (hCSt z) + 1 + mapCLog.plan.cost (hCCopy z) + 1 +
        kCopyWork (hKSt z) + 1 + mapCLog.plan.cost (hKCopy z) + 1 +
        hpReqWork (hCKSt z) + 1 + mapPow.plan.cost (hHPReqs z) + 1 +
        hEntryWork (hPSt z) + 1 := rfl

/-! ## Correctness and bounds -/

private theorem hCCopy_eq (z : HIn) : hCCopy z = (hCSt z).2 := by
  dsimp only [hCCopy, hCSt, cCopyAt]
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.getElem_map, List.getElem_range]
  dsimp only [cCopyAt]
  rw [getD_range, if_pos (by simpa using hi)]

private theorem hKCopy_eq (z : HIn) : hKCopy z = (hKSt z).2 := by
  dsimp only [hKCopy, hKSt]
  apply List.ext_getElem
  · simp [hCCopy]
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hi ⊢
  dsimp only [kCopyAt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hCCopy, hi]), Option.getD_some,
    List.getElem_map]

theorem h_value (fuelH n : ℕ) (y : IVec) :
    (hRun (fuelH, n, y)).length = n ∧
    ∀ a : Fin n,
      0 < ((hRun (fuelH, n, y)).getD a.val ((0, 0), 1)).2 ∧
      decode ((hRun (fuelH, n, y)).getD a.val ((0, 0), 1)) = hClosed fuelH (y.vec n a) := by
  set z : HIn := (fuelH, n, y) with hz
  refine ⟨by simp [hRun, hz], fun a => ?_⟩
  have hget : (hRun z).getD a.val ((0, 0), 1) = hEntryAt (hPSt z) a.val := by
    dsimp only [hRun]; rw [show z.2.1 = n from rfl, getD_range, if_pos a.isLt]
  rw [hget]
  set ya := normR (y.2.getD a.val (0, 0), y.1) with hya
  have hya_pos : 0 < ya.2 := normR_pos _
  have hya_dec : decode ya = y.vec n a := decode_normR _
  have hc_get : (hCSt z).2.getD a.val 0 = (absP ya.1 + 2 * ya.2 - 1) / ya.2 := by
    dsimp only [hCSt]; rw [show z.2.1 = n from rfl, getD_range, if_pos a.isLt]; rfl
  set c := (absP ya.1 + 2 * ya.2 - 1) / ya.2 with hc_def
  have hc_eq : c = ⌈|y.vec n a| + 1⌉₊ := by
    have habs : |y.vec n a| + 1 = ((absP ya.1 + ya.2 : ℕ) : ℚ) / ya.2 := by
      rw [← hya_dec, decode_q', abs_div, Nat.abs_cast, ← absP_cast]
      have hd : (ya.2 : ℚ) ≠ 0 := by exact_mod_cast hya_pos.ne'
      push_cast; field_simp
    rw [habs, natCeil_div_eq _ _ hya_pos, hc_def]
    congr 1; omega
  have hc_pos : 0 < c := by
    rw [hc_def]
    exact Nat.div_pos (by omega) hya_pos
  have hk_get : (hKSt z).2.getD a.val 0 = Nat.clog 2 c := by
    dsimp only [hKSt]
    rw [hCCopy_eq, hCSt, List.map_map, show z.2.1 = n from rfl, getD_range, if_pos a.isLt]
    rfl
  set k := Nat.clog 2 c with hk_def
  have hck_get : (hCKSt z).2.getD a.val 0 = Nat.clog 2 k := by
    dsimp only [hCKSt]
    rw [hKCopy_eq, hKSt, hCCopy_eq, hCSt, List.map_map, List.map_map,
        show z.2.1 = n from rfl, getD_range, if_pos a.isLt]
    rfl
  have hhp_get : (hPSt z).2.getD a.val 0 = 2 ^ (k - 1) := by
    dsimp only [hPSt, hHPReqs]
    rw [List.map_map, show z.2.1 = n from rfl, getD_range, if_pos a.isLt]
    dsimp only [Function.comp_apply, powOne, hpReqAt]
    rw [show (hCKSt z).1 = hKSt z from rfl, show (hKSt z).1 = hCSt z from rfl, hk_get, hc_get]
    exact cappedPower_of_le (two_pow_pred_clog_le c hc_pos)
  dsimp only [hEntryAt]
  rw [show (hPSt z).1 = hCKSt z from rfl, show (hCKSt z).1 = hKSt z from rfl,
      show (hKSt z).1 = hCSt z from rfl, show (hCSt z).1 = z from rfl,
      show z.1 = fuelH from rfl, show z.2.2 = y from rfl, ← hya, hk_get, hck_get, hhp_get]
  have hhp_pos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hdp_pos : 0 < ya.2 * 2 ^ (k - 1) := Nat.mul_pos hya_pos hhp_pos
  have hnonneg : ya.1.2 ≤ ya.1.1 ↔ 0 ≤ y.vec n a := by
    rw [← hya_dec, decode_q']
    have hd : (0 : ℚ) < ya.2 := by exact_mod_cast hya_pos
    rw [div_nonneg_iff]
    constructor
    · intro h; exact Or.inl ⟨(q_nonneg_iff _).2 h, hd.le⟩
    · intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (q_nonneg_iff _).1 h1
      · linarith
  unfold hClosed hPos
  rw [← hc_eq, ← hk_def]
  by_cases hcap : Nat.clog 2 k ≤ fuelH
  · have hok : Nat.clog 2 k ≤ fuelH ∧ 0 < 2 ^ (k - 1) := ⟨hcap, hhp_pos⟩
    rw [if_pos hok, if_pos hok, if_pos hok, if_pos hcap]
    refine ⟨hdp_pos, ?_⟩
    have hval : ((absP ya.1 + ya.2 + ya.2 * 2 ^ (k - 1) * (k - 1) : ℕ) : ℚ) -
        ((ya.2 * 2 ^ (k - 1) : ℕ) : ℚ) =
        ((|y.vec n a| + 1) / 2 ^ (k - 1) + ((k - 1 : ℕ) : ℚ) - 1) *
          ((ya.2 * 2 ^ (k - 1) : ℕ) : ℚ) := by
      have habs : |y.vec n a| = (absP ya.1 : ℚ) / ya.2 := by
        rw [← hya_dec, decode_q', abs_div, Nat.abs_cast, ← absP_cast]
      have hd : (ya.2 : ℚ) ≠ 0 := by exact_mod_cast hya_pos.ne'
      have hp : ((2 : ℚ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [habs]
      push_cast
      field_simp
    have hdpq : ((ya.2 * 2 ^ (k - 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdp_pos.ne'
    by_cases hs : ya.1.2 ≤ ya.1.1
    · rw [if_pos hs, if_pos hs, if_pos (hnonneg.1 hs), decode_q, q, hval,
        mul_div_cancel_right₀ _ hdpq]
    · rw [if_neg hs, if_neg hs, if_neg (fun h => hs (hnonneg.2 h)), decode_q, q]
      have hneg : ((ya.2 * 2 ^ (k - 1) : ℕ) : ℚ) -
          ((absP ya.1 + ya.2 + ya.2 * 2 ^ (k - 1) * (k - 1) : ℕ) : ℚ) =
          -(((absP ya.1 + ya.2 + ya.2 * 2 ^ (k - 1) * (k - 1) : ℕ) : ℚ) -
            ((ya.2 * 2 ^ (k - 1) : ℕ) : ℚ)) := by ring
      rw [hneg, hval, neg_div, mul_div_cancel_right₀ _ hdpq, zero_sub]
  · have hok : ¬ (Nat.clog 2 k ≤ fuelH ∧ 0 < 2 ^ (k - 1)) := fun h => hcap h.1
    rw [if_neg hok, if_neg hok, if_neg hok, if_neg hcap]
    refine ⟨Nat.one_pos, ?_⟩
    rw [decode_q, q_zero, zero_div]
    split <;> simp

theorem h_fits_and_cost (fuelH n : ℕ) (y : IVec) (L : ℕ) (hy : y.Le L) :
    hRegion.plan.cost (fuelH, n, y) ≤ n * (6 * L + 90) + 80 ∧
    ∀ a ∈ hRun (fuelH, n, y), Fits a (3 * L + 6) := by
  set z : HIn := (fuelH, n, y) with hz
  have hya_fits : ∀ a, Fits (normR (y.2.getD a (0, 0), y.1)) L := fun a =>
    fits_normR ⟨getD_bound (fun p => magnitude p ≤ 2 ^ L) _ _ _ hy.2 (by simp [magnitude]), hy.1⟩
  have hc_le : ∀ c ∈ (hCSt z).2, c ≤ 2 ^ (L + 2) := by
    intro c hc
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
    dsimp only [cAt]
    set ya := normR (y.2.getD a (0, 0), y.1)
    have hf := hya_fits a
    have h1 : absP ya.1 ≤ 2 ^ L := (absP_le _).trans hf.num
    have h2 : (absP ya.1 + 2 * ya.2 - 1) / ya.2 ≤ 2 ^ L + 2 := by
      refine Nat.div_le_of_le_mul ?_
      have hpos : 1 ≤ ya.2 := normR_pos _
      have : ya.2 * (2 ^ L + 2) = ya.2 * 2 ^ L + 2 * ya.2 := by ring
      have : 2 ^ L ≤ ya.2 * 2 ^ L := Nat.le_mul_of_pos_left _ hpos
      omega
    have h3 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    omega
  have hk_le : ∀ k ∈ (hKSt z).2, k ≤ L + 2 := by
    intro k hk
    dsimp only [hKSt] at hk
    rw [hCCopy_eq] at hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
    exact Nat.clog_le_of_le_pow (hc_le c hc)
  have hclog_c : mapCLog.plan.cost (hCCopy z) ≤ n * (2 * L + 22) + 10 := by
    rw [hCCopy_eq]
    have h := mapCLog_cost (hCSt z).2 (2 * L + 10) (fun c hc => by
      unfold ceilLogWork
      have hlog := Nat.log_mono_right (b := 2) (hc_le c hc)
      rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hlog
      omega)
    have hlen : (hCSt z).2.length = n := by simp [hCSt, hz]
    rw [hlen] at h
    exact h
  have hclog_k : mapCLog.plan.cost (hKCopy z) ≤ n * (2 * L + 22) + 10 := by
    rw [hKCopy_eq]
    have h := mapCLog_cost (hKSt z).2 (2 * L + 10) (fun k hk => by
      unfold ceilLogWork
      have h1 : k ≤ 2 ^ (L + 2) := (hk_le k hk).trans ((add_two_le_two_pow_succ L).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
      have hlog := Nat.log_mono_right (b := 2) h1
      rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hlog
      omega)
    have hlen : (hKSt z).2.length = n := by simp [hKSt, hCCopy, hz]
    rw [hlen] at h
    exact h
  have hpow_c : mapPow.plan.cost (hHPReqs z) ≤ n * (2 * L + 21) + 10 := by
    have h := mapPow_cost (hHPReqs z) (2 * L + 9) (fun p hp => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
      unfold cappedDyadicWork hpReqAt
      dsimp only
      have hc : (hCSt z).2.getD a 0 ≤ 2 ^ (L + 2) :=
        getD_bound (fun c => c ≤ 2 ^ (L + 2)) _ _ _ hc_le (Nat.zero_le _)
      have hlog := Nat.log_mono_right (b := 2) hc
      rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hlog
      change 2 * (((hCSt z).2.getD a 0).log2 + 1) + 3 ≤ 2 * L + 9
      omega)
    have hlen : (hHPReqs z).length = n := by simp [hHPReqs, hz]
    rw [hlen] at h
    exact h
  constructor
  · rw [hRegion_cost]
    change (3 * n + 4) + (3 * n + 4) + 1 + mapCLog.plan.cost (hCCopy z) + 1 +
        (3 * n + 4) + 1 + mapCLog.plan.cost (hKCopy z) + 1 +
        (3 * n + 4) + 1 + mapPow.plan.cost (hHPReqs z) + 1 + (3 * n + 4) + 1 ≤
      n * (6 * L + 90) + 80
    nlinarith
  · intro r hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    dsimp only [hEntryAt]
    rw [show (hPSt z).1 = hCKSt z from rfl, show (hCKSt z).1 = hKSt z from rfl,
        show (hKSt z).1 = hCSt z from rfl, show (hCSt z).1 = z from rfl,
        show z.1 = fuelH from rfl, show z.2.2 = y from rfl]
    set ya := normR (y.2.getD a (0, 0), y.1)
    set k := (hKSt z).2.getD a 0
    set ck := (hCKSt z).2.getD a 0
    set hp := (hPSt z).2.getD a 0
    have hf := hya_fits a
    have hden : ya.2 ≤ 2 ^ L := hf.den
    have hhp_le : hp ≤ 2 ^ (L + 2) := by
      refine getD_bound (fun v => v ≤ 2 ^ (L + 2)) _ _ _ (fun v hv => ?_) (Nat.zero_le _)
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hv
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp'
      exact (cappedPower_le _ _).trans (getD_bound (fun c => c ≤ 2 ^ (L + 2)) _ _ _ hc_le
        (Nat.zero_le _))
    have hk_bound : k ≤ 2 ^ (L + 1) :=
      (getD_bound (fun v => v ≤ L + 2) _ _ _ hk_le (by omega)).trans (add_two_le_two_pow_succ L)
    have hdp : ya.2 * hp ≤ 2 ^ (2 * L + 2) := by
      rw [show 2 * L + 2 = L + (L + 2) by omega, pow_add]
      exact Nat.mul_le_mul hf.den hhp_le
    have hdp_big : ya.2 * hp ≤ 2 ^ (3 * L + 6) :=
      hdp.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hterm : ya.2 * hp * (k - 1) ≤ 2 ^ (3 * L + 3) := by
      rw [show 3 * L + 3 = (2 * L + 2) + (L + 1) by omega, pow_add]
      exact Nat.mul_le_mul hdp ((Nat.sub_le _ _).trans hk_bound)
    have habs : absP ya.1 ≤ 2 ^ L := (absP_le _).trans hf.num
    have hsum : absP ya.1 + ya.2 + ya.2 * hp * (k - 1) + ya.2 * hp ≤ 2 ^ (3 * L + 6) := by
      have p1 : 2 ^ L ≤ 2 ^ (3 * L + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have p2 : 2 ^ (2 * L + 2) ≤ 2 ^ (3 * L + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have p3 : 2 ^ (3 * L + 6) = 8 * 2 ^ (3 * L + 3) := by
        rw [show 3 * L + 6 = (3 * L + 3) + 3 by omega, pow_add]; ring
      omega
    by_cases hok : ck ≤ fuelH ∧ 0 < hp
    · rw [if_pos hok, if_pos hok, if_pos hok]
      refine ⟨?_, hdp_big⟩
      by_cases hs : ya.1.2 ≤ ya.1.1
      · rw [if_pos hs, if_pos hs]
        exact hsum
      · rw [if_neg hs, if_neg hs]
        change ya.2 * hp + (absP ya.1 + ya.2 + ya.2 * hp * (k - 1)) ≤ 2 ^ (3 * L + 6)
        omega
    · rw [if_neg hok, if_neg hok, if_neg hok]
      exact ⟨by simp [magnitude], Nat.one_le_two_pow⟩

end BlockFlow.Word.BlockStep.Region.Vectors
