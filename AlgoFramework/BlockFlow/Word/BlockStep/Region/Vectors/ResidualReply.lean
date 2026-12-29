import BlockFlow.Word.BlockStep.Region.Vectors.Finish
import BlockFlow.Word.BlockStep.Region.Vectors.Gate

/-! Scaling the evaluator reply by the block exponent `2 ^ E`, with `cappedPower`
so large exponents never produce large words. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio Engine.Library MachineKit.Control Finset
open Engine.RationalWords (encode decode)
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Floor division onto the grid `1 / P` -/

/-- The numerator of `gridQ P (decode a)` over denominator `P`, for `0 < a.2`. -/
def floorDiv (P : ℕ) (a : Rat2) : Parts :=
  (if a.1.2 ≤ a.1.1 then P * (a.1.1 - a.1.2) / a.2 else 0,
   if a.1.2 ≤ a.1.1 then 0 else (P * (a.1.2 - a.1.1) + a.2 - 1) / a.2)

theorem decode_floorDiv (P : ℕ) {a : Rat2} (ha : 0 < a.2) :
    decode (floorDiv P a, P) = gridQ P (decode a) := by
  by_cases hP : P = 0
  · subst hP; rw [decode_q]; simp [gridQ]
  · unfold gridQ
    rw [decode_q]
    congr 1
    have hd : (0 : ℚ) < a.2 := by exact_mod_cast ha
    unfold floorDiv
    by_cases h : a.1.2 ≤ a.1.1
    · rw [if_pos h, if_pos h, q_nat]
      set m := P * (a.1.1 - a.1.2) with hm
      have hval : (P : ℚ) * decode a = (m : ℚ) / a.2 := by
        rw [decode_q', q, hm, Nat.cast_mul, Nat.cast_sub h]
        ring
      rw [hval]
      have hfl : ⌊(m : ℚ) / a.2⌋ = ((m / a.2 : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff]
        have h1 : (m / a.2) * a.2 ≤ m := Nat.div_mul_le_self m a.2
        have h2 : m < (m / a.2 + 1) * a.2 := by
          have := Nat.lt_mul_div_succ m ha; linarith
        refine ⟨(le_div_iff₀ hd).2 (by exact_mod_cast h1),
                (div_lt_iff₀ hd).2 (by exact_mod_cast h2)⟩
      rw [hfl]
      exact_mod_cast rfl
    · rw [if_neg h, if_neg h, q_neg]
      have hlt : a.1.1 ≤ a.1.2 := by omega
      set m := P * (a.1.2 - a.1.1) with hm
      set k := (m + a.2 - 1) / a.2 with hk
      have hval : (P : ℚ) * decode a = -((m : ℚ) / a.2) := by
        rw [decode_q', q, hm, Nat.cast_mul, Nat.cast_sub hlt]
        ring
      rw [hval]
      have hfl : ⌊-((m : ℚ) / a.2)⌋ = -((k : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff]
        have h1 : k * a.2 ≤ m + a.2 - 1 := Nat.div_mul_le_self (m + a.2 - 1) a.2
        have h2 : m + a.2 - 1 < (k + 1) * a.2 := by
          have := Nat.lt_mul_div_succ (m + a.2 - 1) ha
          rw [Nat.mul_comm] at this
          exact this
        rw [Nat.succ_mul] at h2
        have hn1 : m ≤ k * a.2 := by omega
        have hq1 : (m : ℚ) ≤ (k : ℚ) * a.2 := by exact_mod_cast hn1
        have hq1' : (k : ℚ) * a.2 ≤ (m : ℚ) + a.2 - 1 := by
          have : (k * a.2 : ℕ) ≤ m + a.2 - 1 := h1
          have hcast : ((k * a.2 : ℕ) : ℚ) ≤ ((m + a.2 - 1 : ℕ) : ℚ) := by exact_mod_cast this
          have hsub : ((m + a.2 - 1 : ℕ) : ℚ) = (m : ℚ) + a.2 - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          rw [hsub, Nat.cast_mul] at hcast
          exact hcast
        have hq2 : ((k : ℚ) - 1) * a.2 < (m : ℚ) := by linarith
        constructor
        · push_cast
          have := (div_le_iff₀ hd).2 hq1
          linarith
        · push_cast
          have := (lt_div_iff₀ hd).2 hq2
          linarith
      rw [hfl]
      push_cast
      rfl

theorem magnitude_floorDiv_of_absP (P K : ℕ) {a : Rat2} (ha : 0 < a.2)
    (hb : absP a.1 ≤ K * a.2) :
    magnitude (floorDiv P a) ≤ P * K + 1 := by
  unfold floorDiv magnitude absP at *
  split
  · rename_i h
    rw [add_zero]
    have h1 : P * (a.1.1 - a.1.2) / a.2 ≤ P * K := by
      refine Nat.div_le_of_le_mul ?_
      have : a.1.1 - a.1.2 ≤ K * a.2 := by omega
      calc P * (a.1.1 - a.1.2) ≤ P * (K * a.2) := Nat.mul_le_mul_left P this
        _ = a.2 * (P * K) := by ring
    omega
  · rename_i h
    rw [zero_add]
    refine Nat.div_le_of_le_mul ?_
    have : a.1.2 - a.1.1 ≤ K * a.2 := by omega
    have h1 : P * (a.1.2 - a.1.1) ≤ a.2 * (P * K) := by
      calc P * (a.1.2 - a.1.1) ≤ P * (K * a.2) := Nat.mul_le_mul_left P this
        _ = a.2 * (P * K) := by ring
    have h2 : a.2 * (P * K + 1) = a.2 * (P * K) + a.2 := by ring
    omega

theorem magnitude_floorDiv (P : ℕ) {a : Rat2} (ha : 0 < a.2) :
    magnitude (floorDiv P a) ≤ P * magnitude a.1 + 1 := by
  refine magnitude_floorDiv_of_absP P (magnitude a.1) ha ?_
  calc absP a.1 ≤ magnitude a.1 := absP_le a.1
    _ = magnitude a.1 * 1 := (Nat.mul_one _).symm
    _ ≤ magnitude a.1 * a.2 := Nat.mul_le_mul_left _ ha

/-! ## Reply scaling passes -/

abbrev ReplyIn := Packet × Physical.Answer
/-- Input, size `l`, `loads`, `S`, `P`, `M`. -/
abbrev ReplyEnv := ReplyIn × ℕ × ℕ × ℕ × ℕ × ℕ
/-- With block exponent `e`. -/
abbrev ReplyExp := ReplyEnv × ℕ
/-- With `pM = cappedPower e (M + 1)` and `σR`. -/
abbrev ReplySig := ReplyExp × ℕ × Rat2
/-- With capped powers `pds`. -/
abbrev ReplyPow := ReplySig × List ℕ
/-- With unreduced scaled entries before clamp. -/
abbrev ReplyRaw := ReplyPow × List Rat2
/-- With clamped entries. -/
abbrev ReplyCl := ReplyRaw × List Rat2

def replyEnv (z : ReplyIn) : ReplyEnv :=
  (z, z.1.2.length, z.1.1.1.2, z.1.1.2.1.2.1, z.1.1.2.2.2.1.1, z.1.1.2.2.2.1.2.1)

def expStep (e : ReplyEnv) (m : ℕ) (j : ℕ) : ℕ :=
  let w := e.1.2.2.getD j default
  max m (if w.2.2 = 0 then 0 else w.2.1.1 - w.2.1.2)

def seedExp (e : ReplyEnv) : ReplyEnv × ℕ := (e, 0)

def expMask (z : ReplyEnv × ℕ) : ReplyExp :=
  (z.1, if z.1.2.2.1 = 0 ∨ z.1.2.1 = 0 then 0 else z.2)

def prepSigPow (e : ReplyExp) : (ℕ × ℕ) × ReplyExp :=
  ((e.2, e.1.2.2.2.2.2 + 1), e)

def makeSig (z : ℕ × ReplyExp) : ReplySig :=
  let pM := z.1
  let M := z.2.1.2.2.2.2.2
  (z.2, pM, ((if pM ≤ M then 1 else 0, 0), if pM ≤ M then pM else 1))

def powReqAt (s : ReplySig) (j : ℕ) : ℕ × ℕ :=
  let w := s.1.1.1.2.2.getD j default
  (s.1.2 + w.2.1.2 - w.2.1.1, w.2.2 * s.1.1.2.2.2.2.1 + 1)

def swapPowReq (z : ReplySig × List (ℕ × ℕ)) : List (ℕ × ℕ) × ReplySig := (z.2, z.1)
def unswapPow (z : List ℕ × ReplySig) : ReplyPow := (z.2, z.1)

def costRawAt (s : ReplyPow) (j : ℕ) : Rat2 :=
  let e := s.1.1.1
  let w := e.1.2.2.getD j default
  let pd := s.2.getD j 0
  let l := e.2.1
  let loads := e.2.2.1
  let S := e.2.2.2.1
  let P := e.2.2.2.2.1
  let skip := loads = 0 ∨ l = 0 ∨ w.2.2 = 0 ∨ S = 0 ∨ P = 0 ∨ w.2.2 * P < pd
  ((if skip then 0 else if w.1 = 0 then w.2.2 else 0,
    if skip then 0 else if w.1 = 0 then 0 else w.2.2),
   if skip then 1 else S * pd)

def costClampAt (s : ReplyRaw) (j : ℕ) : Rat2 :=
  clampR 2 (s.2.getD j ((0, 0), 1))

def costEntryAt (s : ReplyCl) (j : ℕ) : Rat2 :=
  let p := s.1.1
  let e := p.1.1.1
  let w := e.1.2.2.getD j default
  let pd := p.2.getD j 0
  let cl := s.2.getD j ((0, 0), 1)
  let l := e.2.1
  let loads := e.2.2.1
  let S := e.2.2.2.1
  let P := e.2.2.2.2.1
  let zero := loads = 0 ∨ l = 0 ∨ w.2.2 = 0 ∨ S = 0 ∨ P = 0
  let tiny := w.2.2 * P < pd
  let fl := floorDiv P cl
  ((if zero then 0 else if tiny then 0 else fl.1,
    if zero then 0 else if tiny then (if w.1 = 0 then 0 else 1) else fl.2),
   if zero then 1 else P)

def replyOut (z : ReplyCl × List Rat2) : ReplyIn × (ℕ × Rat2 × List Rat2) :=
  (z.1.1.1.1.1.1.1, (z.1.1.1.1.2.1, z.1.1.1.1.2.2, z.2))

def replyExpSt (z : ReplyIn) : ReplyExp :=
  let e := replyEnv z
  expMask (e, (List.range e.2.1).foldl (expStep e) 0)

def replySigSt (z : ReplyIn) : ReplySig :=
  let rx := replyExpSt z
  makeSig (cappedPower rx.2 (rx.1.2.2.2.2.2 + 1), rx)

def replyPowReqs (z : ReplyIn) : List (ℕ × ℕ) :=
  let rs := replySigSt z
  (List.range rs.1.1.2.1).map (powReqAt rs)

def replyPowSt (z : ReplyIn) : ReplyPow :=
  (replySigSt z, (replyPowReqs z).map powOne)

def replyRawSt (z : ReplyIn) : ReplyRaw :=
  let rp := replyPowSt z
  (rp, (List.range rp.1.1.1.2.1).map (costRawAt rp))

def replyClSt (z : ReplyIn) : ReplyCl :=
  let rr := replyRawSt z
  (rr, (List.range rr.1.1.1.1.2.1).map (costClampAt rr))

def replyRun (z : ReplyIn) : ℕ × Rat2 × List Rat2 :=
  let rc := replyClSt z
  (replyOut (rc, (List.range rc.1.1.1.1.1.2.1).map (costEntryAt rc))).2

def expWork (x : ReplyEnv × ℕ) := 4 * x.1.2.1 + 3
instance : Growth expWork := by unfold expWork; infer_instance
noncomputable def expPass :
    VerifiedRegion (fun x : ReplyEnv × ℕ =>
      (x.1, (List.range x.1.2.1).foldl (expStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun e : ReplyEnv => e.2.1) expStep, expWork,
    foldPlan_cost (fun e : ReplyEnv => e.2.1) expStep)

def powReqWork (s : ReplySig) := 3 * s.1.1.2.1 + 4
instance : Growth powReqWork := by unfold powReqWork; infer_instance
noncomputable def powReqPass :
    VerifiedRegion (fun s : ReplySig => (s, (List.range s.1.1.2.1).map (powReqAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ReplySig => s.1.1.2.1) powReqAt, powReqWork,
    fill_cost (fun s : ReplySig => s.1.1.2.1) powReqAt)

def costRawWork (s : ReplyPow) := 3 * s.1.1.1.2.1 + 4
instance : Growth costRawWork := by unfold costRawWork; infer_instance
noncomputable def costRawPass :
    VerifiedRegion (fun s : ReplyPow => (s, (List.range s.1.1.1.2.1).map (costRawAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ReplyPow => s.1.1.1.2.1) costRawAt, costRawWork,
    fill_cost (fun s : ReplyPow => s.1.1.1.2.1) costRawAt)

def costClampWork (s : ReplyRaw) := 3 * s.1.1.1.1.2.1 + 4
instance : Growth costClampWork := by unfold costClampWork; infer_instance
noncomputable def costClampPass :
    VerifiedRegion (fun s : ReplyRaw => (s, (List.range s.1.1.1.1.2.1).map (costClampAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ReplyRaw => s.1.1.1.1.2.1) costClampAt,
    costClampWork, fill_cost (fun s : ReplyRaw => s.1.1.1.1.2.1) costClampAt)

def costEntryWork (s : ReplyCl) := 3 * s.1.1.1.1.1.2.1 + 4
instance : Growth costEntryWork := by unfold costEntryWork; infer_instance
noncomputable def costEntryPass :
    VerifiedRegion (fun s : ReplyCl => (s, (List.range s.1.1.1.1.1.2.1).map (costEntryAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ReplyCl => s.1.1.1.1.1.2.1) costEntryAt,
    costEntryWork, fill_cost (fun s : ReplyCl => s.1.1.1.1.1.2.1) costEntryAt)

noncomputable def replyRegion : VerifiedRegion (fun z : ReplyIn => (z, replyRun z)) :=
  ((((((((((((((verified_action(replyEnv)).thenDo (verified_action(seedExp))).thenDo expPass).thenDo
    (verified_action(expMask))).thenDo (verified_action(prepSigPow))).thenDo
    (cappedDyadicRegion.first ReplyExp)).thenDo (verified_action(makeSig))).thenDo
    powReqPass).thenDo (verified_action(swapPowReq))).thenDo (mapPow.first ReplySig)).thenDo
    (verified_action(unswapPow))).thenDo costRawPass).thenDo costClampPass).thenDo
    costEntryPass).thenDo (verified_action(replyOut)) |>.congr (fun _ => rfl)

theorem replyRegion_cost (z : ReplyIn) :
    replyRegion.plan.cost z =
      1 + 1 + expWork (replyEnv z, 0) + 1 + 1 +
        cappedDyadicWork ((replyExpSt z).2, z.1.M + 1) + 1 +
        powReqWork (replySigSt z) + 1 + mapPow.plan.cost (replyPowReqs z) + 1 +
        costRawWork (replyPowSt z) + costClampWork (replyRawSt z) +
        costEntryWork (replyClSt z) + 1 := rfl

/-! ## Correctness and bounds -/

private theorem replyExp_toNat (w : SignedWords) :
    (replyExp w).toNat = if w.2.2 = 0 then 0 else w.2.1.1 - w.2.1.2 := by
  unfold replyExp
  split
  · rfl
  · unfold FixedGrid.integer
    omega

private theorem blockExp_eq_foldl (l : ℕ) (ys : List SignedWords) :
    (List.range l).foldl
      (fun m j => max m (let w := ys.getD j default; if w.2.2 = 0 then 0 else w.2.1.1 - w.2.1.2))
      0 = blockExp l ys := by
  rw [max_foldl]
  unfold blockExp
  have h : (range l).sup (fun j => let w := ys.getD j default;
      if w.2.2 = 0 then 0 else w.2.1.1 - w.2.1.2) =
      univ.sup (fun j : Fin l => (replyExp (ys.getD j.val default)).toNat) := by
    apply le_antisymm
    · refine Finset.sup_le (fun j hj => ?_)
      rw [mem_range] at hj
      rw [← replyExp_toNat]
      exact Finset.le_sup (f := fun i : Fin l => (replyExp (ys.getD i.val default)).toNat)
        (mem_univ ⟨j, hj⟩)
    · refine Finset.sup_le (fun j _ => ?_)
      rw [replyExp_toNat]
      exact Finset.le_sup (f := fun i => let w := ys.getD i default;
        if w.2.2 = 0 then 0 else w.2.1.1 - w.2.1.2) (mem_range.2 j.isLt)
  exact h

theorem reply_value (x : Packet) (reply : Physical.Answer) :
    let out := replyRun (x, reply)
    let r := replyOf x reply
    let σ := blockScale x.M r.1
    (out.1 ≤ x.M ↔ σ ≠ 0) ∧
    0 < out.2.1.2 ∧
    decode out.2.1 = σ ∧
    out.2.2.length = x.size ∧
    (∀ j : Fin x.size,
      0 < (out.2.2.getD j.val ((0, 0), 1)).2 ∧
      decode (out.2.2.getD j.val ((0, 0), 1)) = r.2 j) := by
  set z : ReplyIn := (x, reply) with hz
  have hexp : (replyExpSt z).2 = (replyOf x reply).1 := by
    unfold replyExpSt expMask replyEnv replyOf
    dsimp only [hz]
    by_cases h : x.loads ≠ 0 ∧ 0 < x.size
    · have h' : ¬ (x.loads = 0 ∨ x.size = 0) := by omega
      rw [if_pos h]
      change (if x.loads = 0 ∨ x.size = 0 then 0 else _) = blockExp x.size reply.2
      rw [if_neg h']
      exact blockExp_eq_foldl x.size reply.2
    · have h' : x.loads = 0 ∨ x.size = 0 := by omega
      rw [if_neg h]
      change (if x.loads = 0 ∨ x.size = 0 then 0 else _) = 0
      rw [if_pos h']
  set E := (replyOf x reply).1 with hE
  have hpM : (replyRun z).1 = cappedPower E (x.M + 1) := by
    dsimp only [replyRun, replyOut, replyClSt, replyRawSt, replyPowSt, replySigSt, makeSig]
    rw [hexp]; rfl
  have hle_iff : cappedPower E (x.M + 1) ≤ x.M ↔ 2 ^ E ≤ x.M := by
    unfold cappedPower
    omega
  have hsig_pos : 0 < (replyRun z).2.1.2 := by
    dsimp only [replyRun, replyOut, replyClSt, replyRawSt, replyPowSt, replySigSt, makeSig]
    rw [hexp]
    change 0 < if cappedPower E (x.M + 1) ≤ x.M then cappedPower E (x.M + 1) else 1
    split
    · rename_i h
      rw [cappedPower_of_le (by have := hle_iff.1 h; omega)]
      exact Nat.two_pow_pos E
    · exact Nat.one_pos
  have hsig_dec : decode (replyRun z).2.1 = blockScale x.M E := by
    dsimp only [replyRun, replyOut, replyClSt, replyRawSt, replyPowSt, replySigSt, makeSig]
    rw [hexp]
    change decode ((if cappedPower E (x.M + 1) ≤ x.M then 1 else 0, 0),
      if cappedPower E (x.M + 1) ≤ x.M then cappedPower E (x.M + 1) else 1) = blockScale x.M E
    unfold blockScale
    by_cases h : 2 ^ E ≤ x.M
    · have hc : cappedPower E (x.M + 1) ≤ x.M := hle_iff.2 h
      rw [if_pos hc, if_pos hc, if_pos h, cappedPower_of_le (by omega), decode_q, q_nat]
      simp [one_div]
    · have hc : ¬ cappedPower E (x.M + 1) ≤ x.M := fun h' => h (hle_iff.1 h')
      rw [if_neg hc, if_neg hc, if_neg h, decode_q]; simp
  have hsig_ne : (replyRun z).1 ≤ x.M ↔ blockScale x.M E ≠ 0 := by
    rw [hpM, hle_iff]
    unfold blockScale
    by_cases h : 2 ^ E ≤ x.M
    · simp only [h, ↓reduceIte, true_iff]
      exact inv_ne_zero (pow_ne_zero _ two_ne_zero)
    · simp [h]
  have hlen : (replyRun z).2.2.length = x.size := by
    simp [replyRun, replyOut, replyClSt, replyRawSt, replyPowSt, replySigSt, replyExpSt,
      replyEnv, makeSig, expMask, Packet.size, hz]
  refine ⟨hsig_ne, hsig_pos, hsig_dec, hlen, fun j => ?_⟩
  have hget : (replyRun z).2.2.getD j.val ((0, 0), 1) = costEntryAt (replyClSt z) j.val := by
    dsimp only [replyRun, replyOut]
    rw [show (replyClSt z).1.1.1.1.1.2.1 = x.size from rfl, getD_range, if_pos j.isLt]
  rw [hget]
  set w := reply.2.getD j.val default with hw
  have hpd : (replyPowSt z).2.getD j.val 0 =
      cappedPower (E + w.2.1.2 - w.2.1.1) (w.2.2 * x.P + 1) := by
    dsimp only [replyPowSt, replyPowReqs]
    rw [List.map_map, show (replySigSt z).1.1.2.1 = x.size from rfl, getD_range, if_pos j.isLt]
    dsimp only [Function.comp_apply, powOne, powReqAt]
    rw [show (replySigSt z).1.2 = E from hexp]
    rfl
  have hraw : (replyRawSt z).2.getD j.val ((0, 0), 1) = costRawAt (replyPowSt z) j.val := by
    dsimp only [replyRawSt]
    rw [show (replyPowSt z).1.1.1.2.1 = x.size from rfl, getD_range, if_pos j.isLt]
  have hcl : (replyClSt z).2.getD j.val ((0, 0), 1) = costClampAt (replyRawSt z) j.val := by
    dsimp only [replyClSt]
    rw [show (replyRawSt z).1.1.1.1.2.1 = x.size from rfl, getD_range, if_pos j.isLt]
  dsimp only [costEntryAt]
  rw [show (replyClSt z).1.1 = replyPowSt z from rfl,
      show (replyPowSt z).1.1.1 = replyEnv z from rfl,
      show (replyEnv z).1 = (x, reply) from rfl,
      show (replyEnv z).2.1 = x.size from rfl,
      show (replyEnv z).2.2.1 = x.loads from rfl,
      show (replyEnv z).2.2.2.1 = x.scaleWord from rfl,
      show (replyEnv z).2.2.2.2.1 = x.P from rfl, ← hw, hpd, hcl]
  by_cases hact : x.loads ≠ 0 ∧ 0 < x.size
  · have hE_eq : E = blockExp x.size reply.2 := by
      rw [hE]; unfold replyOf; rw [if_pos hact]
    by_cases hzero : x.loads = 0 ∨ x.size = 0 ∨ w.2.2 = 0 ∨ x.scaleWord = 0 ∨ x.P = 0
    · rw [if_pos hzero, if_pos hzero, if_pos hzero]
      refine ⟨Nat.one_pos, ?_⟩
      rw [decode_q, q_zero, zero_div]
      unfold replyOf
      rw [if_pos hact]
      dsimp only
      rw [← hw, ← hE_eq]
      have hz' : w.2.2 = 0 ∨ x.scaleWord = 0 ∨ x.P = 0 := by omega
      have hsc : scaledEntry x.scaleWord x.P E w = 0 := by
        unfold scaledEntry
        rcases hz' with hm | hS | hP
        · simp [replyValue, hm, clampQ, gridQ]
        · simp [replyValue, hS, clampQ, gridQ]
        · simp [hP, gridQ]
      exact hsc.symm
    · rw [if_neg hzero, if_neg hzero, if_neg hzero]
      have hm : w.2.2 ≠ 0 := by omega
      have hS : x.scaleWord ≠ 0 := by omega
      have hP : x.P ≠ 0 := by omega
      refine ⟨Nat.pos_of_ne_zero hP, ?_⟩
      have hle : integer w.2.1 ≤ (E : ℤ) := by
        have := replyExp_le_blockExp reply.2 j
        rw [← hE_eq] at this
        unfold replyExp at this
        rw [← hw, if_neg hm] at this
        exact this
      set d := E + w.2.1.2 - w.2.1.1 with hd_def
      have hd_eq : integer w.2.1 = (E : ℤ) - d := by
        unfold FixedGrid.integer at hle ⊢
        omega
      have hsc := scaledEntry_closed x.scaleWord x.P E w d hd_eq
      have hnot0 : ¬ (w.2.2 = 0 ∨ x.scaleWord = 0 ∨ x.P = 0) := by omega
      rw [if_neg hnot0] at hsc
      have hlt_iff : w.2.2 * x.P < cappedPower d (w.2.2 * x.P + 1) ↔
          Nat.log2 (w.2.2 * x.P) < d := by
        rw [Nat.log2_lt (Nat.mul_ne_zero hm hP)]
        unfold cappedPower
        omega
      unfold replyOf
      rw [if_pos hact]
      dsimp only
      rw [← hw, ← hE_eq, hsc]
      by_cases htiny : w.2.2 * x.P < cappedPower d (w.2.2 * x.P + 1)
      · rw [if_pos htiny, if_pos htiny, if_pos (hlt_iff.1 htiny)]
        by_cases hs : w.1 = 0
        · rw [if_pos hs, if_pos hs, decode_q]; simp
        · rw [if_neg hs, if_neg hs, decode_q]; simp [neg_div]
      · rw [if_neg htiny, if_neg htiny, if_neg (fun h' => htiny (hlt_iff.2 h'))]
        have hpow_le : 2 ^ d ≤ w.2.2 * x.P := by
          have := mt hlt_iff.2 htiny
          rw [Nat.log2_lt (Nat.mul_ne_zero hm hP)] at this
          omega
        have hpd_eq : cappedPower d (w.2.2 * x.P + 1) = 2 ^ d :=
          cappedPower_of_le (by omega)
        have hraw_eq : costRawAt (replyPowSt z) j.val =
            ((if w.1 = 0 then w.2.2 else 0, if w.1 = 0 then 0 else w.2.2),
             x.scaleWord * 2 ^ d) := by
          dsimp only [costRawAt]
          rw [show (replyPowSt z).1.1.1 = replyEnv z from rfl,
              show (replyEnv z).1 = (x, reply) from rfl,
              show (replyEnv z).2.1 = x.size from rfl,
              show (replyEnv z).2.2.1 = x.loads from rfl,
              show (replyEnv z).2.2.2.1 = x.scaleWord from rfl,
              show (replyEnv z).2.2.2.2.1 = x.P from rfl, ← hw, hpd]
          have hnskip : ¬ (x.loads = 0 ∨ x.size = 0 ∨ w.2.2 = 0 ∨ x.scaleWord = 0 ∨ x.P = 0 ∨
              w.2.2 * x.P < cappedPower d (w.2.2 * x.P + 1)) := by omega
          rw [if_neg hnskip, if_neg hnskip, if_neg hnskip, hpd_eq]
        have hraw_pos : 0 < (costRawAt (replyPowSt z) j.val).2 := by
          rw [hraw_eq]; exact Nat.mul_pos (Nat.pos_of_ne_zero hS) (Nat.two_pow_pos d)
        dsimp only [costClampAt]
        rw [hraw, decode_floorDiv x.P (clampR_pos 2 hraw_pos), decode_clampR 2 hraw_pos, hraw_eq]
        congr 2
        rw [decode_q']
        by_cases hs : w.1 = 0
        · rw [if_pos hs, if_pos hs, if_pos hs, q_nat]
          push_cast; ring
        · rw [if_neg hs, if_neg hs, if_neg hs, q_neg]
          push_cast; ring
  · have hzero : x.loads = 0 ∨ x.size = 0 ∨ w.2.2 = 0 ∨ x.scaleWord = 0 ∨ x.P = 0 := by omega
    rw [if_pos hzero, if_pos hzero, if_pos hzero]
    refine ⟨Nat.one_pos, ?_⟩
    rw [decode_q, q_zero, zero_div]
    unfold replyOf
    rw [if_neg hact]

theorem reply_fits (x : Packet) (reply : Physical.Answer) (w : ℕ) (hx : x.Bounded w) :
    Fits (replyRun (x, reply)).2.1 w ∧
    ∀ a ∈ (replyRun (x, reply)).2.2, Fits a (w + 2) := by
  have hM : x.M ≤ 2 ^ w := hx.nat x.M (by simp)
  have hP : x.P ≤ 2 ^ w := hx.nat x.P (by simp)
  constructor
  · dsimp only [replyRun, replyOut, replyClSt, replyRawSt, replyPowSt, replySigSt, makeSig]
    refine ⟨?_, ?_⟩
    · change magnitude (if _ then 1 else 0, 0) ≤ 2 ^ w
      split
      · simp only [magnitude, add_zero]; exact Nat.one_le_two_pow
      · simp [magnitude]
    · change (if cappedPower (replyExpSt (x, reply)).2 (x.M + 1) ≤ x.M then
        cappedPower (replyExpSt (x, reply)).2 (x.M + 1) else 1) ≤ 2 ^ w
      split
      · rename_i h; exact h.trans hM
      · exact Nat.one_le_two_pow
  · intro a ha
    dsimp only [replyRun, replyOut] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    have hj' : j < x.size := hj
    have hcl : (replyClSt (x, reply)).2.getD j ((0, 0), 1) =
        clampR 2 ((replyRawSt (x, reply)).2.getD j ((0, 0), 1)) := by
      dsimp only [replyClSt]
      rw [show (replyRawSt (x, reply)).1.1.1.1.2.1 = x.size from rfl, getD_range, if_pos hj']
      rfl
    have hraw_pos : 0 < ((replyRawSt (x, reply)).2.getD j ((0, 0), 1)).2 := by
      dsimp only [replyRawSt]
      rw [show (replyPowSt (x, reply)).1.1.1.2.1 = x.size from rfl, getD_range, if_pos hj']
      dsimp only [costRawAt]
      split
      · exact Nat.one_pos
      · rename_i h
        have hpd : (replyPowSt (x, reply)).2.getD j 0 =
            cappedPower ((replyExpSt (x, reply)).2 + (reply.2.getD j default).2.1.2 -
              (reply.2.getD j default).2.1.1)
              ((reply.2.getD j default).2.2 * x.P + 1) := by
          dsimp only [replyPowSt, replyPowReqs]
          rw [List.map_map, show (replySigSt (x, reply)).1.1.2.1 = x.size from rfl,
              getD_range, if_pos hj']
          rfl
        have hS : 0 < x.scaleWord :=
          Nat.pos_of_ne_zero (fun h0 => h (Or.inr (Or.inr (Or.inr (Or.inl h0)))))
        have hpd_pos : 0 < (replyPowSt (x, reply)).2.getD j 0 := by
          rw [hpd]
          unfold cappedPower
          exact lt_min (Nat.succ_pos _) (Nat.two_pow_pos _)
        exact Nat.mul_pos hS hpd_pos
    dsimp only [costEntryAt]
    rw [hcl]
    set zero := (replyClSt (x, reply)).1.1.1.1.1.2.2.1 = 0 ∨
      (replyClSt (x, reply)).1.1.1.1.1.2.1 = 0 ∨
      ((replyClSt (x, reply)).1.1.1.1.1.1.2.2.getD j default).2.2 = 0 ∨
      (replyClSt (x, reply)).1.1.1.1.1.2.2.2.1 = 0 ∨
      (replyClSt (x, reply)).1.1.1.1.1.2.2.2.2.1 = 0
    have hP2 : x.P ≤ 2 ^ (w + 2) := hP.trans (Nat.pow_le_pow_right (by omega) (by omega))
    by_cases hz : zero
    · rw [if_pos hz, if_pos hz, if_pos hz]
      exact ⟨by simp [magnitude], Nat.one_le_two_pow⟩
    · rw [if_neg hz, if_neg hz, if_neg hz]
      refine ⟨?_, hP2⟩
      split
      · simp only [magnitude, zero_add]
        split
        · exact Nat.zero_le _
        · exact Nat.one_le_two_pow
      · have hfl := magnitude_floorDiv_of_absP x.P 2 (clampR_pos 2 hraw_pos)
          (clampR_bound 2 hraw_pos)
        change magnitude (floorDiv x.P _) ≤ 2 ^ (w + 2)
        refine hfl.trans ?_
        have hpow : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add]; ring
        have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        omega

theorem reply_cost (x : Packet) (reply : Physical.Answer) (w L : ℕ)
    (hx : x.Bounded w) (hr : ReplyLe L reply) :
    replyRegion.plan.cost (x, reply) ≤ 50 * (x.size + 3) * widthAt x w L := by
  set W := widthAt x w L with hW
  have hW1 : w + L + 1 ≤ W := by
    have := Nat.zero_le (2 ^ x.fuelH); rw [hW]; unfold widthAt; omega
  have hM : x.M ≤ 2 ^ w := hx.nat x.M (by simp)
  have hP : x.P ≤ 2 ^ w := hx.nat x.P (by simp)
  have hMlog : (x.M + 1).log2 ≤ w + 1 := by
    have h1 : x.M + 1 ≤ 2 ^ (w + 1) := by
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; rw [pow_succ]; omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at h2
    exact h2
  have hsig_cost : cappedDyadicWork ((replyExpSt (x, reply)).2, x.M + 1) ≤ 2 * W + 5 := by
    unfold cappedDyadicWork
    dsimp only
    omega
  have hpow_cost : mapPow.plan.cost (replyPowReqs (x, reply)) ≤ x.size * (2 * W + 19) + 10 := by
    have h := mapPow_cost (replyPowReqs (x, reply)) (2 * W + 7) (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      unfold cappedDyadicWork powReqAt
      dsimp only
      have hm : (reply.2.getD j default).2.2 ≤ 2 ^ L :=
        getD_bound (fun sw : SignedWords => sw.2.2 ≤ 2 ^ L) reply.2 j default hr (Nat.zero_le _)
      have hcap : (reply.2.getD j default).2.2 * x.P + 1 ≤ 2 ^ (w + L + 1) := by
        have hmul : (reply.2.getD j default).2.2 * x.P ≤ 2 ^ (w + L) := by
          rw [Nat.add_comm w L, pow_add]; exact Nat.mul_le_mul hm hP
        have h1 : 1 ≤ 2 ^ (w + L) := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have hlog := Nat.log_mono_right (b := 2) hcap
      rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hlog
      change 2 * (((reply.2.getD j default).2.2 * x.P + 1).log2 + 1) + 3 ≤ 2 * W + 7
      omega)
    have hlen : (replyPowReqs (x, reply)).length = x.size := by
      simp [replyPowReqs, replySigSt, replyExpSt, replyEnv, makeSig, expMask, Packet.size]
    rw [hlen] at h
    exact h
  rw [replyRegion_cost]
  change 1 + 1 + (4 * x.size + 3) + 1 + 1 + cappedDyadicWork ((replyExpSt (x, reply)).2, x.M + 1) +
      1 + (3 * x.size + 4) + 1 + mapPow.plan.cost (replyPowReqs (x, reply)) + 1 +
      (3 * x.size + 4) + (3 * x.size + 4) + (3 * x.size + 4) + 1 ≤ 50 * (x.size + 3) * W
  have h1 : 1 ≤ W := by omega
  nlinarith

end BlockFlow.Word.BlockStep.Region.Vectors
