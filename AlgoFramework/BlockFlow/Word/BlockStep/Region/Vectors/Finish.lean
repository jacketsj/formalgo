import BlockFlow.Word.BlockStep.Region.Vectors.Passes
import BlockFlow.Word.BlockStep.Region.Vectors.Readout
import BlockFlow.Word.BlockStep.Region.Vectors.Prep

/-! The rank-one update, the clamp and the grid projection of the central cut.
Every entry is computed as one unreduced ratio, factored into small passes so
each action compiles quickly. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio MachineKit.Control
open Engine.RationalWords (encode decode)
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-- Clamp to `[-K, K]`. -/
def clampR (K : ℕ) (a : Rat2) : Rat2 :=
  ((if K * a.2 + a.1.2 ≤ a.1.1 then K
      else if a.1.1 + K * a.2 ≤ a.1.2 then 0 else a.1.1,
    if K * a.2 + a.1.2 ≤ a.1.1 then 0
      else if a.1.1 + K * a.2 ≤ a.1.2 then K else a.1.2),
   if K * a.2 + a.1.2 ≤ a.1.1 then 1
     else if a.1.1 + K * a.2 ≤ a.1.2 then 1 else a.2)

theorem clampR_eq (K : ℕ) (a : Rat2) : clampR K a =
    if K * a.2 + a.1.2 ≤ a.1.1 then ((K, 0), 1)
    else if a.1.1 + K * a.2 ≤ a.1.2 then ((0, K), 1) else a := by
  unfold clampR
  split
  · rfl
  · split <;> rfl

theorem clampR_pos (K : ℕ) {a : Rat2} (ha : 0 < a.2) : 0 < (clampR K a).2 := by
  rw [clampR_eq]
  split
  · exact Nat.one_pos
  · split
    · exact Nat.one_pos
    · exact ha

theorem decode_clampR (K : ℕ) {a : Rat2} (ha : 0 < a.2) :
    decode (clampR K a) = clampQ K (decode a) := by
  have hd : (0 : ℚ) < a.2 := by exact_mod_cast ha
  have h1 : K * a.2 + a.1.2 ≤ a.1.1 ↔ (K : ℚ) ≤ decode a := by
    rw [decode_q', le_div_iff₀ hd, q, le_sub_iff_add_le]
    exact_mod_cast Iff.rfl
  have h2 : a.1.1 + K * a.2 ≤ a.1.2 ↔ decode a ≤ -(K : ℚ) := by
    rw [decode_q', div_le_iff₀ hd, q, neg_mul, sub_le_iff_le_add, neg_add_eq_sub,
      le_sub_iff_add_le]
    exact_mod_cast Iff.rfl
  have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg _
  rw [clampR_eq]; unfold clampQ
  split
  · rename_i h
    rw [h1] at h
    rw [decode_q', min_eq_left h, max_eq_right (by linarith)]
    simp
  · rename_i h
    rw [h1, not_le] at h
    rw [min_eq_right h.le]
    split
    · rename_i h'
      rw [h2] at h'
      rw [decode_q', max_eq_left h']
      simp
    · rename_i h'
      rw [h2, not_le] at h'
      rw [max_eq_right h'.le]

theorem clampR_bound (K : ℕ) {a : Rat2} (ha : 0 < a.2) :
    absP (clampR K a).1 ≤ K * (clampR K a).2 := by
  have h : |decode (clampR K a)| ≤ (K : ℚ) := by
    rw [decode_clampR K ha, abs_le]
    have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg _
    unfold clampQ
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hd : (0 : ℚ) < (clampR K a).2 := by exact_mod_cast clampR_pos K ha
  rw [decode_q', abs_div, abs_of_pos hd, div_le_iff₀ hd, ← absP_cast] at h
  exact_mod_cast h

/-- The dilation `(1+γ)²` of the projection. -/
def stretchR (n : ℕ) : Rat2 :=
  (((32 * ((n + 1) * (n + 1)) + 1) * (32 * ((n + 1) * (n + 1)) + 1), 0),
    32 * ((n + 1) * (n + 1)) * (32 * ((n + 1) * (n + 1))))

theorem stretchR_eq (n : ℕ) : stretchR n = stretchRatio n := by
  unfold stretchR stretchRatio gammaDen
  refine Prod.ext (Prod.ext ?_ rfl) ?_ <;> simp [pow_two]

/-- The inflation of the regridded cut. -/
def inflR (n : ℕ) : Rat2 :=
  (((4 * ((n + 1) * n) + 1) * (4 * ((n + 1) * n) + 1), 0),
    4 * ((n + 1) * n) * (4 * ((n + 1) * n)))

theorem decode_inflR (n : ℕ) (hn : 0 < n) : decode (inflR n) = Dense.inflationRat n ^ 2 := by
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [decode_q']
  unfold inflR Dense.inflationRat
  rw [q_nat]
  push_cast
  field_simp

theorem inflR_pos (n : ℕ) (hn : 0 < n) : 0 < (inflR n).2 := by
  change 0 < 4 * ((n + 1) * n) * (4 * ((n + 1) * n))
  have h1 : 0 < (n + 1) * n := Nat.mul_pos (by omega) hn
  exact Nat.mul_pos (by omega) (by omega)

/-! ## Factored passes -/

abbrev FinishIn := Packet × IFrame × IVec × RationalWords.Words × RationalWords.Words
/-- Input, dimension and its square. -/
abbrev FinishEnv := FinishIn × ℕ × ℕ
/-- Reciprocal center denominator, rank coefficient, combined `scale * σ`, stretch, `G`, `K`. -/
abbrev FinishCo := Rat2 × Rat2 × Rat2 × Rat2 × ℕ × ℕ
abbrev FinishMid := FinishEnv × FinishCo
/-- With normalized `u` ratios. -/
abbrev FinishU := FinishMid × List Rat2
/-- With raw center ratios. -/
abbrev FinishCR := FinishU × List Rat2
/-- With clamped center ratios. -/
abbrev FinishCC := FinishCR × List Rat2
/-- With projected center parts. -/
abbrev FinishC := FinishCC × List Parts
/-- With rank-one updated shape ratios before scaling. -/
abbrev FinishSD := FinishC × List Rat2
/-- With scaled shape ratios. -/
abbrev FinishSS := FinishSD × List Rat2
/-- With clamped shape ratios. -/
abbrev FinishSC := FinishSS × List Rat2

def finishEnv (z : FinishIn) : FinishEnv :=
  (z, z.1.2.length + 2, (z.1.2.length + 2) * (z.1.2.length + 2))

def finishCo (e : FinishEnv) : FinishMid :=
  (e,
    rInv (rMul ((e.2.1 + 1, 0), 1) (normR e.1.2.2.2.2)),
    rMul ((2, 0), 1) (rInv (rMul ((e.2.1 + 1, 0), 1) (normR e.1.2.2.2.1))),
    rMul (inflR e.2.1) ((e.2.1 * e.2.1, 0), e.2.1 * e.2.1 - 1),
    stretchR e.2.1,
    e.1.1.1.2.2.1.2.2.1,
    e.1.1.1.2.2.1.2.2.2)

def uNormAt (e : FinishMid) (i : ℕ) : Rat2 :=
  normR (e.1.1.2.2.1.2.getD i (0, 0), e.1.1.2.2.1.1)

def centerRawAt (e : FinishU) (i : ℕ) : Rat2 :=
  rAdd (normR (e.1.1.1.2.1.2.1.getD i (0, 0), e.1.1.1.2.1.1))
    (rNeg (rMul (e.2.getD i ((0, 0), 1)) e.1.2.1))

def centerClampAt (e : FinishCR) (i : ℕ) : Rat2 :=
  clampR e.1.1.2.2.2.2.2.2 (e.2.getD i ((0, 0), 1))

def centerProjAt (e : FinishCC) (i : ℕ) : Parts :=
  SignedRatio.convert e.1.1.1.2.2.2.2.2.1 (e.2.getD i ((0, 0), 1))

def shapeDiffAt (e : FinishC) (k : ℕ) : Rat2 :=
  let n := e.1.1.1.1.1.2.1
  let uL := e.1.1.1.2
  rAdd (normR (e.1.1.1.1.1.1.2.1.2.2.getD k (0, 0), e.1.1.1.1.1.1.2.1.1))
    (rNeg (rMul e.1.1.1.1.2.2.1
      (rMul (uL.getD (k / n) ((0, 0), 1)) (uL.getD (k % n) ((0, 0), 1)))))

def shapeScaleAt (e : FinishSD) (k : ℕ) : Rat2 :=
  rMul e.1.1.1.1.1.2.2.2.1 (e.2.getD k ((0, 0), 1))

def shapeClampAt (e : FinishSS) (k : ℕ) : Rat2 :=
  clampR e.1.1.1.1.1.1.2.2.2.2.2.2 (e.2.getD k ((0, 0), 1))

def shapeProjAt (e : FinishSC) (k : ℕ) : Parts :=
  let n := e.1.1.1.1.1.1.1.1.2.1
  FixedGrid.add
    (SignedRatio.convert e.1.1.1.1.1.1.1.2.2.2.2.2.1
      (SignedRatio.mul e.1.1.1.1.1.1.1.2.2.2.2.1 (e.2.getD k ((0, 0), 1))))
    (if k / n = k % n then (n, 0) else (0, 0))

def finishOut (z : FinishSC × List Parts) : Packet × IFrame :=
  (z.1.1.1.1.1.1.1.1.1.1.1, z.1.1.1.1.1.1.1.1.2.2.2.2.2.1, z.1.1.1.1.2, z.2)

def finishU (z : FinishIn) : FinishU :=
  let m := finishCo (finishEnv z)
  (m, (List.range m.1.2.1).map (uNormAt m))

def finishCR (z : FinishIn) : FinishCR :=
  let u := finishU z
  (u, (List.range u.1.1.2.1).map (centerRawAt u))

def finishCC (z : FinishIn) : FinishCC :=
  let cr := finishCR z
  (cr, (List.range cr.1.1.1.2.1).map (centerClampAt cr))

def finishC (z : FinishIn) : FinishC :=
  let cc := finishCC z
  (cc, (List.range cc.1.1.1.1.2.1).map (centerProjAt cc))

def finishSD (z : FinishIn) : FinishSD :=
  let c := finishC z
  (c, (List.range c.1.1.1.1.1.2.2).map (shapeDiffAt c))

def finishSS (z : FinishIn) : FinishSS :=
  let sd := finishSD z
  (sd, (List.range sd.1.1.1.1.1.1.2.2).map (shapeScaleAt sd))

def finishSC (z : FinishIn) : FinishSC :=
  let ss := finishSS z
  (ss, (List.range ss.1.1.1.1.1.1.1.2.2).map (shapeClampAt ss))

def finishRun (z : FinishIn) : Packet × IFrame :=
  let sc := finishSC z
  finishOut (sc, (List.range sc.1.1.1.1.1.1.1.1.2.2).map (shapeProjAt sc))

def uNormWork (e : FinishMid) := 3 * e.1.2.1 + 4
instance : Growth uNormWork := by unfold uNormWork; infer_instance
noncomputable def uNormPass :
    VerifiedRegion (fun e : FinishMid => (e, (List.range e.1.2.1).map (uNormAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishMid => e.1.2.1) uNormAt, uNormWork,
    fill_cost (fun e : FinishMid => e.1.2.1) uNormAt)

def centerRawWork (e : FinishU) := 3 * e.1.1.2.1 + 4
instance : Growth centerRawWork := by unfold centerRawWork; infer_instance
noncomputable def centerRawPass :
    VerifiedRegion (fun e : FinishU => (e, (List.range e.1.1.2.1).map (centerRawAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishU => e.1.1.2.1) centerRawAt, centerRawWork,
    fill_cost (fun e : FinishU => e.1.1.2.1) centerRawAt)

def centerClampWork (e : FinishCR) := 3 * e.1.1.1.2.1 + 4
instance : Growth centerClampWork := by unfold centerClampWork; infer_instance
noncomputable def centerClampPass :
    VerifiedRegion (fun e : FinishCR => (e, (List.range e.1.1.1.2.1).map (centerClampAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishCR => e.1.1.1.2.1) centerClampAt,
    centerClampWork, fill_cost (fun e : FinishCR => e.1.1.1.2.1) centerClampAt)

def centerProjWork (e : FinishCC) := 3 * e.1.1.1.1.2.1 + 4
instance : Growth centerProjWork := by unfold centerProjWork; infer_instance
noncomputable def centerProjPass :
    VerifiedRegion (fun e : FinishCC => (e, (List.range e.1.1.1.1.2.1).map (centerProjAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishCC => e.1.1.1.1.2.1) centerProjAt,
    centerProjWork, fill_cost (fun e : FinishCC => e.1.1.1.1.2.1) centerProjAt)

def shapeDiffWork (e : FinishC) := 3 * e.1.1.1.1.1.2.2 + 4
instance : Growth shapeDiffWork := by unfold shapeDiffWork; infer_instance
noncomputable def shapeDiffPass :
    VerifiedRegion (fun e : FinishC => (e, (List.range e.1.1.1.1.1.2.2).map (shapeDiffAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishC => e.1.1.1.1.1.2.2) shapeDiffAt,
    shapeDiffWork, fill_cost (fun e : FinishC => e.1.1.1.1.1.2.2) shapeDiffAt)

def shapeScaleWork (e : FinishSD) := 3 * e.1.1.1.1.1.1.2.2 + 4
instance : Growth shapeScaleWork := by unfold shapeScaleWork; infer_instance
noncomputable def shapeScalePass :
    VerifiedRegion (fun e : FinishSD => (e, (List.range e.1.1.1.1.1.1.2.2).map (shapeScaleAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishSD => e.1.1.1.1.1.1.2.2) shapeScaleAt,
    shapeScaleWork, fill_cost (fun e : FinishSD => e.1.1.1.1.1.1.2.2) shapeScaleAt)

def shapeClampWork (e : FinishSS) := 3 * e.1.1.1.1.1.1.1.2.2 + 4
instance : Growth shapeClampWork := by unfold shapeClampWork; infer_instance
noncomputable def shapeClampPass :
    VerifiedRegion (fun e : FinishSS =>
      (e, (List.range e.1.1.1.1.1.1.1.2.2).map (shapeClampAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishSS => e.1.1.1.1.1.1.1.2.2) shapeClampAt,
    shapeClampWork, fill_cost (fun e : FinishSS => e.1.1.1.1.1.1.1.2.2) shapeClampAt)

def shapeProjWork (e : FinishSC) := 3 * e.1.1.1.1.1.1.1.1.2.2 + 4
instance : Growth shapeProjWork := by unfold shapeProjWork; infer_instance
noncomputable def shapeProjPass :
    VerifiedRegion (fun e : FinishSC =>
      (e, (List.range e.1.1.1.1.1.1.1.1.2.2).map (shapeProjAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : FinishSC => e.1.1.1.1.1.1.1.1.2.2) shapeProjAt,
    shapeProjWork, fill_cost (fun e : FinishSC => e.1.1.1.1.1.1.1.1.2.2) shapeProjAt)

noncomputable def finishRegion : VerifiedRegion finishRun :=
  (((((((((((verified_action(finishEnv)).thenDo (verified_action(finishCo))).thenDo
    uNormPass).thenDo centerRawPass).thenDo centerClampPass).thenDo centerProjPass).thenDo
    shapeDiffPass).thenDo shapeScalePass).thenDo shapeClampPass).thenDo shapeProjPass).thenDo
    (verified_action(finishOut))).congr (fun _ => rfl)

theorem finishRegion_cost (z : FinishIn) :
    finishRegion.plan.cost z =
      1 + 1 + uNormWork (finishCo (finishEnv z)) + centerRawWork (finishU z) +
        centerClampWork (finishCR z) + centerProjWork (finishCC z) +
        shapeDiffWork (finishC z) + shapeScaleWork (finishSD z) +
        shapeClampWork (finishSS z) + shapeProjWork (finishSC z) + 1 := rfl

/-! ## Values -/

theorem decode_convert (G : ℕ) (a : Rat2) (x : ℚ) (h : decode a = x) :
    SignedRatio.convert G a = SignedRatio.convert G (encode x) := by
  refine convert_congr _ _ _ ?_
  rw [h]
  exact (RationalWords.domain.left x).symm

theorem finish_value (x : Packet) (F : IFrame) (u : IVec) (t rt : RationalWords.Words) :
    (finishRun (x, F, u, t, rt)).2.val (x.size + 2) =
      cutFinish x.G x.K (F.val (x.size + 2)) (u.vec (x.size + 2)) (decode t) (decode rt) := by
  set n := x.size + 2 with hn
  set z : FinishIn := (x, F, u, t, rt) with hz
  set m := finishCo (finishEnv z) with hm
  have hsq : 4 ≤ n * n := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ n by omega)
  have hcinv_pos : 0 < m.2.1.2 := rInv_pos _
  have hrank_pos : 0 < m.2.2.1.2 := rMul_pos Nat.one_pos (rInv_pos _)
  have hscσ_pos : 0 < m.2.2.2.1.2 :=
    rMul_pos (inflR_pos n (by omega)) (by change 0 < n * n - 1; omega)
  have hcinv : decode m.2.1 = (((n : ℚ) + 1) * decode rt)⁻¹ := by
    change decode (rInv (rMul ((n + 1, 0), 1) (normR rt))) = _
    rw [decode_rInv, decode_rMul, decode_normR, decode_q', q_nat]
    push_cast
    ring
  have hrank : decode m.2.2.1 = 2 / (((n : ℚ) + 1) * decode t) := by
    change decode (rMul ((2, 0), 1) (rInv (rMul ((n + 1, 0), 1) (normR t)))) = _
    rw [decode_rMul, decode_rInv, decode_rMul, decode_normR, decode_q', decode_q', q_nat, q_nat]
    push_cast
    ring
  have hscσ : decode m.2.2.2.1 = Dense.inflationRat n ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)) := by
    change decode (rMul (inflR n) ((n * n, 0), n * n - 1)) = _
    rw [decode_rMul, decode_inflR n (by omega), decode_q', q_nat, Nat.cast_sub (by omega)]
    push_cast
    ring
  have huGet : ∀ i < n, (finishU z).2.getD i ((0, 0), 1) = uNormAt m i := by
    intro i hi
    change ((List.range n).map (uNormAt m)).getD i _ = _
    rw [getD_range, if_pos hi]
  have hu : ∀ i < n, 0 < ((finishU z).2.getD i ((0, 0), 1)).2 ∧
      decode ((finishU z).2.getD i ((0, 0), 1)) = u.get i := by
    intro i hi
    rw [huGet i hi]
    exact ⟨normR_pos _, decode_normR _⟩
  have hcrGet : ∀ i < n, (finishCR z).2.getD i ((0, 0), 1) = centerRawAt (finishU z) i := by
    intro i hi
    change ((List.range n).map (centerRawAt (finishU z))).getD i _ = _
    rw [getD_range, if_pos hi]
  have hcr : ∀ i : Fin n, 0 < ((finishCR z).2.getD i.val ((0, 0), 1)).2 ∧
      decode ((finishCR z).2.getD i.val ((0, 0), 1)) =
        (F.val n).1 i - u.vec n i / (((n : ℚ) + 1) * decode rt) := by
    intro i
    rw [hcrGet i.val i.isLt]
    have hneg_pos : 0 < (rNeg (rMul ((finishU z).2.getD i.val ((0, 0), 1)) m.2.1)).2 :=
      rNeg_pos (rMul_pos (hu i.val i.isLt).1 hcinv_pos)
    refine ⟨rAdd_pos (normR_pos _) hneg_pos, ?_⟩
    change decode (rAdd (normR (F.2.1.getD i.val (0, 0), F.1))
      (rNeg (rMul ((finishU z).2.getD i.val ((0, 0), 1)) m.2.1))) = _
    rw [decode_rAdd (normR_pos _) hneg_pos, decode_rNeg, decode_rMul, decode_normR,
      (hu i.val i.isLt).2, hcinv, ← div_eq_mul_inv, ← sub_eq_add_neg]
    rfl
  have hccGet : ∀ i < n, (finishCC z).2.getD i ((0, 0), 1) = centerClampAt (finishCR z) i := by
    intro i hi
    change ((List.range n).map (centerClampAt (finishCR z))).getD i _ = _
    rw [getD_range, if_pos hi]
  have hcc : ∀ i : Fin n, decode ((finishCC z).2.getD i.val ((0, 0), 1)) =
      clampQ x.K ((F.val n).1 i - u.vec n i / (((n : ℚ) + 1) * decode rt)) := by
    intro i
    rw [hccGet i.val i.isLt]
    change decode (clampR x.K ((finishCR z).2.getD i.val ((0, 0), 1))) = _
    rw [decode_clampR x.K (hcr i).1, (hcr i).2]
  have hsdGet : ∀ k < n * n, (finishSD z).2.getD k ((0, 0), 1) = shapeDiffAt (finishC z) k := by
    intro k hk
    change ((List.range (n * n)).map (shapeDiffAt (finishC z))).getD k _ = _
    rw [getD_range, if_pos hk]
  have hssGet : ∀ k < n * n, (finishSS z).2.getD k ((0, 0), 1) = shapeScaleAt (finishSD z) k := by
    intro k hk
    change ((List.range (n * n)).map (shapeScaleAt (finishSD z))).getD k _ = _
    rw [getD_range, if_pos hk]
  have hscGet : ∀ k < n * n, (finishSC z).2.getD k ((0, 0), 1) = shapeClampAt (finishSS z) k := by
    intro k hk
    change ((List.range (n * n)).map (shapeClampAt (finishSS z))).getD k _ = _
    rw [getD_range, if_pos hk]
  have hss : ∀ i j : Fin n,
      let k := i.val * n + j.val
      0 < ((finishSS z).2.getD k ((0, 0), 1)).2 ∧
      decode ((finishSS z).2.getD k ((0, 0), 1)) =
        Dense.inflationRat n ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1) *
          ((F.val n).2 i j - 2 / (((n : ℚ) + 1) * decode t) * (u.vec n i * u.vec n j))) := by
    intro i j
    set k := i.val * n + j.val
    have hk : k < n * n := by
      calc i.val * n + j.val < (i.val + 1) * n := by
            rw [Nat.succ_mul]; have := j.isLt; omega
        _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
    have hd : k / n = i.val := by
      change (i.val * n + j.val) / n = i.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt,
        Nat.zero_add]
    have hmod : k % n = j.val := by
      change (i.val * n + j.val) % n = j.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    dsimp only
    rw [hssGet k hk]
    change 0 < (rMul m.2.2.2.1 ((finishSD z).2.getD k ((0, 0), 1))).2 ∧
      decode (rMul m.2.2.2.1 ((finishSD z).2.getD k ((0, 0), 1))) = _
    rw [hsdGet k hk]
    change 0 < (rMul m.2.2.2.1 (rAdd (normR (F.2.2.getD k (0, 0), F.1))
      (rNeg (rMul m.2.2.1 (rMul ((finishU z).2.getD (k / n) ((0, 0), 1))
        ((finishU z).2.getD (k % n) ((0, 0), 1))))))).2 ∧
      decode (rMul m.2.2.2.1 (rAdd (normR (F.2.2.getD k (0, 0), F.1))
      (rNeg (rMul m.2.2.1 (rMul ((finishU z).2.getD (k / n) ((0, 0), 1))
        ((finishU z).2.getD (k % n) ((0, 0), 1))))))) = _
    rw [hd, hmod]
    have hneg_pos : 0 < (rNeg (rMul m.2.2.1 (rMul ((finishU z).2.getD i.val ((0, 0), 1))
        ((finishU z).2.getD j.val ((0, 0), 1))))).2 :=
      rNeg_pos (rMul_pos hrank_pos (rMul_pos (hu i.val i.isLt).1 (hu j.val j.isLt).1))
    refine ⟨rMul_pos hscσ_pos (rAdd_pos (normR_pos _) hneg_pos), ?_⟩
    rw [decode_rMul, decode_rAdd (normR_pos _) hneg_pos, decode_rNeg, decode_rMul, decode_rMul,
      decode_normR, (hu i.val i.isLt).2, (hu j.val j.isLt).2, hscσ, hrank, ← sub_eq_add_neg,
      mul_assoc]
    rfl
  unfold cutFinish projectRat decodeRat projectWords packRat clampFrame
  refine Prod.ext ?_ ?_
  · funext i
    change IVec.get (x.G, (List.range n).map (centerProjAt (finishCC z))) i.val = decode (_, x.G)
    rw [get_range _ _ _ _ i.isLt]
    congr 2
    exact decode_convert _ _ _ (hcc i)
  · funext i j
    set k := i.val * n + j.val
    have hk : k < n * n := by
      calc i.val * n + j.val < (i.val + 1) * n := by
            rw [Nat.succ_mul]; have := j.isLt; omega
        _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
    have hd : k / n = i.val := by
      change (i.val * n + j.val) / n = i.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt,
        Nat.zero_add]
    have hmod : k % n = j.val := by
      change (i.val * n + j.val) % n = j.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    dsimp only [IFrame.val, finishRun, finishOut]
    rw [show (finishSC z).1.1.1.1.1.1.1.1.2.2 = n * n from rfl,
        show (finishSC z).1.1.1.1.1.1.1.2.2.2.2.2.1 = x.G from rfl]
    rw [get_range _ _ _ _ hk]
    refine congrArg (fun p => decode (p, x.G)) ?_
    dsimp only [shapeProjAt]
    rw [show (finishSC z).1.1.1.1.1.1.1.1.2.1 = n from rfl,
        show (finishSC z).1.1.1.1.1.1.1.2.2.2.2.2.1 = x.G from rfl,
        show (finishSC z).1.1.1.1.1.1.1.2.2.2.2.1 = stretchR n from rfl]
    rw [hd, hmod, hscGet k hk]
    refine congrArg₂ FixedGrid.add ?_ ?_
    · rw [stretchR_eq]
      refine convert_congr _ _ _ ?_
      dsimp only [shapeClampAt]
      rw [show (finishSS z).1.1.1.1.1.1.2.2.2.2.2.2 = x.K from rfl]
      change decode (rMul _ (clampR x.K ((finishSS z).2.getD k ((0, 0), 1)))) =
        decode (rMul _ (encode _))
      rw [decode_rMul, decode_rMul, decode_clampR x.K (hss i j).1, (hss i j).2]
      congr 1
      exact (RationalWords.domain.left _).symm
    · unfold diagonalWord
      simp only [Fin.ext_iff]

/-! ## Bounds on every input -/

theorem magnitude_ofRatio (S K : ℕ) (p : Parts) (d : ℕ) (h : absP p ≤ K * d) :
    magnitude (ofRatio S p d) ≤ S * K := by
  have h0 : magnitude (ofRatio S p d) = S * absP p / d := by
    unfold ofRatio trunc FixedGrid.scale magnitude FixedGrid.normalize absP
    rcases le_total p.1 p.2 with hh | hh
    · simp [Nat.sub_eq_zero_of_le hh]
    · simp [Nat.sub_eq_zero_of_le hh]
  rw [h0]
  refine Nat.div_le_of_le_mul ?_
  calc S * absP p ≤ S * (K * d) := Nat.mul_le_mul_left _ h
    _ = d * (S * K) := by ring

theorem absP_rawMul_nat (m : ℕ) (p : Parts) : absP (rawMul (m, 0) p) = m * absP p := by
  have h : (absP (rawMul (m, 0) p) : ℚ) = m * absP p := by
    rw [absP_cast, absP_cast, q_rawMul, q_nat, abs_mul, Nat.abs_cast]
  exact_mod_cast h

theorem magnitude_stretch (G K n : ℕ) (c : Rat2) (hc : absP c.1 ≤ K * c.2) :
    magnitude (SignedRatio.convert G (SignedRatio.mul (stretchR n) c)) ≤ G * (2 * K) := by
  refine magnitude_ofRatio _ _ _ _ ?_
  change absP (rawMul ((32 * ((n + 1) * (n + 1)) + 1) * (32 * ((n + 1) * (n + 1)) + 1), 0) c.1) ≤
    2 * K * (32 * ((n + 1) * (n + 1)) * (32 * ((n + 1) * (n + 1))) * c.2)
  rw [absP_rawMul_nat]
  set d := 32 * ((n + 1) * (n + 1)) with hd
  have h32 : 32 ≤ d := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have h2 : (d + 1) * (d + 1) ≤ 2 * (d * d) := by nlinarith
  calc (d + 1) * (d + 1) * absP c.1 ≤ 2 * (d * d) * (K * c.2) := Nat.mul_le_mul h2 hc
    _ = _ := by ring

theorem finish_grid (z : FinishIn) :
    (finishRun z).2.1 = z.1.G ∧ ∀ p, p ∈ (finishRun z).2.2.1 ∨ p ∈ (finishRun z).2.2.2 →
      magnitude p ≤ 4 * (z.1.G + 1) * (z.1.K + 1) + (z.1.size + 2) := by
  have hG : z.1.G * (2 * z.1.K) ≤ 4 * (z.1.G + 1) * (z.1.K + 1) := by
    nlinarith
  set n := z.1.size + 2 with hn
  set m := finishCo (finishEnv z) with hm
  have hsq : 4 ≤ n * n := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ n by omega)
  have hcinv_pos : 0 < m.2.1.2 := rInv_pos _
  have hrank_pos : 0 < m.2.2.1.2 := rMul_pos Nat.one_pos (rInv_pos _)
  have hscσ_pos : 0 < m.2.2.2.1.2 :=
    rMul_pos (inflR_pos n (by omega)) (by change 0 < n * n - 1; omega)
  have hu_pos : ∀ i, 0 < ((finishU z).2.getD i ((0, 0), 1)).2 := fun i =>
    getD_bound (fun a : Rat2 => 0 < a.2) _ _ _ (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact normR_pos _) Nat.one_pos
  have hcr_pos : ∀ i, 0 < ((finishCR z).2.getD i ((0, 0), 1)).2 := fun i =>
    getD_bound (fun a : Rat2 => 0 < a.2) _ _ _ (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact rAdd_pos (normR_pos _) (rNeg_pos (rMul_pos (hu_pos j) hcinv_pos))) Nat.one_pos
  have hsd_pos : ∀ k, 0 < ((finishSD z).2.getD k ((0, 0), 1)).2 := fun k =>
    getD_bound (fun a : Rat2 => 0 < a.2) _ _ _ (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact rAdd_pos (normR_pos _) (rNeg_pos (rMul_pos hrank_pos
        (rMul_pos (hu_pos _) (hu_pos _))))) Nat.one_pos
  have hss_pos : ∀ k, 0 < ((finishSS z).2.getD k ((0, 0), 1)).2 := fun k =>
    getD_bound (fun a : Rat2 => 0 < a.2) _ _ _ (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact rMul_pos hscσ_pos (hsd_pos j)) Nat.one_pos
  refine ⟨rfl, fun p hp => ?_⟩
  rcases hp with hp | hp
  · change p ∈ (List.range n).map (centerProjAt (finishCC z)) at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_range] at hi
    have hcc : (finishCC z).2.getD i ((0, 0), 1) = centerClampAt (finishCR z) i := by
      change ((List.range n).map (centerClampAt (finishCR z))).getD i _ = _
      rw [getD_range, if_pos hi]
    change magnitude (ofRatio z.1.G _ _) ≤ _
    rw [hcc]
    have h := magnitude_ofRatio z.1.G z.1.K _ _ (clampR_bound z.1.K (hcr_pos i))
    refine h.trans (le_trans ?_ (hG.trans (Nat.le_add_right _ _)))
    exact Nat.mul_le_mul_left _ (by omega)
  · change p ∈ (List.range (n * n)).map (shapeProjAt (finishSC z)) at hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_range] at hk
    have hsc : (finishSC z).2.getD k ((0, 0), 1) = shapeClampAt (finishSS z) k := by
      change ((List.range (n * n)).map (shapeClampAt (finishSS z))).getD k _ = _
      rw [getD_range, if_pos hk]
    change magnitude (FixedGrid.add (SignedRatio.convert z.1.G (SignedRatio.mul (stretchR n)
      ((finishSC z).2.getD k ((0, 0), 1))))
      (if k / n = k % n then (n, 0) else (0, 0))) ≤ _
    rw [hsc]
    refine (magnitude_add _ _).trans (Nat.add_le_add
      ((magnitude_stretch _ _ _ _ (clampR_bound _ (hss_pos k))).trans hG) ?_)
    split <;> simp [magnitude]

noncomputable def finishKernel : FinishKernel where
  run := finishRun
  region := finishRegion
  A := 100
  e := 1
  keeps _ := rfl
  grid := finish_grid
  value x F u t rt _ _ :=
    ⟨⟨by simp [finishRun, finishOut, finishSC, finishSS, finishSD, finishC, finishCC, finishCR,
        finishU, finishCo, finishEnv, Packet.size],
      by simp [finishRun, finishOut, finishSC, finishSS, finishSD, finishC, finishCC, finishCR,
        finishU, finishCo, finishEnv, Packet.size]⟩, finish_value x F u t rt⟩
  bound x F u t rt w L _ _ _ _ _ _ _ := by
    rw [finishRegion_cost]
    change 1 + 1 + (3 * (x.size + 2) + 4) + (3 * (x.size + 2) + 4) + (3 * (x.size + 2) + 4) +
        (3 * (x.size + 2) + 4) + (3 * ((x.size + 2) * (x.size + 2)) + 4) +
        (3 * ((x.size + 2) * (x.size + 2)) + 4) + (3 * ((x.size + 2) * (x.size + 2)) + 4) +
        (3 * ((x.size + 2) * (x.size + 2)) + 4) + 1 ≤
      100 * (x.size + 3) ^ 2 * widthAt x w L ^ 1
    have h1 : 1 ≤ widthAt x w L := Nat.le_add_left _ _
    have h := Nat.mul_le_mul_left (100 * (x.size + 3) ^ 2) h1
    rw [pow_one]
    nlinarith

end BlockFlow.Word.BlockStep.Region.Vectors
