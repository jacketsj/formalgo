import BlockFlow.Word.BlockStep.Region.Vectors.Passes

/-! The ball test, the domain guard scan and the reduced moved point for the
evaluator. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio MachineKit.Control Finset
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Shared helpers for moved cells and norm-square tests -/

theorem Fits.mono {a : Rat2} {w v : ℕ} (h : Fits a w) (hle : w ≤ v) : Fits a v :=
  ⟨h.num.trans (Nat.pow_le_pow_right (by omega) hle),
   h.den.trans (Nat.pow_le_pow_right (by omega) hle)⟩

/-- Given `base` and `s = 1 + h * r`, select `base` if `s ≤ 0` else `base * s`. -/
def movedFromScale (base s : Rat2) : Rat2 :=
  ((if s.1.1 ≤ s.1.2 then base.1.1 else (rMul base s).1.1,
    if s.1.1 ≤ s.1.2 then base.1.2 else (rMul base s).1.2),
   if s.1.1 ≤ s.1.2 then base.2 else (rMul base s).2)

theorem movedFromScale_eq (base s : Rat2) :
    movedFromScale base s = if s.1.1 ≤ s.1.2 then base else rMul base s := by
  dsimp only [movedFromScale]
  split <;> rfl

theorem movedFromScale_pos {base s : Rat2} (hb : 0 < base.2) (hs : 0 < s.2) :
    0 < (movedFromScale base s).2 := by
  rw [movedFromScale_eq]
  split
  · exact hb
  · exact rMul_pos hb hs

theorem decode_movedFromScale {h base r : Rat2} (hh : 0 < h.2) (hr : 0 < r.2) :
    decode (movedFromScale base (rAdd ((1, 0), 1) (rMul h r))) =
      movedCell (decode h) (decode base) (decode r) := by
  set s := rAdd ((1, 0), 1) (rMul h r) with hs
  have hspos : 0 < s.2 := rAdd_pos Nat.one_pos (rMul_pos hh hr)
  have hsdec : decode s = 1 + decode h * decode r := by
    rw [hs, decode_rAdd Nat.one_pos (rMul_pos hh hr), decode_rMul, decode_q', q_nat]
    simp
  have hle : s.1.1 ≤ s.1.2 ↔ 1 + decode h * decode r ≤ 0 := by
    rw [← hsdec, decode_q']
    have hd : (0 : ℚ) < s.2 := by exact_mod_cast hspos
    rw [div_nonpos_iff]
    constructor
    · intro h'
      refine Or.inr ⟨?_, hd.le⟩
      unfold q
      have : (s.1.1 : ℚ) ≤ s.1.2 := by exact_mod_cast h'
      linarith
    · intro h'
      rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · unfold q at h1
        have : (s.1.1 : ℚ) ≤ s.1.2 := by linarith
        exact_mod_cast this
  rw [movedFromScale_eq]
  unfold movedCell
  by_cases hc : s.1.1 ≤ s.1.2
  · rw [if_pos hc, if_pos (hle.1 hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (hle.2 h')), decode_rMul, hsdec]

theorem fits_movedFromScale {base s : Rat2} {w v : ℕ} (hb : Fits base w) (hs : Fits s v) :
    Fits (movedFromScale base s) (w + v) := by
  rw [movedFromScale_eq]
  split
  · exact hb.mono (by omega)
  · exact fits_rMul hb hs

theorem sum_sq_foldl (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s i => s + f i * f i) 0 = ∑ i ∈ range n, f i * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sum_range_succ]

theorem normSq_le_iff (v : IVec) (n : ℕ) (r : Rat2) (hr : 0 < r.2) :
    (v.1 = 0 ∨
      (∑ i ∈ range n, absP (v.2.getD i (0, 0)) * absP (v.2.getD i (0, 0))) * (r.2 * r.2) ≤
        (absP r.1 * absP r.1) * (v.1 * v.1)) ↔
    ∑ a : Fin n, v.vec n a * v.vec n a ≤ decode r ^ 2 := by
  by_cases hv : v.1 = 0
  · simp only [hv, true_or, true_iff]
    have h0 : ∀ a : Fin n, v.vec n a = 0 := fun a => by
      unfold IVec.vec IVec.get
      rw [hv, decode_q]; simp
    simp only [h0, mul_zero, sum_const_zero]
    exact sq_nonneg _
  · simp only [hv, false_or]
    have hvd : (0 : ℚ) < (v.1 : ℚ) * v.1 := by
      have : (0 : ℚ) < v.1 := by exact_mod_cast Nat.pos_of_ne_zero hv
      positivity
    have hrd : (0 : ℚ) < (r.2 : ℚ) * r.2 := by
      have : (0 : ℚ) < r.2 := by exact_mod_cast hr
      positivity
    have hlhs : ∑ a : Fin n, v.vec n a * v.vec n a =
        ((∑ i ∈ range n, absP (v.2.getD i (0, 0)) * absP (v.2.getD i (0, 0)) : ℕ) : ℚ) /
          ((v.1 : ℚ) * v.1) := by
      unfold IVec.vec
      rw [Fin.sum_univ_eq_sum_range (fun i => IVec.get v i * IVec.get v i), Nat.cast_sum, sum_div]
      refine sum_congr rfl (fun i _ => ?_)
      unfold IVec.get
      rw [decode_q]
      change (q (v.2.getD i (0, 0)) / v.1) * (q (v.2.getD i (0, 0)) / v.1) = _
      rw [Nat.cast_mul, ← pow_two (absP _ : ℚ), absP_sq]
      ring
    have hrhs : decode r ^ 2 = ((absP r.1 * absP r.1 : ℕ) : ℚ) / ((r.2 : ℚ) * r.2) := by
      rw [decode_q', div_pow, Nat.cast_mul, ← pow_two, absP_sq, pow_two, pow_two]
    rw [hlhs, hrhs, div_le_div_iff₀ hvd hrd]
    exact_mod_cast Iff.rfl

theorem ratio_le_iff {a b : Rat2} (ha : 0 < a.2) (hb : 0 < b.2) :
    a.1.1 * b.2 + b.1.2 * a.2 ≤ a.1.2 * b.2 + b.1.1 * a.2 ↔ decode a ≤ decode b := by
  have ha' : (0 : ℚ) < a.2 := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b.2 := by exact_mod_cast hb
  rw [decode_q', decode_q', div_le_div_iff₀ ha' hb', q, q]
  constructor
  · intro h
    have hq : (a.1.1 : ℚ) * b.2 + b.1.2 * a.2 ≤ a.1.2 * b.2 + b.1.1 * a.2 := by exact_mod_cast h
    linarith
  · intro h
    have hq : (a.1.1 : ℚ) * b.2 + b.1.2 * a.2 ≤ a.1.2 * b.2 + b.1.1 * a.2 := by linarith
    exact_mod_cast hq

private theorem find?_ext {A : Type} (p q : A → Bool) (xs : List A)
    (h : ∀ a ∈ xs, p a = q a) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.find?_cons]
    rw [h a (by simp)]
    cases q a
    · exact ih (fun b hb => h b (by simp [hb]))
    · rfl

theorem scan_foldl (l : ℕ) (bad : ℕ → Bool) (k : ℕ) (hk : k ≤ l) :
    match (List.range k).find? bad with
    | some j =>
      j < k ∧
        (List.range k).foldl
          (fun found i => if found < l then found else if bad i then i else l) l = j
    | none =>
      (List.range k).foldl
        (fun found i => if found < l then found else if bad i then i else l) l = l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [List.range_succ, List.find?_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hf : (List.range k).find? bad with
    | some j =>
      rw [hf] at ih'
      simp only [Option.some_or]
      refine ⟨by omega, ?_⟩
      rw [ih'.2, if_pos (by omega)]
    | none =>
      rw [hf] at ih'
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      rw [ih', if_neg (Nat.lt_irrefl l)]
      cases hb : bad k with
      | true => simp
      | false => simp

/-! ## Gate passes -/

abbrev GateIn := Packet × IVec
/-- Input, member count `l`, dimension `n = l + 2`, normalized `R`, `h`, and guard `lo`. -/
abbrev GateEnv := GateIn × ℕ × ℕ × Rat2 × Rat2 × Rat2
/-- With `normSq`. -/
abbrev GateNorm := GateEnv × ℕ
/-- With guard-scan result `found` (`< l` if violated, `l` if safe). -/
abbrev GateScan := GateNorm × ℕ
/-- With `inside` flag (`1` if inside ball, `0` otherwise). -/
abbrev GateFlag := GateScan × ℕ
/-- With cut vector numerators. -/
abbrev GateCut := GateFlag × List Parts
/-- With scale ratios `1 + h * y_{j+2}`. -/
abbrev GateScale := GateCut × List Rat2

def gateEnv (z : GateIn) : GateEnv :=
  (z, z.1.2.length, z.1.2.length + 2,
    normR z.1.1.2.2.2.2.2.1,
    normR z.1.1.2.2.2.2.1.1,
    rAdd (rNeg (rInv z.1.1.2.2.2.2.1.1)) (normR z.1.1.2.2.2.2.2.2.2))

def normStep (e : GateEnv) (s : ℕ) (i : ℕ) : ℕ :=
  s + absP (e.1.2.2.getD i (0, 0)) * absP (e.1.2.2.getD i (0, 0))

def guardStep (e : GateNorm) (found : ℕ) (j : ℕ) : ℕ :=
  let yj := normR (e.1.1.2.2.getD (j + 2) (0, 0), e.1.1.2.1)
  let lo := e.1.2.2.2.2.2
  if found < e.1.2.1 then found
  else if yj.1.1 * lo.2 + lo.1.2 * yj.2 ≤ yj.1.2 * lo.2 + lo.1.1 * yj.2 then j else e.1.2.1

def gateFlag (s : GateScan) : GateFlag :=
  let yden := s.1.1.1.2.1
  let rR := s.1.1.2.2.2.1
  let nsq := s.1.2
  (s, if yden = 0 ∨ nsq * (rR.2 * rR.2) ≤ (absP rR.1 * absP rR.1) * (yden * yden) then 1 else 0)

def cutVecAt (s : GateFlag) (a : ℕ) : Parts :=
  let y := s.1.1.1.1.2.2.getD a (0, 0)
  (if s.2 = 1 then 0 else y.1,
   if s.2 = 1 then (if a = s.1.2 + 2 then 1 else 0) else y.2)

def scaleAt (s : GateCut) (j : ℕ) : Rat2 :=
  let e := s.1.1.1.1
  rAdd ((1, 0), 1) (rMul e.2.2.2.2.1 (normR (e.1.2.2.getD (j + 2) (0, 0), e.1.2.1)))

def movedAt (s : GateScale) (j : ℕ) : Rat2 :=
  let e := s.1.1.1.1.1
  movedFromScale (normR (e.1.1.2.getD j default).1) (s.2.getD j ((0, 0), 1))

def gateSwap (z : GateScale × List Rat2) : List Rat2 × GateCut := (z.2, z.1.1)

def gateOut (z : List Rat2 × GateCut) : GateIn × (ℕ × IVec × List Rat2) :=
  let s := z.2.1
  let e := s.1.1.1
  let tag := if s.2 = 1 ∧ s.1.2 = e.2.1 then 1 else 0
  let cutDen := if s.2 = 1 then 1 else e.1.2.1
  (e.1, (tag, (cutDen, z.2.2), z.1))

def gateNorm (z : GateIn) : GateNorm :=
  let e := gateEnv z
  (e, (List.range e.2.2.1).foldl (normStep e) 0)

def gateScan (z : GateIn) : GateScan :=
  let gn := gateNorm z
  (gn, (List.range gn.1.2.1).foldl (guardStep gn) gn.1.2.1)

def gateCut (z : GateIn) : GateCut :=
  let gf := gateFlag (gateScan z)
  (gf, (List.range gf.1.1.1.2.2.1).map (cutVecAt gf))

def gateScale (z : GateIn) : GateScale :=
  let gc := gateCut z
  (gc, (List.range gc.1.1.1.1.2.1).map (scaleAt gc))

def gateRawMoved (z : GateIn) : List Rat2 :=
  let gs := gateScale z
  (List.range gs.1.1.1.1.1.2.1).map (movedAt gs)

def gateRun (z : GateIn) : GateIn × (ℕ × IVec × List Rat2) :=
  gateOut ((gateRawMoved z).map RationalWords.reduce, gateCut z)

def seedNorm (e : GateEnv) : GateEnv × ℕ := (e, 0)
def seedScan (e : GateNorm) : GateNorm × ℕ := (e, e.1.2.1)

def normWork (x : GateEnv × ℕ) := 4 * x.1.2.2.1 + 3
instance : Growth normWork := by unfold normWork; infer_instance
noncomputable def normPass :
    VerifiedRegion (fun x : GateEnv × ℕ =>
      (x.1, (List.range x.1.2.2.1).foldl (normStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun e : GateEnv => e.2.2.1) normStep, normWork,
    foldPlan_cost (fun e : GateEnv => e.2.2.1) normStep)

def scanWork (x : GateNorm × ℕ) := 4 * x.1.1.2.1 + 3
instance : Growth scanWork := by unfold scanWork; infer_instance
noncomputable def scanPass :
    VerifiedRegion (fun x : GateNorm × ℕ =>
      (x.1, (List.range x.1.1.2.1).foldl (guardStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun e : GateNorm => e.1.2.1) guardStep, scanWork,
    foldPlan_cost (fun e : GateNorm => e.1.2.1) guardStep)

def cutVecWork (s : GateFlag) := 3 * s.1.1.1.2.2.1 + 4
instance : Growth cutVecWork := by unfold cutVecWork; infer_instance
noncomputable def cutVecPass :
    VerifiedRegion (fun s : GateFlag => (s, (List.range s.1.1.1.2.2.1).map (cutVecAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : GateFlag => s.1.1.1.2.2.1) cutVecAt, cutVecWork,
    fill_cost (fun s : GateFlag => s.1.1.1.2.2.1) cutVecAt)

def scaleWork (s : GateCut) := 3 * s.1.1.1.1.2.1 + 4
instance : Growth scaleWork := by unfold scaleWork; infer_instance
noncomputable def scalePass :
    VerifiedRegion (fun s : GateCut => (s, (List.range s.1.1.1.1.2.1).map (scaleAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : GateCut => s.1.1.1.1.2.1) scaleAt, scaleWork,
    fill_cost (fun s : GateCut => s.1.1.1.1.2.1) scaleAt)

def movedWork (s : GateScale) := 3 * s.1.1.1.1.1.2.1 + 4
instance : Growth movedWork := by unfold movedWork; infer_instance
noncomputable def movedPass :
    VerifiedRegion (fun s : GateScale => (s, (List.range s.1.1.1.1.1.2.1).map (movedAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : GateScale => s.1.1.1.1.1.2.1) movedAt, movedWork,
    fill_cost (fun s : GateScale => s.1.1.1.1.1.2.1) movedAt)

noncomputable def gateRegion : VerifiedRegion gateRun :=
  ((((((((((((verified_action(gateEnv)).thenDo (verified_action(seedNorm))).thenDo normPass).thenDo
    (verified_action(seedScan))).thenDo scanPass).thenDo (verified_action(gateFlag))).thenDo
    cutVecPass).thenDo scalePass).thenDo movedPass).thenDo (verified_action(gateSwap))).thenDo
    (mapReduce.first GateCut)).thenDo (verified_action(gateOut))).congr (fun _ => rfl)

theorem gateRegion_cost (z : GateIn) :
    gateRegion.plan.cost z =
      1 + 1 + normWork (gateEnv z, 0) + 1 + scanWork (gateNorm z, (gateEnv z).2.1) + 1 +
        cutVecWork (gateFlag (gateScan z)) + scaleWork (gateCut z) + movedWork (gateScale z) + 1 +
        mapReduce.plan.cost (gateRawMoved z) + 1 := rfl

/-! ## Values and bounds -/

theorem gate_value (x : Packet) (y : IVec) :
    match gateValue x (y.vec (x.size + 2)) with
    | .inl a => (gateRun (x, y)).2.1 = 0 ∧ (gateRun (x, y)).2.2.1.2.length = x.size + 2 ∧
        (gateRun (x, y)).2.2.1.vec (x.size + 2) = a
    | .inr z => (gateRun (x, y)).2.1 = 1 ∧
        (gateRun (x, y)).2.2.2 = List.ofFn fun j => encode (z j) := by
  set n := x.size + 2 with hn
  set l := x.size with hl
  set e := gateEnv (x, y) with he
  have hr_pos : 0 < e.2.2.2.1.2 := normR_pos _
  have hr_dec : decode e.2.2.2.1 = x.R := decode_normR _
  have hh_pos : 0 < e.2.2.2.2.1.2 := normR_pos _
  have hh_dec : decode e.2.2.2.2.1 = x.h := decode_normR _
  have hlo_pos : 0 < e.2.2.2.2.2.2 := rAdd_pos (rNeg_pos (rInv_pos _)) (normR_pos _)
  have hlo_dec : decode e.2.2.2.2.2 = -1 / x.h + x.rho := by
    change decode (rAdd (rNeg (rInv x.1.2.2.2.2.1.1)) (normR x.1.2.2.2.2.2.2.2)) = _
    rw [decode_rAdd (rNeg_pos (rInv_pos _)) (normR_pos _), decode_rNeg, decode_rInv, decode_normR]
    change -(x.h)⁻¹ + x.rho = -1 / x.h + x.rho
    ring
  have hnsq : (gateNorm (x, y)).2 =
      ∑ i ∈ range n, absP (y.2.getD i (0, 0)) * absP (y.2.getD i (0, 0)) :=
    sum_sq_foldl (fun i => absP (y.2.getD i (0, 0))) n
  have hins : (gateFlag (gateScan (x, y))).2 = 1 ↔
      ∑ a : Fin n, y.vec n a * y.vec n a ≤ x.R ^ 2 := by
    dsimp only [gateFlag]
    rw [show (gateScan (x, y)).1.1 = e from rfl, show (gateScan (x, y)).1.2 = (gateNorm (x, y)).2
      from rfl, show e.1.2.1 = y.1 from rfl, hnsq]
    have hiff := normSq_le_iff y n e.2.2.2.1 hr_pos
    rw [hr_dec] at hiff
    rw [← hiff]
    split <;> simp_all
  set bad : ℕ → Bool := fun j =>
    let yj := normR (y.2.getD (j + 2) (0, 0), y.1)
    let lo := e.2.2.2.2.2
    decide (yj.1.1 * lo.2 + lo.1.2 * yj.2 ≤ yj.1.2 * lo.2 + lo.1.1 * yj.2) with hbad
  have hbad_eq : ∀ j : Fin l,
      bad j.val = decide (y.vec n ⟨j.val + 2, by omega⟩ ≤ -1 / x.h + x.rho) := by
    intro j
    rw [hbad]
    refine decide_eq_decide.mpr ?_
    rw [ratio_le_iff (normR_pos _) hlo_pos, decode_normR, hlo_dec]
    rfl
  have hscan_eq : (gateScan (x, y)).2 =
      (List.range l).foldl
        (fun found i => if found < l then found else if bad i then i else l) l := by
    change (List.range l).foldl (guardStep (gateNorm (x, y))) l = _
    refine List.foldl_ext _ _ _ (fun found i _ => ?_)
    unfold guardStep
    rw [hbad]
    simp only [decide_eq_true_eq]
    rfl
  have hfind : (List.range l).find? bad =
      (guardScan (-1 / x.h + x.rho) (y.vec n) (List.finRange l)).map Fin.val := by
    unfold guardScan
    rw [← List.map_coe_finRange_eq_range, List.find?_map]
    congr 1
    exact find?_ext _ _ _ (fun j _ => hbad_eq j)
  have hcutLen : (gateCut (x, y)).2.length = n := by
    simp [gateCut, gateFlag, gateScan, gateNorm, gateEnv, Packet.size, hn, hl]
  have hscGet : ∀ j < l, (gateScale (x, y)).2.getD j ((0, 0), 1) = scaleAt (gateCut (x, y)) j := by
    intro j hj
    change ((List.range l).map (scaleAt (gateCut (x, y)))).getD j _ = _
    rw [getD_range, if_pos hj]
  unfold gateValue
  by_cases hball : ∑ a : Fin n, y.vec n a * y.vec n a ≤ x.R ^ 2
  · rw [if_pos hball]
    have hins1 : (gateFlag (gateScan (x, y))).2 = 1 := hins.2 hball
    have hsf := scan_foldl l bad l le_rfl
    rw [hfind, ← hscan_eq] at hsf
    cases hgs : guardScan (-1 / x.h + x.rho) (y.vec n) (List.finRange l) with
    | some j =>
      rw [hgs, Option.map_some] at hsf
      have hne : (gateScan (x, y)).2 ≠ l := by omega
      dsimp only [gateRun, gateOut]
      rw [show (gateCut (x, y)).1 = gateFlag (gateScan (x, y)) from rfl,
          show (gateFlag (gateScan (x, y))).1 = gateScan (x, y) from rfl,
          show (gateScan (x, y)).1.1.2.1 = l from rfl]
      refine ⟨by simp [hins1, hne], hcutLen, ?_⟩
      funext a
      dsimp only [IVec.vec]
      rw [if_pos hins1]
      change IVec.get (1, (List.range n).map (cutVecAt (gateFlag (gateScan (x, y))))) a.val = _
      rw [get_range _ _ _ _ a.isLt]
      dsimp only [cutVecAt, guardNormal]
      rw [hins1, if_pos rfl, if_pos rfl,
          show (gateFlag (gateScan (x, y))).1.2 = (gateScan (x, y)).2 from rfl, hsf.2]
      by_cases ha : a.val = j.val + 2
      · rw [if_pos ha, if_pos ha, decode_q]; simp
      · rw [if_neg ha, if_neg ha, decode_q]; simp
    | none =>
      rw [hgs, Option.map_none] at hsf
      dsimp only [gateRun, gateOut]
      rw [show (gateCut (x, y)).1 = gateFlag (gateScan (x, y)) from rfl,
          show (gateFlag (gateScan (x, y))).1 = gateScan (x, y) from rfl,
          show (gateScan (x, y)).1.1.2.1 = l from rfl]
      refine ⟨by simp [hins1, hsf], ?_⟩
      apply List.ext_getElem
      · simp [gateRawMoved, gateScale, gateCut, gateFlag, gateScan, gateNorm, gateEnv, Packet.size]
      intro j h1 h2
      simp only [gateRawMoved, List.map_map, List.getElem_map, List.getElem_range,
        List.getElem_ofFn, Function.comp_apply]
      rw [RationalWords.reduce_eq]
      congr 1
      have hj : j < l := by simpa [Packet.size, hl] using h2
      dsimp only [movedAt]
      rw [hscGet j hj]
      dsimp only [scaleAt]
      rw [show (gateScale (x, y)).1.1.1.1.1 = e from rfl,
          show (gateCut (x, y)).1.1.1.1 = e from rfl,
          decode_movedFromScale hh_pos (normR_pos _), hh_dec, decode_normR, decode_normR,
          show e.1 = (x, y) from rfl]
      have hbase : decode (x.2.getD j default).1 = x.base ⟨j, hj⟩ := by
        unfold Packet.base
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        rfl
      rw [hbase]
      rfl
  · rw [if_neg hball]
    have hins0 : (gateFlag (gateScan (x, y))).2 ≠ 1 := fun h => hball (hins.1 h)
    dsimp only [gateRun, gateOut]
    rw [show (gateCut (x, y)).1 = gateFlag (gateScan (x, y)) from rfl,
        show (gateFlag (gateScan (x, y))).1 = gateScan (x, y) from rfl,
        show (gateScan (x, y)).1.1.2.1 = l from rfl]
    refine ⟨by simp [hins0], hcutLen, ?_⟩
    funext a
    dsimp only [IVec.vec]
    rw [if_neg hins0]
    change IVec.get (y.1, (List.range n).map (cutVecAt (gateFlag (gateScan (x, y))))) a.val = _
    rw [get_range _ _ _ _ a.isLt]
    dsimp only [cutVecAt]
    rw [if_neg hins0, if_neg hins0]
    rfl

theorem gate_bound (x : Packet) (y : IVec) (w L : ℕ) (hx : x.Bounded w) (hy : y.Le L) :
    gateRegion.plan.cost (x, y) ≤ kernelWork 120 1 1 x w L ∧
    (gateRun (x, y)).2.2.1.Le (3 * widthAt x w L) ∧
    ∀ q ∈ (gateRun (x, y)).2.2.2, ScalarLe (3 * widthAt x w L) q := by
  set W := widthAt x w L with hW
  have hW1 : w + L + 1 ≤ W := by
    have := Nat.zero_le (2 ^ x.fuelH); rw [hW]; unfold widthAt; omega
  have h3W : 2 * w + L + 1 ≤ 3 * W := by omega
  have hLW : L ≤ 3 * W := by omega
  have hh : Fits (gateEnv (x, y)).2.2.2.2.1 w :=
    fits_normR (hx.scalar _ (by simp))
  have hsc : ∀ j < x.size, Fits ((gateScale (x, y)).2.getD j ((0, 0), 1)) (w + L + 1) := by
    intro j hj
    have hget : (gateScale (x, y)).2.getD j ((0, 0), 1) = scaleAt (gateCut (x, y)) j := by
      change ((List.range x.size).map (scaleAt (gateCut (x, y)))).getD j _ = _
      rw [getD_range, if_pos hj]
    rw [hget]
    have hr : Fits (normR (y.2.getD (j + 2) (0, 0), y.1)) L :=
      fits_normR ⟨getD_bound (fun p => magnitude p ≤ 2 ^ L) _ _ _ hy.2 (by simp [magnitude]), hy.1⟩
    exact (fits_rAdd (fits_nat (w := 0) (by simp) (by simp)) (fits_rMul hh hr)).mono (by omega)
  have hraw : ∀ a ∈ gateRawMoved (x, y), Fits a (3 * W) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    have hb : Fits (normR (x.2.getD j default).1) w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact fits_normR (hx.member x.2[j] (List.getElem_mem hj)).1
    exact (fits_movedFromScale hb (hsc j hj)).mono (by omega)
  have hred_cost : mapReduce.plan.cost (gateRawMoved (x, y)) ≤
      x.size * (36 * W + 35) + 10 := by
    have h := mapReduce_cost (gateRawMoved (x, y)) (36 * W + 23) (fun a ha => by
      have hf := RationalWords.reduceWork_le_bits (hraw a ha)
      omega)
    have hlen : (gateRawMoved (x, y)).length = x.size := by
      simp [gateRawMoved, gateScale, gateCut, gateFlag, gateScan, gateNorm, gateEnv, Packet.size]
    rw [hlen] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [gateRegion_cost]
    change 1 + 1 + (4 * (x.size + 2) + 3) + 1 + (4 * x.size + 3) + 1 + (3 * (x.size + 2) + 4) +
        (3 * x.size + 4) + (3 * x.size + 4) + 1 + mapReduce.plan.cost (gateRawMoved (x, y)) + 1 ≤
      120 * (x.size + 3) ^ 1 * W ^ 1
    simp only [pow_one]
    have h1 : 1 ≤ W := by omega
    nlinarith
  · constructor
    · change (if (gateFlag (gateScan (x, y))).2 = 1 then 1 else y.1) ≤ 2 ^ (3 * W)
      split
      · exact Nat.one_le_two_pow
      · exact hy.1.trans (Nat.pow_le_pow_right (by omega) hLW)
    · intro p hp
      change p ∈ (List.range (x.size + 2)).map (cutVecAt (gateFlag (gateScan (x, y)))) at hp
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
      dsimp only [cutVecAt]
      by_cases h1 : (gateFlag (gateScan (x, y))).2 = 1
      · rw [if_pos h1, if_pos h1]
        split
        · simp only [magnitude, zero_add]; exact Nat.one_le_two_pow
        · simp [magnitude]
      · rw [if_neg h1, if_neg h1]
        exact (getD_bound (fun q => magnitude q ≤ 2 ^ L) _ _ _ hy.2 (by simp [magnitude])).trans
          (Nat.pow_le_pow_right (by omega) hLW)
  · intro q hq
    change q ∈ (gateRawMoved (x, y)).map RationalWords.reduce at hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    have hf := RationalWords.reduce_fits (hraw a ha)
    exact ⟨hf.num, hf.den⟩

noncomputable def gateKernel : GateKernel where
  run := gateRun
  region := gateRegion
  A := 120
  e := 1
  c := 3
  keeps _ := rfl
  value x y _ := gate_value x y
  bound x y w L hx hy _ := gate_bound x y w L hx hy

end BlockFlow.Word.BlockStep.Region.Vectors
