import BlockFlow.Word.BlockStep.Region.State
import BlockFlow.Word.Exit.Region

/-! Task (b): the root bisection, the visit loop and the evaluator call. -/

namespace BlockFlow.Word.BlockStep.Region

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver
open BlockFlow.Word.Exit.Region (wired natProbe sizeOK_parts sizeOK_rows)
open BlockFlow.Word.Exit.Pass (foldPlan foldPlan_cost logRegion logWork)
open Engine.FlagRetry.Glue (Wire)

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-! ## Root bisection -/

def powStep (c : ℕ × ℕ) (acc : ℕ) (_ : ℕ) : ℕ := min (2 * acc) c.2

def powWork (x : (ℕ × ℕ) × ℕ) := 4 * x.1.1 + 3
instance : Growth powWork := by unfold powWork; infer_instance
noncomputable def powRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × ℕ =>
      (x.1, (List.range x.1.1).foldl (powStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun c : ℕ × ℕ => c.1) powStep, powWork,
    foldPlan_cost (fun c : ℕ × ℕ => c.1) powStep)

theorem pow_fold (j c : ℕ) (h : 2 ^ j ≤ c) :
    (List.range j).foldl (powStep (j, c)) 1 = 2 ^ j := by
  have key : ∀ i ≤ j, (List.range i).foldl (powStep (j, c)) 1 = 2 ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, powStep]
      rw [pow_succ, mul_comm]
      refine min_eq_left ?_
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right two_pos hi).trans h
  exact key j le_rfl

/-- `(remaining, flag)`, `(lo, hi, den)`, the mass `t` and the caps. -/
abbrev Bis := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)

/-- `mid * mid ≤ decode t` for `mid = m / D`, on integers. -/
def midOK (m D : ℕ) (t : (ℕ × ℕ) × ℕ) : ℕ :=
  if t.2 = 0 then (if m = 0 then 1 else 0)
  else if t.1.2 ≤ t.1.1 then (if m * m * t.2 ≤ (t.1.1 - t.1.2) * (D * D) then 1 else 0) else 0

def bisNext (s : ℕ × ℕ × ℕ) (t : (ℕ × ℕ) × ℕ) (caps : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if s.2.2 ≤ caps.1 then
    if s.1 ≤ caps.2 then
      if s.2.1 ≤ caps.2 then
        if midOK (s.1 + s.2.1) (2 * s.2.2) t = 1 then (s.1 + s.2.1, 2 * s.2.1, 2 * s.2.2)
        else (2 * s.1, s.1 + s.2.1, 2 * s.2.2)
      else s
    else s
  else s

def bisStep (b : Bis) : Bis :=
  ((b.1.1 - 1, b.1.2), bisNext b.2.1 b.2.2.1 b.2.2.2, b.2.2.1, b.2.2.2)

noncomputable def bisStepR : VerifiedRegion bisStep := verified_action(bisStep)

def bisRem (b : Bis) : ℕ := b.1.1
def bisFlag (b : Bis) : ℕ := b.1.2

instance : Growth bisRem := by unfold bisRem; infer_instance

noncomputable def bisProbe : CheckedProbe (Countdown.more bisRem bisFlag) :=
  compile_checked_probe(fun b : Bis => 0 < b.1.1 ∧ b.1.2 = 0)

def bisInv (m : ℕ) (b : Bis) : Prop :=
  b.1.1 < m ∧ b.1.2 < m ∧ b.2.2.1.1.1 < m ∧ b.2.2.1.1.2 < m ∧ b.2.2.1.2 < m ∧
    b.2.2.2.1 < m ∧ b.2.2.2.2 < m ∧ b.2.1.1 < 2 * m ∧ b.2.1.2.1 < 2 * m ∧ b.2.1.2.2 < 2 * m

def twice : Envelope where
  eval m _ := 2 * m
  mono hm _ := by omega
  covers _ _ := by omega
  small := by
    intro A _ f g hf _
    letI := hf
    exact Growth.mul (f := fun _ => 2) (g := f)

theorem bisNext_lt (s : ℕ × ℕ × ℕ) (t : (ℕ × ℕ) × ℕ) (caps : ℕ × ℕ) {m : ℕ}
    (h1 : caps.1 < m) (h2 : caps.2 < m) (hs : s.1 < 2 * m ∧ s.2.1 < 2 * m ∧ s.2.2 < 2 * m) :
    (bisNext s t caps).1 < 2 * m ∧ (bisNext s t caps).2.1 < 2 * m ∧
      (bisNext s t caps).2.2 < 2 * m := by
  unfold bisNext
  split_ifs <;> first | exact hs | (dsimp only; omega)

theorem bis_start {m : ℕ} {b : Bis} (h : SizeOK m b) : bisInv m b := by
  obtain ⟨⟨r, f⟩, ⟨lo, hi, den⟩, ⟨⟨a, b⟩, c⟩, ⟨D, H⟩⟩ := b
  simp only [SizeOK.pair_iff, SizeOK.nat_iff] at h
  unfold bisInv
  dsimp only
  omega

noncomputable def bisBound (price : Bis → ℕ) : IterationBound (Kernel.call bisStep price) where
  cap := twice
  inv m _ b := bisInv m b
  start := bis_start
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
    have := bisNext_lt x.2.1 x.2.2.1 x.2.2.2 h6 h7 h8
    exact ⟨(Nat.sub_le _ _).trans_lt h1, h2, h3, h4, h5, h6, h7, this⟩
  fits := by
    intro m k b _ h
    obtain ⟨⟨r, f⟩, ⟨lo, hi, den⟩, ⟨⟨a, b⟩, c⟩, ⟨D, H⟩⟩ := b
    unfold bisInv at h
    dsimp only at h
    simp only [SizeOK.pair_iff, SizeOK.nat_iff, twice]
    omega

noncomputable def bisLoop : VerifiedRegion (Countdown.output bisRem bisFlag bisStep) :=
  VerifiedRegion.countdown bisRem bisFlag bisStep bisStepR bisProbe
    (fun _ _ => rfl) (bisBound bisStepR.plan.cost)

theorem bisStep_cost (b : Bis) : bisStepR.plan.cost b = 1 := rfl

theorem bisLoop_cost (b : Bis) : bisLoop.plan.cost b ≤ 3 * b.1.1 + 1 := by
  change Countdown.charge bisFlag bisStep bisStepR.plan.cost b.1.1 b ≤ _
  generalize b.1.1 = k
  induction k generalizing b with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge]
    split
    · have := ih (bisStep b)
      rw [bisStep_cost]
      omega
    · omega

abbrev RootIn := Packet × Engine.RationalWords.Words

def r1 (p : RootIn) : ℕ × RootIn := (p.1.1.2.2.1.2.2.2, p)
def r2 (z : ℕ × RootIn) : ℕ × ℕ × RootIn := (z.2.1.2.length + 2, z.1, z.2)
def r3 (z : ℕ × ℕ × RootIn) : ((ℕ × ℕ) × ℕ) × ℕ × ℕ × RootIn :=
  (((min (97 * z.2.2.1.1.2.2.1.1 + 12) z.2.1, z.2.2.1.1.2.2.1.2.2.2 + 1), 1),
    z.1 + 1, z.2.2.1.2.length + 2, z.2.2)
def r4 (z : ((ℕ × ℕ) × ℕ) × ℕ × ℕ × RootIn) : ((ℕ × ℕ) × ℕ) × ℕ × ℕ × ℕ × RootIn :=
  (((z.2.1, 4 * z.2.2.1), 1), z.1.2, z.1.1.1, z.2.1, z.2.2.2)
/-- `(Q, P, j, rb, input)` to the bisection state. -/
def r5 (z : ((ℕ × ℕ) × ℕ) × ℕ × ℕ × ℕ × RootIn) : Bis × RootIn :=
  let Q := z.1.2
  let H := z.2.1 * Q
  let D := H * H * Q * 4
  (((2 * (z.2.2.1 + z.2.2.2.1) + z.2.2.2.1 + 2, 0), (0, H, 1), z.2.2.2.2.2, (D, H * D)),
    z.2.2.2.2)
def r6 (z : Bis × RootIn) : RootIn × Engine.RationalWords.Words :=
  (z.2, ((z.1.2.1.2.1, 0), z.1.2.1.2.2))

noncomputable def r1R : VerifiedRegion r1 := verified_action(r1)
noncomputable def r2R : VerifiedRegion r2 := verified_action(r2)
noncomputable def r3R : VerifiedRegion r3 := verified_action(r3)
noncomputable def r4R : VerifiedRegion r4 := verified_action(r4)
noncomputable def r5R : VerifiedRegion r5 := verified_action(r5)
noncomputable def r6R : VerifiedRegion r6 := verified_action(r6)

noncomputable def rootRegion :=
  r1R.thenDo ((logRegion.first _).thenDo (r2R.thenDo ((logRegion.first _).thenDo
    (r3R.thenDo ((powRegion.first _).thenDo (r4R.thenDo ((powRegion.first _).thenDo
      (r5R.thenDo ((bisLoop.first _).thenDo r6R)))))))))



/-! ### What the root region computes -/

noncomputable def rootF (p : RootIn) : RootIn × Engine.RationalWords.Words :=
  BlockFlow.Word.Exit.Region.fn rootRegion p

theorem midOK_iff (m D : ℕ) (hD : 0 < D) (t : (ℕ × ℕ) × ℕ) :
    midOK m D t = 1 ↔ (m : ℚ) / D * ((m : ℚ) / D) ≤ Engine.RationalWords.decode t := by
  obtain ⟨⟨a, b⟩, c⟩ := t
  have hdec : Engine.RationalWords.decode ((a, b), c) = ((a : ℚ) - b) / c := by
    unfold Engine.RationalWords.decode
    rw [Rat.mkRat_eq_div]
    change (((a : ℤ) - b : ℤ) : ℚ) / c = _
    push_cast
    rfl
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hsq : (m : ℚ) / D * ((m : ℚ) / D) = ((m : ℚ) * m) / (D * D) := by
    rw [div_mul_div_comm]
  have hnn : (0 : ℚ) ≤ (m : ℚ) / D * ((m : ℚ) / D) := by positivity
  rw [hdec]
  unfold midOK
  dsimp only
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl, Nat.cast_zero, div_zero]
    by_cases hm : m = 0
    · simp [hm]
    · have : (0 : ℚ) < (m : ℚ) / D * ((m : ℚ) / D) := by
        have : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
        positivity
      rw [if_neg hm]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (not_le.2 this)⟩
  have hcq : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  rw [if_neg hc]
  by_cases hab : b ≤ a
  · rw [if_pos hab, hsq, div_le_div_iff₀ (mul_pos hDq hDq) hcq]
    have h : (m * m * c ≤ (a - b) * (D * D)) ↔
        (m : ℚ) * m * c ≤ ((a : ℚ) - b) * (D * D) := by
      rw [← Nat.cast_le (α := ℚ)]
      push_cast [Nat.cast_sub hab]
      rfl
    rw [← h]
    split_ifs with g
    · exact iff_of_true rfl g
    · exact iff_of_false (by simp) g
  · rw [if_neg hab]
    refine iff_of_false (by omega) fun h => ?_
    have : ((a : ℚ) - b) / c < 0 := by
      refine div_neg_of_neg_of_pos (sub_neg.2 ?_) hcq
      exact_mod_cast Nat.lt_of_not_le hab
    exact absurd (hnn.trans h) (not_le.2 this)

theorem bis_run (t : (ℕ × ℕ) × ℕ) (H N k : ℕ) (i r lo hi : ℕ) (hi' : i + k ≤ N)
    (h1 : lo ≤ hi) (h2 : hi ≤ H * 2 ^ i) :
    let out := Countdown.run bisFlag bisStep k
      ((r, 0), (lo, hi, 2 ^ i), t, (2 ^ N, H * 2 ^ N))
    out.2.1.2.2 = 2 ^ (i + k) ∧ out.2.1.2.1 ≤ H * 2 ^ (i + k) ∧
      ((out.2.1.2.1 : ℚ) / out.2.1.2.2) =
        (bisect (Engine.RationalWords.decode t) k ((lo : ℚ) / 2 ^ i, (hi : ℚ) / 2 ^ i)).2 := by
  induction k generalizing i r lo hi with
  | zero =>
    refine ⟨rfl, h2, ?_⟩
    change (hi : ℚ) / ((2 ^ i : ℕ) : ℚ) = (hi : ℚ) / 2 ^ i
    push_cast
    rfl
  | succ k ih =>
    intro out
    have hiN : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right two_pos (by omega)
    have hhi : hi ≤ H * 2 ^ N := h2.trans (Nat.mul_le_mul_left _ hiN)
    have hlo : lo ≤ H * 2 ^ N := h1.trans hhi
    have h2i : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
    have hH : H * 2 ^ (i + 1) = 2 * (H * 2 ^ i) := by rw [← h2i]; ring
    have hmid := midOK_iff (lo + hi) (2 ^ (i + 1)) (by positivity) t
    have hcast : ((lo + hi : ℕ) : ℚ) / ((2 ^ (i + 1) : ℕ) : ℚ) =
        ((lo : ℚ) / 2 ^ i + (hi : ℚ) / 2 ^ i) / 2 := by
      push_cast
      rw [pow_succ]
      field_simp
    rw [hcast] at hmid
    have half : ∀ n : ℕ, ((2 * n : ℕ) : ℚ) / 2 ^ (i + 1) = (n : ℚ) / 2 ^ i := by
      intro n
      push_cast
      rw [pow_succ]
      field_simp
    have msum : ((lo + hi : ℕ) : ℚ) / 2 ^ (i + 1) =
        ((lo : ℚ) / 2 ^ i + (hi : ℚ) / 2 ^ i) / 2 := by
      rw [← hcast]
      push_cast
      rfl
    have hstep : out = Countdown.run bisFlag bisStep k
        ((r - 1, 0),
          (if midOK (lo + hi) (2 ^ (i + 1)) t = 1 then (lo + hi, 2 * hi, 2 ^ (i + 1))
            else (2 * lo, lo + hi, 2 ^ (i + 1))), t, (2 ^ N, H * 2 ^ N)) := by
      unfold out
      rw [Countdown.run]
      refine (if_pos rfl).trans ?_
      unfold bisStep bisNext
      dsimp only
      rw [if_pos hiN, if_pos hlo, if_pos hhi, h2i]
    have e : i + (k + 1) = (i + 1) + k := by omega
    rw [hstep, e, bisect]
    dsimp only
    by_cases hm : midOK (lo + hi) (2 ^ (i + 1)) t = 1
    · rw [if_pos hm, if_pos (hmid.1 hm), ← msum, ← half hi]
      exact ih (i + 1) (r - 1) (lo + hi) (2 * hi) (by omega) (by omega) (by omega)
    · rw [if_neg hm, if_neg (fun h => hm (hmid.2 h)), ← msum, ← half lo]
      exact ih (i + 1) (r - 1) (2 * lo) (lo + hi) (by omega) (by omega) (by omega)

/-- The number of bisection steps. -/
def rootRounds (x : Packet) : ℕ := Root.rounds (rootBits (x.size + 2)) x.rootExp

def rootJ (x : Packet) : ℕ := min (97 * x.B + 12) (Nat.log2 x.K)

theorem rootBits_log (x : Packet) : rootBits (x.size + 2) = Nat.log2 (x.size + 2) + 1 := by
  rw [Nat.log2_eq_log_two]
  change Nat.clog 2 (x.size + 2 + 1) = Nat.log 2 (x.size + 2) + 1
  refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 ?_)
    (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).2 ?_))
  · exact Nat.lt_pow_succ_log_self one_lt_two _
  · exact Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (by omega))

theorem rootExp_log (x : Packet) : x.rootExp = rootJ x + (Nat.log2 (x.size + 2) + 1) := by
  unfold Packet.rootExp rootJ
  unfold tightRootCap rootCap upperBits
  rw [rootBits_log]
  omega

theorem root_arg (x : Packet) (t : Engine.RationalWords.Words) :
    ∃ b : Bis, rootF (x, t) = r6 (Countdown.output bisRem bisFlag bisStep b, (x, t)) ∧
      b = ((rootRounds x, 0), (0, 2 ^ x.rootExp, 1), t,
        (2 ^ rootRounds x, 2 ^ x.rootExp * 2 ^ rootRounds x)) := by
  set n := x.size + 2 with hn
  set j := rootJ x with hj
  set rb := Nat.log2 n + 1 with hrb
  have hP : (List.range j).foldl (powStep (j, x.K + 1)) 1 = 2 ^ j := by
    refine pow_fold _ _ ?_
    by_cases hK : x.K = 0
    · have : j = 0 := by
        rw [hj]; unfold rootJ; rw [hK]; simp [Nat.log2_zero]
      rw [this, hK]
      simp
    · have h1 : j ≤ Nat.log2 x.K := min_le_right _ _
      exact (Nat.pow_le_pow_right two_pos h1).trans ((Nat.log2_self_le hK).trans (Nat.le_succ _))
  have hQ : (List.range rb).foldl (powStep (rb, 4 * n)) 1 = 2 ^ rb := by
    refine pow_fold _ _ ?_
    have := Nat.log2_self_le (show n ≠ 0 by omega)
    rw [hrb, pow_succ]
    omega
  have hE : x.rootExp = j + rb := by
    rw [hj, hrb, hn]
    exact rootExp_log x
  have hR : rootRounds x = 2 * (j + rb) + rb + 2 := by
    unfold rootRounds Root.rounds
    rw [rootBits_log, hE]
  have hH : 2 ^ j * 2 ^ rb = 2 ^ x.rootExp := by
    rw [hE]
    exact (pow_add 2 j rb).symm
  have hD : 2 ^ x.rootExp * 2 ^ x.rootExp * 2 ^ rb * 4 = 2 ^ rootRounds x := by
    rw [hR, hE, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  refine ⟨_, ?_, rfl⟩
  have key : rootF (x, t) = r6 (Countdown.output bisRem bisFlag bisStep
      (r5 (((rb, 4 * n), (List.range rb).foldl (powStep (rb, 4 * n)) 1),
        (List.range j).foldl (powStep (j, x.K + 1)) 1, j, rb, (x, t))).1, (x, t)) := rfl
  rw [key, hP, hQ]
  unfold r5
  dsimp only
  rw [hH, hD, ← hR]

theorem root_spec (x : Packet) (t : Engine.RationalWords.Words) :
    (rootF (x, t)).1 = (x, t) ∧
      Engine.RationalWords.decode (rootF (x, t)).2 =
        rootValue (rootBits (x.size + 2)) x.rootExp (Engine.RationalWords.decode t) ∧
      magnitude (rootF (x, t)).2.1 ≤ 2 ^ (x.rootExp + rootRounds x) ∧
      (rootF (x, t)).2.2 = 2 ^ rootRounds x := by
  obtain ⟨b, hb, rfl⟩ := root_arg x t
  have h := bis_run t (2 ^ x.rootExp) (rootRounds x) (rootRounds x) 0 (rootRounds x) 0
    (2 ^ x.rootExp) (by omega) (Nat.zero_le _) (by simp)
  simp only [pow_zero, Nat.zero_add] at h
  rw [hb]
  unfold r6 Countdown.output bisRem
  dsimp only
  obtain ⟨hden, hhi, hv⟩ := h
  refine ⟨rfl, ?_, ?_, hden⟩
  · unfold rootValue
    change _ = (bisect (Engine.RationalWords.decode t) (rootRounds x) (0, 2 ^ x.rootExp)).2
    have e : (((0 : ℕ) : ℚ) / 1, ((2 ^ x.rootExp : ℕ) : ℚ) / 1) =
        ((0 : ℚ), (2 : ℚ) ^ x.rootExp) := by simp
    rw [e] at hv
    rw [← hv]
    unfold Engine.RationalWords.decode
    rw [Rat.mkRat_eq_div]
    change (((_ : ℤ) - (0 : ℕ) : ℤ) : ℚ) / _ = _
    push_cast
    rw [sub_zero]
  · unfold magnitude
    rw [pow_add]
    simpa using hhi

/-! ## Stages of one visit -/

abbrev St := ℕ × ℕ × Packet × IFrame
abbrev Gated := ℕ × IVec × List SignedRatio.Ratio
abbrev M2 := (ℕ × IVec) × St

/-- The frame has the shape of the packet. -/
def shapeOK (st : St) : Prop :=
  st.2.2.2.2.1.length = st.2.2.1.2.length + 2 ∧
    st.2.2.2.2.2.length = (st.2.2.1.2.length + 2) * (st.2.2.1.2.length + 2)

instance : DecidablePred shapeOK := fun _ => by unfold shapeOK; infer_instance

def shapeAct (st : St) : ℕ × St :=
  (if st.2.2.2.2.1.length = st.2.2.1.2.length + 2 then
    (if st.2.2.2.2.2.length = (st.2.2.1.2.length + 2) * (st.2.2.1.2.length + 2) then 1 else 0)
    else 0, st)

noncomputable def shapeR : VerifiedRegion shapeAct := verified_action(shapeAct)

def gIn (st : St) : (Packet × IVec) × (ℕ × ℕ × List Parts) :=
  ((st.2.2.1, (st.2.2.2.1, st.2.2.2.2.1)), (st.1, st.2.1, st.2.2.2.2.2))
def gOut (z : ((Packet × IVec) × Gated) × (ℕ × ℕ × List Parts)) : Gated × St :=
  (z.1.2, (z.2.1, z.2.2.1, z.1.1.1, (z.1.1.2.1, z.1.1.2.2, z.2.2.2)))

noncomputable def gInR : VerifiedRegion gIn := verified_action(gIn)
noncomputable def gOutR : VerifiedRegion gOut := verified_action(gOut)

noncomputable def gateStage (K : GateKernel) :=
  gInR.thenDo ((K.region.first _).thenDo gOutR)

def reqF (z : Gated × St) : (ℕ × Eval.Request) × M2 :=
  let x := z.2.2.2.1
  let f := if z.1.1 = 1 then
    (if x.1.1.2 ≠ 0 then (if 0 < x.2.length then 1 else 0) else 0) else 0
  ((f, (x.1.1.1, x.1.2.1.1, x.1.2.1.2.1, x.1.2.1.2.2, z.1.2.2)), ((z.1.1, z.1.2.1), z.2))

noncomputable def reqR : VerifiedRegion reqF := verified_action(reqF)

def nilEntry (_ : ℕ) (_ : ℕ) : SignedWords := (0, ((0, 0), 0))
def nilWork (_ : ℕ) := 4
instance : Growth nilWork := by unfold nilWork; infer_instance
noncomputable def nilRegion :
    VerifiedRegion (fun n : ℕ => (n, (List.range 0).map (nilEntry n))) :=
  verified_bounded(Algorithm.fillRows (fun _ : ℕ => 0) nilEntry, nilWork,
    BlockFlow.Word.Exit.Pass.fill_cost (fun _ : ℕ => 0) nilEntry)

def n1 (z : (ℕ × Eval.Request) × M2) : ℕ × M2 := (0, z.2)
def n2 (z : (ℕ × List SignedWords) × M2) : Eval.Answer × M2 := ((((0, 0), 0), z.1.2), z.2)
noncomputable def n1R : VerifiedRegion n1 := verified_action(n1)
noncomputable def n2R : VerifiedRegion n2 := verified_action(n2)

def noCall (z : (ℕ × Eval.Request) × M2) : Eval.Answer × M2 := ((((0, 0), 0), []), z.2)

noncomputable def noCallR : VerifiedRegion noCall :=
  (n1R.thenDo ((nilRegion.first _).thenDo n2R)).congr (fun _ => rfl)

def resIn (z : Eval.Answer × M2) : (Packet × IVec × Eval.Answer) × (ℕ × ℕ × List Parts) :=
  ((z.2.2.2.2.1, (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1), z.1),
    (z.2.2.1, z.2.2.2.1, z.2.2.2.2.2.2.2))
def resOut (w : ((Packet × IVec × Eval.Answer) × (ℕ × IVec)) × (ℕ × ℕ × List Parts)) : M2 :=
  ((if w.1.2.1 = 0 then 0 else 1, w.1.2.2),
    (w.2.1, w.2.2.1, w.1.1.1, (w.1.1.2.1.1, w.1.1.2.1.2, w.2.2.2)))
def resSkip (z : Eval.Answer × M2) : M2 := ((if z.2.1.1 = 0 then 1 else 2, z.2.1.2), z.2.2)

noncomputable def resInR : VerifiedRegion resIn := verified_action(resIn)
noncomputable def resOutR : VerifiedRegion resOut := verified_action(resOut)
noncomputable def resSkipR : VerifiedRegion resSkip := verified_action(resSkip)

noncomputable def tagProbe : CheckedProbe (fun z : Eval.Answer × M2 => z.2.1.1 = 1) :=
  compile_checked_probe(fun z : Eval.Answer × ((ℕ × IVec) × (ℕ × ℕ × Packet × IFrame)) =>
    z.2.1.1 = 1)

noncomputable def resStage (K : ResidualKernel) :=
  VerifiedRegion.branch (fun z : Eval.Answer × M2 => z.2.1.1 = 1) tagProbe
    (resInR.thenDo ((K.region.first _).thenDo resOutR)) resSkipR

def cIn (z : M2) : (Packet × IFrame × IVec) × (ℕ × ℕ) :=
  ((z.2.2.2.1, z.2.2.2.2, z.1.2), (z.2.1, z.2.2.1))
def pOut (w : ((Packet × IFrame × IVec) × (IVec × Engine.RationalWords.Words)) × (ℕ × ℕ)) :
    RootIn × (IFrame × IVec × ℕ × ℕ) :=
  ((w.1.1.1, w.1.2.2), (w.1.1.2.1, w.1.2.1, w.2.1, w.2.2))
def fIn (w : (RootIn × Engine.RationalWords.Words) × (IFrame × IVec × ℕ × ℕ)) :
    (Packet × IFrame × IVec × Engine.RationalWords.Words × Engine.RationalWords.Words) ×
      (ℕ × ℕ) :=
  ((w.1.1.1, w.2.1, w.2.2.1, w.1.1.2, w.1.2), (w.2.2.2.1, w.2.2.2.2))
def cOut (w : (Packet × IFrame) × (ℕ × ℕ)) : St := (w.2.1 - 1, w.2.2, w.1.1, w.1.2)

noncomputable def cInR : VerifiedRegion cIn := verified_action(cIn)
noncomputable def pOutR : VerifiedRegion pOut := verified_action(pOut)
noncomputable def fInR : VerifiedRegion fIn := verified_action(fIn)
noncomputable def cOutR : VerifiedRegion cOut := verified_action(cOut)

noncomputable def cutStage (P : PrepKernel) (F : FinishKernel) :=
  cInR.thenDo ((P.region.first _).thenDo (pOutR.thenDo ((rootRegion.first _).thenDo
    (fInR.thenDo ((F.region.first _).thenDo cOutR)))))

/-- The source function of the cut. -/
noncomputable def cutF (P : PrepKernel) (F : FinishKernel) (z : M2) : St :=
  BlockFlow.Word.Exit.Region.fn (cutStage P F) z

def doneF (z : M2) : St :=
  (z.2.1 - 1, (if z.1.1 = 0 then 1 else z.2.2.1), z.2.2.2)

noncomputable def doneR : VerifiedRegion doneF := verified_action(doneF)

noncomputable def cutProbe : CheckedProbe (fun z : M2 => z.1.1 = 1) :=
  compile_checked_probe(fun z : (ℕ × IVec) × (ℕ × ℕ × Packet × IFrame) => z.1.1 = 1)

noncomputable def updStage (P : PrepKernel) (F : FinishKernel) :=
  VerifiedRegion.branch (fun z : M2 => z.1.1 = 1) cutProbe
    (BlockFlow.Word.Exit.Region.opq (cutStage P F)) doneR

/-! ## Routing around the evaluator -/

local macro "wires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [Wire.pair, Wire.fst, Wire.snd, Wire.id,
      Engine.FlagRetry.Glue.count_pair, List.range_eq_range',
      BlockFlow.Word.Exit.Region.take_left_range, BlockFlow.Word.Exit.Region.drop_left_range]
   try simp only [List.nodup_append, BlockFlow.Word.Exit.Region.nodup_range1, List.mem_append,
      List.mem_range'_1, List.nodup_nil, true_and, and_true]
   repeat' (first | exact BlockFlow.Word.Exit.Region.nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

/-! ## The evaluator call -/

noncomputable def shuffleIn (F Q M S : Type) [MachineKit.Control.Layout F]
    [MachineKit.Control.Layout Q] [MachineKit.Control.Layout M] [MachineKit.Control.Layout S]
    [Formalgo.Code F ℕ] [Formalgo.Code Q ℕ] [Formalgo.Code M ℕ] [Formalgo.Code S ℕ] :
    VerifiedRegion (fun z : ((F × Q) × M) × S => ((z.2, z.1.1.2), z.1.2)) :=
  let w := Wire.id (((F × Q) × M) × S)
  wired (Wire.pair (Wire.pair w.snd w.fst.fst.snd) w.fst.snd) (by wires)

noncomputable def shuffleOut (S Q M : Type) [MachineKit.Control.Layout S]
    [MachineKit.Control.Layout Q] [MachineKit.Control.Layout M]
    [Formalgo.Code S ℕ] [Formalgo.Code Q ℕ] [Formalgo.Code M ℕ] :
    VerifiedRegion (fun z : (S × Q) × M => ((z.1.2, z.2), z.1.1)) :=
  let w := Wire.id ((S × Q) × M)
  wired (Wire.pair (Wire.pair w.fst.snd w.snd) w.fst.fst) (by wires)

noncomputable def shuffleSwap (A B : Type) [MachineKit.Control.Layout A]
    [MachineKit.Control.Layout B] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] :
    VerifiedRegion (fun z : A × B => (z.2, z.1)) :=
  let w := Wire.id (A × B)
  wired (Wire.pair w.snd w.fst) (by wires)

noncomputable def shuffleEnd (X P S : Type) [MachineKit.Control.Layout X]
    [MachineKit.Control.Layout P] [MachineKit.Control.Layout S]
    [Formalgo.Code X ℕ] [Formalgo.Code P ℕ] [Formalgo.Code S ℕ] :
    VerifiedRegion (fun z : (X × P) × S => ((z.2, z.1.1), z.1.2)) :=
  let w := Wire.id ((X × P) × S)
  wired (Wire.pair (Wire.pair w.snd w.fst.fst) w.fst.snd) (by wires)

section Store

variable {S : Type} [MachineKit.Control.Layout S] [Formalgo.Code S ℕ]

def wireIn (z : ((ℕ × Eval.Request) × M2) × S) : (S × Eval.Request) × M2 :=
  ((z.2, z.1.1.2), z.1.2)
def wireOut (z : (S × Eval.Answer) × M2) : (Eval.Answer × M2) × S := ((z.1.2, z.2), z.1.1)

noncomputable def wireInR : VerifiedRegion (wireIn (S := S)) :=
  (shuffleIn (ℕ) Eval.Request M2 S).congr (fun _ => rfl)

noncomputable def wireOutR : VerifiedRegion (wireOut (S := S)) :=
  (shuffleOut S Eval.Answer M2).congr (fun _ => rfl)

def evalF (E : Evaluator S) (z : ((ℕ × Eval.Request) × M2) × S) : (Eval.Answer × M2) × S :=
  if z.1.1.1 = 1 then wireOut ((E.run (wireIn z).1), (wireIn z).2) else (noCall z.1, z.2)

noncomputable def callProbe (S : Type) [MachineKit.Control.Layout S] :
    CheckedProbe (fun z : ((ℕ × Eval.Request) × M2) × S => z.1.1.1 = 1) :=
  compile_checked_probe(fun z : ((ℕ × (ℕ × ℕ × ℕ × ℕ × List SignedRatio.Ratio)) ×
    ((ℕ × IVec) × (ℕ × ℕ × Packet × IFrame))) × S => z.1.1.1 = 1)

variable [Loader S] [MachineKit.Control.Layout.MetricBound S]

noncomputable def evalStage (E : Evaluator S) : VerifiedRegion (evalF E) :=
  VerifiedRegion.branch (fun z : ((ℕ × Eval.Request) × M2) × S => z.1.1.1 = 1) (callProbe S)
    (wireInR.thenDo ((E.region.first _).thenDo wireOutR)) (noCallR.first S)

end Store

/-! ## The visit -/

def dropFlag (z : ℕ × St) : St := z.2
def skipF (z : ℕ × St) : St := (z.2.1 - 1, z.2.2)
noncomputable def dropFlagR : VerifiedRegion dropFlag := verified_action(dropFlag)
noncomputable def skipR : VerifiedRegion skipF := verified_action(skipF)

/-! ## Start and readout -/

def initF (p : Packet × IFrame) : St :=
  (2 * (4 * (p.1.2.length + 2) * (p.1.2.length + 2 + 1) *
    (p.1.1.2.2.1.1 + p.1.1.2.2.1.1) + 1), 0, p.1, p.2)
noncomputable def initR : VerifiedRegion initF := verified_action(initF)

def rIn (st : St) : (Packet × IVec) × List Parts :=
  ((st.2.2.1, (st.2.2.2.1, st.2.2.2.2.1)), st.2.2.2.2.2)
def rOut (w : ((Packet × IVec) × List Parts) × List Parts) : Packet × List Parts :=
  (w.1.1.1, w.1.2)
noncomputable def rInR : VerifiedRegion rIn := verified_action(rIn)
noncomputable def rOutR : VerifiedRegion rOut := verified_action(rOut)

def partsNil (_ : ℕ) (_ : ℕ) : Parts := (0, 0)
noncomputable def partsNilRegion :
    VerifiedRegion (fun n : ℕ => (n, (List.range 0).map (partsNil n))) :=
  verified_bounded(Algorithm.fillRows (fun _ : ℕ => 0) partsNil, nilWork,
    BlockFlow.Word.Exit.Pass.fill_cost (fun _ : ℕ => 0) partsNil)

def s1F (st : St) : ℕ × St := (0, st)
def s2F (z : (ℕ × List Parts) × St) : Packet × List Parts := (z.2.2.2.1, z.1.2)
noncomputable def s1R : VerifiedRegion s1F := verified_action(s1F)
noncomputable def s2R : VerifiedRegion s2F := verified_action(s2F)

def noReadF (st : St) : Packet × List Parts := (st.2.2.1, [])

noncomputable def noReadR : VerifiedRegion noReadF :=
  (s1R.thenDo ((partsNilRegion.first _).thenDo s2R)).congr (fun _ => rfl)

noncomputable def doneProbe : CheckedProbe (fun st : St => st.2.1 = 1) :=
  compile_checked_probe(fun st : ℕ × ℕ × Packet × IFrame => st.2.1 = 1)

noncomputable def readStage (K : ReadoutKernel) :=
  VerifiedRegion.branch (fun st : St => st.2.1 = 1) doneProbe
    (rInR.thenDo ((K.region.first _).thenDo rOutR)) noReadR

def readF (K : ReadoutKernel) (st : St) : Packet × List Parts :=
  if st.2.1 = 1 then rOut (K.run (rIn st).1, (rIn st).2) else noReadF st

/-! ## The visit and the loop -/

section Loop

variable {S : Type} [MachineKit.Control.Layout S] [Formalgo.Code S ℕ]

def resF (K : ResidualKernel) (z : Eval.Answer × M2) : M2 :=
  if z.2.1.1 = 1 then resOut (K.run (resIn z).1, (resIn z).2) else resSkip z

noncomputable def updF (K : Kernels) (z : M2) : St :=
  if z.1.1 = 1 then cutF K.prep K.finish z else doneF z

def askF (K : GateKernel) (st : St) : (ℕ × Eval.Request) × M2 :=
  reqF (gOut (K.run (gIn st).1, (gIn st).2))

noncomputable def mainF (K : Kernels) (E : Evaluator S) (z : St × S) : St × S :=
  let e := evalF E (askF K.gate z.1, z.2)
  (updF K (resF K.residual e.1), e.2)

def shapeF (z : St × S) : (ℕ × St) × S := (shapeAct z.1, z.2)

noncomputable def bodyF (K : Kernels) (E : Evaluator S) (z : St × S) : St × S :=
  if (shapeAct z.1).1 = 1 then mainF K E (dropFlag (shapeAct z.1), z.2)
  else (skipF (shapeAct z.1), z.2)

noncomputable def shapeFlagProbe (S : Type) [MachineKit.Control.Layout S] :
    CheckedProbe (fun z : (ℕ × St) × S => z.1.1 = 1) :=
  compile_checked_probe(fun z : (ℕ × (ℕ × ℕ × Packet × IFrame)) × S => z.1.1 = 1)

def rem (z : St × S) : ℕ := z.1.1
def flag (z : St × S) : ℕ := z.1.2.1

instance : Growth (rem (S := S)) := by unfold rem; infer_instance

noncomputable def moreProbe (S : Type) [MachineKit.Control.Layout S] [Formalgo.Code S ℕ] :
    CheckedProbe (Countdown.more (rem (S := S)) flag) :=
  compile_checked_probe(fun z : (ℕ × ℕ × Packet × IFrame) × S => 0 < z.1.1 ∧ z.1.2.1 = 0)

variable [Loader S] [MachineKit.Control.Layout.MetricBound S]

noncomputable def mainR (K : Kernels) (E : Evaluator S) : VerifiedRegion (mainF K E) :=
  (((gInR.thenDo ((K.gate.region.first _).thenDo (gOutR.thenDo reqR))).first S).thenDo
    ((evalStage E).thenDo
      (((resStage K.residual).thenDo (updStage K.prep K.finish)).first S))).congr (fun _ => rfl)

noncomputable def bodyR (K : Kernels) (E : Evaluator S) : VerifiedRegion (bodyF K E) :=
  (((shapeR.first S).thenDo
    (VerifiedRegion.branch (fun z : (ℕ × St) × S => z.1.1 = 1) (shapeFlagProbe S)
      ((dropFlagR.first S).thenDo (mainR K E)) (skipR.first S)))).congr (fun _ => rfl)

/-! ## What one visit does -/

abbrev FrameShape (n : ℕ) (F : IFrame) : Prop := F.Shape n

theorem shape_flag (st : St) (h : st.2.2.2.Shape (st.2.2.1.size + 2)) :
    shapeAct st = (1, st) := by
  unfold shapeAct
  unfold IFrame.Shape Packet.size at h
  rw [if_pos h.1, if_pos h.2]

/-- The cut applied to a frame. -/
def Cut (x : Packet) (F F' : IFrame) (a : Fin (x.size + 2) → ℚ) : Prop :=
  F'.Shape (x.size + 2) ∧
    F'.val (x.size + 2) = nextFrame x.G x.K x.rootExp (F.val (x.size + 2)) a ∧
    F'.1 = x.G ∧ ∀ p, p ∈ F'.2.1 ∨ p ∈ F'.2.2 →
      magnitude p ≤ 4 * (x.G + 1) * (x.K + 1) + (x.size + 2)

theorem cut_spec (K : Kernels) (tag : ℕ) (a : IVec) (rem done : ℕ) (x : Packet) (F : IFrame)
    (hF : F.Shape (x.size + 2)) (ha : a.2.length = x.size + 2) :
    ∃ F', cutF K.prep K.finish ((tag, a), (rem, done, x, F)) = (rem - 1, done, x, F') ∧
      Cut x F F' (a.vec (x.size + 2)) := by
  have hp := K.prep.value x F a hF ha
  have hk := K.prep.keeps (x, F, a)
  set p := K.prep.run (x, F, a) with hpd
  obtain ⟨hu, huv, ht⟩ := hp
  have hr := root_spec x p.2.2
  set rt := (rootF (x, p.2.2)).2 with hrt
  have hroot : rootF (x, p.2.2) = ((x, p.2.2), rt) := Prod.ext hr.1 rfl
  have hfk := K.finish.keeps (x, F, p.2.1, p.2.2, rt)
  have hfv := K.finish.value x F p.2.1 p.2.2 rt hF hu
  have hfg := K.finish.grid (x, F, p.2.1, p.2.2, rt)
  set f := K.finish.run (x, F, p.2.1, p.2.2, rt) with hfd
  refine ⟨f.2, ?_, hfv.1, ?_, hfg.1, hfg.2⟩
  · have e1 : cutF K.prep K.finish ((tag, a), (rem, done, x, F)) =
        (rem - 1, done, f.1, f.2) := by
      have hpo : pOut (p, (rem, done)) = ((x, p.2.2), (F, p.2.1, rem, done)) := by
        unfold pOut
        rw [hk]
      change cOut (K.finish.run (fIn (rootF (pOut (p, (rem, done))).1,
          (pOut (p, (rem, done))).2)).1, (fIn (rootF (pOut (p, (rem, done))).1,
          (pOut (p, (rem, done))).2)).2) = _
      rw [hpo]
      dsimp only
      rw [hroot]
      rfl
    rw [e1, hfk]
  · rw [hfv.2, huv, nextFrame_eq, ← ht, hr.2.1]

theorem center_len {n : ℕ} {F : IFrame} (hF : F.Shape n) : F.center.2.length = n := hF.1

/-- The reply used by the residual. -/
def replyAt (E : Evaluator S) (s : S) (x : Packet) (pts : List SignedRatio.Ratio) :
    Eval.Answer :=
  if x.loads ≠ 0 ∧ 0 < x.size then evalCall E s x.blockId x.bits x.scaleWord x.width pts
  else (((0, 0), 0), [])

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem eval_one (E : Evaluator S) (s : S) (x : Packet) (pts : List SignedRatio.Ratio) (m : M2)
    (f : ℕ) (hf : f = if x.loads ≠ 0 then (if 0 < x.size then 1 else 0) else 0) :
    evalF E (((f, (x.blockId, x.bits, x.scaleWord, x.width, pts)), m), s) =
      ((replyAt E s x pts, m), s) := by
  unfold evalF replyAt
  by_cases h : x.loads ≠ 0 ∧ 0 < x.size
  · have h1 : f = 1 := by rw [hf, if_pos h.1, if_pos h.2]
    rw [if_pos h1, if_pos h]
    exact Prod.ext rfl (E.keeps _)
  · have h1 : f ≠ 1 := by
      rw [hf]
      split_ifs with a b
      exacts [absurd ⟨a, b⟩ h, by omega, by omega]
    rw [if_neg h1, if_neg h]
    rfl

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem residual_reply (E : Evaluator S) (s : S) (x : Packet) (y : Fin (x.size + 2) → ℚ)
    (z : Fin x.size → ℚ) :
    residualOf x y (replyAt E s x (List.ofFn fun j => encode (z j))) =
      residualOf x y (evalCall E s x.blockId x.bits x.scaleWord x.width
        (List.ofFn fun j => encode (z j))) := by
  unfold replyAt
  by_cases h : x.loads ≠ 0 ∧ 0 < x.size
  · rw [if_pos h]
  · rw [if_neg h]
    unfold residualOf replyOf
    simp only [if_neg h]

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
/-- The visit, split by the outcome of the gate. -/
theorem main_eq (K : Kernels) (E : Evaluator S) (s : S) (rem done : ℕ) (x : Packet) (F : IFrame)
    (hF : F.Shape (x.size + 2)) :
    match gateValue x (F.center.vec (x.size + 2)) with
    | .inl a => ∃ g : IVec, g.2.length = x.size + 2 ∧ g.vec (x.size + 2) = a ∧
        (K.gate.run (x, F.center)).2.1 = 0 ∧ (K.gate.run (x, F.center)).2.2.1 = g ∧
        mainF K E ((rem, done, x, F), s) =
          (cutF K.prep K.finish ((1, g), (rem, done, x, F)), s)
    | .inr z => (K.gate.run (x, F.center)).2.1 = 1 ∧
        (K.gate.run (x, F.center)).2.2.2 = List.ofFn (fun j => encode (z j)) ∧
        mainF K E ((rem, done, x, F), s) =
          (updF K (resF K.residual (replyAt E s x (List.ofFn fun j => encode (z j)),
            ((1, (K.gate.run (x, F.center)).2.2.1), (rem, done, x, F)))), s) := by
  have hv := K.gate.value x F.center (center_len hF)
  have hk := K.gate.keeps (x, F.center)
  have ha : askF K.gate (rem, done, x, F) =
      reqF ((K.gate.run (x, F.center)).2, (rem, done, x, F)) := by
    unfold askF
    congr 1
    change gOut (K.gate.run (x, F.center), (rem, done, F.2.2)) = _
    unfold gOut
    rw [hk]
    rfl
  cases hg : gateValue x (F.center.vec (x.size + 2)) with
  | inl a =>
    rw [hg] at hv
    obtain ⟨h0, hl, hvec⟩ := hv
    refine ⟨_, hl, hvec, h0, rfl, ?_⟩
    have hreq : askF K.gate (rem, done, x, F) =
        ((0, (x.blockId, x.bits, x.scaleWord, x.width, (K.gate.run (x, F.center)).2.2.2)),
          ((0, (K.gate.run (x, F.center)).2.2.1), (rem, done, x, F))) := by
      rw [ha]
      unfold reqF
      simp only [h0, zero_ne_one, if_false]
      rfl
    unfold mainF
    simp only [hreq]
    unfold evalF
    simp only [zero_ne_one, if_false]
    unfold noCall resF
    simp only [zero_ne_one, if_false]
    unfold resSkip updF
    simp only [if_true]
  | inr z =>
    rw [hg] at hv
    obtain ⟨h1, hpts⟩ := hv
    refine ⟨h1, hpts, ?_⟩
    have hreq : askF K.gate (rem, done, x, F) =
        ((if x.loads ≠ 0 then (if 0 < x.size then 1 else 0) else 0,
            (x.blockId, x.bits, x.scaleWord, x.width, List.ofFn fun j => encode (z j))),
          ((1, (K.gate.run (x, F.center)).2.2.1), (rem, done, x, F))) := by
      rw [ha]
      unfold reqF
      simp only [h1, if_true, hpts]
      rfl
    unfold mainF
    simp only [hreq]
    rw [eval_one E s x _ _ _ rfl]

theorem res_spec (K : ResidualKernel) (reply : Eval.Answer) (g0 : IVec) (rem done : ℕ)
    (x : Packet) (F : IFrame) (hF : F.Shape (x.size + 2)) :
    match residualOf x (F.center.vec (x.size + 2)) reply with
    | none => ∃ g, resF K (reply, ((1, g0), (rem, done, x, F))) = ((0, g), (rem, done, x, F))
    | some a => ∃ g : IVec, g = (K.run (x, F.center, reply)).2.2 ∧ g.2.length = x.size + 2 ∧
        g.vec (x.size + 2) = a ∧
        resF K (reply, ((1, g0), (rem, done, x, F))) = ((1, g), (rem, done, x, F)) := by
  have hv := K.value x F.center reply (center_len hF)
  have hk := K.keeps (x, F.center, reply)
  have he : resF K (reply, ((1, g0), (rem, done, x, F))) =
      ((if (K.run (x, F.center, reply)).2.1 = 0 then 0 else 1,
        (K.run (x, F.center, reply)).2.2), (rem, done, x, F)) := by
    unfold resF
    simp only [if_true]
    change resOut (K.run (x, F.center, reply), (rem, done, F.2.2)) = _
    unfold resOut
    rw [hk]
    rfl
  cases hr : residualOf x (F.center.vec (x.size + 2)) reply with
  | none =>
    rw [hr] at hv
    exact ⟨_, by rw [he, if_pos hv]⟩
  | some a =>
    rw [hr] at hv
    obtain ⟨h1, hl, hvec⟩ := hv
    exact ⟨_, rfl, hl, hvec, by rw [he, if_neg (by omega)]⟩

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem body_eq (K : Kernels) (E : Evaluator S) (s : S) (rem done : ℕ) (x : Packet)
    (F : IFrame) (hF : F.Shape (x.size + 2)) :
    bodyF K E ((rem, done, x, F), s) = mainF K E ((rem, done, x, F), s) := by
  unfold bodyF
  rw [shape_flag _ hF]
  rfl

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem body_spec (K : Kernels) (E : Evaluator S) (s : S) (rem done : ℕ) (x : Packet)
    (F : IFrame) (hF : F.Shape (x.size + 2)) :
    match probeValue E s x (F.center.vec (x.size + 2)) with
    | none => bodyF K E ((rem, done, x, F), s) = ((rem - 1, 1, x, F), s)
    | some a => ∃ F', bodyF K E ((rem, done, x, F), s) = ((rem - 1, done, x, F'), s) ∧
        Cut x F F' a := by
  rw [probeValue_eq, body_eq K E s rem done x F hF]
  have hm := main_eq K E s rem done x F hF
  cases hg : gateValue x (F.center.vec (x.size + 2)) with
  | inl a =>
    rw [hg] at hm
    obtain ⟨g, hl, hvec, _, _, he⟩ := hm
    obtain ⟨F', hc, hcut⟩ := cut_spec K 1 g rem done x F hF hl
    exact ⟨F', by rw [he, hc], hvec ▸ hcut⟩
  | inr z =>
    rw [hg] at hm
    obtain ⟨_, _, he⟩ := hm
    have hr := res_spec K.residual (replyAt E s x (List.ofFn fun j => encode (z j)))
      (K.gate.run (x, F.center)).2.2.1 rem done x F hF
    rw [residual_reply] at hr
    dsimp only
    cases hres : residualOf x (F.center.vec (x.size + 2)) (evalCall E s x.blockId x.bits
        x.scaleWord x.width (List.ofFn fun j => encode (z j))) with
    | none =>
      rw [hres] at hr
      obtain ⟨g, hg'⟩ := hr
      rw [he, hg']
      rfl
    | some a =>
      rw [hres] at hr
      obtain ⟨g, _, hl, hvec, hg'⟩ := hr
      obtain ⟨F', hc, hcut⟩ := cut_spec K 1 g rem done x F hF hl
      refine ⟨F', ?_, hvec ▸ hcut⟩
      rw [he, hg']
      unfold updF
      simp only [if_true]
      rw [hc]

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
/-- Every visit, on any input, keeps the store and the packet, decrements the
counter and either keeps the frame or installs a grid frame. -/
theorem body_frame (K : Kernels) (E : Evaluator S) (s : S) (rem done : ℕ) (x : Packet)
    (F : IFrame) :
    ∃ done' F', bodyF K E ((rem, done, x, F), s) = ((rem - 1, done', x, F'), s) ∧
      (done' = done ∨ done' = 1) ∧ (F' = F ∨ ∃ a, F.Shape (x.size + 2) ∧ Cut x F F' a) := by
  by_cases hF : F.Shape (x.size + 2)
  · have h := body_spec K E s rem done x F hF
    cases hp : probeValue E s x (F.center.vec (x.size + 2)) with
    | none =>
      rw [hp] at h
      exact ⟨1, F, h, .inr rfl, .inl rfl⟩
    | some a =>
      rw [hp] at h
      obtain ⟨F', he, hc⟩ := h
      exact ⟨done, F', he, .inl rfl, .inr ⟨a, hF, hc⟩⟩
  · refine ⟨done, F, ?_, .inl rfl, .inl rfl⟩
    have h : (shapeAct (rem, done, x, F)).1 ≠ 1 := by
      unfold shapeAct
      unfold IFrame.Shape Packet.size at hF
      dsimp only
      split_ifs with a b
      exacts [absurd ⟨a, b⟩ hF, by omega, by omega]
    unfold bodyF
    rw [if_neg h]
    rfl

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem body_rem (K : Kernels) (E : Evaluator S) (z : St × S) :
    rem (bodyF K E z) = rem z - 1 := by
  obtain ⟨⟨r, d, x, F⟩, s⟩ := z
  obtain ⟨d', F', he, _⟩ := body_frame K E s r d x F
  rw [he]
  rfl

/-! ## The iteration bound -/

def frameCap : Envelope where
  eval m _ := 16 * ((m + 3) * (m + 3))
  mono hm _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  covers m _ := by nlinarith
  small := by
    intro A _ f g hf _
    letI := hf
    letI h3 : Growth (fun x => f x + 3) := Growth.add (f := f) (g := fun _ => 3)
    letI h4 : Growth (fun x => (f x + 3) * (f x + 3)) :=
      Growth.mul (f := fun x => f x + 3) (g := fun x => f x + 3)
    exact Growth.mul (f := fun _ => 16) (g := fun x => (f x + 3) * (f x + 3))

/-- A frame installed by a cut of a packet with values below `m`. -/
def GridFrame (m : ℕ) (x : Packet) (F : IFrame) : Prop :=
  F.Shape (x.size + 2) ∧ F.1 < m ∧ ∀ p, p ∈ F.2.1 ∨ p ∈ F.2.2 →
    magnitude p ≤ 4 * (m * m) + m + 2

def LoopInv (m : ℕ) (z : St × S) : Prop :=
  SizeOK m z.2 ∧ SizeOK m z.1.2.2.1 ∧ z.1.1 < m ∧ z.1.2.1 < m + 2 ∧
    (SizeOK m z.1.2.2.2 ∨ GridFrame m z.1.2.2.1 z.1.2.2.2)

theorem packet_sizes {m : ℕ} {x : Packet} (h : SizeOK m x) :
    x.G < m ∧ x.K < m ∧ x.size < m := by
  obtain ⟨⟨ids, ev, ⟨B, f, G, K⟩, rest⟩, ms⟩ := x
  simp only [SizeOK.pair_iff, SizeOK.nat_iff] at h
  exact ⟨h.1.2.2.1.2.2.1, h.1.2.2.1.2.2.2, ((sizeOK_rows m ms).mp h.2).1⟩

noncomputable def loopBound (K : Kernels) (E : Evaluator S) (price : St × S → ℕ) :
    IterationBound (Kernel.call (bodyF K E) price) where
  cap := frameCap
  inv m _ z := LoopInv m z
  start := by
    intro m z h
    obtain ⟨⟨r, d, x, F⟩, s⟩ := z
    obtain ⟨h, hs⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hr, h⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hd, h⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hx, hF⟩ := SizeOK.pair_iff.mp h
    have hd' := SizeOK.nat_iff.mp hd
    exact ⟨hs, hx, SizeOK.nat_iff.mp hr, show d < m + 2 by omega, .inl hF⟩
  step := by
    intro m k z y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨⟨r, d, x, F⟩, s⟩ := z
    obtain ⟨hs, hxs, hr, hd, hF⟩ := hx
    dsimp only at hs hxs hr hd hF
    obtain ⟨d', F', he, hd', hF'⟩ := body_frame K E s r d x F
    rw [he]
    refine ⟨hs, hxs, show r - 1 < m by omega, show d' < m + 2 by omega, ?_⟩
    rcases hF' with rfl | ⟨a, _, hc⟩
    · exact hF
    · obtain ⟨hG, hK, hn⟩ := packet_sizes hxs
      refine .inr ⟨hc.1, hc.2.2.1 ▸ hG, fun p hp => (hc.2.2.2 p hp).trans ?_⟩
      have h1 : 4 * (x.G + 1) * (x.K + 1) ≤ 4 * (m * m) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hG hK)
      change _ ≤ 4 * (m * m) + m + 2
      omega
  fits := by
    intro m k z _ h
    obtain ⟨⟨r, d, x, F⟩, s⟩ := z
    obtain ⟨hs, hx, hr, hd, hF⟩ := h
    dsimp only at hs hx hr hd hF
    have hm : m ≤ frameCap.eval m k := frameCap.covers m k
    have hbig : 4 * (m * m) + m + 2 < frameCap.eval m k ∧ m + 2 < frameCap.eval m k ∧
        2 * ((m + 2) * (m + 2)) < frameCap.eval m k := by
      change _ < 16 * ((m + 3) * (m + 3)) ∧ _ < 16 * ((m + 3) * (m + 3)) ∧
        _ < 16 * ((m + 3) * (m + 3))
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨hx.widen hm, ?_⟩⟩⟩, hs.widen hm⟩
    rcases hF with hF | ⟨hsh, hden, hmag⟩
    · exact hF.widen hm
    · obtain ⟨_, _, hn⟩ := packet_sizes hx
      have hlen : ∀ (xs : List Parts), xs.length ≤ (m + 2) * (m + 2) →
          (∀ p ∈ xs, magnitude p ≤ 4 * (m * m) + m + 2) →
          SizeOK (frameCap.eval m k) xs := by
        intro xs hl hp
        refine (sizeOK_parts _ _).mpr ⟨by omega, by omega, fun p h => ?_⟩
        have := hp p h
        unfold magnitude at this
        omega
      refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (hden.trans_le hm), SizeOK.pair_iff.mpr
        ⟨hlen _ ?_ (fun p h => hmag p (.inl h)), hlen _ ?_ (fun p h => hmag p (.inr h))⟩⟩
      · rw [hsh.1]
        exact (show x.size + 2 ≤ m + 2 by omega).trans (Nat.le_mul_self _)
      · rw [hsh.2]
        exact Nat.mul_le_mul (by omega) (by omega)

noncomputable def visits (K : Kernels) (E : Evaluator S) :
    VerifiedRegion (Countdown.output rem flag (bodyF K E)) :=
  VerifiedRegion.countdown rem flag (bodyF K E) (bodyR K E) (moreProbe S)
    (fun z _ => body_rem K E z) (loopBound K E (bodyR K E).plan.cost)

/-! ## The whole solve -/

noncomputable def solveF (K : Kernels) (E : Evaluator S) (y : S × Packet) :
    (S × Packet) × List Parts :=
  let a := (K.start.run y.2, y.1)
  let b := Countdown.output rem flag (bodyF K E) (initF a.1, a.2)
  let c := readF K.readout b.1
  ((b.2, c.1), c.2)

noncomputable def solveRegion (K : Kernels) (E : Evaluator S) : VerifiedRegion (solveF K E) :=
  let read : VerifiedRegion (readF K.readout) := (readStage K.readout).congr (fun _ => rfl)
  ((shuffleSwap S Packet).thenDo ((K.start.region.first S).thenDo ((initR.first S).thenDo
    ((visits K E).thenDo ((read.first S).thenDo
      (shuffleEnd Packet (List Parts) S)))))).congr (fun _ => rfl)

/-! ## Correctness -/

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem run_done (K : Kernels) (E : Evaluator S) (k : ℕ) (z : St × S) (h : flag z ≠ 0) :
    Countdown.run flag (bodyF K E) k z = z := by
  cases k with
  | zero => rfl
  | succ k => rw [Countdown.run, if_neg h]

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem run_spec (K : Kernels) (E : Evaluator S) (s : S) (x : Packet) (k : ℕ) (F : IFrame)
    (hF : F.Shape (x.size + 2)) :
    match runValue (probeValue E s x) x.G x.K x.rootExp k (F.val (x.size + 2)) with
    | some w => ∃ r F', Countdown.run flag (bodyF K E) k ((k, 0, x, F), s) = ((r, 1, x, F'), s) ∧
        F'.Shape (x.size + 2) ∧ F'.center.vec (x.size + 2) = w
    | none => ∃ r F', Countdown.run flag (bodyF K E) k ((k, 0, x, F), s) = ((r, 0, x, F'), s) := by
  induction k generalizing F with
  | zero => exact ⟨0, F, rfl⟩
  | succ k ih =>
    have h := body_spec K E s (k + 1) 0 x F hF
    have hstep : Countdown.run flag (bodyF K E) (k + 1) ((k + 1, 0, x, F), s) =
        Countdown.run flag (bodyF K E) k (bodyF K E ((k + 1, 0, x, F), s)) := by
      rw [Countdown.run]
      exact if_pos rfl
    have hc : (F.val (x.size + 2)).1 = F.center.vec (x.size + 2) := rfl
    rw [runValue, hc]
    cases hp : probeValue E s x (F.center.vec (x.size + 2)) with
    | none =>
      rw [hp] at h
      refine ⟨k, F, ?_, hF, rfl⟩
      rw [hstep, h]
      exact run_done K E _ _ (by simp [flag])
    | some a =>
      rw [hp] at h
      obtain ⟨F', he, hcut⟩ := h
      have := ih F' hcut.1
      rw [hcut.2.1] at this
      rw [hstep, he]
      exact this

theorem init_eq (x : Packet) (F : IFrame) :
    initF (x, F) = (Regrid.fuel (x.size + 2) (x.B + x.B), 0, x, F) := rfl

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
theorem solve_eq (K : Kernels) (E : Evaluator S) (y : S × Packet) :
    solveF K E y = (y, answer E y.1 y.2) := by
  obtain ⟨s, x⟩ := y
  have hk := K.start.keeps x
  have hv := K.start.value x
  set F0 := (K.start.run x).2 with hF0
  have hstart : K.start.run x = (x, F0) := Prod.ext hk rfl
  have h := run_spec K E s x (Regrid.fuel (x.size + 2) (x.B + x.B)) F0 hv.1
  rw [hv.2] at h
  rw [answer_eq]
  unfold solveF answerValue solveValue
  simp only [hstart, init_eq]
  have key : ∀ z : St × S, Countdown.output rem flag (bodyF K E) z =
      Countdown.run flag (bodyF K E) (rem z) z := fun _ => rfl
  simp only [key]
  have hrem : rem (S := S) ((Regrid.fuel (x.size + 2) (x.B + x.B), 0, x, F0), s) =
      Regrid.fuel (x.size + 2) (x.B + x.B) := rfl
  rw [hrem]
  cases hr : runValue (probeValue E s x) x.G x.K x.rootExp
      (Regrid.fuel (x.size + 2) (x.B + x.B)) (startFrame x.R) with
  | none =>
    rw [hr] at h
    obtain ⟨r, F', he⟩ := h
    simp only [he]
    rfl
  | some w =>
    rw [hr] at h
    obtain ⟨r, F', he, hsh, hw⟩ := h
    have hrd := K.readout.value x F'.center (center_len hsh)
    have hrk := K.readout.keeps (x, F'.center)
    have : readF K.readout (r, 1, x, F') = (x, (K.readout.run (x, F'.center)).2) := by
      unfold readF
      simp only [if_true]
      change rOut (K.readout.run (x, F'.center), F'.2.2) = _
      unfold rOut
      rw [hrk]
    simp only [he, this, hrd, hw]

/-! ## Cost -/

private theorem log2_le_of_le_pow {a w : ℕ} (h : a ≤ 2 ^ w) : Nat.log2 a ≤ w := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.log2_self_le ha).trans h)

private theorem ivec_le_mono {L₁ L₂ : ℕ} {v : IVec} (h : L₁ ≤ L₂) (hv : v.Le L₁) : v.Le L₂ :=
  ⟨hv.1.trans (Nat.pow_le_pow_right two_pos h),
    fun p hp => (hv.2 p hp).trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem iframe_le_mono {L₁ L₂ : ℕ} {F : IFrame} (h : L₁ ≤ L₂) (hF : F.Le L₁) :
    F.Le L₂ :=
  ⟨hF.1.trans (Nat.pow_le_pow_right two_pos h),
    fun p hp => (hF.2.1 p hp).trans (Nat.pow_le_pow_right two_pos h),
    fun p hp => (hF.2.2 p hp).trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem iframe_center_le {L : ℕ} {F : IFrame} (hF : F.Le L) : F.center.Le L :=
  ⟨hF.1, hF.2.1⟩

private theorem scalar_le_mono {L₁ L₂ : ℕ} {t : Engine.RationalWords.Words} (h : L₁ ≤ L₂)
    (ht : ScalarLe L₁ t) : ScalarLe L₂ t :=
  ⟨ht.1.trans (Nat.pow_le_pow_right two_pos h), ht.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem reply_le_mono {L₁ L₂ : ℕ} {y : Eval.Answer} (h : L₁ ≤ L₂) (hy : ReplyLe L₁ y) :
    ReplyLe L₂ y :=
  fun w hw => (hy w hw).trans (Nat.pow_le_pow_right two_pos h)

private theorem widthAt_add (x : Packet) (w L : ℕ) :
    widthAt x w L = widthAt x w 0 + L := by
  unfold widthAt
  omega

private theorem widthAt_ge_two (x : Packet) (w : ℕ) : w + 2 ≤ widthAt x w 0 := by
  unfold widthAt
  have : 1 ≤ 2 ^ x.fuelH := Nat.one_le_two_pow
  omega

private theorem widthAt_le_mul (x : Packet) (w c : ℕ) :
    widthAt x w (c * widthAt x w 0) ≤ (c + 1) * widthAt x w 0 := by
  rw [widthAt_add, Nat.add_mul, one_mul, add_comm]

private theorem kernelWork_scale {A e κ c : ℕ} {x : Packet} {w L E : ℕ}
    (hκ : κ ≤ 2) (he : e ≤ E) (hL : L ≤ c * widthAt x w 0) :
    kernelWork A e κ x w L ≤ A * (c + 1) ^ E * (x.size + 3) ^ 2 * widthAt x w 0 ^ E := by
  have hw0 : 1 ≤ widthAt x w 0 := by have := widthAt_ge_two x w; omega
  have hwL : widthAt x w L ≤ (c + 1) * widthAt x w 0 := by
    rw [widthAt_add]
    have := widthAt_le_mul x w c
    rw [widthAt_add] at this
    omega
  have h1 : (x.size + 3) ^ κ ≤ (x.size + 3) ^ 2 :=
    Nat.pow_le_pow_right (by omega) hκ
  have h2 : widthAt x w L ^ e ≤ ((c + 1) * widthAt x w 0) ^ E := by
    refine (Nat.pow_le_pow_left hwL e).trans (Nat.pow_le_pow_right ?_ he)
    have : 1 ≤ c + 1 := Nat.succ_pos c
    exact Nat.mul_pos this hw0
  rw [Nat.mul_pow] at h2
  unfold kernelWork
  calc A * (x.size + 3) ^ κ * widthAt x w L ^ e
      ≤ A * (x.size + 3) ^ 2 * ((c + 1) ^ E * widthAt x w 0 ^ E) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    _ = A * (c + 1) ^ E * (x.size + 3) ^ 2 * widthAt x w 0 ^ E := by ring

private theorem rootRounds_le_tight (x : Packet) :
    rootRounds x ≤ Root.rounds (rootBits (x.size + 2))
      (tightRootCap (x.size + 2) x.B (x.B + x.B)) := by
  unfold rootRounds Root.rounds Packet.rootExp
  have : min (tightRootCap (x.size + 2) x.B (x.B + x.B))
      (Nat.log2 x.K + rootBits (x.size + 2)) ≤ tightRootCap (x.size + 2) x.B (x.B + x.B) :=
    min_le_left _ _
  omega

private theorem rootRegion_cost (x : Packet) (t : Engine.RationalWords.Words) {w : ℕ}
    (hw : x.Bounded w) :
    rootRegion.plan.cost (x, t) ≤ 10 * rootRounds x + 2 * widthAt x w 0 + 25 := by
  have hK : Nat.log2 x.K ≤ w := log2_le_of_le_pow (hw.nat x.K (by simp))
  have hJ : rootJ x ≤ rootRounds x := by
    have hE := rootExp_log x
    have hR : rootRounds x = 2 * x.rootExp + (Nat.log2 (x.size + 2) + 1) + 2 := by
      unfold rootRounds Root.rounds
      rw [rootBits_log]
    omega
  have hlog : Nat.log2 (x.size + 2) + 1 ≤ rootRounds x := by
    have hR : rootRounds x = 2 * x.rootExp + (Nat.log2 (x.size + 2) + 1) + 2 := by
      unfold rootRounds Root.rounds
      rw [rootBits_log]
    omega
  have hR : 2 * (rootJ x + (Nat.log2 (x.size + 2) + 1)) + (Nat.log2 (x.size + 2) + 1) + 2 =
      rootRounds x := by
    unfold rootRounds Root.rounds
    rw [rootBits_log, rootExp_log]
  have hw0 : w ≤ widthAt x w 0 := by have := widthAt_ge_two x w; omega
  set arg : Bis := (r5 (((Nat.log2 (x.size + 2) + 1, 4 * (x.size + 2)),
      (List.range (Nat.log2 (x.size + 2) + 1)).foldl
        (powStep (Nat.log2 (x.size + 2) + 1, 4 * (x.size + 2))) 1),
      (List.range (rootJ x)).foldl (powStep (rootJ x, x.K + 1)) 1,
      rootJ x, Nat.log2 (x.size + 2) + 1, (x, t))).1 with harg
  change 1 + (logWork x.K + (1 + (logWork (x.size + 2) + (1 +
    (powWork ((rootJ x, x.K + 1), 1) + (1 +
    (powWork ((Nat.log2 (x.size + 2) + 1, 4 * (x.size + 2)), 1) + (1 +
    (bisLoop.plan.cost arg + 1))))))))) ≤ _
  have hbis := bisLoop_cost arg
  have hrem : arg.1.1 = rootRounds x := hR
  rw [hrem] at hbis
  unfold logWork powWork
  dsimp only
  omega

private theorem rootF_scalarLe (x : Packet) (t : Engine.RationalWords.Words) {w : ℕ}
    (hw : x.Bounded w) : ScalarLe (6 * widthAt x w 0) (rootF (x, t)).2 := by
  have hK : Nat.log2 x.K ≤ w := log2_le_of_le_pow (hw.nat x.K (by simp))
  have hJ : rootJ x ≤ w := (min_le_right _ _).trans hK
  have hE : x.rootExp ≤ w + Nat.log2 (x.size + 2) + 1 := by
    rw [rootExp_log]
    omega
  have hR : rootRounds x ≤ 2 * w + 3 * Nat.log2 (x.size + 2) + 5 := by
    unfold rootRounds Root.rounds
    rw [rootBits_log]
    omega
  have hsum : x.rootExp + rootRounds x ≤ 6 * widthAt x w 0 := by
    unfold widthAt
    have : 1 ≤ 2 ^ x.fuelH := Nat.one_le_two_pow
    omega
  have hspec := root_spec x t
  refine ⟨hspec.2.2.1.trans (Nat.pow_le_pow_right two_pos hsum), ?_⟩
  rw [hspec.2.2.2]
  exact Nat.pow_le_pow_right two_pos (by omega)

private theorem grid_frame_le {x : Packet} {w : ℕ} (hw : x.Bounded w) {F : IFrame}
    (h1 : F.1 = x.G)
    (h2 : ∀ p, p ∈ F.2.1 ∨ p ∈ F.2.2 → magnitude p ≤ 4 * (x.G + 1) * (x.K + 1) + (x.size + 2)) :
    F.Le (3 * widthAt x w 0) := by
  have hG : x.G ≤ 2 ^ w := hw.nat x.G (by simp)
  have hK : x.K ≤ 2 ^ w := hw.nat x.K (by simp)
  have hsz : x.size ≤ 2 ^ w := hw.size
  have h1p : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hw0 : w + 2 ≤ widthAt x w 0 := widthAt_ge_two x w
  have hbound : 4 * (x.G + 1) * (x.K + 1) + (x.size + 2) ≤ 2 ^ (3 * widthAt x w 0) := by
    have hGK : (x.G + 1) * (x.K + 1) ≤ (2 * 2 ^ w) * (2 * 2 ^ w) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
    have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right two_pos (by omega)
    have h19 : 4 * (x.G + 1) * (x.K + 1) + (x.size + 2) ≤ 2 ^ (2 * w + 5) := by
      have : 2 ^ (2 * w + 5) = 32 * 2 ^ (2 * w) := by rw [pow_add]; ring
      rw [this]
      have : 4 * ((2 * 2 ^ w) * (2 * 2 ^ w)) = 16 * 2 ^ (2 * w) := by
        rw [← hsq]; ring
      nlinarith
    exact h19.trans (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨?_, fun p hp => (h2 p (.inl hp)).trans hbound,
    fun p hp => (h2 p (.inr hp)).trans hbound⟩
  rw [h1]
  exact hG.trans (Nat.pow_le_pow_right two_pos (by omega))

/-- Every member coordinate of the frame center lies on the grid `1 / x.G`. -/
private def GridCenter (x : Packet) (F : IFrame) : Prop :=
  ∀ j : Fin x.size, ∃ t : ℤ, F.center.vec (x.size + 2) ⟨j.val + 2, by omega⟩ = (t : ℚ) / x.G

private theorem gridCenter_of_zero {x : Packet} {F : IFrame}
    (h : F.val (x.size + 2) = startFrame x.R) : GridCenter x F := by
  intro j
  refine ⟨0, ?_⟩
  have hc : F.center.vec (x.size + 2) = (startFrame x.R).1 := congrArg Prod.fst h
  rw [hc]
  simp [startFrame]

private theorem gridCenter_of_den {x : Packet} {F : IFrame} (h : F.1 = x.G) :
    GridCenter x F := by
  intro j
  set p := F.2.1.getD (j.val + 2) default
  refine ⟨MachineKit.Signed.domain.decode p, ?_⟩
  change Engine.RationalWords.decode (p, F.1) = _
  rw [h]
  unfold Engine.RationalWords.decode
  rw [Rat.mkRat_eq_div]

/-- Constants depending only on the supplied kernels `K`. -/
private def cFrame (K : Kernels) : ℕ := max K.start.c 3
private def cGate (K : Kernels) : ℕ := K.gate.c * (cFrame K + 1)
private def cRes (K : Kernels) : ℕ := K.residual.c * (cFrame K + 1)
private def cPrep (K : Kernels) : ℕ := max (cFrame K) (max (cGate K) (cRes K))
private def cU (K : Kernels) : ℕ := K.prep.c * (cPrep K + 1)
private def cFin (K : Kernels) : ℕ := max (cFrame K) (max (cU K) 6)

private def maxExp (K : Kernels) : ℕ :=
  max (max K.start.e K.gate.e) (max (max K.residual.e K.prep.e) (max K.finish.e K.readout.e)) + 1

private def bodyConst (K : Kernels) : ℕ :=
  K.gate.A * (cFrame K + 1) ^ maxExp K + K.residual.A * (cFrame K + 1) ^ maxExp K +
    K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K + 100

private def outerConst (K : Kernels) : ℕ :=
  K.start.A + K.readout.A * (cFrame K + 1) ^ maxExp K + 30

private def totalConst (K : Kernels) : ℕ := max (bodyConst K) (outerConst K + 1)

/-- Frame invariant preserved across the search loop. -/
private def GoodFrame (K : Kernels) (x : Packet) (w : ℕ) (F : IFrame) : Prop :=
  F.Shape (x.size + 2) ∧ F.Le (cFrame K * widthAt x w 0) ∧ GridCenter x F

private theorem goodFrame_cut {K : Kernels} {x : Packet} {w : ℕ} (hw : x.Bounded w)
    {F F' : IFrame} {a : Fin (x.size + 2) → ℚ} (hc : Cut x F F' a) :
    GoodFrame K x w F' := by
  refine ⟨hc.1, ?_, gridCenter_of_den hc.2.2.1⟩
  have hle := grid_frame_le hw hc.2.2.1 hc.2.2.2
  exact iframe_le_mono (Nat.mul_le_mul_right _ (le_max_right K.start.c 3)) hle

omit [Loader S] [MachineKit.Control.Layout.MetricBound S] in
/-- Bound on one evaluator call and its returned mantissas when `gateValue` returns `.inr z`. -/
private theorem eval_call_bound (E : Evaluator S) {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ}
    {T Hx : ℕ → ℕ → ℕ} (hE : Implements E F s κ W₀ T Hx)
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
    (k : ℕ) {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} {x : Packet}
    (hx : Gathered c k i order r v x)
    (hcalls : (src c i order).loads = true → 0 < l →
      ∃ (B : Fin F.K) (hw : F.width B = l),
        Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x)
    {w : ℕ} (hw : x.Bounded w) {Fr : IFrame} (hgrid : GridCenter x Fr)
    {z : Fin x.size → ℚ} (hg : gateValue x (Fr.center.vec (x.size + 2)) = .inr z)
    (hcall : x.loads ≠ 0 ∧ 0 < x.size) :
    E.region.plan.cost (s, (x.blockId, x.bits, x.scaleWord, x.width,
        List.ofFn fun j => encode (z j))) ≤ T x.width x.bits ∧
      ReplyLe (w + 1) (evalCall E s x.blockId x.bits x.scaleWord x.width
        (List.ofFn fun j => encode (z j))) := by
  have hl0 : 0 < l := hx.size ▸ hcall.2
  have hloads : (src c i order).loads = true := by
    rw [← hx.loads]
    simp [hcall.1]
  obtain ⟨B, hwidth, hC⟩ := hcalls hloads hl0
  have hszB : F.width B = x.size := hwidth.trans hx.size.symm
  set y := Fr.center.vec (x.size + 2) with hydef
  have hball : ∑ a, y a * y a ≤ x.R ^ 2 ∧
      z = fun j => movedCell x.h (x.base j) (y ⟨j.val + 2, by omega⟩) := by
    unfold gateValue at hg
    split_ifs at hg with hb
    cases hgs : guardScan (-1 / x.h + x.rho) y (List.finRange x.size) with
    | some j => rw [hgs] at hg; cases hg
    | none =>
      rw [hgs] at hg
      cases hg
      exact ⟨hb, rfl⟩
  set zB : Fin (F.width B) → ℚ := fun j => z ⟨j.val, by omega⟩ with hzBdef
  set zr : Fin (F.width B) → ℝ := fun j => (zB j : ℝ) with hzrdef
  have hlist : (List.ofFn fun j : Fin x.size => encode (z j)) =
      List.ofFn fun j : Fin (F.width B) => encode (zB j) := by
    refine List.ext_getElem (by simp [hszB]) fun m hm1 hm2 => ?_
    simp [zB]
  have hbase : ∀ j, 0 < (src c i order).base j :=
    Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i order
  have hzr_pos : zr ∈ posOrthant := by
    intro j
    set j' : Fin x.size := ⟨j.val, by omega⟩
    have hbj : (0 : ℝ) < (x.base j' : ℝ) := by
      rw [hx.base j']
      exact hbase _
    have hbjq : (0 : ℚ) < x.base j' := by exact_mod_cast hbj
    have hzq : (0 : ℚ) < z j' := by
      rw [hball.2]
      dsimp only
      unfold movedCell
      split_ifs with hle
      · exact hbjq
      · exact mul_pos hbjq (lt_of_not_ge hle)
    change (0 : ℝ) < (z j' : ℝ)
    exact_mod_cast hzq
  have hfit : ∀ j : Fin (F.width B), SignedRatio.Fits (encode (zB j)) x.width := by
    intro j
    set j' : Fin x.size := ⟨j.val, by omega⟩
    obtain ⟨t, ht⟩ := hgrid j'
    rw [← hydef] at ht
    have hsq : y ⟨j'.val + 2, by omega⟩ * y ⟨j'.val + 2, by omega⟩ ≤ x.R ^ 2 := by
      refine (Finset.single_le_sum (f := fun a => y a * y a)
        (fun a _ => mul_self_nonneg (y a)) (Finset.mem_univ _)).trans hball.1
    have hsqR : ((t : ℝ) / x.G) ^ 2 ≤ (Cache.Live.R c) ^ 2 := by
      have h1 : (y ⟨j'.val + 2, by omega⟩ : ℝ) ^ 2 ≤ (x.R : ℝ) ^ 2 := by
        have : y ⟨j'.val + 2, by omega⟩ ^ 2 ≤ x.R ^ 2 := by simpa [sq] using hsq
        exact_mod_cast this
      rw [ht, hx.radius] at h1
      push_cast at h1
      exact h1
    have htR : |(t : ℝ) / x.G| ≤ Cache.Live.R c :=
      abs_le_of_sq_le_sq hsqR (Cache.Live.radius_pos c).le
    refine hC.fits j t htR (zB j) ?_
    have hbb : (src c i (order.trans (finCongr hwidth.symm))).base j =
        (src c i order).base (Fin.cast hx.size j') := by
      unfold src Oracle.sourceData
      dsimp only
      congr 3
    have hhh : (src c i (order.trans (finCongr hwidth.symm))).h = (src c i order).h := rfl
    rw [hbb, hhh, ← hx.base j', ← hx.h]
    change (z j' : ℝ) = _
    rw [hball.2]
    dsimp only
    rw [ht]
    unfold movedCell
    have hiff : (1 + x.h * ((t : ℚ) / x.G) ≤ 0) ↔
        ¬ (0 < 1 + (x.h : ℝ) * ((t : ℝ) / x.G)) := by
      rw [not_lt]
      exact_mod_cast Iff.rfl
    by_cases hle : 1 + x.h * ((t : ℚ) / x.G) ≤ 0
    · rw [if_pos hle, if_neg (hiff.1 hle), mul_one]
    · rw [if_neg hle, if_pos (not_not.1 (mt hiff.2 hle))]
      push_cast
      rfl
  have hrep : Represents x.width (List.ofFn fun j => encode (zB j)) zr :=
    ⟨fun j => encode (zB j), rfl, fun j => Engine.RationalWords.model_encode _, hfit⟩
  have heval := hE.eval B x.bits x.width zr _ hC.one_le_bits hC.width hzr_pos hrep
  dsimp only at heval
  rw [hlist, hC.blockId, hC.scaleWord]
  refine ⟨heval.1, fun u hu => ?_⟩
  have hval : Valid x.bits u.2 := (heval.2.1.2.2 u hu).2.1
  have hsc : x.scaleWord ≤ 2 ^ w := hw.nat x.scaleWord (by simp)
  rcases hval with h0 | hp
  · rw [h0]
    exact Nat.zero_le _
  · have hlt : u.2.2 < 2 * x.scaleWord := by
      rw [hC.scaleWord]
      exact hp.2
    have : 2 * 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ, mul_comm]
    omega

private theorem cutStage_cost (K : Kernels) {x : Packet} {w : ℕ} (hw : x.Bounded w)
    (tag : ℕ) (a : IVec) (rem done : ℕ) (F : IFrame)
    (hF : F.Shape (x.size + 2)) (hFLe : F.Le (cFrame K * widthAt x w 0))
    (haLen : a.2.length = x.size + 2)
    (haLe : a.Le (max (cGate K) (cRes K) * widthAt x w 0)) :
    (cutStage K.prep K.finish).plan.cost ((tag, a), (rem, done, x, F)) ≤
      (K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
          (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K +
        10 * rootRounds x + 2 * widthAt x w 0 + 30 := by
  have hFprep : F.Le (cPrep K * widthAt x w 0) :=
    iframe_le_mono (Nat.mul_le_mul_right _ (le_max_left _ _)) hFLe
  have haPrep : a.Le (cPrep K * widthAt x w 0) :=
    ivec_le_mono (Nat.mul_le_mul_right _ (le_max_right _ _)) haLe
  have hpB := K.prep.bound x F a w (cPrep K * widthAt x w 0) hw hFprep haPrep hF haLen
  have hpV := K.prep.value x F a hF haLen
  have hpK := K.prep.keeps (x, F, a)
  set p := K.prep.run (x, F, a) with hpd
  have hpo : pOut (p, (rem, done)) = ((x, p.2.2), (F, p.2.1, rem, done)) := by
    unfold pOut
    rw [hpK]
  have huLe : p.2.1.Le (cU K * widthAt x w 0) := by
    have h1 := widthAt_le_mul x w (cPrep K)
    exact ivec_le_mono (by
      calc K.prep.c * widthAt x w (cPrep K * widthAt x w 0)
          ≤ K.prep.c * ((cPrep K + 1) * widthAt x w 0) := Nat.mul_le_mul_left _ h1
        _ = cU K * widthAt x w 0 := by unfold cU; ring) hpB.2.1
  have htLe : ScalarLe (cU K * widthAt x w 0) p.2.2 := by
    have h1 := widthAt_le_mul x w (cPrep K)
    exact scalar_le_mono (by
      calc K.prep.c * widthAt x w (cPrep K * widthAt x w 0)
          ≤ K.prep.c * ((cPrep K + 1) * widthAt x w 0) := Nat.mul_le_mul_left _ h1
        _ = cU K * widthAt x w 0 := by unfold cU; ring) hpB.2.2
  have hrtLe : ScalarLe (6 * widthAt x w 0) (rootF (x, p.2.2)).2 := rootF_scalarLe x p.2.2 hw
  have hrtK : (rootF (x, p.2.2)).1 = (x, p.2.2) := (root_spec x p.2.2).1
  set rt := (rootF (x, p.2.2)).2 with hrtd
  have hroot : rootF (x, p.2.2) = ((x, p.2.2), rt) := Prod.ext hrtK rfl
  have hFfin : F.Le (cFin K * widthAt x w 0) :=
    iframe_le_mono (Nat.mul_le_mul_right _ (le_max_left _ _)) hFLe
  have huFin : p.2.1.Le (cFin K * widthAt x w 0) :=
    ivec_le_mono (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))) huLe
  have htFin : ScalarLe (cFin K * widthAt x w 0) p.2.2 :=
    scalar_le_mono (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))) htLe
  have hrtFin : ScalarLe (cFin K * widthAt x w 0) rt :=
    scalar_le_mono (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))) hrtLe
  have hfB := K.finish.bound x F p.2.1 p.2.2 rt w (cFin K * widthAt x w 0) hw hFfin huFin htFin
    hrtFin hF hpV.1
  have hpCost : K.prep.region.plan.cost (x, F, a) ≤
      K.prep.A * (cPrep K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K :=
    hpB.1.trans (kernelWork_scale le_rfl (by unfold maxExp; omega) le_rfl)
  have hfCost : K.finish.region.plan.cost (x, F, p.2.1, p.2.2, rt) ≤
      K.finish.A * (cFin K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K :=
    hfB.trans (kernelWork_scale le_rfl (by unfold maxExp; omega) le_rfl)
  have hrCost := rootRegion_cost x p.2.2 hw
  have hcost_eq : (cutStage K.prep K.finish).plan.cost ((tag, a), (rem, done, x, F)) =
      1 + (K.prep.region.plan.cost (x, F, a) + (1 + (rootRegion.plan.cost (x, p.2.2) +
        (1 + (K.finish.region.plan.cost (x, F, p.2.1, p.2.2, rt) + 1))))) := by
    change 1 + (K.prep.region.plan.cost (x, F, a) + (1 +
      (rootRegion.plan.cost (pOut (p, (rem, done))).1 + (1 +
        (K.finish.region.plan.cost (fIn (rootF (pOut (p, (rem, done))).1,
          (pOut (p, (rem, done))).2)).1 + 1))))) = _
    rw [hpo]
    dsimp only
    rw [hroot]
    rfl
  rw [hcost_eq]
  have hdist :
      (K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
          (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K =
        K.prep.A * (cPrep K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K +
          K.finish.A * (cFin K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K := by
    ring
  omega

/-- Cost bound for one search visit at a good frame. -/
private theorem body_cost (K : Kernels) (E : Evaluator S) {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ}
    {T Hx : ℕ → ℕ → ℕ} (hE : Implements E F s κ W₀ T Hx)
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
    (k : ℕ) {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} {x : Packet}
    (hx : Gathered c k i order r v x)
    (hcalls : (src c i order).loads = true → 0 < l →
      ∃ (B : Fin F.K) (hw : F.width B = l),
        Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x)
    {w : ℕ} (hw : x.Bounded w) (rem done : ℕ) {Fr : IFrame} (hFr : GoodFrame K x w Fr) :
    (bodyR K E).plan.cost ((rem, done, x, Fr), s) + 2 ≤
      bodyConst K * ((x.size + 3) ^ 2 +
          4 * Root.rounds (rootBits (x.size + 2))
            (tightRootCap (x.size + 2) x.B (x.B + x.B)) +
          T x.width x.bits + 1) * widthAt x w 0 ^ maxExp K := by
  obtain ⟨hsh, hFLe, hgrid⟩ := hFr
  have hcenLe : Fr.center.Le (cFrame K * widthAt x w 0) := iframe_center_le hFLe
  have hgateB := K.gate.bound x Fr.center w (cFrame K * widthAt x w 0) hw hcenLe (center_len hsh)
  have hgateCost : K.gate.region.plan.cost (x, Fr.center) ≤
      K.gate.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K :=
    hgateB.1.trans (kernelWork_scale (by omega) (by unfold maxExp; omega) le_rfl)
  have hgateK := K.gate.keeps (x, Fr.center)
  have ha : askF K.gate (rem, done, x, Fr) =
      reqF ((K.gate.run (x, Fr.center)).2, (rem, done, x, Fr)) := by
    unfold askF
    congr 1
    change gOut (K.gate.run (x, Fr.center), (rem, done, Fr.2.2)) = _
    unfold gOut
    rw [hgateK]
    rfl
  have hbody_eq : (bodyR K E).plan.cost ((rem, done, x, Fr), s) =
      3 + (1 + (K.gate.region.plan.cost (x, Fr.center) + 2) +
        ((evalStage E).plan.cost (askF K.gate (rem, done, x, Fr), s) +
          ((resStage K.residual).plan.cost (evalF E (askF K.gate (rem, done, x, Fr), s)).1 +
            (updStage K.prep K.finish).plan.cost
              (resF K.residual (evalF E (askF K.gate (rem, done, x, Fr), s)).1)))) := by
    change 1 + (1 + if (shapeAct (rem, done, x, Fr)).1 = 1 then
      1 + ((1 + (K.gate.region.plan.cost (x, Fr.center) + (1 + 1))) +
        ((evalStage E).plan.cost (askF K.gate (rem, done, x, Fr), s) +
          ((resStage K.residual).plan.cost (evalF E (askF K.gate (rem, done, x, Fr), s)).1 +
            (updStage K.prep K.finish).plan.cost
              (resF K.residual (evalF E (askF K.gate (rem, done, x, Fr), s)).1))))
      else 1) = _
    rw [shape_flag _ hsh]
    dsimp only
    rw [if_pos rfl]
    omega
  have hmain : (bodyR K E).plan.cost ((rem, done, x, Fr), s) + 2 ≤
      (K.gate.A * (cFrame K + 1) ^ maxExp K + K.residual.A * (cFrame K + 1) ^ maxExp K +
          K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
          (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K +
        10 * rootRounds x + 2 * widthAt x w 0 + T x.width x.bits + 60 := by
    rw [hbody_eq]
    have hgv := K.gate.value x Fr.center (center_len hsh)
    cases hg : gateValue x (Fr.center.vec (x.size + 2)) with
    | inl a =>
      rw [hg] at hgv
      obtain ⟨h0, hglen, _⟩ := hgv
      set g := (K.gate.run (x, Fr.center)).2.2.1 with hgd
      have hreq : askF K.gate (rem, done, x, Fr) =
          ((0, (x.blockId, x.bits, x.scaleWord, x.width, (K.gate.run (x, Fr.center)).2.2.2)),
            ((0, g), (rem, done, x, Fr))) := by
        rw [ha]
        unfold reqF
        simp only [h0, zero_ne_one, if_false]
        rfl
      have heval_eq : evalF E (askF K.gate (rem, done, x, Fr), s) =
          (((((0, 0), 0), []), ((0, g), (rem, done, x, Fr))), s) := by
        rw [hreq]
        unfold evalF
        simp only [zero_ne_one, if_false]
        rfl
      have heval_cost : (evalStage E).plan.cost (askF K.gate (rem, done, x, Fr), s) = 7 := by
        rw [hreq]
        change (1 + if (0 : ℕ) = 1 then _ else 1 + (4 + 1)) = 7
        simp
      have hres_eq : resF K.residual (evalF E (askF K.gate (rem, done, x, Fr), s)).1 =
          ((1, g), (rem, done, x, Fr)) := by
        rw [heval_eq]
        unfold resF
        simp only [zero_ne_one, if_false]
        rfl
      have hres_cost : (resStage K.residual).plan.cost
          (evalF E (askF K.gate (rem, done, x, Fr), s)).1 = 2 := by
        rw [heval_eq]
        change (1 + if (0 : ℕ) = 1 then _ else 1) = 2
        simp
      have hupd_cost : (updStage K.prep K.finish).plan.cost
          (resF K.residual (evalF E (askF K.gate (rem, done, x, Fr), s)).1) =
          1 + (cutStage K.prep K.finish).plan.cost ((1, g), (rem, done, x, Fr)) := by
        rw [hres_eq]
        change (1 + if (1 : ℕ) = 1 then (cutStage K.prep K.finish).plan.cost _ else 1) = _
        simp
      have hgLe : g.Le (max (cGate K) (cRes K) * widthAt x w 0) := by
        have h1 := widthAt_le_mul x w (cFrame K)
        refine ivec_le_mono ?_ hgateB.2.1
        calc K.gate.c * widthAt x w (cFrame K * widthAt x w 0)
            ≤ K.gate.c * ((cFrame K + 1) * widthAt x w 0) := Nat.mul_le_mul_left _ h1
          _ = cGate K * widthAt x w 0 := by unfold cGate; ring
          _ ≤ max (cGate K) (cRes K) * widthAt x w 0 :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
      have hcut := cutStage_cost K hw 1 g rem done Fr hsh hFLe hglen hgLe
      rw [heval_cost, hres_cost, hupd_cost]
      have hdist :
          (K.gate.A * (cFrame K + 1) ^ maxExp K + K.residual.A * (cFrame K + 1) ^ maxExp K +
              K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
              (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K =
            K.gate.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K +
              K.residual.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 *
                widthAt x w 0 ^ maxExp K +
              (K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
                (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K := by
        ring
      omega
    | inr z =>
      rw [hg] at hgv
      obtain ⟨h1, hpts⟩ := hgv
      set g0 := (K.gate.run (x, Fr.center)).2.2.1 with hg0d
      set pts := List.ofFn (fun j : Fin x.size => encode (z j)) with hptsd
      set fl := if x.loads ≠ 0 then (if 0 < x.size then 1 else 0) else 0 with hfld
      have hreq : askF K.gate (rem, done, x, Fr) =
          ((fl, (x.blockId, x.bits, x.scaleWord, x.width, pts)),
            ((1, g0), (rem, done, x, Fr))) := by
        rw [ha]
        unfold reqF
        simp only [h1, if_true, hpts]
        rfl
      set reply := replyAt E s x pts with hreplyd
      have heval_eq : evalF E (askF K.gate (rem, done, x, Fr), s) =
          ((reply, ((1, g0), (rem, done, x, Fr))), s) := by
        rw [hreq]
        exact eval_one E s x pts _ fl rfl
      have heval_and_rep : (evalStage E).plan.cost (askF K.gate (rem, done, x, Fr), s) ≤
            T x.width x.bits + 7 ∧ ReplyLe (cFrame K * widthAt x w 0) reply := by
        rw [hreq]
        change (1 + if fl = 1 then
            1 + (E.region.plan.cost (s, (x.blockId, x.bits, x.scaleWord, x.width, pts)) + 1)
          else 1 + (4 + 1)) ≤ _ ∧ _
        by_cases hcall : x.loads ≠ 0 ∧ 0 < x.size
        · have hfl1 : fl = 1 := by simp [fl, hcall.1, hcall.2]
          rw [if_pos hfl1]
          have heb := eval_call_bound E hE c k i order hx hcalls hw hgrid hg hcall
          have heb1 : E.region.plan.cost (s, (x.blockId, x.bits, x.scaleWord, x.width, pts)) ≤
              T x.width x.bits := heb.1
          have hw1 : w + 1 ≤ cFrame K * widthAt x w 0 := by
            have := widthAt_ge_two x w
            have hcf : 3 ≤ cFrame K := le_max_right K.start.c 3
            nlinarith
          refine ⟨by omega, ?_⟩
          have hr_eq : reply = evalCall E s x.blockId x.bits x.scaleWord x.width pts := by
            unfold reply replyAt
            rw [if_pos hcall]
          rw [hr_eq]
          exact reply_le_mono hw1 heb.2
        · have hfl0 : fl ≠ 1 := by
            unfold fl
            split_ifs with h1' h2'
            exacts [absurd ⟨h1', h2'⟩ hcall, by omega, by omega]
          rw [if_neg hfl0]
          refine ⟨by omega, ?_⟩
          have hr_eq : reply = (((0, 0), 0), []) := by
            unfold reply replyAt
            rw [if_neg hcall]
          rw [hr_eq]
          intro u hu
          simp at hu
      have hresB := K.residual.bound x Fr.center reply w (cFrame K * widthAt x w 0) hw hcenLe
        heval_and_rep.2 (center_len hsh)
      have hresCost : K.residual.region.plan.cost (x, Fr.center, reply) ≤
          K.residual.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 *
            widthAt x w 0 ^ maxExp K :=
        hresB.1.trans (kernelWork_scale (by omega) (by unfold maxExp; omega) le_rfl)
      have hres_stage_cost : (resStage K.residual).plan.cost
          (evalF E (askF K.gate (rem, done, x, Fr), s)).1 =
          K.residual.region.plan.cost (x, Fr.center, reply) + 3 := by
        rw [heval_eq]
        change (1 + if (1 : ℕ) = 1 then
            1 + (K.residual.region.plan.cost (x, Fr.center, reply) + 1)
          else 1) = _
        simp
        omega
      have hres_spec := res_spec K.residual reply g0 rem done x Fr hsh
      have hupd_cost : (updStage K.prep K.finish).plan.cost
          (resF K.residual (evalF E (askF K.gate (rem, done, x, Fr), s)).1) ≤
          (K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
              (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K +
            10 * rootRounds x + 2 * widthAt x w 0 + 31 := by
        rw [heval_eq]
        cases hro : residualOf x (Fr.center.vec (x.size + 2)) reply with
        | none =>
          rw [hro] at hres_spec
          obtain ⟨g, hg_eq⟩ := hres_spec
          rw [hg_eq]
          change (1 + if (0 : ℕ) = 1 then _ else 1) ≤ _
          simp
        | some a =>
          rw [hro] at hres_spec
          obtain ⟨g, hg_run, hglen, _, hg_eq⟩ := hres_spec
          rw [hg_eq]
          have hgLe : g.Le (max (cGate K) (cRes K) * widthAt x w 0) := by
            rw [hg_run]
            have h1 := widthAt_le_mul x w (cFrame K)
            refine ivec_le_mono ?_ hresB.2
            calc K.residual.c * widthAt x w (cFrame K * widthAt x w 0)
                ≤ K.residual.c * ((cFrame K + 1) * widthAt x w 0) := Nat.mul_le_mul_left _ h1
              _ = cRes K * widthAt x w 0 := by unfold cRes; ring
              _ ≤ max (cGate K) (cRes K) * widthAt x w 0 :=
                Nat.mul_le_mul_right _ (le_max_right _ _)
          have hcut := cutStage_cost K hw 1 g rem done Fr hsh hFLe hglen hgLe
          change (1 + if (1 : ℕ) = 1 then (cutStage K.prep K.finish).plan.cost _ else 1) ≤ _
          simp only [if_true]
          omega
      have hdist :
          (K.gate.A * (cFrame K + 1) ^ maxExp K + K.residual.A * (cFrame K + 1) ^ maxExp K +
              K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
              (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K =
            K.gate.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K +
              K.residual.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 *
                widthAt x w 0 ^ maxExp K +
              (K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) *
                (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K := by
        ring
      have hec := heval_and_rep.1
      omega
  have hw0 : 1 ≤ widthAt x w 0 := by have := widthAt_ge_two x w; omega
  have hW : widthAt x w 0 ≤ widthAt x w 0 ^ maxExp K := by
    have h1 : 1 ≤ maxExp K := by unfold maxExp; omega
    simpa using Nat.pow_le_pow_right hw0 h1
  have hW1 : 1 ≤ widthAt x w 0 ^ maxExp K := hw0.trans hW
  have hD1 : 1 ≤ (x.size + 3) ^ 2 := Nat.one_le_pow 2 (x.size + 3) (by omega)
  have hrt := rootRounds_le_tight x
  set RR := Root.rounds (rootBits (x.size + 2))
    (tightRootCap (x.size + 2) x.B (x.B + x.B))
  set D := (x.size + 3) ^ 2
  set W := widthAt x w 0 ^ maxExp K
  have h10 : 10 * rootRounds x ≤ 3 * (4 * RR) * W := by
    have : 10 * rootRounds x ≤ 3 * (4 * RR) := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ hW1)
  have hT : T x.width x.bits ≤ T x.width x.bits * W := Nat.le_mul_of_pos_right _ hW1
  have hW2 : 2 * widthAt x w 0 + 60 ≤ 62 * D * W := by
    have : 62 * W ≤ 62 * D * W := by
      have : 62 ≤ 62 * D := Nat.le_mul_of_pos_right 62 hD1
      exact Nat.mul_le_mul_right W this
    omega
  have h62 : 62 * D * W ≤ 100 * D * W :=
    Nat.mul_le_mul_right W (Nat.mul_le_mul_right D (by omega))
  refine hmain.trans ?_
  have hbc : bodyConst K =
      (K.gate.A * (cFrame K + 1) ^ maxExp K + K.residual.A * (cFrame K + 1) ^ maxExp K +
        K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K) + 100 := rfl
  rw [hbc]
  set M := K.gate.A * (cFrame K + 1) ^ maxExp K + K.residual.A * (cFrame K + 1) ^ maxExp K +
    K.prep.A * (cPrep K + 1) ^ maxExp K + K.finish.A * (cFin K + 1) ^ maxExp K
  have hexp : (M + 100) * (D + 4 * RR + T x.width x.bits + 1) * W =
      M * D * W + 100 * D * W + (M + 100) * (4 * RR) * W + (M + 100) * T x.width x.bits * W +
        (M + 100) * W := by
    ring
  rw [hexp]
  have h3 : 3 * (4 * RR) * W ≤ (M + 100) * (4 * RR) * W :=
    Nat.mul_le_mul_right W (Nat.mul_le_mul_right (4 * RR) (by omega))
  have hT' : T x.width x.bits * W ≤ (M + 100) * T x.width x.bits * W :=
    Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left _ (by omega))
  omega

/-- Loop induction: preserves `GoodFrame` and charges at most `k` visits. -/
private theorem visits_cost (K : Kernels) (E : Evaluator S) {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ}
    {T Hx : ℕ → ℕ → ℕ} (hE : Implements E F s κ W₀ T Hx)
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
    (k : ℕ) {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} {x : Packet}
    (hx : Gathered c k i order r v x)
    (hcalls : (src c i order).loads = true → 0 < l →
      ∃ (B : Fin F.K) (hw : F.width B = l),
        Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x)
    {w : ℕ} (hw : x.Bounded w) (steps rem done : ℕ) {Fr : IFrame} (hFr : GoodFrame K x w Fr) :
    (∃ rem' done' Fr', Countdown.run flag (bodyF K E) steps ((rem, done, x, Fr), s) =
        ((rem', done', x, Fr'), s) ∧ GoodFrame K x w Fr') ∧
      Countdown.charge flag (bodyF K E) (bodyR K E).plan.cost steps ((rem, done, x, Fr), s) ≤
        steps * (bodyConst K * ((x.size + 3) ^ 2 +
          4 * Root.rounds (rootBits (x.size + 2))
            (tightRootCap (x.size + 2) x.B (x.B + x.B)) +
          T x.width x.bits + 1) * widthAt x w 0 ^ maxExp K) + 1 := by
  induction steps generalizing rem done Fr with
  | zero =>
    exact ⟨⟨rem, done, Fr, rfl, hFr⟩, by simp [Countdown.charge]⟩
  | succ steps ih =>
    by_cases hd : done = 0
    · subst hd
      obtain ⟨done', Fr', hstep, _, hF'⟩ := body_frame K E s rem 0 x Fr
      have hFr' : GoodFrame K x w Fr' := by
        rcases hF' with rfl | ⟨a, _, hc⟩
        · exact hFr
        · exact goodFrame_cut hw hc
      have hbc := body_cost K E hE c k i order hx hcalls hw rem 0 hFr
      obtain ⟨hrun, hchg⟩ := ih (rem - 1) done' hFr'
      have hf0 : flag ((rem, 0, x, Fr), s) = 0 := rfl
      refine ⟨?_, ?_⟩
      · rw [Countdown.run, if_pos hf0, hstep]
        exact hrun
      · rw [Countdown.charge, if_pos hf0, hstep, Nat.succ_mul]
        omega
    · have hfne : ¬ flag ((rem, done, x, Fr), s) = 0 := hd
      refine ⟨⟨rem, done, Fr, ?_, hFr⟩, ?_⟩
      · rw [Countdown.run, if_neg hfne]
      · rw [Countdown.charge, if_neg hfne]
        omega

end Loop

/-- The compiled local solve, assembled from any kernels. The conclusion is that
of `blockStep_region`. -/
theorem blockStep_of_kernels (K : Kernels) {S : Type} [Layout S] [Formalgo.Code S ℕ]
    [Loader S] [Layout.MetricBound S] (E : Evaluator S) :
    ∃ (region : VerifiedRegion (fun y : S × Packet => (y, answer E y.1 y.2))) (A e : ℕ),
      ∀ (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
        Implements E F s κ W₀ T Hx →
        ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
          (k : ℕ), BlockWidth I k →
        ∀ {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
          (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ), c.saddle.Dom r →
          (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
        ∀ (x : Packet), Gathered c k i order r v x →
          ((src c i order).loads = true → 0 < l →
            ∃ (B : Fin F.K) (hw : F.width B = l),
              Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x) →
        ∀ w : ℕ, x.Bounded w →
          region.plan.cost (s, x) ≤ stepWork A e (T x.width x.bits) x w := by
  refine ⟨(solveRegion K E).congr (solve_eq K E), totalConst K, maxExp K, ?_⟩
  intro F s κ W₀ T Hx hE I d q overlap c k _ l i order r v _ _ x hx hcalls w hw
  have hsk := K.start.keeps x
  have hsv := K.start.value x
  have hsb := K.start.bound x w hw
  set F0 := (K.start.run x).2 with hF0d
  have hstart : K.start.run x = (x, F0) := Prod.ext hsk rfl
  have hF0 : GoodFrame K x w F0 :=
    ⟨hsv.1, iframe_le_mono (Nat.mul_le_mul_right _ (le_max_left K.start.c 3)) hsb.2,
      gridCenter_of_zero hsv.2⟩
  set fuel := Regrid.fuel (x.size + 2) (x.B + x.B) with hfueld
  obtain ⟨⟨rem', done', Fr', hrun, hFr'⟩, hvis⟩ :=
    visits_cost K E hE c k i order hx hcalls hw fuel fuel 0 hF0
  have hstartCost : K.start.region.plan.cost x ≤
      K.start.A * (x.size + 3) ^ 2 * widthAt x w 0 ^ maxExp K := by
    have h := hsb.1.trans (kernelWork_scale (c := 0) (E := maxExp K) le_rfl
      (by unfold maxExp; omega) (by simp))
    simpa using h
  have hreadCost : (readStage K.readout).plan.cost (rem', done', x, Fr') ≤
      K.readout.A * (cFrame K + 1) ^ maxExp K * (x.size + 3) ^ 2 *
        widthAt x w 0 ^ maxExp K + 7 := by
    change (1 + if done' = 1 then
        1 + (K.readout.region.plan.cost (x, Fr'.center) + 1)
      else 1 + (4 + 1)) ≤ _
    split_ifs
    · have hrb := K.readout.bound x Fr'.center w (cFrame K * widthAt x w 0) hw
        (iframe_center_le hFr'.2.1) (center_len hFr'.1)
      have hrc := hrb.trans (kernelWork_scale (E := maxExp K) (by omega)
        (by unfold maxExp; omega) le_rfl)
      omega
    · omega
  have hsolve_eq : ((solveRegion K E).congr (solve_eq K E)).plan.cost (s, x) =
      1 + (K.start.region.plan.cost x + (1 +
        (Countdown.charge flag (bodyF K E) (bodyR K E).plan.cost fuel ((fuel, 0, x, F0), s) +
          ((readStage K.readout).plan.cost (rem', done', x, Fr') + 1)))) := by
    change 1 + (K.start.region.plan.cost x + (1 +
      (Countdown.metered rem flag (bodyF K E) (bodyR K E).plan.cost (initF (K.start.run x), s) +
        ((readStage K.readout).plan.cost
          (Countdown.output rem flag (bodyF K E) (initF (K.start.run x), s)).1 + 1)))) = _
    rw [hstart, init_eq]
    have hmet : Countdown.metered rem flag (bodyF K E) (bodyR K E).plan.cost
        ((fuel, 0, x, F0), s) =
        Countdown.charge flag (bodyF K E) (bodyR K E).plan.cost fuel ((fuel, 0, x, F0), s) := rfl
    have hout : Countdown.output rem flag (bodyF K E) ((fuel, 0, x, F0), s) =
        ((rem', done', x, Fr'), s) := hrun
    rw [hmet, hout]
  rw [hsolve_eq]
  set RR := Root.rounds (rootBits (x.size + 2))
    (tightRootCap (x.size + 2) x.B (x.B + x.B))
  set D := (x.size + 3) ^ 2
  set W := widthAt x w 0 ^ maxExp K
  set V := D + 4 * RR + T x.width x.bits + 1
  have hw0 : 1 ≤ widthAt x w 0 := by have := widthAt_ge_two x w; omega
  have hW1 : 1 ≤ W := Nat.one_le_pow _ _ hw0
  have hD1 : 1 ≤ D := Nat.one_le_pow 2 (x.size + 3) (by omega)
  have hDW : 1 ≤ D * W := Nat.mul_pos hD1 hW1
  have hout_le : 1 + (K.start.region.plan.cost x + (1 + (1 +
      ((readStage K.readout).plan.cost (rem', done', x, Fr') + 1)))) ≤
      (outerConst K + 1) * V * W := by
    have h1 : 1 + (K.start.region.plan.cost x + (1 + (1 +
        ((readStage K.readout).plan.cost (rem', done', x, Fr') + 1)))) ≤
        (K.start.A + K.readout.A * (cFrame K + 1) ^ maxExp K + 11) * D * W := by
      have hdist : (K.start.A + K.readout.A * (cFrame K + 1) ^ maxExp K + 11) * D * W =
          K.start.A * D * W + K.readout.A * (cFrame K + 1) ^ maxExp K * D * W + 11 * (D * W) := by
        ring
      omega
    have h2 : K.start.A + K.readout.A * (cFrame K + 1) ^ maxExp K + 11 ≤ outerConst K + 1 := by
      unfold outerConst
      omega
    have hDV : D ≤ V := by unfold V; omega
    calc _ ≤ (K.start.A + K.readout.A * (cFrame K + 1) ^ maxExp K + 11) * D * W := h1
      _ ≤ (outerConst K + 1) * V * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul h2 hDV)
  have htot : ((solveRegion K E).congr (solve_eq K E)).plan.cost (s, x) ≤
      totalConst K * (fuel + 1) * V * W := by
    rw [hsolve_eq]
    have hA1 : bodyConst K ≤ totalConst K := le_max_left _ _
    have hA2 : outerConst K + 1 ≤ totalConst K := le_max_right _ _
    have hmul : totalConst K * (fuel + 1) * V * W =
        fuel * (totalConst K * V * W) + totalConst K * V * W := by ring
    have hstep1 : fuel * (bodyConst K * V * W) ≤ fuel * (totalConst K * V * W) :=
      Nat.mul_le_mul_left fuel (Nat.mul_le_mul_right W (Nat.mul_le_mul_right V hA1))
    have hstep2 : (outerConst K + 1) * V * W ≤ totalConst K * V * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_right V hA2)
    omega
  rw [← hsolve_eq]
  refine htot.trans ?_
  unfold stepWork
  have hV_le : V ≤ (x.size + 3) ^ 2 +
      4 * Root.rounds (rootBits (x.size + 2)) (tightRootCap (x.size + 2) x.B (x.B + x.B)) +
      (x.size + 2) * (x.fuelH + 2) ^ 2 + T x.width x.bits + 1 := by
    unfold V D RR
    omega
  have hW_le : W ≤ (w + x.B + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1) ^ maxExp K := by
    apply Nat.pow_le_pow_left
    unfold widthAt
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left (totalConst K * (fuel + 1)) hV_le) hW_le

end BlockFlow.Word.BlockStep.Region
