import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Width.Cut
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Width

/-! Operand widths of one probe: `hM`, the block map, the scaled residual and
the guards. -/

namespace BlockFlow.Word.BlockStep.Width

open Engine Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (encode decode)
open BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Applications.Power.Arithmetic
open BlockFlow.Word.Eval
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision

variable {W : ℕ}

/-! ## The scalar kernel `hM` -/

theorem w_natPow (e : ℕ) : RatWidth (e + 1) ((2 : ℚ) ^ e) := by
  have := RatWidth.ofNat (n := 2 ^ e) (w := e) le_rfl
  simpa using this

theorem powM_tr (e : ℕ) (hW : e + 2 ≤ W) :
    Tr W (fun r => r = (2 : ℚ) ^ e) (powM (1 : ℚ) 2 e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powM]
    split
    · next h => subst h; exact Tr.pure (by simp)
    · next h =>
      refine (ih (e / 2) (by omega) (by omega)).bind fun z hz => ?_
      subst hz
      have hsq : (2 : ℚ) ^ (e / 2) * 2 ^ (e / 2) = 2 ^ (e / 2 + e / 2) := (pow_add _ _ _).symm
      have wz : RatWidth W ((2 : ℚ) ^ (e / 2)) := mw (w_natPow _) (by omega)
      refine Tr.ask ⟨wz, wz⟩ rfl ?_
      rw [hsq]
      split
      · next h2 => exact Tr.pure (by congr 1; omega)
      · next h2 =>
        refine Tr.last ⟨mw (w_natPow _) (by omega), mw w_two (by omega)⟩ rfl ?_
        rw [← pow_succ]
        congr 1
        omega

theorem powerTwo_tr (e : ℕ) (hW : e + 2 ≤ W) :
    Tr W (fun r => r = (2 : ℚ) ^ e) (powerTwoM (V := ℚ) e) := by
  unfold powerTwoM
  refine Tr.ask (mw RatWidth.one (by omega)) rfl ?_
  refine Tr.ask (mw w_two (by omega)) rfl ?_
  exact powM_tr e hW

theorem search_tr (test : ℕ → Method (OpRet ℚ) Bool)
    (h : ∀ j, Tr W (fun _ => True) (test j)) (fuel lo : ℕ) :
    Tr W (fun _ => True) (ceilingSearchM test fuel lo) := by
  induction fuel generalizing lo with
  | zero =>
    refine (h lo).bind fun b _ => ?_
    cases b <;> exact Tr.pure trivial
  | succ fuel ih =>
    refine (h _).bind fun b _ => ?_
    cases b <;> exact ih _

theorem ceiling_tr (test : ℕ → Method (OpRet ℚ) Bool)
    (h : ∀ j, Tr W (fun _ => True) (test j)) (fuel : ℕ) :
    Tr W (fun _ => True) (ceilingM test fuel) := by
  refine (h _).bind fun b _ => ?_
  cases b
  · exact Tr.pure trivial
  · exact (search_tr test h _ _).bind fun _ _ => Tr.pure trivial

/-- Output width of `hM` on an operand of width `F`. -/
def hW (F f : ℕ) : ℕ := F + 2 * 2 ^ f + 20

theorem hPositive_tr {F f : ℕ} (t : ℚ) (ht : RatWidth F t) (hbound : hW F f ≤ W) :
    Tr W (RatWidth (hW F f)) (hPositiveM t f) := by
  unfold hW at hbound ⊢
  have h1 : RatWidth (F + 2) (t + 1) := (RatWidth.add_tight ht RatWidth.one).mono (by omega)
  have hfirst : Tr W (fun r => r = t + 1) (Expr.val t + 1 : Expr ℚ).run := by
    change Tr W (fun r => r = t + 1)
      (Method.ask (R := OpRet ℚ) (.const 1) >>= fun y =>
        Method.ask (R := OpRet ℚ) (.add t y))
    refine Tr.ask (mw RatWidth.one (by omega)) rfl ?_
    exact Tr.last ⟨mw ht (by omega), mw RatWidth.one (by omega)⟩ rfl rfl
  unfold hPositiveM
  refine hfirst.bind fun tt htt => ?_
  subst htt
  have htest : ∀ j, Tr W (fun _ => True) (powerTestM (t + 1) f j) := by
    intro j
    unfold powerTestM
    have hj : min j (exponentCap f) ≤ 2 ^ f := min_le_right _ _
    refine (powerTwo_tr _ (by omega)).bind fun p hp => ?_
    subst hp
    exact Tr.last ⟨mw h1 (by omega), mw (w_natPow _) (by omega)⟩ rfl trivial
  refine (ceiling_tr _ htest f).bind fun k _ => ?_
  cases k with
  | none => exact Tr.last (mw w_zero (by omega)) rfl (mw w_zero (by omega))
  | some k =>
    dsimp only
    generalize hj : min (k - 1) (exponentCap f) = j
    have hjf : j ≤ 2 ^ f := hj ▸ min_le_right _ _
    refine (powerTwo_tr j (by omega)).bind fun p hp => ?_
    subst hp
    have hp := w_natPow j
    have hq := w_div h1 hp
    have hjw : RatWidth (j + 1) (j : ℚ) := RatWidth.ofNat (Nat.lt_two_pow_self (n := j)).le
    have hs := RatWidth.add_tight hq hjw
    change Tr W (RatWidth (F + 2 * 2 ^ f + 20))
      (((Method.ask (R := OpRet ℚ) (.div (t + 1) ((2 : ℚ) ^ j)) >>= fun a =>
          Method.ask (R := OpRet ℚ) (.const (j : ℚ)) >>= fun b =>
          Method.ask (R := OpRet ℚ) (.add a b)) >>= fun c =>
        Method.ask (R := OpRet ℚ) (.const 1) >>= fun d =>
        Method.ask (R := OpRet ℚ) (.sub c d)))
    simp only [bind_assoc]
    refine Tr.ask ⟨mw h1 (by omega), mw hp (by omega)⟩ rfl ?_
    refine Tr.ask (mw hjw (by omega)) rfl ?_
    refine Tr.ask ⟨mw hq (by omega), mw hjw (by omega)⟩ rfl ?_
    refine Tr.ask (mw RatWidth.one (by omega)) rfl ?_
    exact Tr.last ⟨mw hs (by omega), mw RatWidth.one (by omega)⟩ rfl
      (mw (w_sub hs RatWidth.one) (by omega))

theorem hM_tr {F f : ℕ} (x : ℚ) (hx : RatWidth F x) (hF : 1 ≤ F) (hbound : hW F f + 4 ≤ W) :
    Tr W (RatWidth (hW F f + 2)) (hM x f) := by
  have hF' : F ≤ hW F f := by unfold hW; omega
  unfold hM signedM
  refine Tr.ask (mw w_zero (by omega)) rfl ?_
  refine Tr.ask ⟨mw w_zero (by omega), mw hx (by omega)⟩ rfl ?_
  refine Tr.ask (mw hx (by omega)) rfl ?_
  refine (hPositive_tr _ (w_abs hx) (by omega)).bind fun y hy => ?_
  split
  · exact Tr.pure (mw hy (by omega))
  · exact Tr.last ⟨mw w_zero (by omega), mw hy (by omega)⟩ rfl
      ((w_sub w_zero hy).mono (by omega))

/-! ## The block map -/

theorem moved_tr {k a F : ℕ} (d : Oracle.Data ℚ k) (r : Fin k → ℚ)
    (hh : RatWidth a d.h) (hb : ∀ j, RatWidth a (d.base j)) (hr : ∀ j, RatWidth F (r j))
    (hbound : F + 2 * a + 4 ≤ W) :
    Tr W (fun z => ∀ j, RatWidth (F + 2 * a + 3) (z j)) (Oracle.movedM 0 1 d r) := by
  refine Tr.gather fun j => ?_
  unfold Oracle.movedCellM
  have h1 := RatWidth.mul_tight hh (hr j)
  have h2 := RatWidth.add_tight RatWidth.one h1
  refine Tr.ask ⟨mw hh (by omega), mw (hr j) (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw RatWidth.one (by omega), mw h1 (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw h2 (by omega), mw w_zero (by omega)⟩ rfl ?_
  split
  · exact Tr.pure (mw (hb j) (by omega))
  · exact Tr.last ⟨mw (hb j) (by omega), mw h2 (by omega)⟩ rfl
      ((RatWidth.mul_tight (hb j) h2).mono (by omega))

/-- Output width of one residual cell. -/
def resW (a dw gw lw zw : ℕ) : ℕ := 2 * a + dw + gw + 3 * lw + zw + 4

theorem residual_tr {k a dw gw lw zw : ℕ} (d : Oracle.Data ℚ k) (den : ℚ) (z g : Fin k → ℚ)
    (htau : RatWidth a d.tau) (hbase : ∀ j, RatWidth a (d.base j))
    (hden : RatWidth dw den) (hg : ∀ j, RatWidth gw (g j))
    (hlin : ∀ j, RatWidth lw (d.linear j)) (hmult : ∀ j, RatWidth lw (d.mult j))
    (hprice : ∀ j, RatWidth lw (d.price j)) (hz : ∀ j, RatWidth zw (z j))
    (hbound : resW a dw gw lw zw ≤ W) :
    Tr W (fun o => ∀ j, RatWidth (resW a dw gw lw zw) (o j))
      (Oracle.residualM d den z g) := by
  unfold resW at hbound ⊢
  refine Tr.gather fun j => ?_
  unfold Oracle.residualCellM
  have h1 := RatWidth.mul_tight htau (hg j)
  have h2 := RatWidth.add_tight h1 (hlin j)
  have h3 := w_div (hmult j) (hz j)
  have h4 := w_sub h2 h3
  have h5 := w_sub h4 (hprice j)
  have h6 := w_div (hbase j) hden
  refine Tr.ask ⟨mw htau (by omega), mw (hg j) (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw h1 (by omega), mw (hlin j) (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw (hmult j) (by omega), mw (hz j) (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw h2 (by omega), mw h3 (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw h4 (by omega), mw (hprice j) (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw (hbase j) (by omega), mw hden (by omega)⟩ rfl ?_
  exact Tr.last ⟨mw h6 (by omega), mw h5 (by omega)⟩ rfl
    ((RatWidth.mul_tight h6 h5).mono (by omega))

/-! ## The probe -/

/-- Frame-entry width. -/
def frameW (w : ℕ) : ℕ := 2 * w + 5

/-- Width of the residual entries before rounding. -/
def exactW (w f : ℕ) : ℕ := 2 * 2 ^ f + 40 * w + 80

/-- Width of the returned cut entries. -/
def normalW (w f : ℕ) : ℕ := 2 * 2 ^ f + 42 * w + 90

theorem w_decode {a : Ratio} {w : ℕ} (h : Fits a w) : RatWidth (w + 1) (decode a) :=
  decodeWidth h

theorem w_scaledEntry {w S P E : ℕ} (y : SignedWords) (hP : P ≤ 2 ^ w) :
    RatWidth (2 * w + 3) (scaledEntry S P E y) := by
  unfold scaledEntry gridQ
  set a := clampQ 2 (replyValue S y / 2 ^ E) with ha
  have h2 : |a| ≤ 2 := by
    rw [abs_le, ha]
    unfold clampQ
    push_cast
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hz : RatWidth (w + 2) ((⌊(P : ℚ) * a⌋ : ℤ) : ℚ) := by
    have hPa : |(P : ℚ) * a| ≤ 2 * P := by
      rw [abs_mul, Nat.abs_cast, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    obtain ⟨hl, hu⟩ := abs_le.mp hPa
    have h1 : -(2 * P : ℤ) ≤ ⌊(P : ℚ) * a⌋ := Int.le_floor.mpr (by push_cast; exact hl)
    have h3 : ⌊(P : ℚ) * a⌋ ≤ (2 * P : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
    refine ⟨?_, ?_⟩
    · rw [Rat.num_intCast, pow_add]
      have : 0 < 2 ^ w := pow_pos two_pos _
      omega
    · rw [Rat.den_intCast]
      exact Nat.one_lt_two_pow (by omega)
  have hPw : RatWidth (w + 1) (P : ℚ) := RatWidth.ofNat hP
  exact (w_div hz hPw).mono (by omega)

theorem w_gridQ {w e P : ℕ} {q : ℚ} (hq : RatWidth e q) (hP : P ≤ 2 ^ w) :
    RatWidth (e + 2 * w + 3) (gridQ P q) := by
  unfold gridQ
  have hz : RatWidth (w + e + 2) ((⌊(P : ℚ) * q⌋ : ℤ) : ℚ) := by
    have hPq : |(P : ℚ) * q| ≤ (2 ^ (w + e) : ℕ) := by
      rw [abs_mul, Nat.abs_cast, pow_add, Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast hP) hq.abs_le (abs_nonneg _) (Nat.cast_nonneg _)
    obtain ⟨hl, hu⟩ := abs_le.mp hPq
    have h1 : -((2 ^ (w + e) : ℕ) : ℤ) ≤ ⌊(P : ℚ) * q⌋ :=
      Int.le_floor.mpr (by rw [Int.cast_neg, Int.cast_natCast]; exact hl)
    have h3 : ⌊(P : ℚ) * q⌋ ≤ ((2 ^ (w + e) : ℕ) : ℤ) :=
      Int.floor_le_iff.mpr (by rw [Int.cast_natCast]; linarith)
    refine ⟨?_, ?_⟩
    · rw [Rat.num_intCast, show w + e + 2 = (w + e) + 1 + 1 by omega, pow_succ, pow_succ]
      have : 0 < 2 ^ (w + e) := pow_pos two_pos _
      omega
    · rw [Rat.den_intCast]
      exact Nat.one_lt_two_pow (by omega)
  have hPw : RatWidth (w + 1) (P : ℚ) := RatWidth.ofNat hP
  exact (w_div hz hPw).mono (by omega)

variable {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
  {x : Packet} {w : ℕ}

theorem residualProbe_tr (hx : x.Bounded w) (y : Fin (x.size + 2) → ℚ)
    (hy : ∀ a, RatWidth (frameW w) (y a))
    (hbound : 2 * normalW w x.fuelH + 3 * frameW w + 40 ≤ W) :
    Tr W (fun o => ∀ g, o = some g →
        Common (frameW w) g ∧ ∀ a, RatWidth (normalW w x.fuelH) (g a))
      (residualProbe E s x y) := by
  have hN : normalW w x.fuelH ≤ W := by omega
  have hsize : x.size + 2 ≤ 2 ^ (w + 2) := by
    have := hx.size
    have : 0 < 2 ^ w := pow_pos two_pos _
    rw [pow_add]
    omega
  unfold frameW at hy
  unfold normalW at hN
  have sc : ∀ a ∈ [x.1.2.2.2.2.1.1, x.1.2.2.2.2.1.2.1, x.1.2.2.2.2.1.2.2.1,
      x.1.2.2.2.2.1.2.2.2, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2.1,
      x.1.2.2.2.2.2.2.2], RatWidth (w + 1) (decode a) := fun a ha => w_decode (hx.scalar a ha)
  have hh : RatWidth (w + 1) x.h := sc _ (by simp)
  have hal : RatWidth (w + 1) x.alpha := sc _ (by simp)
  have hta : RatWidth (w + 1) x.tau := sc _ (by simp)
  have hrate : RatWidth (w + 1) x.rate := sc _ (by simp)
  have hom : RatWidth (w + 1) x.omega := sc _ (by simp)
  have hmem := fun j : Fin x.size => hx.member (x.2.get j) (List.get_mem _ _)
  have hbase : ∀ j, RatWidth (w + 1) (x.base j) := fun j => w_decode (hmem j).1
  have hlin : ∀ j, RatWidth (w + 1) (x.linear j) := fun j => w_decode (hmem j).2.1
  have hpr : ∀ j, RatWidth (w + 1) (x.price j) := fun j => w_decode (hmem j).2.2.1
  have hmu : ∀ j, RatWidth (w + 1) (x.mult j) := fun j => w_decode (hmem j).2.2.2.1
  have hrhs : ∀ j, RatWidth (w + 1) (x.rhs j) := fun j => w_decode (hmem j).2.2.2.2
  have hP : x.P ≤ 2 ^ w := hx.nat _ (by simp)
  have hMw : x.M ≤ 2 ^ w := hx.nat _ (by simp)
  have hr : ∀ j : Fin x.size, RatWidth (2 * w + 5) (y ⟨j.val + 2, by omega⟩) := fun j => hy _
  unfold residualProbe
  refine (moved_tr (W := W) x.oracleData (fun j => y ⟨j.val + 2, by omega⟩) hh hbase hr
    (by omega)).bind fun z hz => ?_
  extract_lets reply σ
  have hreply : ∀ j, RatWidth (2 * w + 3) (reply.2 j) := by
    intro j
    simp only [reply, scaledReply]
    split
    · exact w_scaledEntry _ hP
    · exact mw w_zero (by omega)
  have hσ : RatWidth (w + 1) σ := by
    simp only [σ, blockScale]
    split
    · next h =>
      have := RatWidth.ofNat (h.trans hMw)
      push_cast at this
      exact this.inv
    · exact mw w_zero (by omega)
  clear_value reply σ
  unfold gradientL Oracle.blockM
  simp only [bind_assoc]
  refine Tr.ask (mw w_zero (by omega)) rfl ?_
  refine Tr.ask (mw RatWidth.one (by omega)) rfl ?_
  have hden := RatWidth.mul_tight hal hh
  refine Tr.ask ⟨mw hal (by omega), mw hh (by omega)⟩ rfl ?_
  refine (moved_tr (W := W) (scaleData σ x.oracleData) (fun j => y ⟨j.val + 2, by omega⟩)
    hh hbase hr (by omega)).bind fun z' hz' => ?_
  have hcost : Tr W (fun g => ∀ j, RatWidth (2 * w + 3) (g j))
      (if (scaleData σ x.oracleData).loads = true then (pure reply.2 :
        Method (OpRet ℚ) (Fin x.size → ℚ)) else pure fun _ => 0) := by
    split
    · exact Tr.pure hreply
    · exact Tr.pure fun _ => mw w_zero (by omega)
  refine hcost.bind fun g hg => ?_
  have hres := residual_tr (W := W) (a := w + 1) (dw := w + 1 + (w + 1)) (gw := 2 * w + 3)
    (lw := w + 1 + (w + 1)) (zw := 2 * w + 5 + 2 * (w + 1) + 3)
    (scaleData σ x.oracleData) (x.alpha * x.h) z' g hta hbase hden hg
    (fun j => RatWidth.mul_tight hσ (hlin j)) (fun j => RatWidth.mul_tight hσ (hmu j))
    (fun j => RatWidth.mul_tight hσ (hpr j)) hz' (by unfold resW; omega)
  refine hres.bind fun o ho => ?_
  have hexact : exactW w x.fuelH ≤ W := by unfold exactW; omega
  unfold exactW at hexact
  have hgrad : Tr W (fun g => ∀ a, RatWidth (exactW w x.fuelH) (g a))
      (Method.gather fun a : Fin (x.size + 2) => do
        let h ← hM (y a) x.fuelH
        let hx ← Method.ask (R := OpRet ℚ) (.mul σ h)
        if ha : 2 ≤ a.val then
          let j : Fin x.size := ⟨a.val - 2, by have := a.isLt; omega⟩
          let sc ← Method.ask (R := OpRet ℚ) (.div (o j) x.rate)
          let rc ← Method.ask (R := OpRet ℚ) (.sub sc (σ * x.rhs j))
          Method.ask (R := OpRet ℚ) (.add hx rc)
        else pure hx) := by
    refine Tr.gather fun a => ?_
    refine (hM_tr (W := W) (y a) (hy a) (by omega) (by unfold Width.hW; omega)).bind
      fun h hh' => ?_
    have h1 := RatWidth.mul_tight hσ hh'
    refine Tr.ask ⟨mw hσ (by omega), mw hh' (by unfold Width.hW; omega)⟩ rfl ?_
    unfold Width.hW at h1
    split
    · next ha =>
      have h2 := w_div (ho ⟨a.val - 2, by have := a.isLt; omega⟩) hrate
      have h3 := RatWidth.mul_tight hσ (hrhs ⟨a.val - 2, by have := a.isLt; omega⟩)
      have h4 := w_sub h2 h3
      unfold resW at h2 h4
      refine Tr.ask ⟨mw (ho _) (by unfold resW; omega), mw hrate (by omega)⟩ rfl ?_
      refine Tr.ask ⟨mw h2 (by omega), mw h3 (by omega)⟩ rfl ?_
      exact Tr.last ⟨mw h1 (by omega), mw h4 (by omega)⟩ rfl
        ((RatWidth.add_tight h1 h4).mono (by unfold exactW; omega))
    · exact Tr.pure (h1.mono (by unfold exactW; omega))
  refine hgrad.bind fun ex hex => ?_
  have hgr : ∀ a, RatWidth (normalW w x.fuelH) (gridQ x.P (ex a)) := fun a =>
    (w_gridQ (hex a) hP).mono (by unfold exactW normalW; omega)
  have hgr' : ∀ a, RatWidth (normalW w x.fuelH)
      ((fun a => gridQ x.P (ex a) : Fin (x.size + 2) → ℚ) a) := hgr
  have hgr_def : ∀ a, (fun a => gridQ x.P (ex a) : Fin (x.size + 2) → ℚ) a =
      gridQ x.P (ex a) := fun _ => rfl
  generalize (fun a => gridQ x.P (ex a) : Fin (x.size + 2) → ℚ) = gr at hgr' hgr_def ⊢
  clear hgr
  have hgr := hgr'
  unfold frameW at hbound
  have hPb : max x.P 1 ≤ 2 ^ w := max_le hP Nat.one_le_two_pow
  have hgd : ∀ a, Denom (max x.P 1) (gr a) := by
    intro a
    rw [hgr_def]
    exact denom_int_div _ _
  have hcommon : Common (frameW w) gr :=
    ⟨_, by omega, hPb.trans (Nat.pow_le_pow_right two_pos (by unfold frameW; omega)), hgd⟩
  refine (dot_tr gr gr (W := W) hsize (by omega) hPb (by omega) hPb hgd hgd hgr hgr
    (by omega)).bind fun q hq => ?_
  replace hq := hq.1
  have hw2 : RatWidth (w + 1 + 2) (x.omega / 2) := w_div hom w_two
  have hsq : RatWidth (w + 1 + (w + 1 + 2) + (w + 1 + (w + 1 + 2)))
      ((σ * (x.omega / 2)) ^ 2) := by
    rw [pow_two]
    have h := RatWidth.mul_tight hσ hw2
    exact RatWidth.mul_tight h h
  refine Tr.ask ⟨mw hq (by omega), mw hsq (by omega)⟩ rfl ?_
  refine Tr.pure fun g hg => ?_
  split at hg
  · exact absurd hg (by simp)
  · exact Option.some.inj hg ▸ ⟨hcommon, hgr⟩

theorem guard_tr {l a : ℕ} (lo : ℚ) (y : Fin (l + 2) → ℚ) (hlo : RatWidth a lo)
    (hy : ∀ i, RatWidth a (y i)) (haW : a ≤ W) (xs : List (Fin l)) :
    Tr W (fun _ => True) (guardScanM lo y xs) := by
  induction xs with
  | nil => exact Tr.pure trivial
  | cons j js ih =>
    unfold guardScanM
    refine Tr.ask ⟨mw (hy _) haW, mw hlo haW⟩ rfl ?_
    split
    · exact Tr.pure trivial
    · exact ih

theorem domain_tr {l a : ℕ} (lo : ℚ) (y : Fin (l + 2) → ℚ) (hlo : RatWidth a lo)
    (hy : ∀ i, RatWidth a (y i)) (ha : 1 ≤ a) (haW : a ≤ W) :
    Tr W (fun o => ∀ g, o = some g → ∀ i, RatWidth 1 (g i) ∧ Denom 1 (g i))
      (domainL lo y) := by
  unfold domainL
  refine (guard_tr lo y hlo hy haW _).bind fun o _ => ?_
  cases o with
  | none => exact Tr.pure (by simp)
  | some j =>
    refine Tr.ask (mw w_zero (by omega)) rfl ?_
    refine Tr.ask (mw w_neg_one (by omega)) rfl ?_
    refine Tr.pure fun g hg i => ?_
    obtain rfl := Option.some.inj hg
    dsimp only
    split
    exacts [⟨w_neg_one, by simp [Denom]⟩, ⟨w_zero, by simp [Denom]⟩]

theorem probe_tr (hx : x.Bounded w) (y : Fin (x.size + 2) → ℚ)
    (hy : ∀ a, RatWidth (frameW w) (y a)) (hyd : Common (frameW w) y)
    (hbound : 2 * normalW w x.fuelH + 6 * frameW w + 40 ≤ W) :
    Tr W (fun o => ∀ g, o = some g →
        Common (frameW w) g ∧ ∀ a, RatWidth (normalW w x.fuelH) (g a))
      (probeQ E s x y) := by
  have hf : frameW w ≤ normalW w x.fuelH := by unfold frameW normalW; omega
  have hN : normalW w x.fuelH ≤ W := by omega
  have hsize : x.size + 2 ≤ 2 ^ (w + 2) := by
    have := hx.size
    have : 0 < 2 ^ w := pow_pos two_pos _
    rw [pow_add]
    omega
  have hN' := hN
  unfold normalW at hN'
  have hRw : RatWidth (w + 1) x.R := w_decode (hx.scalar _ (by simp))
  have hhw : RatWidth (w + 1) x.h := w_decode (hx.scalar _ (by simp))
  have hrho : RatWidth (w + 1) x.rho := w_decode (hx.scalar _ (by simp))
  unfold probeQ
  have hfw : w + 2 ≤ frameW w := by unfold frameW; omega
  obtain ⟨Dy, hDy0, hDyb, hDy⟩ := hyd
  refine (dot_tr y y (W := W) hsize hDy0 hDyb hDy0 hDyb hDy hDy hy hy
    (by omega)).bind fun q hq => ?_
  replace hq := hq.1
  have hR2 : RatWidth (w + 1 + (w + 1)) (x.R ^ 2) := by
    rw [pow_two]; exact RatWidth.mul_tight hRw hRw
  refine Tr.ask ⟨mw hq (by omega), mw hR2 (by omega)⟩ rfl ?_
  split
  · have hlo : RatWidth (2 * w + 5) (-1 / x.h + x.rho) :=
      (RatWidth.add_tight (w_div w_neg_one hhw) hrho).mono (by omega)
    refine (domain_tr (W := W) _ y hlo hy (by omega) (by omega)).bind fun o ho => ?_
    cases o with
    | none => exact residualProbe_tr E s hx y hy (by omega)
    | some a =>
      refine Tr.pure fun g hg => ?_
      obtain rfl := Option.some.inj hg
      exact ⟨⟨1, one_pos, Nat.one_le_two_pow, fun i => ho a rfl i |>.2⟩,
        fun i => mw (ho a rfl i).1 (by omega)⟩
  · refine Tr.pure fun g hg => ?_
    obtain rfl := Option.some.inj hg
    exact ⟨⟨Dy, hDy0, hDyb, hDy⟩, fun i => mw (hy i) hf⟩

end BlockFlow.Word.BlockStep.Width
