import BlockFlow.Word.BlockStep.Correct.Run

/-! The real residual represented by one visit of the word program. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver Finset
open BlockFlow.Rbcd.BlockSolver.Arithmetic BlockFlow.Rbcd.Budget
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- Padding axes first, then member `j` of the order at `j + 2`. -/
noncomputable def axisOf {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l) :
    BlockSolver.Axis c.saddle i ≃ Fin (l + 2) :=
  ((Equiv.sumCongr finTwoEquiv.symm order).trans finSumFinEquiv).trans (finCongr (add_comm 2 l))

theorem axisOf_member {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (m : Fiber c.saddle i) :
    axisOf c order (.inr m) = ⟨(order m).val + 2, by have := (order m).isLt; omega⟩ := by
  apply Fin.ext
  change 2 + (order m).val = (order m).val + 2
  omega

theorem axisOf_pad {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (b : Bool) : (axisOf c order (.inl b)).val < 2 := by
  change (finTwoEquiv.symm b).val < 2
  exact (finTwoEquiv.symm b).isLt

/-- The point of the block space with coordinates `y`. -/
noncomputable def pt {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (y : Fin (l + 2) → ℚ) : BlockSolver.Space c.saddle i :=
  WithLp.toLp 2 fun a => (y (axisOf c order a) : ℝ)

theorem pt_member {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (y : Fin (l + 2) → ℚ) (j : Fin l) :
    pt c order y (.inr (order.symm j)) = (y ⟨j.val + 2, by omega⟩ : ℝ) := by
  change (y (axisOf c order (.inr (order.symm j))) : ℝ) = _
  rw [axisOf_member]
  simp only [Equiv.apply_symm_apply]

theorem weighted_le {l : ℕ} {i : Fin c.saddle.q} (order : Fiber c.saddle i ≃ Fin l)
    (f : BlockSolver.Axis c.saddle i → ℝ) {e : ℝ} (hpad : ∀ b, f (.inl b) ≤ 0)
    (hmem : ∀ m, f (.inr m) ≤ e) : ∑ a, f a ≤ l * e := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ b, f (.inl b) ≤ 0 := Finset.sum_nonpos fun b _ => hpad b
  have h2 : ∑ m, f (.inr m) ≤ ∑ _m : Fiber c.saddle i, e := sum_le_sum fun m _ => hmem m
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr order, Fintype.card_fin,
    nsmul_eq_mul] at h2
  linarith

/-! ## Evaluator replies -/

theorem eval_reply {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T Hx : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T Hx) (hk : BlockWidth I k) {l : ℕ}
    (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) (x : Packet)
    (B : Fin F.K) (hw : F.width B = l)
    (hC : Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x)
    (z : Fin l → ℚ) (hz : ∀ j, 0 < (z j : ℝ))
    (hfit : ∀ j, SignedRatio.Fits (encode (z j)) x.width) :
    let y := evalCall E s x.blockId x.bits x.scaleWord x.width
      (List.ofFn fun j => encode (z j))
    let zr : Fin l → ℝ := fun j => (z j : ℝ)
    y.2.length = l ∧
      (∀ j : Fin l, (y.2.getD j.val default).1 ≤ 1 ∧
        Valid x.bits (y.2.getD j.val default).2) ∧
      ∀ j : Fin l, |signedReal x.bits (y.2.getD j.val default) -
          costGrad (localC c i order) zr j| * zr j ≤
        probeAccuracyAt c k i order (storedTolerance c k) r v * localC c i order zr := by
  subst hw
  have ho : order.trans (finCongr (rfl : F.width B = F.width B).symm) = order := by
    ext; simp
  obtain ⟨hid, hcost, ⟨L₀, hcurv⟩, hb, hsc, hW, hbits, _⟩ := hC
  rw [ho] at hcost hcurv hbits
  intro y zr
  have hzr : zr ∈ posOrthant := hz
  have hrep : Represents x.width (List.ofFn fun j => encode (z j)) zr :=
    ⟨fun j => encode (z j), rfl, fun j => Engine.RationalWords.model_encode _, hfit⟩
  have h := hE.eval B x.bits x.width zr _ hb hW hzr hrep
  dsimp only at h
  have hy : y = (E.run (s, (B.val, x.bits, Precision.scale x.bits, x.width,
      List.ofFn fun j => encode (z j)))).2 := by
    unfold y evalCall
    rw [hid, hsc]
  rw [← hy] at h
  obtain ⟨_, hfits, hacc⟩ := h
  refine ⟨hfits.2.1, fun j => ?_, fun j => ?_⟩
  · have hj : j.val < y.2.length := by rw [hfits.2.1]; exact j.isLt
    have hmem : y.2.getD j.val default ∈ y.2 := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact ⟨(hfits.2.2 _ hmem).1, (hfits.2.2 _ hmem).2.1⟩
  · have hω : 0 < storedTolerance c k := storedTolerance_pos c k hk
    have hC0 : 0 ≤ localC c i order zr := hcurv.2.2.1 zr hzr
    have h' := (hacc _ (min_le_left 1 _) hbits).2 j
    rw [hcost]
    rw [hcost] at hC0
    exact h'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hC0)

/-- The value of a normalized float. -/
theorem replyValue_bounds {b : ℕ} {w : SignedWords} (hw : w.1 ≤ 1) (hv : Valid b w.2) :
    (replyValue (Precision.scale b) w : ℝ) = signedReal b w ∧
      |(replyValue (Precision.scale b) w : ℝ)| ≤ 2 * (2 : ℝ) ^ replyExp w ∧
      (w.2.2 ≠ 0 → (2 : ℝ) ^ replyExp w ≤ |(replyValue (Precision.scale b) w : ℝ)|) := by
  have hsc : (0:ℝ) < (Precision.scale b : ℝ) := by
    unfold Precision.scale; positivity
  have h2 : (0:ℝ) < (2:ℝ) ^ integer w.2.1 := by positivity
  have he : (replyValue (Precision.scale b) w : ℝ) = signedReal b w := by
    unfold replyValue signedReal real FloatWords.model Precision.decode
    split <;> push_cast <;> ring
  have habs : |(replyValue (Precision.scale b) w : ℝ)| =
      (w.2.2 : ℝ) / (Precision.scale b : ℝ) * (2:ℝ) ^ integer w.2.1 := by
    have h0 : 0 ≤ (w.2.2 : ℝ) / (Precision.scale b : ℝ) * (2:ℝ) ^ integer w.2.1 := by positivity
    unfold replyValue
    split <;> push_cast
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, neg_mul, abs_neg, abs_of_nonneg h0]
  refine ⟨he, ?_, ?_⟩
  · rw [habs]
    rcases hv with h0 | hp
    · rw [h0, Nat.cast_zero, zero_div, zero_mul]
      positivity
    · have hlt : (w.2.2 : ℝ) < 2 * (Precision.scale b : ℝ) := by exact_mod_cast hp.2
      have : (w.2.2 : ℝ) / (Precision.scale b : ℝ) ≤ 2 := (div_le_iff₀ hsc).2 hlt.le
      have h0 : w.2.2 ≠ 0 := by
        have : 0 < Precision.scale b := by unfold Precision.scale; positivity
        exact (this.trans_le hp.1).ne'
      unfold replyExp
      rw [if_neg h0]
      exact mul_le_mul_of_nonneg_right this h2.le
  · intro hne
    rw [habs]
    rcases hv with h0 | hp
    · exact (hne h0).elim
    · have hle : (Precision.scale b : ℝ) ≤ (w.2.2 : ℝ) := by exact_mod_cast hp.1
      have : 1 ≤ (w.2.2 : ℝ) / (Precision.scale b : ℝ) := (one_le_div hsc).2 hle
      unfold replyExp
      rw [if_neg hne]
      exact le_mul_of_one_le_left h2.le this

/-- Rounding one reply at the common exponent `n`. -/
theorem scaledEntry_close {b P n : ℕ} {w : SignedWords} (hP : 1 ≤ P) (hw : w.1 ≤ 1)
    (hv : Valid b w.2) (hn : (replyExp w).toNat ≤ n) :
    |2 ^ n * (scaledEntry (Precision.scale b) P n w : ℝ) - signedReal b w| ≤ 2 ^ n / (P:ℝ) := by
  obtain ⟨he, hle, _⟩ := replyValue_bounds hw hv
  have h2 : (0:ℝ) < (2:ℝ) ^ n := by positivity
  set a : ℚ := replyValue (Precision.scale b) w / 2 ^ n with ha
  have har : (a : ℝ) = (replyValue (Precision.scale b) w : ℝ) / 2 ^ n := by
    rw [ha]; push_cast; rfl
  have ha2 : |(a:ℝ)| ≤ 2 := by
    rw [har, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have haq : |a| ≤ 2 := by exact_mod_cast ha2
  have hcl : clampQ 2 a = a := by
    unfold clampQ
    obtain ⟨h1, h3⟩ := abs_le.1 haq
    rw [min_eq_right (by simpa using h3), max_eq_right (by simpa using h1)]
  have hg := gridQ_close hP a
  unfold scaledEntry
  rw [← ha, hcl, ← he]
  have e : (2:ℝ) ^ n * (gridQ P a : ℝ) - (replyValue (Precision.scale b) w : ℝ) =
      2 ^ n * ((gridQ P a : ℝ) - a) := by
    rw [har]; field_simp
  rw [e, abs_mul, abs_of_pos h2, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hg h2.le

/-- What the scaled reply at a grid center inside the search domain means. -/
theorem reply_data {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T Hx : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T Hx) (hk : BlockWidth I k) (i : Fin c.saddle.q)
    {x : Packet} (order : Fiber c.saddle i ≃ Fin x.size)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} (hr : c.saddle.Dom r)
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c))
    (hx : Gathered c k i order r v x) (hP : 1 ≤ x.P)
    (hcalls : (src c i order).loads = true → 0 < x.size →
      ∃ (B : Fin F.K) (hw : F.width B = x.size),
        Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x)
    (y : Fin (x.size + 2) → ℚ)
    (hgrid : ∀ j : Fin x.size, ∃ t : ℤ, y ⟨j.val + 2, by omega⟩ = (t:ℚ) / x.G)
    (hy : ‖pt c order y‖ ≤ Cache.Live.R c)
    (hin : BlockSolver.Inexact.Inside (margin c k) (pt c order y)) :
    let η := probeAccuracyAt c k i order (storedTolerance c k) r v
    let reply := scaledReply E s x (movedQ x fun j => y ⟨j.val + 2, by omega⟩)
    ∃ gv : Fin x.size → ℝ,
      (∀ j, |2 ^ reply.1 * (reply.2 j : ℝ) - gv j| ≤ 2 ^ reply.1 / (x.P:ℝ)) ∧
      (0 < reply.1 → ∃ j, (2:ℝ) ^ reply.1 ≤ |gv j|) ∧
      ((src c i order).loads = false → ∀ j, gv j = 0) ∧
      ‖groupedResidual order (src c i order) (fun _ => gv) r v (pt c order y) -
          residual c.saddle i r v (pt c order y)‖ ≤
        absCoeff c k i order r v * η +
          relCoeff c k i order * η * ‖residual c.saddle i r v (pt c order y)‖ := by
  intro η reply
  set X := pt c order y with hX
  have hρ : 0 < margin c k := by
    unfold margin blockRadius Local.radius
    positivity [blockProgress_nonneg c k, c.hyp.h_pos, d.curvature.1]
  have hbase : ∀ j, 0 < (src c i order).base j :=
    Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i order
  have hF : FSpec c.saddle i (Oracle.blockMapM order (src c i order)
      (fun z => pure (costGrad (localC c i order) z))) :=
    Oracle.blockMapM_spec c.hyp c.active.ipm.1.tau_pos.le i order _
      (Oracle.localCost_oracle_spec c.hyp c.active.ipm.1.tau_pos.le d.curvature rfl i order _
        (fun _ _ => rfl))
  have href : groupedResidual order (src c i order) (costGrad (localC c i order)) r v X =
      residual c.saddle i r v X :=
    grouped_reference order (src c i order) r v (localC c i order) _ hF (fun _ _ => rfl) hbase X
  have hω := storedTolerance_pos c k hk
  obtain ⟨hη, ha, hb, _, _⟩ := probeAccuracyAt_bounds c k i order _ hω r v
  have hload : decide (x.loads ≠ 0) = (src c i order).loads := hx.loads
  by_cases hcase : (src c i order).loads = true ∧ 0 < x.size
  swap
  · have hrep : reply = (0, fun _ => 0) := by
      unfold reply scaledReply
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hcase
      exact ⟨by rw [← hload]; simpa using h1, h2⟩
    have heq : groupedResidual order (src c i order) (fun _ => fun _ => 0) r v X =
        groupedResidual order (src c i order) (costGrad (localC c i order)) r v X := by
      by_cases hl : (src c i order).loads = true
      · have h0 : ¬ 0 < x.size := fun h => hcase ⟨hl, h⟩
        have : IsEmpty (Fin x.size) := ⟨fun j => h0 (by have := j.isLt; omega)⟩
        congr 1
        funext z j
        exact isEmptyElim j
      · unfold groupedResidual Oracle.blockValue
        simp only [Bool.eq_false_of_not_eq_true hl, Bool.false_eq_true, if_false]
    refine ⟨fun _ => 0, ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro j
      rw [hrep]
      simp
    · rw [hrep]
      simp
    · rw [heq, href, sub_self, norm_zero]
      positivity
  obtain ⟨hl, hl0⟩ := hcase
  obtain ⟨B, hw, hC⟩ := hcalls hl hl0
  set qr : Fin x.size → ℚ := fun j => y ⟨j.val + 2, by omega⟩ with hqr
  set z := movedQ x qr with hz
  have hzr : (fun j => (z j : ℝ)) =
      Oracle.movedValues (src c i order) (fun j => X (.inr (order.symm j))) := by
    have hq : (fun j => X (.inr (order.symm j))) = fun j =>
        (y ⟨j.val + 2, by omega⟩ : ℝ) := funext fun j => pt_member c order y j
    rw [hq]
    funext j
    have hb : (x.base j : ℝ) = (src c i order).base j := by simpa using hx.base j
    unfold z movedQ Oracle.movedValues
    change _ = _ * (if 0 < 1 + (src c i order).h * (qr j : ℝ)
      then 1 + (src c i order).h * (qr j : ℝ) else 1)
    have hiff : (0 < 1 + x.h * qr j) ↔ (0 < 1 + (src c i order).h * (qr j : ℝ)) := by
      rw [← hx.h]; exact_mod_cast Iff.rfl
    by_cases h : 0 < 1 + x.h * qr j
    · rw [if_pos h, if_pos (hiff.1 h)]
      push_cast
      rw [hb, hx.h]
    · rw [if_neg h, if_neg (mt hiff.2 h)]
      push_cast
      rw [hb]
  have hzpos : ∀ j, 0 < (z j : ℝ) := by
    intro j
    have := Oracle.movedValues_pos (src c i order) (fun j => X (.inr (order.symm j))) hbase j
    rwa [← hzr] at this
  have hfit : ∀ j, SignedRatio.Fits (encode (z j)) x.width := by
    intro j
    obtain ⟨t, ht⟩ := hgrid j
    have hfits := hC.fits
    have htR : |(t:ℝ) / x.G| ≤ Cache.Live.R c := by
      have h1 := (abs_coord X (.inr (order.symm j))).trans hy
      rw [hX, pt_member c order y j, ht] at h1
      push_cast at h1
      exact h1
    refine hfits (Fin.cast hw.symm j) t htR (z j) ?_
    have hzj := congrFun hzr j
    rw [hzj]
    unfold Oracle.movedValues
    have hbb : (src c i (order.trans (finCongr hw.symm))).base (Fin.cast hw.symm j) =
        (src c i order).base j := by
      unfold src Oracle.sourceData
      dsimp only
      congr 3
    have hhh : (src c i (order.trans (finCongr hw.symm))).h = (src c i order).h := rfl
    have hXj : X (.inr (order.symm j)) = (t:ℝ) / x.G := by
      rw [hX, pt_member c order y j, ht]; push_cast; rfl
    rw [hbb, hhh]
    simp only [hXj]
  have hev := eval_reply c k hE hk i order r v x B hw hC z hzpos hfit
  dsimp only at hev
  set ye := evalCall E s x.blockId x.bits x.scaleWord x.width
    (List.ofFn fun j => encode (z j)) with hye
  obtain ⟨hlen, hwords, herr⟩ := hev
  set n := blockExp x.size ye.2 with hn
  set gv : Fin x.size → ℝ := fun j => signedReal x.bits (ye.2.getD j.val default) with hgv
  have hrep : reply = (n, fun j =>
      scaledEntry x.scaleWord x.P n (ye.2.getD j.val default)) := by
    have hx0 : x.loads ≠ 0 := by
      have := hload.trans hl
      simpa using this
    unfold reply scaledReply
    rw [if_pos ⟨hx0, hl0⟩]
  refine ⟨gv, ?_, ?_, fun h => ?_, ?_⟩
  · intro j
    rw [hrep]
    dsimp only
    rw [hC.scaleWord]
    refine scaledEntry_close hP (hwords j).1 (hwords j).2 ?_
    exact Finset.le_sup (f := fun j : Fin x.size =>
      (replyExp (ye.2.getD j.val default)).toNat) (Finset.mem_univ j)
  · rw [hrep]
    dsimp only
    intro hn0
    have : Nonempty (Fin x.size) := ⟨⟨0, hl0⟩⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin x.size)) univ_nonempty
      (fun j : Fin x.size => (replyExp (ye.2.getD j.val default)).toNat)
    change n = _ at hj
    have he : replyExp (ye.2.getD j.val default) = (n:ℤ) := by omega
    have hm : (ye.2.getD j.val default).2.2 ≠ 0 := by
      intro h0
      unfold replyExp at he
      rw [if_pos h0] at he
      omega
    obtain ⟨hev, _, hlow⟩ := replyValue_bounds (hwords j).1 (hwords j).2
    refine ⟨j, ?_⟩
    have := hlow hm
    rw [he, zpow_natCast, hev] at this
    exact this
  · rw [h] at hl; cases hl
  · have hG := source_caps c i order
    obtain ⟨hA, hPr, hT, hGc⟩ := hG
    obtain ⟨_, _, _, hD⟩ := live_bounds c k hr hlive i hk
    obtain ⟨L₀, hcurv⟩ := hC.curvature
    have hcurv' : CurvatureBound L₀ (localC c i order) := by
      have key : ∀ (w : ℕ) (hw : w = x.size),
          CurvatureBound L₀ (localC c i (order.trans (finCongr hw.symm))) →
          CurvatureBound L₀ (localC c i order) := by
        intro w hw h
        have hrec : ∀ (l : ℕ) (o : Fiber c.saddle i ≃ Fin l) (w : ℕ) (hw : w = l),
            CurvatureBound L₀ (localC c i (o.trans (finCongr hw.symm))) →
            CurvatureBound L₀ (localC c i o) := by
          intro l o w hw h
          subst hw
          have : o.trans (finCongr (rfl : w = w).symm) = o := by ext; simp
          rwa [this] at h
        exact hrec _ order w hw h
      exact key _ hw hcurv
    have hrate : 0 < c.saddle.blockRate r v i := zero_lt_one.trans_le
      (rate_ge_one c.saddle i r v (order.symm ⟨0, hl0⟩))
    have h := grouped_error order (src c i order) (localC c i order) (fun _ => gv) r v X
      L₀ (Cache.Live.R c) (margin c k) (baseCost c) (baseCost c) (Cache.Live.P c) (I.m+1)
      ((2*overlap+3) * Cache.Live.R c) η hl hcurv' c.hyp.h_pos c.hyp.α_pos
      c.active.ipm.1.tau_pos.le hrate hρ (radius_pos c).le hη.le hbase hGc hy hin
      (fun _ => rfl) hA hPr hT hD href (by
        intro zz j
        have hzz : zz = fun j => (z j : ℝ) := hzr.symm
        rw [hzz]
        exact herr j)
    refine h.trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_of_eq ?_)
      (norm_nonneg _)))
    · unfold absCoeff absFee
      ring
    · unfold relCoeff relFee
      ring

end BlockFlow.Word.BlockStep
