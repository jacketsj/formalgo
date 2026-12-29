import BlockFlow.Word.Applications.High.ClipMath
import MachineKit.VerifiedCountdown
import MachineKit.VerifiedRegionWork
import Engine.Library.PublicPowerRegion

/-!
# Compiled word-RAM clipped circuit evaluator (`clipEvaluator`, `clip_implements`, `clipStore_ops`)

Builds the compiled `Eval.Evaluator ClipStore` implementing
`SmoothClip.cost (P.circuit B).cost p (r_num / r_den)` by composing:
1. `E_circ` (`Program.circuit_implements_tight`) — one call per query;
2. `powRegion` — `O(log p)` repeated squaring via `VerifiedRegion.countdown` with a
   size-preserving `safeMulRegion` (identical to `powWords` on all `LeafWidth` inputs);
3. `subOneRegion` — cancellation-free `t - 1` via `cappedDyadicRegion` + `mobileSourceRegion`;
4. `clipScalarRegion` — `SmoothClip.clip` and `SmoothClip.first / r`;
5. `scaleGradListRegion` — `OwnedTabulate` multiplying each gradient entry by the scalar slope.

Proves `clip_implements : Eval.Implements clipEvaluator ...` with tight work
`O((sMax + k + Nat.clog 2 (p + 1) + 1) * (b + W + Nat.clog 2 P.Q + 1))`
and `clipStore_ops` (linear-time copy and metric scan for `ClipStore`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Applications.Scaling
open BlockFlow.Word BlockFlow.Word.Eval

/-! ## 1. Size-guarded float multiplication `safeMul` and `powRegion` -/

abbrev SafeMulIn := (ℕ × ℕ) × Words × Words

def mulGuard (x : SafeMulIn) : Prop :=
  x.2.1.2 < 2 * x.1.1 ∧ x.2.2.2 < 2 * x.1.1 ∧
  x.2.1.1.1 ≤ x.1.2 ∧ x.2.1.1.2 ≤ x.1.2 ∧
  x.2.2.1.1 ≤ x.1.2 ∧ x.2.2.1.2 ≤ x.1.2

instance (x : SafeMulIn) : Decidable (mulGuard x) := by
  unfold mulGuard; infer_instance

def safeMulClamp (z : Words × SafeMulIn) : Words :=
  if z.1.1.1 ≤ z.2.1.2 ∧ z.1.1.2 ≤ z.2.1.2 ∧ z.1.2 < 2 * z.2.1.1 then z.1 else z.2.2.1

def safeMul (x : SafeMulIn) : Words :=
  if mulGuard x then safeMulClamp (mulWords (x.1.1, x.2.1, x.2.2), x) else x.2.1

def mulGuardFlag (x : SafeMulIn) : ℕ × SafeMulIn :=
  (if mulGuard x then 1 else 0, x)

noncomputable def safeMulTrueRegion :
    VerifiedRegion (fun z : ℕ × SafeMulIn => safeMulClamp (mulWords (z.2.1.1, z.2.2.1, z.2.2.2), z.2)) :=
  (((verified_action(fun z : ℕ × SafeMulIn => ((z.2.1.1, z.2.2.1, z.2.2.2), z.2))).thenDo
    (productRegion.first SafeMulIn)).thenDo
    (verified_action(safeMulClamp))).congr (fun _ => rfl)

noncomputable def safeMulRegion : VerifiedRegion safeMul :=
  ((verified_action(mulGuardFlag)).thenDo
    (VerifiedRegion.branch (fun z : ℕ × SafeMulIn => z.1 = 1)
      (compile_checked_probe(fun z : ℕ × SafeMulIn => z.1 = 1))
      safeMulTrueRegion
      (verified_action(fun z : ℕ × SafeMulIn => z.2.2.1)))).congr (fun x => by
    unfold mulGuardFlag safeMul
    by_cases h : mulGuard x <;> simp [h])

theorem safeMul_cost (x : SafeMulIn) :
    safeMulRegion.plan.cost x =
      if mulGuard x then mulWork (x.1.1, x.2.1, x.2.2) + 4 else 3 := by
  simp only [safeMulRegion, safeMulTrueRegion, mulGuardFlag, VerifiedRegion.congr_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, productRegion, VerifiedRegion.ofBound_cost]
  by_cases h : mulGuard x <;> simp [h] <;> omega

theorem safeMul_bounds (x : SafeMulIn) (m : ℕ)
    (hS : x.1.1 < m) (hcap : x.1.2 < m)
    (ha1 : x.2.1.1.1 < m + m) (ha2 : x.2.1.1.2 < m + m) (ham : x.2.1.2 < m + m) :
    (safeMul x).1.1 < m + m ∧ (safeMul x).1.2 < m + m ∧ (safeMul x).2 < m + m := by
  unfold safeMul safeMulClamp
  dsimp only
  split
  · split
    · next h => exact ⟨by omega, by omega, by omega⟩
    · exact ⟨ha1, ha2, ham⟩
  · exact ⟨ha1, ha2, ham⟩

theorem safeMul_eq_mulWords (b H1 H2 expCap : ℕ) (a c : Words)
    (ha : LeafWidth b H1 a) (hc : LeafWidth b H2 c)
    (h1 : H1 ≤ expCap) (h2 : H2 ≤ expCap) (hsum : H1 + H2 + 1 ≤ expCap) :
    safeMul ((scale b, expCap), a, c) = mulWords (scale b, a, c) := by
  have hS : 0 < scale b := by unfold scale; positivity
  have ha_m : a.2 < 2 * scale b := by rcases ha.1 with hz | hp; omega; exact hp.2
  have hc_m : c.2 < 2 * scale b := by rcases hc.1 with hz | hp; omega; exact hp.2
  have ha_e : a.1.1 ≤ expCap ∧ a.1.2 ≤ expCap := by
    have hmag := ha.2.2.2; unfold FixedGrid.magnitude at hmag; omega
  have hc_e : c.1.1 ≤ expCap ∧ c.1.2 ≤ expCap := by
    have hmag := hc.2.2.2; unfold FixedGrid.magnitude at hmag; omega
  have hg : mulGuard ((scale b, expCap), a, c) := ⟨ha_m, hc_m, ha_e.1, ha_e.2, hc_e.1, hc_e.2⟩
  have hmulW := mul_leafWidth b H1 H2 a c ha hc
  have hm_m : (mulWords (scale b, a, c)).2 < 2 * scale b := by
    rcases hmulW.1 with hz | hp; omega; exact hp.2
  have hm_e : (mulWords (scale b, a, c)).1.1 ≤ expCap ∧ (mulWords (scale b, a, c)).1.2 ≤ expCap := by
    have hmag := hmulW.2.2.2; unfold FixedGrid.magnitude at hmag; omega
  simp only [safeMul, safeMulClamp, hg, hm_m, hm_e.1, hm_e.2, and_self, ite_true]

/-- State for compiled binary exponentiation: `((cnt, S, expCap), (acc, base, rem))`. -/
abbrev PowState := (ℕ × ℕ × ℕ) × (Words × Words × ℕ)

def powStepAcc (st : PowState) : PowState :=
  let acc' := if st.2.2.2 % 2 = 1 then
      safeMul ((st.1.2.1, st.1.2.2), st.2.1, st.2.2.1)
    else st.2.1
  (st.1, (acc', st.2.2.1, st.2.2.2))

def powStepBase (st : PowState) : PowState :=
  let rem' := st.2.2.2 / 2
  let base' := if 0 < rem' then
      safeMul ((st.1.2.1, st.1.2.2), st.2.2.1, st.2.2.1)
    else st.2.2.1
  ((st.1.1 - 1, st.1.2.1, st.1.2.2), (st.2.1, base', rem'))

def powStepSafe (st : PowState) : PowState :=
  powStepBase (powStepAcc st)

noncomputable def powStepAccRegion : VerifiedRegion powStepAcc :=
  ((verified_action(fun st : PowState => (st.2.2.2 % 2, st))).thenDo
    (VerifiedRegion.branch (fun z : ℕ × PowState => z.1 = 1)
      (compile_checked_probe(fun z : ℕ × PowState => z.1 = 1))
      (((verified_action(fun z : ℕ × PowState =>
          (((z.2.1.2.1, z.2.1.2.2), z.2.2.1, z.2.2.2.1), z.2))).thenDo
        (safeMulRegion.first PowState)).thenDo
        (verified_action(fun r : Words × PowState =>
          (r.2.1, (r.1, r.2.2.2.1, r.2.2.2.2)))))
      (verified_action(fun z : ℕ × PowState => z.2)))).congr (fun st => by
    unfold powStepAcc
    by_cases h : st.2.2.2 % 2 = 1 <;> simp [h])

noncomputable def powStepBaseRegion : VerifiedRegion powStepBase :=
  ((verified_action(fun st : PowState => (if 2 ≤ st.2.2.2 then 1 else 0, st))).thenDo
    (VerifiedRegion.branch (fun z : ℕ × PowState => z.1 = 1)
      (compile_checked_probe(fun z : ℕ × PowState => z.1 = 1))
      (((verified_action(fun z : ℕ × PowState =>
          (((z.2.1.2.1, z.2.1.2.2), z.2.2.2.1, z.2.2.2.1), z.2))).thenDo
        (safeMulRegion.first PowState)).thenDo
        (verified_action(fun r : Words × PowState =>
          ((r.2.1.1 - 1, r.2.1.2.1, r.2.1.2.2), (r.2.2.1, r.1, r.2.2.2.2 / 2)))))
      (verified_action(fun z : ℕ × PowState =>
        ((z.2.1.1 - 1, z.2.1.2.1, z.2.1.2.2), (z.2.2.1, z.2.2.2.1, z.2.2.2.2 / 2)))))).congr
    (fun st => by
      unfold powStepBase
      by_cases h : 2 ≤ st.2.2.2
      · have hpos : 0 < st.2.2.2 / 2 := by omega
        simp [h, hpos]
      · have hzero : ¬ 0 < st.2.2.2 / 2 := by omega
        simp [h, hzero])

noncomputable def powStepRegion : VerifiedRegion powStepSafe :=
  powStepAccRegion.thenDo powStepBaseRegion

theorem powStep_cost (st : PowState) :
    powStepRegion.plan.cost st ≤
      (if st.2.2.2 % 2 = 1 then safeMulRegion.plan.cost ((st.1.2.1, st.1.2.2), st.2.1, st.2.2.1) else 0) +
      (if 0 < st.2.2.2 / 2 then safeMulRegion.plan.cost ((st.1.2.1, st.1.2.2), st.2.2.1, st.2.2.1) else 0) + 12 := by
  simp only [powStepRegion, powStepAccRegion, powStepBaseRegion, VerifiedRegion.thenDo_cost,
    VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, powStepAcc]
  by_cases h1 : st.2.2.2 % 2 = 1 <;> by_cases h2 : 2 ≤ st.2.2.2
  · have hp : 0 < st.2.2.2 / 2 := by omega
    simp [h1, h2, hp]; omega
  · have hp : ¬ 0 < st.2.2.2 / 2 := by omega
    simp [h1, h2, hp]; omega
  · have hp : 0 < st.2.2.2 / 2 := by omega
    simp [h1, h2, hp]; omega
  · have hp : ¬ 0 < st.2.2.2 / 2 := by omega
    simp [h1, h2, hp]

private theorem powState_sizeOK_iff (N : ℕ) (st : PowState) :
    SizeOK N st ↔
      st.1.1 < N ∧ st.1.2.1 < N ∧ st.1.2.2 < N ∧
      st.2.1.1.1 < N ∧ st.2.1.1.2 < N ∧ st.2.1.2 < N ∧
      st.2.2.1.1.1 < N ∧ st.2.2.1.1.2 < N ∧ st.2.2.1.2 < N ∧
      st.2.2.2 < N := by
  rcases st with ⟨⟨c, s, ec⟩, ⟨⟨⟨a1, a2⟩, am⟩, ⟨⟨b1, b2⟩, bm⟩, r⟩⟩
  simp only [SizeOK.pair_iff, SizeOK.nat_iff, and_assoc]

def powLoopBound : IterationBound (Kernel.call powStepSafe powStepRegion.plan.cost) where
  cap := Envelope.plus
  inv m _ st := SizeOK (m + m) st ∧ st.1.2.1 < m ∧ st.1.2.2 < m
  start := by
    intro m st h
    have h' := (powState_sizeOK_iff m st).mp h
    exact ⟨h.widen (Nat.le_add_right m m), h'.2.1, h'.2.2.1⟩
  step := by
    intro m k st y j hinv hr
    obtain ⟨rfl, _⟩ := hr
    obtain ⟨hsz, hS, hcap⟩ := hinv
    have h := (powState_sizeOK_iff (m + m) st).mp hsz
    have hacc := safeMul_bounds ((st.1.2.1, st.1.2.2), st.2.1, st.2.2.1) m hS hcap
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    have hbase := safeMul_bounds ((st.1.2.1, st.1.2.2), st.2.2.1, st.2.2.1) m hS hcap
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
    refine ⟨(powState_sizeOK_iff (m + m) (powStepSafe st)).mpr ?_, hS, hcap⟩
    unfold powStepSafe powStepBase powStepAcc
    dsimp only
    refine ⟨by omega, h.2.1, h.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h.2.2.2.2.2.2.2.2.2⟩
    · split <;> [exact hacc.1; exact h.2.2.2.1]
    · split <;> [exact hacc.2.1; exact h.2.2.2.2.1]
    · split <;> [exact hacc.2.2; exact h.2.2.2.2.2.1]
    · split <;> [exact hbase.1; exact h.2.2.2.2.2.2.1]
    · split <;> [exact hbase.2.1; exact h.2.2.2.2.2.2.2.1]
    · split <;> [exact hbase.2.2; exact h.2.2.2.2.2.2.2.2.1]
  fits := fun _ h => h.1

def powRem (st : PowState) : ℕ := st.1.1
def powFlag (_ : PowState) : ℕ := 0

instance : Growth powRem := by unfold powRem; infer_instance

noncomputable def powLoopRegion : VerifiedRegion (Countdown.output powRem powFlag powStepSafe) :=
  VerifiedRegion.countdown powRem powFlag powStepSafe powStepRegion
    (compile_checked_probe(Countdown.more powRem powFlag))
    (fun st _ => rfl)
    powLoopBound

def powExpCap (w : Words) (e : ℕ) : ℕ :=
  (2 * e + 2) * (max w.1.1 w.1.2 + 2) + 2

def powInit (z : ℕ × (ℕ × Words × ℕ)) : PowState :=
  ((z.1, z.2.1, powExpCap z.2.2.1 z.2.2.2), (oneWord z.2.1, z.2.2.1, z.2.2.2))

def powSafe (x : ℕ × Words × ℕ) : Words :=
  (Countdown.output powRem powFlag powStepSafe (powInit (Nat.clog 2 (x.2.2 + 1), x))).2.1

noncomputable def powRegion : VerifiedRegion powSafe :=
  ((((verified_action(fun x : ℕ × Words × ℕ => (x.2.2 + 1, x))).thenDo
    (ceilLogRegion.first (ℕ × Words × ℕ))).thenDo
    (verified_action(powInit))).thenDo
    powLoopRegion).thenDo
    (verified_action(fun st : PowState => st.2.1))
    |>.congr (fun _ => rfl)

private theorem countdown_run_eq_iter (k : ℕ) (st : PowState) :
    Countdown.run powFlag powStepSafe k st = powStepSafe^[k] st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, powFlag, ↓reduceIte, Function.iterate_succ_apply, ih]

private theorem clog_succ_eq_powSteps (e : ℕ) : Nat.clog 2 (e + 1) = powSteps e := by
  unfold powSteps
  by_cases h0 : e = 0
  · subst h0; simp
  · rw [if_neg h0, Nat.log2_eq_log_two]
    have hlo : 2 ^ Nat.log 2 e < e + 1 := by
      have := Nat.pow_log_le_self 2 h0
      omega
    have hhi : e + 1 ≤ 2 ^ (Nat.log 2 e + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
    have h1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlo
    have h2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hhi
    omega

private theorem powStepSafe_iter_eq (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e k : ℕ)
    (k0 : ℕ) (hk : k ≤ k0) :
    let st0 : PowState := ((k0, scale b, powExpCap w e), (oneWord (scale b), w, e))
    let st := powStepSafe^[k] st0
    let stM := (powStep (scale b))^[k] (oneWord (scale b), w, e)
    st.1.2.1 = scale b ∧ st.1.2.2 = powExpCap w e ∧ st.2 = stM := by
  have hw_mag : FixedGrid.magnitude w.1 = max w.1.1 w.1.2 := by
    unfold FixedGrid.magnitude
    rcases hw.2.1 with h | h <;> simp [h]
  have hH_le : FixedGrid.magnitude w.1 ≤ max w.1.1 w.1.2 := hw_mag.le
  set H0 := FixedGrid.magnitude w.1
  have hw0 : LeafWidth b H0 w := ⟨hw.1, hw.2.1, hw.2.2.1, le_rfl⟩
  have hcap_ge : ∀ n : ℕ, n ≤ 2 * e + 1 → n * (H0 + 1) ≤ powExpCap w e := by
    intro n hn
    unfold powExpCap
    have h1 : n * (H0 + 1) ≤ (2 * e + 2) * (max w.1.1 w.1.2 + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hS, hcap, heq⟩ := ih (by omega)
    dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set st := powStepSafe^[k] ((k0, scale b, powExpCap w e), (oneWord (scale b), w, e))
    set stM := (powStep (scale b))^[k] (oneWord (scale b), w, e)
    have hinv := powStep_iter_inv_export b H0 w hw0 e k
    obtain ⟨hrem, haccW, hbaseW⟩ := hinv
    have h2 : st.2 = stM := heq
    have hm_le : e % 2 ^ k ≤ e := Nat.mod_le e _
    -- Prove powStepSafe st matches powStep stM
    have hstep_eq : (powStepSafe st).2 = powStep (scale b) stM := by
      unfold powStepSafe powStepBase powStepAcc powStep
      dsimp only
      rw [hS, hcap, h2]
      have hacc_eq :
          (if stM.2.2 % 2 = 1 then safeMul ((scale b, powExpCap w e), stM.1, stM.2.1) else stM.1) =
          (if stM.2.2 % 2 = 1 then mulWords (scale b, stM.1, stM.2.1) else stM.1) := by
        split
        · next hbit =>
          have hpos : 0 < stM.2.2 := by omega
          have h2k_le : 2 ^ k ≤ e := by
            have : 1 ≤ e / 2 ^ k := by rw [← hrem]; exact hpos
            exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp this |>.trans' (by omega)
          have hbw := hbaseW hpos
          have h1 : (e % 2 ^ k) * (H0 + 1) ≤ powExpCap w e := hcap_ge _ (by omega)
          have h2' : 2 ^ k * (H0 + 1) - 1 ≤ powExpCap w e :=
            (Nat.sub_le _ 1).trans (hcap_ge _ (by omega))
          have hsum : (e % 2 ^ k) * (H0 + 1) + (2 ^ k * (H0 + 1) - 1) + 1 ≤ powExpCap w e := by
            have hp : 1 ≤ 2 ^ k * (H0 + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
            have hle : (e % 2 ^ k + 2 ^ k) * (H0 + 1) ≤ powExpCap w e := hcap_ge _ (by omega)
            rw [Nat.add_mul] at hle
            omega
          exact safeMul_eq_mulWords b _ _ _ stM.1 stM.2.1 haccW hbw h1 h2' hsum
        · rfl
      have hbase_eq :
          (if 0 < stM.2.2 / 2 then safeMul ((scale b, powExpCap w e), stM.2.1, stM.2.1) else stM.2.1) =
          (if 0 < stM.2.2 / 2 then mulWords (scale b, stM.2.1, stM.2.1) else stM.2.1) := by
        split
        · next hpos2 =>
          have hpos : 0 < stM.2.2 := by omega
          have h2k2_le : 2 * 2 ^ k ≤ e := by
            have h1 : 2 ≤ e / 2 ^ k := by rw [← hrem]; change 2 ≤ stM.2.2; omega
            exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp h1
          have hbw := hbaseW hpos
          have h1 : 2 ^ k * (H0 + 1) - 1 ≤ powExpCap w e :=
            (Nat.sub_le _ 1).trans (hcap_ge _ (by linarith))
          have hsum : (2 ^ k * (H0 + 1) - 1) + (2 ^ k * (H0 + 1) - 1) + 1 ≤ powExpCap w e := by
            have hp : 1 ≤ 2 ^ k * (H0 + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
            have hle : (2 * 2 ^ k) * (H0 + 1) ≤ powExpCap w e := hcap_ge _ (by linarith)
            rw [Nat.mul_assoc] at hle
            omega
          exact safeMul_eq_mulWords b _ _ _ stM.2.1 stM.2.1 hbw hbw h1 h1 hsum
        · rfl
      rw [hacc_eq, hbase_eq]
    refine ⟨?_, ?_, hstep_eq⟩
    · simpa [powStepSafe, powStepBase, powStepAcc] using hS
    · simpa [powStepSafe, powStepBase, powStepAcc] using hcap
where
  powStep_iter_inv_export (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e k : ℕ) :
      let st := (powStep (scale b))^[k] (oneWord (scale b), w, e)
      st.2.2 = e / 2 ^ k ∧
      LeafWidth b ((e % 2 ^ k) * (H + 1)) st.1 ∧
      (0 < st.2.2 → LeafWidth b (2 ^ k * (H + 1) - 1) st.2.1) := by
    -- Direct induction on k (lightweight width-only slice)
    induction k with
    | zero =>
      refine ⟨by simp, by simpa [Nat.mod_one] using oneWord_width b, fun _ => by simpa using hw⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (powStep (scale b))^[k] (oneWord (scale b), w, e)
      obtain ⟨hrem, haccW, hbaseW⟩ := ih
      have hrem' : st.2.2 / 2 = e / 2 ^ (k + 1) := by
        rw [hrem, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hm_next : e % 2 ^ (k + 1) = e % 2 ^ k + (st.2.2 % 2) * 2 ^ k := by
        have hdiv := Nat.div_add_mod e (2 ^ k)
        have hrem2 := Nat.div_add_mod st.2.2 2
        have hmod_lt : e % 2 ^ k < 2 ^ k := Nat.mod_lt e (Nat.two_pow_pos k)
        have hbit_lt : st.2.2 % 2 < 2 := Nat.mod_lt _ (by decide)
        have h1 : 2 ^ k * st.2.2 + e % 2 ^ k = e := by rw [hrem]; exact hdiv
        have heq : e = (e % 2 ^ k + (st.2.2 % 2) * 2 ^ k) + (st.2.2 / 2) * 2 ^ (k + 1) := by
          calc e = 2 ^ k * st.2.2 + e % 2 ^ k := h1.symm
            _ = 2 ^ k * (2 * (st.2.2 / 2) + st.2.2 % 2) + e % 2 ^ k := by rw [hrem2]
            _ = (e % 2 ^ k + st.2.2 % 2 * 2 ^ k) + st.2.2 / 2 * 2 ^ (k + 1) := by
              rw [Nat.pow_succ]; ring
        have hlt : e % 2 ^ k + (st.2.2 % 2) * 2 ^ k < 2 ^ (k + 1) := by
          rw [Nat.pow_succ]
          have h1 : st.2.2 % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      refine ⟨hrem', ?_, ?_⟩
      · unfold powStep; dsimp only
        by_cases hbit : st.2.2 % 2 = 1
        · have hpos : 0 < st.2.2 := by omega
          have hm1 : e % 2 ^ (k + 1) = e % 2 ^ k + 2 ^ k := by rw [hm_next, hbit, one_mul]
          rw [if_pos hbit, hm1]
          have hw_mul := mul_leafWidth b _ _ _ _ haccW (hbaseW hpos)
          have heqW : (e % 2 ^ k) * (H + 1) + (2 ^ k * (H + 1) - 1) + 1 =
              (e % 2 ^ k + 2 ^ k) * (H + 1) := by
            have hp : 1 ≤ 2 ^ k * (H + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
            rw [Nat.add_mul]; omega
          exact heqW ▸ hw_mul
        · have hbit0 : st.2.2 % 2 = 0 := by omega
          have hm0 : e % 2 ^ (k + 1) = e % 2 ^ k := by rw [hm_next, hbit0]; simp
          rw [if_neg hbit, hm0]
          exact haccW
      · intro hpos2
        unfold powStep at hpos2 ⊢; dsimp only at hpos2 ⊢
        rw [if_pos hpos2]
        have hpos : 0 < st.2.2 := by omega
        have hbw := hbaseW hpos
        have hw_sq := mul_leafWidth b _ _ _ _ hbw hbw
        have heqW : (2 ^ k * (H + 1) - 1) + (2 ^ k * (H + 1) - 1) + 1 =
            2 ^ (k + 1) * (H + 1) - 1 := by
          have hp : 1 ≤ 2 ^ k * (H + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
          have hpow : 2 ^ (k + 1) * (H + 1) = 2 * (2 ^ k * (H + 1)) := by
            rw [Nat.pow_succ]; ring
          omega
        exact heqW ▸ hw_sq

theorem powSafe_eq_powWords (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e : ℕ) :
    powSafe (scale b, w, e) = powWords (scale b) w e := by
  unfold powSafe powWords Countdown.output powRem powInit
  dsimp only
  rw [countdown_run_eq_iter, clog_succ_eq_powSteps]
  have h := (powStepSafe_iter_eq b H w hw e (powSteps e) (powSteps e) le_rfl).2.2
  exact congrArg Prod.fst h

private theorem charge_le_of_step {f : PowState → PowState} {p : PowState → ℕ} {B : ℕ}
    (n : ℕ) (st : PowState) (h : ∀ j < n, p (f^[j] st) ≤ B) :
    Countdown.charge powFlag f p n st ≤ n * (B + 2) + 1 := by
  induction n generalizing st with
  | zero => simp [Countdown.charge]
  | succ n ih =>
    simp only [Countdown.charge, powFlag, ↓reduceIte]
    have h0 : p st ≤ B := h 0 (Nat.zero_lt_succ n)
    have hrest : Countdown.charge powFlag f p n (f st) ≤ n * (B + 2) + 1 :=
      ih (f st) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [Function.iterate_succ_apply] using this)
    rw [Nat.succ_mul]
    omega

theorem powRegion_cost_le (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e : ℕ) :
    powRegion.plan.cost (scale b, w, e) ≤
      (Nat.clog 2 (e + 1) + 1) * (16 * b + 56) + 2 * (e + 1).log2 + 20 := by
  simp only [powRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion,
    VerifiedRegion.ofBound_cost, ceilLogWork, powLoopRegion]
  change 1 + (2 * (e + 1).log2 + 6) + 1 +
      Countdown.metered powRem powFlag powStepSafe powStepRegion.plan.cost
        (powInit (Nat.clog 2 (e + 1), (scale b, w, e))) + 1 ≤ _
  unfold Countdown.metered powRem powInit
  dsimp only
  have hcharge := charge_le_of_step (f := powStepSafe) (p := powStepRegion.plan.cost)
    (B := 16 * b + 52) (Nat.clog 2 (e + 1))
    ((Nat.clog 2 (e + 1), scale b, powExpCap w e), (oneWord (scale b), w, e)) (by
      intro j hj
      have heq := powStepSafe_iter_eq b H w hw e j (Nat.clog 2 (e + 1)) hj.le
      have hv := powStep_iter_valid b H w hw e j
      set st := powStepSafe^[j] ((Nat.clog 2 (e + 1), scale b, powExpCap w e), (oneWord (scale b), w, e))
      have hcost := powStep_cost st
      have h1 : safeMulRegion.plan.cost ((st.1.2.1, st.1.2.2), st.2.1, st.2.2.1) ≤ 8 * b + 20 := by
        rw [safeMul_cost, heq.1]
        dsimp only
        have hst1 : st.2.1 = ((powStep (scale b))^[j] (oneWord (scale b), w, e)).1 :=
          congrArg Prod.fst heq.2.2
        have hst2 : st.2.2.1 = ((powStep (scale b))^[j] (oneWord (scale b), w, e)).2.1 :=
          congrArg (fun x => x.2.1) heq.2.2
        rw [hst1, hst2]
        have hmw := mul_work_bits b _ _ hv.1 hv.2
        split <;> omega
      have h2 : safeMulRegion.plan.cost ((st.1.2.1, st.1.2.2), st.2.2.1, st.2.2.1) ≤ 8 * b + 20 := by
        rw [safeMul_cost, heq.1]
        dsimp only
        have hst2 : st.2.2.1 = ((powStep (scale b))^[j] (oneWord (scale b), w, e)).2.1 :=
          congrArg (fun x => x.2.1) heq.2.2
        rw [hst2]
        have hmw := mul_work_bits b _ _ hv.2 hv.2
        split <;> omega
      split at hcost <;> split at hcost <;> omega)
  have h1 : Nat.clog 2 (e + 1) * (16 * b + 52 + 2) ≤ (Nat.clog 2 (e + 1) + 1) * (16 * b + 56) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## 2. Compiled `subOneRegion` -/

noncomputable def subOneRegion : VerifiedRegion (fun x : ℕ × Words => subOneWords x.1 x.2) :=
  (((verified_action(fun x : ℕ × Words => ((x.2.1.1 - x.2.1.2, 2 * x.1), x))).thenDo
    (cappedDyadicRegion.first (ℕ × Words))).thenDo
    (VerifiedRegion.branch (fun z : ℕ × (ℕ × Words) => z.1 < 2 * z.2.1)
      (compile_checked_probe(fun z : ℕ × (ℕ × Words) => z.1 < 2 * z.2.1))
      ((verified_action(fun z : ℕ × (ℕ × Words) =>
          (z.2.1, ((z.2.2.2 * z.1 - z.2.1, 0), z.2.1)))).thenDo
        Rational.mobileSourceRegion)
      (verified_action(fun z : ℕ × (ℕ × Words) => z.2.2)))).congr (fun x => by
    unfold subOneWords; rfl)

theorem subOneRegion_cost_le (b : ℕ) (w : Words) (hw : Valid b w) :
    subOneRegion.plan.cost (scale b, w) ≤ 34 * b + 90 := by
  simp only [subOneRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost,
    cappedDyadicRegion, Rational.mobileSourceRegion, VerifiedRegion.ofBound_cost,
    cappedDyadicWork]
  have h2S : (2 * scale b).log2 = b + 1 := by
    have : 2 * scale b = 2 ^ (b + 1) := by unfold scale; rw [Nat.pow_succ, Nat.mul_comm]
    rw [this, Nat.log2_two_pow]
  rw [h2S]
  split
  · have hm : w.2 ≤ 2 * scale b := by rcases hw with hz | hp; omega; exact hp.2.le
    have hq : cappedPower (w.1.1 - w.1.2) (2 * scale b) ≤ 2 * scale b := cappedPower_le _ _
    have hprod : w.2 * cappedPower (w.1.1 - w.1.2) (2 * scale b) - scale b ≤ 2 ^ (2 * b + 2) := by
      have h1 : w.2 * cappedPower (w.1.1 - w.1.2) (2 * scale b) ≤ (2 * scale b) * (2 * scale b) :=
        Nat.mul_le_mul hm hq
      have h2 : (2 * scale b) * (2 * scale b) = 2 ^ (2 * b + 2) := by
        unfold scale; rw [Nat.pow_add, Nat.mul_comm 2 b, Nat.pow_mul]; ring
      omega
    have hfit : SignedRatio.Fits ((w.2 * cappedPower (w.1.1 - w.1.2) (2 * scale b) - scale b, 0),
        scale b) (2 * b + 2) :=
      ⟨by simpa [FixedGrid.magnitude] using hprod,
       by unfold scale; exact Nat.pow_le_pow_right (by decide) (by omega)⟩
    have hsrc := FloatWords.Ratio.source_bits b (2 * b + 2) _ hfit
    omega
  · omega

/-! ## 3. Compiled `clipScalarRegion` -/

abbrev ClipScalarIn := (ℕ × ℕ × ℕ × ℕ) × Words

/-- Compiled-equivalent version of `clipScalarWords` using `powSafe`. -/
def clipScalarSafe (x : ClipScalarIn) : Words × Words :=
  let S := x.1.1
  let p := x.1.2.1
  let r_num := x.1.2.2.1
  let r_den := x.1.2.2.2
  let v_w := x.2
  let r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
  let p_w := FloatWords.Ratio.sourceConvert (S, ((p, 0), 1))
  let t_w := divWords (S, v_w, r_w)
  if isLeOne S t_w then
    let pm1 := powSafe (S, t_w, p - 1)
    let val := mulWords (S, pm1, t_w)
    let num_s := mulWords (S, p_w, pm1)
    let slope := divWords (S, num_s, r_w)
    (val, slope)
  else
    let d_w := subOneWords S t_w
    let coef_w := FloatWords.Ratio.sourceConvert (S, ((p * (p - 1), 0), 2))
    let lin := mulWords (S, p_w, d_w)
    let qlin := mulWords (S, coef_w, d_w)
    let quad := mulWords (S, qlin, d_w)
    let v1 := addWords (S, oneWord S, lin)
    let val := addWords (S, v1, quad)
    let g1 := addWords (S, p_w, qlin)
    let num_s := addWords (S, g1, qlin)
    let slope := divWords (S, num_s, r_w)
    (val, slope)

theorem clipScalarSafe_eq (b E W p r_num r_den : ℕ) (v_w : Words)
    (hv : LeafWidth b E v_w) (hr : SignedRatio.Fits ((r_num, 0), r_den) W) :
    clipScalarSafe ((scale b, p, r_num, r_den), v_w) =
      clipScalarWords (scale b) p r_num r_den v_w := by
  unfold clipScalarSafe clipScalarWords
  dsimp only
  split
  · have hrW : LeafWidth b (2 * W + 1) (FloatWords.Ratio.sourceConvert (scale b, ((r_num, 0), r_den))) :=
      FloatWords.Ratio.source_width b W _ hr
    have htW := div_leafWidth b _ _ _ _ hv hrW
    rw [powSafe_eq_powWords b _ _ htW (p - 1)]
  · rfl

abbrev ClipBranchIn := (ℕ × ℕ) × (Words × Words × Words)

private def isLeOneProp (z : ClipBranchIn) : Prop :=
  z.2.2.2.2 = 0 ∨ z.2.2.2.1.1 < z.2.2.2.1.2 ∨
    (z.2.2.2.1.1 = z.2.2.2.1.2 ∧ z.2.2.2.2 ≤ z.1.1)

private instance (z : ClipBranchIn) : Decidable (isLeOneProp z) := by
  unfold isLeOneProp; infer_instance

private def clipLowFn (z : ClipBranchIn) : Words × Words :=
  let S := z.1.1
  let p := z.1.2
  let r_w := z.2.1
  let p_w := z.2.2.1
  let t_w := z.2.2.2
  let pm1 := powSafe (S, t_w, p - 1)
  let val := mulWords (S, pm1, t_w)
  let num_s := mulWords (S, p_w, pm1)
  let slope := divWords (S, num_s, r_w)
  (val, slope)

private noncomputable def clipLowRegion : VerifiedRegion clipLowFn :=
  let s1 := (verified_action(fun z : ClipBranchIn => ((z.1.1, z.2.2.2, z.1.2 - 1), z))).thenDo
    (powRegion.first ClipBranchIn)
  let s2 := (s1.thenDo (verified_action(fun z : Words × ClipBranchIn =>
      ((z.2.1.1, z.1, z.2.2.2.2), (z.1, z.2))))).thenDo
    (productRegion.first (Words × ClipBranchIn))
  let s3 := (s2.thenDo (verified_action(fun z : Words × Words × ClipBranchIn =>
      ((z.2.2.1.1, z.2.2.2.2.1, z.2.1), (z.1, z.2.2))))).thenDo
    (productRegion.first (Words × ClipBranchIn))
  let s4 := (s3.thenDo (verified_action(fun z : Words × Words × ClipBranchIn =>
      ((z.2.2.1.1, z.1, z.2.2.2.1), z.2.1)))).thenDo
    (divisionRegion.first Words)
  (s4.thenDo (verified_action(fun z : Words × Words => (z.2, z.1)))).congr (fun _ => rfl)

private def clipHighFn (z : ClipBranchIn) : Words × Words :=
  let S := z.1.1
  let p := z.1.2
  let r_w := z.2.1
  let p_w := z.2.2.1
  let t_w := z.2.2.2
  let d_w := subOneWords S t_w
  let coef_w := FloatWords.Ratio.sourceConvert (S, ((p * (p - 1), 0), 2))
  let lin := mulWords (S, p_w, d_w)
  let qlin := mulWords (S, coef_w, d_w)
  let quad := mulWords (S, qlin, d_w)
  let v1 := addWords (S, oneWord S, lin)
  let val := addWords (S, v1, quad)
  let g1 := addWords (S, p_w, qlin)
  let num_s := addWords (S, g1, qlin)
  let slope := divWords (S, num_s, r_w)
  (val, slope)

private abbrev HighMid1 := Words × Words × Words × ClipBranchIn
private abbrev HighMid2 := Words × Words × ClipBranchIn

private def clipHighPart1Fn (z : ClipBranchIn) : HighMid1 :=
  let S := z.1.1
  let p := z.1.2
  let d_w := subOneWords S z.2.2.2
  let coef_w := FloatWords.Ratio.sourceConvert (S, ((p * (p - 1), 0), 2))
  let lin := mulWords (S, z.2.2.1, d_w)
  (lin, coef_w, d_w, z)

private noncomputable def clipHighPart1Region : VerifiedRegion clipHighPart1Fn :=
  let s1 := (verified_action(fun z : ClipBranchIn => ((z.1.1, z.2.2.2), z))).thenDo
    (subOneRegion.first ClipBranchIn)
  let s2 := (s1.thenDo (verified_action(fun z : Words × ClipBranchIn =>
      ((z.2.1.1, ((z.2.1.2 * (z.2.1.2 - 1), 0), 2)), z)))).thenDo
    (Rational.mobileSourceRegion.first (Words × ClipBranchIn))
  let s3 := (s2.thenDo (verified_action(fun z : Words × Words × ClipBranchIn =>
      ((z.2.2.1.1, z.2.2.2.2.1, z.2.1), z)))).thenDo
    (productRegion.first (Words × Words × ClipBranchIn))
  s3.congr (fun _ => rfl)

private def clipHighPart2Fn (z : HighMid1) : HighMid2 :=
  let S := z.2.2.2.1.1
  let lin := z.1
  let coef_w := z.2.1
  let d_w := z.2.2.1
  let qlin := mulWords (S, coef_w, d_w)
  let quad := mulWords (S, qlin, d_w)
  let v1 := addWords (S, oneWord S, lin)
  let val := addWords (S, v1, quad)
  (val, qlin, z.2.2.2)

private noncomputable def clipHighPart2Region : VerifiedRegion clipHighPart2Fn :=
  let s4 := (verified_action(fun z : HighMid1 =>
      ((z.2.2.2.1.1, z.2.1, z.2.2.1), (z.1, z.2.2.1, z.2.2.2)))).thenDo
    (productRegion.first (Words × Words × ClipBranchIn))
  let s5 := (s4.thenDo (verified_action(fun z : Words × Words × Words × ClipBranchIn =>
      ((z.2.2.2.1.1, z.1, z.2.2.1), (z.1, z.2.1, z.2.2.2))))).thenDo
    (productRegion.first (Words × Words × ClipBranchIn))
  let s6 := (s5.thenDo (verified_action(fun z : Words × Words × Words × ClipBranchIn =>
      ((z.2.2.2.1.1, oneWord z.2.2.2.1.1, z.2.2.1), (z.1, z.2.1, z.2.2.2))))).thenDo
    (additionRegion.first (Words × Words × ClipBranchIn))
  let s7 := (s6.thenDo (verified_action(fun z : Words × Words × Words × ClipBranchIn =>
      ((z.2.2.2.1.1, z.1, z.2.1), (z.2.2.1, z.2.2.2))))).thenDo
    (additionRegion.first (Words × ClipBranchIn))
  s7.congr (fun _ => rfl)

private def clipHighPart3Fn (z : HighMid2) : Words × Words :=
  let S := z.2.2.1.1
  let val := z.1
  let qlin := z.2.1
  let g1 := addWords (S, z.2.2.2.2.1, qlin)
  let num_s := addWords (S, g1, qlin)
  let slope := divWords (S, num_s, z.2.2.2.1)
  (val, slope)

private noncomputable def clipHighPart3Region : VerifiedRegion clipHighPart3Fn :=
  let s8 := (verified_action(fun z : HighMid2 =>
      ((z.2.2.1.1, z.2.2.2.2.1, z.2.1), z))).thenDo
    (additionRegion.first HighMid2)
  let s9 := (s8.thenDo (verified_action(fun z : Words × HighMid2 =>
      ((z.2.2.2.1.1, z.1, z.2.2.1), (z.2.1, z.2.2.2.1.1, z.2.2.2.2.1))))).thenDo
    (additionRegion.first (Words × ℕ × Words))
  let s10 := (s9.thenDo (verified_action(fun z : Words × Words × ℕ × Words =>
      ((z.2.2.1, z.1, z.2.2.2), z.2.1)))).thenDo
    (divisionRegion.first Words)
  (s10.thenDo (verified_action(fun z : Words × Words => (z.2, z.1)))).congr (fun _ => rfl)

private noncomputable def clipHighRegion : VerifiedRegion clipHighFn :=
  ((clipHighPart1Region.thenDo clipHighPart2Region).thenDo clipHighPart3Region).congr (fun _ => rfl)

noncomputable def clipScalarRegion : VerifiedRegion clipScalarSafe :=
  let prepR := (verified_action(fun x : ClipScalarIn =>
      ((x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)), x))).thenDo
    (Rational.mobileSourceRegion.first ClipScalarIn)
  -- Words (r_w) × ClipScalarIn
  let prepP := (prepR.thenDo (verified_action(fun z : Words × ClipScalarIn =>
      ((z.2.1.1, ((z.2.1.2.1, 0), 1)), z)))).thenDo
    (Rational.mobileSourceRegion.first (Words × ClipScalarIn))
  -- Words (p_w) × Words (r_w) × ClipScalarIn
  let prepT := (prepP.thenDo (verified_action(fun z : Words × Words × ClipScalarIn =>
      ((z.2.2.1.1, z.2.2.2, z.2.1), ((z.2.2.1.1, z.2.2.1.2.1), (z.2.1, z.1)))))).thenDo
    (divisionRegion.first ((ℕ × ℕ) × (Words × Words)))
  -- Words (t_w) × ((S, p) × (r_w, p_w))
  let toBranch := prepT.thenDo (verified_action(fun z : Words × ((ℕ × ℕ) × (Words × Words)) =>
      (z.2.1, (z.2.2.1, z.2.2.2, z.1))))
  let branchR := VerifiedRegion.branch isLeOneProp
    (compile_checked_probe(isLeOneProp))
    clipLowRegion clipHighRegion
  (toBranch.thenDo branchR).congr (fun x => by
    unfold clipScalarSafe clipLowFn clipHighFn isLeOne isLeOneProp
    dsimp only
    by_cases h : (divWords (x.1.1, x.2, FloatWords.Ratio.sourceConvert (x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)))).2 = 0 ∨
        (divWords (x.1.1, x.2, FloatWords.Ratio.sourceConvert (x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)))).1.1 <
          (divWords (x.1.1, x.2, FloatWords.Ratio.sourceConvert (x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)))).1.2 ∨
        ((divWords (x.1.1, x.2, FloatWords.Ratio.sourceConvert (x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)))).1.1 =
          (divWords (x.1.1, x.2, FloatWords.Ratio.sourceConvert (x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)))).1.2 ∧
          (divWords (x.1.1, x.2, FloatWords.Ratio.sourceConvert (x.1.1, ((x.1.2.2.1, 0), x.1.2.2.2)))).2 ≤ x.1.1)
    · simp [h]
    · simp [h])

theorem clipScalarRegion_cost_le (b E W p r_num r_den : ℕ) (hb : 1 ≤ b) (hp : 1 ≤ p)
    (v_w : Words) (hv : LeafWidth b E v_w)
    (hr : SignedRatio.Fits ((r_num, 0), r_den) W)
    (hpF : SignedRatio.Fits ((p * p, 0), 2) W) :
    clipScalarRegion.plan.cost ((scale b, p, r_num, r_den), v_w) ≤
      140 * (Nat.clog 2 (p + 1) + 1) * (b + W + 1) + 500 := by
  have hp_fit : SignedRatio.Fits ((p, 0), 1) W := by
    refine ⟨?_, Nat.one_le_two_pow⟩
    have h1 : p ≤ p * p := Nat.le_mul_self p
    have h2 : p * p ≤ 2 ^ W := by simpa [FixedGrid.magnitude] using hpF.num
    simpa [FixedGrid.magnitude] using h1.trans h2
  have hcoef_fit : SignedRatio.Fits ((p * (p - 1), 0), 2) W := by
    refine ⟨?_, hpF.den⟩
    have h1 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
    have h2 : p * p ≤ 2 ^ W := by simpa [FixedGrid.magnitude] using hpF.num
    simpa [FixedGrid.magnitude] using h1.trans h2
  set r_w := FloatWords.Ratio.sourceConvert (scale b, ((r_num, 0), r_den))
  set p_w := FloatWords.Ratio.sourceConvert (scale b, ((p, 0), 1))
  set t_w := divWords (scale b, v_w, r_w)
  have hrW : LeafWidth b (2 * W + 1) r_w := FloatWords.Ratio.source_width b W _ hr
  have hpW : LeafWidth b (2 * W + 1) p_w := FloatWords.Ratio.source_width b W _ hp_fit
  have htW : LeafWidth b (E + (2 * W + 1) + 1) t_w := div_leafWidth b _ _ _ _ hv hrW
  have hsr_r := FloatWords.Ratio.source_bits b W _ hr
  have hsr_p := FloatWords.Ratio.source_bits b W _ hp_fit
  have hdiv_t := div_work_bits b v_w r_w hv.1
  simp only [clipScalarRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost,
    Rational.mobileSourceRegion, divisionRegion, VerifiedRegion.ofBound_cost]
  split
  · -- Low branch
    simp only [clipLowRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, productRegion, divisionRegion,
      VerifiedRegion.ofBound_cost]
    have hpow_c := powRegion_cost_le b _ t_w htW (p - 1)
    have hpm1_eq : powSafe (scale b, t_w, p - 1) = powWords (scale b) t_w (p - 1) :=
      powSafe_eq_powWords b _ t_w htW (p - 1)
    have hpm1V : Valid b (powSafe (scale b, t_w, p - 1)) := by
      rw [hpm1_eq]; exact (powWords_spec b _ t_w htW (p - 1)).1.1
    have hm1 := mul_work_bits b _ t_w hpm1V htW.1
    have hm2 := mul_work_bits b p_w _ hpW.1 hpm1V
    have hnsV : Valid b (mulWords (scale b, p_w, powSafe (scale b, t_w, p - 1))) :=
      (mul_correct b p_w _ hpW.1 hpm1V).2
    have hd1 := div_work_bits b _ r_w hnsV
    have hclog_le : Nat.clog 2 (p - 1 + 1) ≤ Nat.clog 2 (p + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hlog_le : (p - 1 + 1).log2 ≤ Nat.clog 2 (p + 1) := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_le_clog 2 _).trans hclog_le
    set C := Nat.clog 2 (p + 1) + 1
    have hC1 : 1 ≤ C := by omega
    have hb_le : (Nat.clog 2 (p - 1 + 1) + 1) * (16 * b + 56) ≤ 56 * C * (b + W + 1) := by
      have h1 : (Nat.clog 2 (p - 1 + 1) + 1) * (16 * b + 56) ≤ C * (56 * (b + W + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith only [h1]
    have h1 : 2 * (p - 1 + 1).log2 ≤ 2 * C * (b + W + 1) := by
      have : (p - 1 + 1).log2 ≤ C := by omega
      have : 1 ≤ b + W + 1 := by omega
      nlinarith
    have h2 : 40 * b + 28 * W ≤ 40 * C * (b + W + 1) := by
      have : 40 * b + 28 * W ≤ 40 * (b + W + 1) := by omega
      nlinarith
    have hsum_C : 56 * C * (b + W + 1) + 2 * C * (b + W + 1) + 40 * C * (b + W + 1) ≤
        140 * C * (b + W + 1) := by nlinarith
    dsimp only [r_w, p_w, t_w] at hdiv_t hpow_c hm1 hm2 hd1
    omega
  · -- High branch
    simp only [clipHighRegion, clipHighPart1Region, clipHighPart2Region, clipHighPart3Region,
      clipHighPart1Fn, clipHighPart2Fn, clipHighPart3Fn,
      VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, productRegion, divisionRegion,
      additionRegion, Rational.mobileSourceRegion, VerifiedRegion.ofBound_cost]
    have hsub_c := subOneRegion_cost_le b t_w htW.1
    have hdV : Valid b (subOneWords (scale b) t_w) := (subOneWords_width b _ t_w htW).1
    have hsr_c := FloatWords.Ratio.source_bits b W _ hcoef_fit
    set d_w := subOneWords (scale b) t_w
    set coef_w := FloatWords.Ratio.sourceConvert (scale b, ((p * (p - 1), 0), 2))
    have hcV : Valid b coef_w := (FloatWords.Ratio.source_width b W _ hcoef_fit).1
    set lin := mulWords (scale b, p_w, d_w)
    set qlin := mulWords (scale b, coef_w, d_w)
    set quad := mulWords (scale b, qlin, d_w)
    set v1 := addWords (scale b, oneWord (scale b), lin)
    set g1 := addWords (scale b, p_w, qlin)
    set num_s := addWords (scale b, g1, qlin)
    have hlinV : Valid b lin := (mul_correct b p_w d_w hpW.1 hdV).2
    have hqlinV : Valid b qlin := (mul_correct b coef_w d_w hcV hdV).2
    have hquadV : Valid b quad := (mul_correct b qlin d_w hqlinV hdV).2
    have hv1V : Valid b v1 := (add_correct b (oneWord (scale b)) lin (oneWord_width b).1 hlinV).2
    have hg1V : Valid b g1 := (add_correct b p_w qlin hpW.1 hqlinV).2
    have hnsV : Valid b num_s := (add_correct b g1 qlin hg1V hqlinV).2
    have hm1 := mul_work_bits b p_w d_w hpW.1 hdV
    have hm2 := mul_work_bits b coef_w d_w hcV hdV
    have hm3 := mul_work_bits b qlin d_w hqlinV hdV
    have ha1 := flat_add_bits b (oneWord (scale b)) lin (oneWord_width b).1 hlinV
    have ha2 := flat_add_bits b v1 quad hv1V hquadV
    have ha3 := flat_add_bits b p_w qlin hpW.1 hqlinV
    have ha4 := flat_add_bits b g1 qlin hg1V hqlinV
    have hd1 := div_work_bits b num_s r_w hnsV
    have hC1 : 1 ≤ Nat.clog 2 (p + 1) + 1 := by omega
    have hlin_bd : 140 * (b + W + 1) ≤ 140 * (Nat.clog 2 (p + 1) + 1) * (b + W + 1) := by
      nlinarith
    dsimp only [r_w, p_w, t_w, d_w, coef_w, lin, qlin, quad, v1, g1, num_s] at hdiv_t hsub_c hm1 hm2 hm3 ha1 ha2 ha3 ha4 hd1 ⊢
    omega

/-! ## 4. Compiled gradient scaling `scaleGradListRegion` -/

abbrev GradJob := ℕ × Words × List SignedWords
abbrev GradState := (ℕ × ℕ) × (ℕ × Words × List SignedWords)

def gradStep (st : GradState) : GradState :=
  let idx := st.1.2
  let S := st.2.1
  let slope := st.2.2.1
  let out := st.2.2.2
  let g := out.getD idx default
  let w' := mulWords (S, g.2, slope)
  ((st.1.1 - 1, idx + 1), (S, slope, out.set idx (g.1, w')))

noncomputable def gradStepRegion : VerifiedRegion gradStep :=
  (((verified_action(fun st : GradState =>
      let g := st.2.2.2.getD st.1.2 default
      ((st.2.1, g.2, st.2.2.1), (g.1, st)))).thenDo
    (productRegion.first (ℕ × GradState))).thenDo
    (verified_action(fun z : Words × (ℕ × GradState) =>
      let st := z.2.2
      ((st.1.1 - 1, st.1.2 + 1), (st.2.1, st.2.2.1, st.2.2.2.set st.1.2 (z.2.1, z.1)))))).congr
    (fun _ => rfl)

theorem gradStep_cost (st : GradState) :
    gradStepRegion.plan.cost st =
      mulWork (st.2.1, (st.2.2.2.getD st.1.2 default).2, st.2.2.1) + 2 := by
  simp only [gradStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, productRegion,
    VerifiedRegion.ofBound_cost]
  omega

def gradEnv : Envelope where
  eval m k := m * m + 4 * m + 5 + k
  mono hm hi := by nlinarith
  covers m k := by nlinarith
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    change Growth (fun x => f x * f x + 4 * f x + 5 + g x)
    infer_instance

private theorem words_sizeOK_iff (N : ℕ) (w : Words) :
    SizeOK N w ↔ w.1.1 < N ∧ w.1.2 < N ∧ w.2 < N := by
  rcases w with ⟨⟨e1, e2⟩, m⟩
  simp only [SizeOK.pair_iff, SizeOK.nat_iff, and_assoc]

private theorem signedWords_sizeOK_iff (N : ℕ) (g : SignedWords) :
    SizeOK N g ↔ g.1 < N ∧ g.2.1.1 < N ∧ g.2.1.2 < N ∧ g.2.2 < N := by
  rcases g with ⟨s, ⟨⟨e1, e2⟩, m⟩⟩
  simp only [SizeOK.pair_iff, SizeOK.nat_iff, and_assoc]

private theorem mulWords_sizeOK (m S : ℕ) (a c : Words)
    (ha : SizeOK m a) (hc : SizeOK m c) :
    SizeOK (m * m + 4 * m + 5) (mulWords (S, a, c)) := by
  obtain ⟨ha1, ha2, ham⟩ := (words_sizeOK_iff m a).mp ha
  obtain ⟨hc1, hc2, hcm⟩ := (words_sizeOK_iff m c).mp hc
  rw [words_sizeOK_iff]
  have hprod : a.2 * c.2 ≤ m * m := Nat.mul_le_mul ham.le hcm.le
  have hmant : (mulWords (S, a, c)).2 ≤ m * m := by
    unfold mulWords finish
    exact (Nat.div_le_self _ _).trans ((mul_request_growth (S, a, c)).trans hprod)
  have hexp : FixedGrid.magnitude (mulWords (S, a, c)).1 ≤
      FixedGrid.magnitude a.1 + FixedGrid.magnitude c.1 + 1 :=
    mul_exp_bound (S, a, c)
  have haM : FixedGrid.magnitude a.1 ≤ 2 * m := by unfold FixedGrid.magnitude; omega
  have hcM : FixedGrid.magnitude c.1 ≤ 2 * m := by unfold FixedGrid.magnitude; omega
  have he12 : (mulWords (S, a, c)).1.1 ≤ FixedGrid.magnitude (mulWords (S, a, c)).1 ∧
      (mulWords (S, a, c)).1.2 ≤ FixedGrid.magnitude (mulWords (S, a, c)).1 := by
    unfold FixedGrid.magnitude; omega
  exact ⟨by omega, by omega, by omega⟩

private theorem default_signedWords_sizeOK (m : ℕ) (hm : 0 < m) :
    SizeOK m (default : SignedWords) := by
  rw [signedWords_sizeOK_iff]
  exact ⟨hm, hm, hm, hm⟩

def gradLoopBound : IterationBound (Kernel.call gradStep gradStepRegion.plan.cost) where
  cap := gradEnv
  inv m k st :=
    st.1.1 < m ∧ st.1.2 < m + k ∧ st.2.1 < m ∧ SizeOK m st.2.2.1 ∧
    SizeOK (gradEnv.eval m k) st.2.2.2 ∧
    ∀ (j : ℕ) (hj : j < st.2.2.2.length), st.1.2 ≤ j → SizeOK m (st.2.2.2[j]'hj)
  start := by
    intro m st h
    have h1 := SizeOK.pair_iff.mp h
    have h11 := SizeOK.pair_iff.mp h1.1
    have h12 := SizeOK.pair_iff.mp h1.2
    have h122 := SizeOK.pair_iff.mp h12.2
    refine ⟨SizeOK.nat_iff.mp h11.1, by have := SizeOK.nat_iff.mp h11.2; omega,
      SizeOK.nat_iff.mp h12.1, h122.1, h122.2.widen (gradEnv.covers m 0), fun j hj _ => ?_⟩
    exact (RowForm.size_iff.mp h122.2).2.2 _ (List.getElem_mem hj)
  step := by
    intro m k st y j hinv hr
    obtain ⟨rfl, _⟩ := hr
    obtain ⟨hrem, hidx, hS, hslope, hout, hunread⟩ := hinv
    have hm_pos : 0 < m := by omega
    have hg_m : SizeOK m (st.2.2.2.getD st.1.2 default) := by
      by_cases hi : st.1.2 < st.2.2.2.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hunread st.1.2 hi le_rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi),
          Option.getD_none]
        exact default_signedWords_sizeOK m hm_pos
    have hg1 : (st.2.2.2.getD st.1.2 default).1 < m := (signedWords_sizeOK_iff m _).mp hg_m |>.1
    have hg2 : SizeOK m (st.2.2.2.getD st.1.2 default).2 := (SizeOK.pair_iff.mp hg_m).2
    have hmul : SizeOK (m * m + 4 * m + 5)
        (mulWords (st.2.1, (st.2.2.2.getD st.1.2 default).2, st.2.2.1)) :=
      mulWords_sizeOK m st.2.1 _ st.2.2.1 hg2 hslope
    have hentry : SizeOK (gradEnv.eval m (k + 1))
        ((st.2.2.2.getD st.1.2 default).1,
          mulWords (st.2.1, (st.2.2.2.getD st.1.2 default).2, st.2.2.1)) := by
      refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by unfold gradEnv; dsimp; omega),
        hmul.widen (by unfold gradEnv; dsimp; omega)⟩
    have hout' : SizeOK (gradEnv.eval m (k + 1))
        (st.2.2.2.set st.1.2 ((st.2.2.2.getD st.1.2 default).1,
          mulWords (st.2.1, (st.2.2.2.getD st.1.2 default).2, st.2.2.1))) :=
      SizeOK.rowSet (hout.widen (gradEnv.mono le_rfl (Nat.le_succ k))) hentry
    refine ⟨by unfold gradStep; dsimp; omega, by unfold gradStep; dsimp; omega,
      hS, hslope, hout', ?_⟩
    intro i hlen hi
    unfold gradStep at hi hlen ⊢
    dsimp only at hi hlen ⊢
    have hne : i ≠ st.1.2 := by omega
    rw [List.getElem_set_ne hne.symm]
    exact hunread i (by simpa using hlen) (by omega)
  fits := by
    intro m k st _ hinv
    obtain ⟨hrem, hidx, hS, hslope, hout, _⟩ := hinv
    have hcov := gradEnv.covers m k
    refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr (Nat.lt_of_lt_of_le hrem hcov),
       SizeOK.nat_iff.mpr (by
         change st.1.2 < m * m + 4 * m + 5 + k
         omega)⟩,
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (Nat.lt_of_lt_of_le hS hcov),
        SizeOK.pair_iff.mpr ⟨hslope.widen hcov, hout⟩⟩⟩

def gradRem (st : GradState) : ℕ := st.1.1
def gradFlag (_ : GradState) : ℕ := 0

instance : Growth gradRem := by unfold gradRem; infer_instance

noncomputable def gradLoopRegion : VerifiedRegion (Countdown.output gradRem gradFlag gradStep) :=
  VerifiedRegion.countdown gradRem gradFlag gradStep gradStepRegion
    (compile_checked_probe(Countdown.more gradRem gradFlag))
    (fun _ _ => rfl)
    gradLoopBound

private theorem grad_run_eq_iter (k : ℕ) (st : GradState) :
    Countdown.run gradFlag gradStep k st = gradStep^[k] st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, gradFlag, ↓reduceIte, Function.iterate_succ_apply, ih]

private theorem gradStep_iter_spec (S : ℕ) (slope : Words) (gs : List SignedWords) (k : ℕ)
    (hk : k ≤ gs.length) :
    let st := gradStep^[k] ((gs.length, 0), (S, slope, gs))
    st.1.1 = gs.length - k ∧ st.1.2 = k ∧ st.2.1 = S ∧ st.2.2.1 = slope ∧
    st.2.2.2.length = gs.length ∧
    ∀ (j : ℕ) (hj : j < gs.length) (hj' : j < st.2.2.2.length),
      st.2.2.2[j]'hj' = if j < k then scaleGradWord S slope (gs[j]'hj) else gs[j]'hj := by
  induction k with
  | zero =>
    refine ⟨by simp, rfl, rfl, rfl, rfl, fun j hj _ => by simp⟩
  | succ k ih =>
    obtain ⟨hrem, hidx, hS, hslp, hlen, hget⟩ := ih (by omega)
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := gradStep^[k] ((gs.length, 0), (S, slope, gs))
    have hlt : k < gs.length := by omega
    have hlt' : k < st.2.2.2.length := by omega
    have hget_k : st.2.2.2.getD st.1.2 default = gs[k]'hlt := by
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      have := hget k hlt hlt'
      simpa using this
    refine ⟨by unfold gradStep; dsimp; omega, by unfold gradStep; dsimp; omega,
      by unfold gradStep; exact hS, by unfold gradStep; exact hslp,
      by unfold gradStep; simp [hlen], ?_⟩
    intro j hj hj'
    rw [hidx] at hget_k
    by_cases hjk : j = k
    · subst hjk
      simp only [gradStep, hS, hslp, hidx, hget_k, List.getElem_set_self, lt_add_iff_pos_right,
        zero_lt_one, ↓reduceIte, scaleGradWord]
    · simp only [gradStep, hS, hslp, hidx, List.getElem_set_ne (Ne.symm hjk)]
      have hg := hget j hj (by omega)
      by_cases hlt'' : j < k
      · have hlt2 : j < k + 1 := by omega
        simpa [hlt'', hlt2] using hg
      · have hlt2 : ¬ j < k + 1 := by omega
        simpa [hlt'', hlt2] using hg

theorem gradLoop_eq_map (x : GradJob) :
    (Countdown.output gradRem gradFlag gradStep ((x.2.2.length, 0), x)).2.2.2 =
      x.2.2.map (scaleGradWord x.1 x.2.1) := by
  rcases x with ⟨S, slope, gs⟩
  unfold Countdown.output gradRem
  dsimp only
  rw [grad_run_eq_iter]
  have h := gradStep_iter_spec S slope gs gs.length le_rfl
  dsimp only at h
  apply List.ext_getElem
  · simp [h.2.2.2.2.1]
  · intro i hi1 hi2
    have hi : i < gs.length := by simpa using hi2
    have hg := h.2.2.2.2.2 i hi hi1
    simpa [hi] using hg

noncomputable def scaleGradListRegion :
    VerifiedRegion (fun x : GradJob => x.2.2.map (scaleGradWord x.1 x.2.1)) :=
  (((verified_action(fun x : GradJob => ((x.2.2.length, 0), x))).thenDo
    gradLoopRegion).thenDo
    (verified_action(fun st : GradState => st.2.2.2))).congr gradLoop_eq_map

private theorem grad_charge_le {f : GradState → GradState} {p : GradState → ℕ} {B : ℕ}
    (n : ℕ) (st : GradState) (h : ∀ j < n, p (f^[j] st) ≤ B) :
    Countdown.charge gradFlag f p n st ≤ n * (B + 2) + 1 := by
  induction n generalizing st with
  | zero => simp [Countdown.charge]
  | succ n ih =>
    simp only [Countdown.charge, gradFlag, ↓reduceIte]
    have h0 : p st ≤ B := h 0 (Nat.zero_lt_succ n)
    have hrest : Countdown.charge gradFlag f p n (f st) ≤ n * (B + 2) + 1 :=
      ih (f st) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [Function.iterate_succ_apply] using this)
    rw [Nat.succ_mul]
    omega

theorem scaleGradListRegion_cost_le (b : ℕ) (slope : Words) (gs : List SignedWords)
    (hslp : Valid b slope) (hgs : ∀ g ∈ gs, Valid b g.2) :
    scaleGradListRegion.plan.cost (scale b, slope, gs) ≤ gs.length * (8 * b + 20) + 5 := by
  simp only [scaleGradListRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, gradLoopRegion]
  change 1 + Countdown.metered gradRem gradFlag gradStep gradStepRegion.plan.cost
      ((gs.length, 0), (scale b, slope, gs)) + 1 ≤ _
  unfold Countdown.metered gradRem
  dsimp only
  have hcharge := grad_charge_le (f := gradStep) (p := gradStepRegion.plan.cost)
    (B := 8 * b + 18) gs.length ((gs.length, 0), (scale b, slope, gs)) (by
      intro j hj
      have hsp := gradStep_iter_spec (scale b) slope gs j hj.le
      dsimp only at hsp
      set st := gradStep^[j] ((gs.length, 0), (scale b, slope, gs))
      rw [gradStep_cost, hsp.2.2.1, hsp.2.2.2.1]
      have hj' : j < st.2.2.2.length := by rw [hsp.2.2.2.2.1]; exact hj
      have hget : st.2.2.2.getD st.1.2 default = gs[j]'hj := by
        rw [hsp.2.1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj', Option.getD_some]
        simpa using hsp.2.2.2.2.2 j hj hj'
      rw [hget]
      have hv := hgs _ (List.getElem_mem hj)
      have hmw := mul_work_bits b (gs[j]'hj).2 slope hv hslp
      omega)
  have h20 : 8 * b + 18 + 2 = 8 * b + 20 := by omega
  rw [h20] at hcharge
  omega

/-! ## 5. Compiled `clipEvaluator` and `clip_implements` -/

/-- Tight query work of one clipped circuit evaluator call. -/
def clipWork (A sMax k Q p W b : ℕ) : ℕ :=
  A * (sMax + k + Nat.clog 2 (p + 1) + 1) * (b + W + Nat.clog 2 Q + 1)

/-- Compiled clipped circuit evaluator `E_clip` over `ClipStore`, implementing
`SmoothClip.cost (P.circuit B).cost p (r_num / r_den)` with tight query work
linear in `sMax + k + clog 2 (p + 1) + 1`. -/
theorem clip_implements :
    ∃ (E : Evaluator ClipStore) (A : ℕ),
      (∀ (P : CircuitBlocks) (s : CircuitStore) (W₀ k sMax : ℕ), s.Encodes P W₀ →
        (∀ B, P.width B ≤ k) → (∀ B, (P.circuit B).size ≤ sMax) →
        ∀ (p r_num r_den W_ext : ℕ),
          1 ≤ p → 0 < r_num → 0 < r_den →
          SignedRatio.Fits ((r_num, 0), r_den) W_ext →
          SignedRatio.Fits ((p * p, 0), 2) W_ext →
          Implements E (clippedFamily P p ((r_num : ℝ) / r_den)) (s, (p, r_num, r_den))
            (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2) (max W₀ W_ext)
            (clipWork A sMax k P.Q p) (clipExponent P.Q p)) ∧
      (∀ (x : ClipStore × Request), (E.run x).1 = x.1) := by
  obtain ⟨E_c, A_c, hE_run, hE_impl⟩ := BlockFlow.Word.Program.circuit_implements_tight
  let runClip : ClipStore × Request → ClipStore × Eval.Answer := fun x =>
    let base := E_c.run (x.1.1, x.2)
    let S := x.2.2.2.1
    let p := x.1.2.1
    let r_num := x.1.2.2.1
    let r_den := x.1.2.2.2
    let sc := clipScalarSafe ((S, p, r_num, r_den), base.2.1)
    (x.1, (sc.1, base.2.2.map (scaleGradWord S sc.2)))
  let regClip : VerifiedRegion runClip :=
    let step1 := (verified_action(fun x : ClipStore × Request =>
        ((x.1.1, x.2), (x.1.2, x.2.2.2.1)))).thenDo
      (E_c.region.first ((ℕ × ℕ × ℕ) × ℕ))
    -- (CircuitStore × Answer) × ((p, r_num, r_den) × S)
    let step2 := (step1.thenDo (verified_action(fun z : (CircuitStore × Eval.Answer) × ((ℕ × ℕ × ℕ) × ℕ) =>
        (((z.2.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2), z.1.2.1),
         ((z.1.1, z.2.1), (z.2.2, z.1.2.2)))))).thenDo
      (clipScalarRegion.first (ClipStore × (ℕ × List SignedWords)))
    -- (Words × Words) × (ClipStore × (S × List SignedWords))
    let step3 := (step2.thenDo (verified_action(fun z : (Words × Words) × (ClipStore × (ℕ × List SignedWords)) =>
        ((z.2.2.1, z.1.2, z.2.2.2), (z.2.1, z.1.1))))).thenDo
      (scaleGradListRegion.first (ClipStore × Words))
    -- List SignedWords × (ClipStore × Words)
    (step3.thenDo (verified_action(fun z : List SignedWords × (ClipStore × Words) =>
      (z.2.1, (z.2.2, z.1))))).congr (fun x => by
      dsimp only [runClip]
      rw [E_c.keeps (x.1.1, x.2)])
  refine ⟨⟨runClip, regClip, fun _ => rfl⟩, A_c + 800, ?_, fun _ => rfl⟩
  intro P s W₀ k sMax henc hk hsMax p r_num r_den W_ext hp hrn hrd hrF hpF
  have himpl := hE_impl P s W₀ k sMax henc hk hsMax
  have hQ1 : (1 : ℝ) ≤ P.Q := by exact_mod_cast P.one_le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by nlinarith only [one_le_pow₀ hQ1 (n := 5), one_le_pow₀ hp1 (n := 2)], ?_⟩
  intro B b W z xs hb hW hz hxs x
  have hW0 : W₀ ≤ W := (le_max_left _ _).trans hW
  have hWe : W_ext ≤ W := (le_max_right _ _).trans hW
  have hrW : SignedRatio.Fits ((r_num, 0), r_den) W :=
    ⟨hrF.num.trans (Nat.pow_le_pow_right (by decide) hWe),
     hrF.den.trans (Nat.pow_le_pow_right (by decide) hWe)⟩
  have hpW : SignedRatio.Fits ((p * p, 0), 2) W :=
    ⟨hpF.num.trans (Nat.pow_le_pow_right (by decide) hWe),
     hpF.den.trans (Nat.pow_le_pow_right (by decide) hWe)⟩
  have hbase := himpl.eval B b W z xs hb hW0 hz hxs
  have hbase_cost : E_c.region.plan.cost (s, (B.val, b, scale b, W, xs)) ≤
      Program.circuitWorkTight A_c sMax k P.Q W b := hbase.1
  have hbase_fits : AnswerFits b (circuitExponent P.Q W b) (P.width B)
      (circuitRun (s, (B.val, b, scale b, W, xs))).2 := by
    have h := hbase.2.1; rw [hE_run] at h; exact h
  have hrun_eq : (runClip x).2 = (clipRun x).2 := by
    dsimp only [runClip, clipRun, x]
    rw [hE_run]
    have hsc := clipScalarSafe_eq b (circuitExponent P.Q W b) W p r_num r_den
      (circuitRun (s, (B.val, b, scale b, W, xs))).2.1 hbase_fits.1 hrW
    rw [hsc]
  refine ⟨?_, ?_, ?_⟩
  · -- Work bound
    change regClip.plan.cost x ≤ clipWork (A_c + 800) sMax k P.Q p W b
    simp only [regClip, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    dsimp only [x]
    have hsc_cost : clipScalarRegion.plan.cost ((scale b, p, r_num, r_den),
        (E_c.run (s, (B.val, b, scale b, W, xs))).2.1) ≤
        140 * (Nat.clog 2 (p + 1) + 1) * (b + W + 1) + 500 := by
      rw [hE_run]
      exact clipScalarRegion_cost_le b (circuitExponent P.Q W b) W p r_num r_den hb hp _
        hbase_fits.1 hrW hpW
    have hsc_val : Valid b (clipScalarSafe ((scale b, p, r_num, r_den),
        (E_c.run (s, (B.val, b, scale b, W, xs))).2.1)).2 := by
      rw [hE_run, clipScalarSafe_eq b _ W p r_num r_den _ hbase_fits.1 hrW]
      exact (clipScalarWords_valid b _ p r_num r_den _ hbase_fits.1).2
    have hgrad_cost : scaleGradListRegion.plan.cost (scale b,
        (clipScalarSafe ((scale b, p, r_num, r_den),
          (E_c.run (s, (B.val, b, scale b, W, xs))).2.1)).2,
        (E_c.run (s, (B.val, b, scale b, W, xs))).2.2) ≤
        k * (8 * b + 20) + 5 := by
      have h1 := scaleGradListRegion_cost_le b _ (E_c.run (s, (B.val, b, scale b, W, xs))).2.2
        hsc_val (fun g hg => by rw [hE_run] at hg; exact (hbase_fits.2.2 g hg).2.1)
      have hlen : (E_c.run (s, (B.val, b, scale b, W, xs))).2.2.length ≤ k := by
        rw [hE_run, hbase_fits.2.1]; exact hk B
      exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)
    unfold clipWork
    unfold Program.circuitWorkTight at hbase_cost
    set N := sMax + k + Nat.clog 2 (p + 1) + 1
    set M := b + W + Nat.clog 2 P.Q + 1
    have hN1 : 1 ≤ N := by omega
    have hM1 : 1 ≤ M := by omega
    have hc1 : A_c * (sMax + k + 1) * M ≤ A_c * N * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_left A_c (by omega))
    have hc2 : 140 * (Nat.clog 2 (p + 1) + 1) * (b + W + 1) ≤ 140 * N * M :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hc3 : k * (8 * b + 20) ≤ 20 * N * M := by
      have : k * (8 * b + 20) ≤ N * (20 * M) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith only [this]
    have hc4 : 520 ≤ 520 * (N * M) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN1 hM1)
    nlinarith only [hbase_cost, hsc_cost, hgrad_cost, hc1, hc2, hc3, hc4]
  · -- AnswerFits
    change AnswerFits b (clipExponent P.Q p W b) (P.width B) (runClip x).2
    rw [hrun_eq]
    exact clipRun_answerFits P s W₀ k sMax henc hk hsMax p r_num r_den W_ext hrF hpF
      B b W z xs hb hW0 hWe hz hxs
  · -- Accurate
    intro ε hε hbits
    change Accurate b ε (SmoothClip.cost (P.circuit B).cost p ((r_num : ℝ) / r_den)) z (runClip x).2
    rw [hrun_eq]
    exact clipRun_accurate P s W₀ k sMax henc hk hsMax p r_num r_den hp hrn hrd
      B b W z xs hb hW0 hz hxs ε hε hbits

/-! ## 6. Linear-time `copyClipStore` and `measureClipStore` -/

theorem clipStore_ops :
    ∃ (copyS : VerifiedRegion (fun s : ClipStore => (s, s)))
      (measureS : VerifiedRegion (fun s : ClipStore => (s, RawMetricPlan.measure s)))
      (C : ℕ),
      (∀ s : ClipStore, copyS.plan.cost s ≤ C * (s.1.2.1.length + s.1.2.2.length + 1)) ∧
      (∀ s : ClipStore, measureS.plan.cost s ≤ C * (s.1.2.1.length + s.1.2.2.length + 1)) := by
  obtain ⟨copyC, measureC, C, hcopy, hmeas⟩ := BlockFlow.Word.Program.circuitStore_ops
  let copyS : VerifiedRegion (fun s : ClipStore => (s, s)) :=
    ((copyC.first (ℕ × ℕ × ℕ)).thenDo
      (verified_action(fun z : (CircuitStore × CircuitStore) × (ℕ × ℕ × ℕ) =>
        ((z.1.1, z.2), (z.1.2, z.2))))).congr (fun _ => rfl)
  let measureS : VerifiedRegion (fun s : ClipStore => (s, RawMetricPlan.measure s)) :=
    ((measureC.first (ℕ × ℕ × ℕ)).thenDo
      (verified_action(fun z : (CircuitStore × RawMetricPlan.Stats) × (ℕ × ℕ × ℕ) =>
        ((z.1.1, z.2),
         RawMetricPlan.merge z.1.2
           (RawMetricPlan.merge (1, z.2.1)
             (RawMetricPlan.merge (1, z.2.2.1) (1, z.2.2.2))))))).congr (fun s => by
      rfl)
  refine ⟨copyS, measureS, C + 2, ?_, ?_⟩
  · intro s
    simp only [copyS, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hc := hcopy s.1
    nlinarith
  · intro s
    simp only [measureS, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hm := hmeas s.1
    nlinarith

end BlockFlow.Word.Applications.High

