import BlockFlow.Word.Program.Core.Pipeline
import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Word.Setup.Arith
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordConsumer

/-!
# WP7c shared pipeline, circuit constructors, and analytic helpers (`Multi/Pipeline.lean`)

Provides reusable infrastructure shared by `tKCommodity` and `tKMultiflow`:
1. `solvesNearLinear_of_region`: lifts any compiled `VerifiedRegion (List ℕ × List ℕ → Output)`
   with unconditional soundness, near-linear cost, and `tapeFraction ≤ 1 / R^a` risk bound directly
   to `SolvesNearLinear α accepts a` via `CoreRawLoader.trial_tdWordRAM`.
2. `divBlockCost` and `zeroBlockCost`: the 3-gate `z_j / (cap / U)` and 1-gate `0`
   `Circuit.BlockCost` constructors with their `GridConstants`, `formalDegree`, `degrees`, and
   `circuitRows` formulas.
3. `lp_root_two_le` and `lp_approx_factor_le`: elementary Bernoulli-inequality bounds for
   `ℓ_p`-smoothed congestion (`m^(1/p) ≤ 2` and `((1 + ε/8) * m)^(1/p) ≤ 1 + ε`).
4. `logScale_le_of_poly`: transfers polynomial scale domination `R₂ ≤ C * (R₁ + 2)^d` to
   `logScale₂ ≤ C' * logScale₁`.
5. `zeroPairsRegion`: compiled `O(k + 1)` region generating `List.replicate k (0, 0)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Word.Program
open BlockFlow.Word.Applications.Direct

/-! ## 1. Polynomial-scale logarithm & `inputMetric` helpers -/

theorem clog_le_mul_of_poly {R₁ R₂ C d : ℕ} (hR₁ : 2 ≤ R₁)
    (hpoly : R₂ ≤ C * (R₁ + 2) ^ d) :
    Nat.clog 2 R₂ + 1 ≤ (C + 2 * d + 3) * (Nat.clog 2 R₁ + 1) := by
  set ell := Nat.clog 2 R₁
  have hell : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hR₁_le : R₁ ≤ 2 ^ ell := Nat.le_pow_clog (by decide) R₁
  have h2_le : 2 ≤ 2 ^ ell := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hell
  have hR12 : R₁ + 2 ≤ 2 ^ (ell + 1) := by rw [pow_succ]; omega
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hpow : R₂ ≤ 2 ^ (C + d * (ell + 1)) := by
    calc R₂ ≤ C * (R₁ + 2) ^ d := hpoly
      _ ≤ 2 ^ C * (2 ^ (ell + 1)) ^ d := Nat.mul_le_mul hC (Nat.pow_le_pow_left hR12 d)
      _ = 2 ^ (C + d * (ell + 1)) := by rw [← pow_mul, Nat.mul_comm (ell + 1) d, ← pow_add]
  have hclog : Nat.clog 2 R₂ ≤ C + d * (ell + 1) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow
  have hlin : C + d * (ell + 1) + 1 ≤ (C + 2 * d + 3) * (ell + 1) := by
    have : (C + 2 * d + 3) * (ell + 1) =
        C * ell + C + 2 * d * (ell + 1) + 3 * ell + 3 := by ring
    nlinarith
  omega

theorem pow_le_two_pow_logScale {R : ℕ} (hR : 2 ≤ R) (C d : ℕ) :
    C * (R + 2) ^ d ≤ 2 ^ ((C + 2 * d + 2) * (Nat.clog 2 R + 1)) := by
  set ell := Nat.clog 2 R
  have hell : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hR_le : R ≤ 2 ^ ell := Nat.le_pow_clog (by decide) R
  have h2_le : 2 ≤ 2 ^ ell := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hell
  have hR2 : R + 2 ≤ 2 ^ (ell + 1) := by rw [pow_succ]; omega
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  calc C * (R + 2) ^ d
      ≤ 2 ^ C * (2 ^ (ell + 1)) ^ d := Nat.mul_le_mul hC (Nat.pow_le_pow_left hR2 d)
    _ = 2 ^ (C + d * (ell + 1)) := by rw [← pow_mul, Nat.mul_comm (ell + 1) d, ← pow_add]
    _ ≤ 2 ^ ((C + 2 * d + 2) * (ell + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      have : (C + 2 * d + 2) * (ell + 1) = C * ell + C + 2 * d * (ell + 1) + 2 * ell + 2 := by
        ring
      nlinarith

/-! ## 2. Generic `VerifiedRegion → SolvesNearLinear` driver -/

private theorem fin2_bool_roundtrip (b : Bool) :
    decide ((if b then (1 : Fin 2) else 0).val = 1) = b := by
  cases b <;> decide

private theorem fin2_val_roundtrip (c : Fin 2) :
    (if decide (c.val = 1) then (1 : ℕ) else 0) = c.val := by
  fin_cases c <;> decide

/-- Lift any compiled `VerifiedRegion (List ℕ × List ℕ → Output)` with unconditional soundness,
binary flag, near-linear cost, and `tapeFraction ≤ 1 / R^a` to `SolvesNearLinear α accepts a`. -/
theorem solvesNearLinear_of_region {α : Type} [PublicInput α]
    {accepts : α → Output → Prop} {a : ℕ}
    {run : List ℕ × List ℕ → Output}
    (R_reg : VerifiedRegion run)
    (C_tape d_tape C_cost d_cost C_enc d_enc C_sz : ℕ)
    (hsize_pos : ∀ x : α, 1 ≤ PublicInput.size x)
    (hR_two : ∀ x : α, 2 ≤ PublicInput.R x)
    (hsize_le_R : ∀ x : α, PublicInput.size x ≤ (PublicInput.R x + 2) ^ C_sz)
    (henc_len : ∀ x : α,
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
        C_enc * (PublicInput.size x + 1) * (logScale x) ^ d_enc)
    (henc_met : ∀ x : α,
      inputMetric (PublicInput.encode x) ≤
        C_enc * (PublicInput.R x + PublicInput.size x + 2) ^ d_enc)
    (hsound : ∀ (x : α) (xs : List ℕ),
      (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)).1 = 1 →
        accepts x (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)))
    (hflag : ∀ (x : α) (xs : List ℕ),
      (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)).1 = 0 ∨
      (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)).1 = 1)
    (hcost : ∀ (x : α) (xs : List ℕ),
      R_reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost)
    (hrisk : ∀ (x : α) (N : ℕ),
      C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)).1 = 1) :
    SolvesNearLinear α accepts a := by
  classical
  let C_b : ℕ := max 1 C_tape
  let bits : Budget := ⟨C_b, d_tape⟩
  have hbits_ge : ∀ x : α, C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ bits.eval x :=
    fun x => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_tape))
  let C_ld : ℕ := 3
  let badBool (x : α) : List Bool → Prop :=
    Classical.choose (hrisk x (bits.eval x) (hbits_ge x))
  let goodTape (x : α) (fs : List (Fin 2)) : Prop :=
    ¬ badBool x (fs.map fun c => decide (c.val = 1))
  let bad : Trial α bits.eval → Prop := fun t => ¬ goodTape t.input (List.ofFn t.bits)
  -- Time budget
  let d_time : ℕ := max d_enc (d_cost + d_tape)
  let C_time : ℕ := C_b + C_ld * (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) + 2
  let time : Budget := ⟨C_time, d_time⟩
  have hcert : MachineKit.Portable.Certificate R_reg.code.program ⟨fun z y => y = run z⟩
      (MachineKit.Control.total R_reg.plan.cost) := by
    letI := R_reg.growth
    exact R_reg.code.certificate R_reg.plan.correct
  have hw : Witness α accepts a :=
    { time := time
      bits := bits
      bad := bad
      run := run
      pSol := R_reg.code.program
      solBudget := MachineKit.Control.total R_reg.plan.cost
      cert := hcert
      halts := fun t => by
        set x := t.input
        set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        set xs := (List.ofFn t.bits).map Fin.val
        have htot : MachineKit.Control.total R_reg.plan.cost (raw, xs) ≤
            C_ld * (raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1) := by
          unfold MachineKit.Control.total MachineKit.Control.words
          have hlen : (Formalgo.Code.encode (Value := ℕ) (raw, xs)).length =
              raw.length + xs.length + 2 := by
            change (Formalgo.Code.encode (Value := ℕ) raw ++
              Formalgo.Code.encode (Value := ℕ) xs).length = _
            rw [CoreRawLoader.code_list_nat, CoreRawLoader.code_list_nat]
            simp; omega
          rw [hlen]; dsimp only [C_ld]; omega
        refine htot.trans ?_
        have hxs : xs.length = bits.eval x := by simp [xs, x]
        have hS1 : 1 ≤ PublicInput.size x := hsize_pos x
        have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
        have hraw : raw.length ≤ 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time := by
          refine (henc_len x).trans ?_
          have h1 : PublicInput.size x + 1 ≤ 2 * PublicInput.size x := by omega
          have h2 : (logScale x) ^ d_enc ≤ (logScale x) ^ d_time :=
            Nat.pow_le_pow_right hlog1 (le_max_left _ _)
          calc C_enc * (PublicInput.size x + 1) * (logScale x) ^ d_enc
              ≤ C_enc * (2 * PublicInput.size x) * (logScale x) ^ d_time :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
            _ = 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time := by ring
        have hxs_le : xs.length ≤ C_b * PublicInput.size x * (logScale x) ^ d_time := by
          rw [hxs]
          unfold Budget.eval
          have h2 : (logScale x) ^ d_tape ≤ (logScale x) ^ d_time :=
            Nat.pow_le_pow_right hlog1 (le_trans (Nat.le_add_left _ _) (le_max_right _ _))
          exact Nat.mul_le_mul_left _ h2
        have hcost_le : R_reg.plan.cost (raw, xs) ≤
            C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time := by
          refine (hcost x xs).trans ?_
          rw [hxs]
          have hlogt : 1 ≤ (logScale x) ^ d_tape := Nat.one_le_pow _ _ hlog1
          have hsum : PublicInput.size x + bits.eval x + 1 ≤
              (C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape := by
            unfold Budget.eval
            dsimp only [bits]
            have hS : PublicInput.size x ≤ PublicInput.size x * (logScale x) ^ d_tape :=
              Nat.le_mul_of_pos_right _ hlogt
            have h1 : 1 ≤ PublicInput.size x * (logScale x) ^ d_tape :=
              Nat.mul_pos hS1 hlogt
            have hdist : (C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape =
                C_b * PublicInput.size x * (logScale x) ^ d_tape +
                PublicInput.size x * (logScale x) ^ d_tape +
                PublicInput.size x * (logScale x) ^ d_tape := by ring
            omega
          have hd : (logScale x) ^ (d_tape + d_cost) ≤ (logScale x) ^ d_time := by
            refine Nat.pow_le_pow_right hlog1 ?_
            have : d_tape + d_cost = d_cost + d_tape := by omega
            rw [this]; exact le_max_right _ _
          calc C_cost * (PublicInput.size x + bits.eval x + 1) * (logScale x) ^ d_cost
              ≤ C_cost * ((C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape) *
                  (logScale x) ^ d_cost :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)
            _ = C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ (d_tape + d_cost) := by
                rw [pow_add]; ring
            _ ≤ C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time :=
                Nat.mul_le_mul_left _ hd
        have h1_le : 1 ≤ PublicInput.size x * (logScale x) ^ d_time :=
          Nat.mul_pos hS1 (Nat.one_le_pow _ _ hlog1)
        have hsum_all :
            raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1 ≤
              (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) * PublicInput.size x *
                (logScale x) ^ d_time := by
          have hdist : (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) * PublicInput.size x *
              (logScale x) ^ d_time =
              2 * C_enc * PublicInput.size x * (logScale x) ^ d_time +
              C_b * PublicInput.size x * (logScale x) ^ d_time +
              C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time +
              2 * (PublicInput.size x * (logScale x) ^ d_time) := by ring
          omega
        unfold Budget.eval
        calc C_ld * (raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1)
            ≤ C_ld * ((2 * C_enc + C_b + C_cost * (C_b + 2) + 2) * PublicInput.size x *
                (logScale x) ^ d_time) := Nat.mul_le_mul_left _ hsum_all
          _ = (C_ld * (2 * C_enc + C_b + C_cost * (C_b + 2) + 2)) * PublicInput.size x *
                (logScale x) ^ d_time := by ring
          _ ≤ C_time * PublicInput.size x * (logScale x) ^ d_time :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_time]; omega))
      accepted := fun t h1 => hsound t.input _ h1
      coverage := fun t hne => by
        have h01 := hflag t.input ((List.ofFn t.bits).map Fin.val)
        have h0 : (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
            (List.ofFn t.bits).map Fin.val)).1 = 0 := by
          rcases h01 with h0 | h1
          · exact h0
          · exact absurd h1 hne
        refine ⟨h0, ?_⟩
        intro hgood
        have hspec := Classical.choose_spec (hrisk t.input (bits.eval t.input) (hbits_ge t.input))
        let bs : List Bool := (List.ofFn t.bits).map (fun c => decide (c.val = 1))
        have hbs_len : bs.length = bits.eval t.input := by simp [bs]
        have hmap : bs.map (fun b => if b then (1 : ℕ) else 0) = (List.ofFn t.bits).map Fin.val := by
          dsimp only [bs]
          rw [List.map_map]
          congr 1; funext c
          exact fin2_val_roundtrip c
        have h1 := hspec.2 bs hbs_len hgood
        rw [hmap] at h1
        exact hne h1
      rare := fun x => by
        have hspec := Classical.choose_spec (hrisk x (bits.eval x) (hbits_ge x))
        have heq_pred :
            (fun bs : List Bool => ¬ goodTape x (bs.map fun b => if b then (1 : Fin 2) else 0)) =
              badBool x := by
          funext bs
          dsimp only [goodTape]
          rw [List.map_map]
          have hrt : (List.map ((fun c : Fin 2 => decide (c.val = 1)) ∘
              fun b : Bool => if b then (1 : Fin 2) else 0) bs) = bs := by
            induction bs with
            | nil => rfl
            | cons b t ih =>
              simp only [List.map_cons, Function.comp, fin2_bool_roundtrip, ih]
          rw [hrt, not_not]
        refine CoreExitMag.failureProbability_le_of_tapeFraction (goodTape x) x a ?_
        rw [heq_pred]
        exact ENNReal.ofReal_le_ofReal hspec.1
      bits_le := fun x => by
        unfold Budget.eval
        have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
        have hC : C_b ≤ C_time := by dsimp only [C_time]; omega
        have hd : d_tape ≤ d_time := le_trans (Nat.le_add_left _ _) (le_max_right _ _)
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hlog1 hd) }
  exact hw.solves

/-! ## 3. Shared 3-gate division block circuit & 1-gate zero block circuit -/

/-- 3-gate linear division circuit `z ↦ z j / a` with constant `a > 0`. -/
noncomputable def divCircuit (J : ℕ) (j : Fin J) (a : ℝ) (ha : 0 ≤ a) : Circuit J where
  size := 3
  dag :=
    Circuit.DAG.snoc
      (Circuit.DAG.snoc
        (Circuit.DAG.snoc Circuit.DAG.empty (.input j))
        (.constant a ha))
      (.div ⟨0, by decide⟩ ⟨1, by decide⟩)
  out := ⟨2, by decide⟩

theorem divCircuit_cost (J : ℕ) (j : Fin J) (a : ℝ) (ha : 0 ≤ a) (x : Fin J → ℝ) :
    (divCircuit J j a ha).cost x = x j / a := by
  simp [divCircuit, Circuit.cost, Circuit.DAG.values, Circuit.Gate.eval]

theorem divCircuit_safe (J : ℕ) (j : Fin J) (a : ℝ) (ha : 0 < a) :
    (divCircuit J j a ha.le).SafeAtZero := by
  simp [divCircuit, Circuit.SafeAtZero, Circuit.DAG.Defined, Circuit.Gate.Defined,
    Circuit.DAG.values, Circuit.Gate.eval, ha.ne']

theorem divCircuit_supported {J K : ℕ} (block : Fin J → Fin K) (B : Fin K)
    (j : Fin J) (hj : block j = B) (a : ℝ) (ha : 0 ≤ a) :
    (divCircuit J j a ha).Supported {j' | block j' = B} := by
  refine ⟨⟨⟨trivial, hj⟩, trivial⟩, trivial⟩

theorem divCircuit_convex (J : ℕ) (j : Fin J) (a : ℝ) (ha : 0 ≤ a) :
    ConvexOn ℝ (BlockFlow.Nonneg J) (divCircuit J j a ha).cost := by
  refine ⟨BlockFlow.Ipm.Center.convex_nonneg J, ?_⟩
  intro x _ y _ c d _ _ _
  simp only [divCircuit_cost, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
  exact le_rfl

/-- `BlockCost` for `z ↦ z j / a` (`a > 0`) on block `B` containing `j`. -/
noncomputable def divBlockCost {J K : ℕ} (block : Fin J → Fin K) (B : Fin K)
    (j : Fin J) (hj : block j = B) (a : ℝ) (ha : 0 < a) :
    Circuit.BlockCost block B where
  circuit := divCircuit J j a ha.le
  safe := divCircuit_safe J j a ha
  support := divCircuit_supported block B j hj a ha.le
  convex := divCircuit_convex J j a ha.le

theorem divCircuit_formalDegree (J : ℕ) (j : Fin J) (a : ℝ) (ha : 0 ≤ a) :
    (divCircuit J j a ha).formalDegree = 2 := by
  simp [divCircuit, Circuit.formalDegree, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem divCircuit_degrees_le (J : ℕ) (j : Fin J) (a : ℝ) (ha : 0 ≤ a)
    (i : Fin (divCircuit J j a ha).size) :
    (divCircuit J j a ha).dag.degrees[i.val] ≤ 2 := by
  fin_cases i <;> simp [divCircuit, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem divCircuit_gridConstants (U_h : ℕ) (J : ℕ) (j : Fin J) (num : ℕ)
    (hnum : num ≤ U_h ^ 2) :
    GridConstants U_h (divCircuit J j ((num : ℝ) / U_h) (by positivity)).dag :=
  ⟨⟨⟨trivial, trivial⟩, ⟨num, hnum, rfl⟩⟩, trivial⟩

theorem divCircuit_rows (U_h : ℕ) (hU : 0 < U_h) (J : ℕ) (j : Fin J) (num : ℕ) :
    circuitRows U_h (divCircuit J j ((num : ℝ) / U_h) (by positivity)) =
      [[2], [0, j.val, 0], [1, num, 0], [4, 0, 1]] := by
  have hU' : (U_h : ℝ) ≠ 0 := by positivity
  simp only [circuitRows, divCircuit, gateRows, gateRow, List.nil_append, List.cons_append]
  rw [div_mul_cancel₀ _ hU', Nat.floor_natCast]

/-- 1-gate constant-zero circuit. -/
noncomputable def zeroCircuit (J : ℕ) : Circuit J where
  size := 1
  dag := Circuit.DAG.snoc Circuit.DAG.empty (.constant 0 le_rfl)
  out := ⟨0, by decide⟩

theorem zeroCircuit_cost (J : ℕ) (x : Fin J → ℝ) :
    (zeroCircuit J).cost x = 0 := by
  simp [zeroCircuit, Circuit.cost, Circuit.DAG.values, Circuit.Gate.eval]

/-- `BlockCost` for the constant-zero circuit on any block `B`. -/
noncomputable def zeroBlockCost {J K : ℕ} (block : Fin J → Fin K) (B : Fin K) :
    Circuit.BlockCost block B where
  circuit := zeroCircuit J
  safe := by simp [zeroCircuit, Circuit.SafeAtZero, Circuit.DAG.Defined, Circuit.Gate.Defined]
  support := ⟨trivial, trivial⟩
  convex := by
    have h : (zeroCircuit J).cost = fun _ => 0 := funext (zeroCircuit_cost J)
    rw [h]
    exact convexOn_const 0 (Ipm.Center.convex_nonneg J)

theorem zeroCircuit_formalDegree (J : ℕ) : (zeroCircuit J).formalDegree = 1 := by
  simp [zeroCircuit, Circuit.formalDegree, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem zeroCircuit_degrees_le (J : ℕ) (i : Fin (zeroCircuit J).size) :
    (zeroCircuit J).dag.degrees[i.val] ≤ 2 := by
  fin_cases i
  simp [zeroCircuit, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem zeroCircuit_gridConstants (U_h : ℕ) (J : ℕ) :
    GridConstants U_h (zeroCircuit J).dag :=
  ⟨trivial, ⟨0, Nat.zero_le _, by simp⟩⟩

theorem zeroCircuit_rows (U_h : ℕ) (J : ℕ) :
    circuitRows U_h (zeroCircuit J) = [[0], [1, 0, 0]] := by
  simp [circuitRows, zeroCircuit, gateRows, gateRow]

/-! ## 4. Analytic Bernoulli bounds for `ℓ_p` congestion smoothing -/

/-- `(m : ℝ) ≤ (2 : ℝ) ^ p` whenever `Nat.clog 2 (m + 2) ≤ p`. -/
theorem nat_le_two_pow_of_clog {m p : ℕ} (hp : Nat.clog 2 (m + 2) ≤ p) :
    (m : ℝ) ≤ (2 : ℝ) ^ p := by
  have h1 : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by decide) (m + 2)
  have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  exact_mod_cast (show m ≤ 2 ^ p by omega)

/-- `(m : ℝ) ^ (1 / (p : ℝ)) ≤ 2` whenever `1 ≤ p` and `Nat.clog 2 (m + 2) ≤ p`. -/
theorem rpow_inv_le_two {m p : ℕ} (hp1 : 1 ≤ p) (hp : Nat.clog 2 (m + 2) ≤ p) :
    (m : ℝ) ^ (1 / (p : ℝ)) ≤ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ p := nat_le_two_pow_of_clog hp
  calc (m : ℝ) ^ (1 / (p : ℝ))
      ≤ ((2 : ℝ) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hm_le (by positivity)
    _ = ((2 : ℝ) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((p : ℝ) * (1 / (p : ℝ))) := by rw [← Real.rpow_mul (by positivity)]
    _ = 2 := by rw [mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Purely algebraic `ℓ_p`-smoothing approximation factor bound via Bernoulli's inequality:
for `1 ≤ eps ≤ U`, `c ≥ 4`, and `p = c * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)`,
`((1 + (eps/U)/8) * m) ^ (1 / p) ≤ 1 + eps / U`. -/
theorem lp_approx_factor_le {m U eps c : ℕ} (heps : 1 ≤ eps) (hle : eps ≤ U) (hc : 4 ≤ c) :
    let p := c * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
    let ε : ℝ := (eps : ℝ) / U
    ((1 + ε / 8) * (m : ℝ)) ^ (1 / (p : ℝ)) ≤ 1 + ε := by
  intro p ε
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast le_trans heps hle
  have hε_pos : 0 < ε := div_pos (by exact_mod_cast heps) hU_pos
  have hε_le1 : ε ≤ 1 := (div_le_one hU_pos).mpr (by exact_mod_cast hle)
  let q := c * (U / eps + 1)
  let L := Nat.clog 2 (m + 2) + 1
  have hp_eq : p = q * L := rfl
  have hp1 : 1 ≤ p := by
    have hq1 : 1 ≤ q := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hL1 : 1 ≤ L := Nat.succ_pos _
    exact Nat.mul_pos hq1 hL1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  -- Step 1: `(1 + ε / 2) ^ q ≥ 2` by Bernoulli's inequality
  have hdiv_gt : (U : ℝ) < ((U / eps + 1 : ℕ) : ℝ) * (eps : ℝ) := by
    have hmod : U < (U / eps + 1) * eps := by
      have h1 := Nat.div_add_mod U eps
      have h2 : U % eps < eps := Nat.mod_lt U (by omega)
      have h3 : (U / eps + 1) * eps = eps * (U / eps) + eps := by ring
      omega
    exact_mod_cast hmod
  have hqε : (2 : ℝ) ≤ (q : ℝ) * (ε / 2) := by
    have h1 : (1 : ℝ) < ((U / eps + 1 : ℕ) : ℝ) * ε := by
      dsimp only [ε]
      rw [← mul_div_assoc, one_lt_div hU_pos]
      exact hdiv_gt
    have hc4 : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hq_cast : (q : ℝ) = (c : ℝ) * ((U / eps + 1 : ℕ) : ℝ) := by
      dsimp only [q]; push_cast; rfl
    rw [hq_cast]
    nlinarith
  have hbern : (2 : ℝ) ≤ (1 + ε / 2) ^ q := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε / 2) q
    linarith
  -- Step 2: `(m : ℝ) ≤ (1 + ε / 2) ^ p`
  have hm_le : (m : ℝ) ≤ (1 + ε / 2) ^ p := by
    have h1 : (m : ℝ) ≤ (2 : ℝ) ^ L := nat_le_two_pow_of_clog (Nat.le_succ _)
    have h2 : (2 : ℝ) ^ L ≤ ((1 + ε / 2) ^ q) ^ L := pow_le_pow_left₀ (by positivity) hbern L
    rw [← pow_mul] at h2
    exact h1.trans h2
  -- Step 3: `1 + ε / 8 ≤ (1 + ε / 8) ^ p`
  have h18_le : 1 + ε / 8 ≤ (1 + ε / 8) ^ p := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ε / 8) hp1
  -- Step 4: combine and take `p`-th root
  have hprod : (1 + ε / 8) * (m : ℝ) ≤ ((1 + ε / 8) * (1 + ε / 2)) ^ p := by
    rw [mul_pow]
    exact mul_le_mul h18_le hm_le (by positivity) (by positivity)
  have hfactor : (1 + ε / 8) * (1 + ε / 2) ≤ 1 + ε := by nlinarith
  calc ((1 + ε / 8) * (m : ℝ)) ^ (1 / (p : ℝ))
      ≤ (((1 + ε / 8) * (1 + ε / 2)) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hprod (by positivity)
    _ = (((1 + ε / 8) * (1 + ε / 2)) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by rw [Real.rpow_natCast]
    _ = ((1 + ε / 8) * (1 + ε / 2)) ^ ((p : ℝ) * (1 / (p : ℝ))) := by
        rw [← Real.rpow_mul (by positivity)]
    _ = (1 + ε / 8) * (1 + ε / 2) := by rw [mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ 1 + ε := hfactor

/-! ## 5. Shared compiled `O(k + 1)` region generating `List.replicate k (0, 0)` -/

private def zeroPairEntry (_ : ℕ) (_ : ℕ) : ℕ × ℕ := (0, 0)
private def zeroPairKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := (z, (0, 0))
private noncomputable def zeroPairKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroPairEntry z.1 z.2)) :=
  (verified_action(zeroPairKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroPairKeepTree :
    InvariantProgram zeroPairKeepRegion.plan.kernel := .infer _
private noncomputable def zeroPairKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroPairEntry z.1 z.2)) :=
  Classical.choice
    (zeroPairKeepRegion.code.outputBound (ht := zeroPairKeepRegion.growth)
      zeroPairKeepRegion.plan.correct)
private noncomputable def zeroPairsPlan :
    Algorithm (fun k : ℕ => (k, (List.range k).map (zeroPairEntry k))) :=
  OwnedTabulate.plan zeroPairEntry zeroPairKeepRegion.plan (fun k => k)
private instance : Growth zeroPairsPlan.cost := by
  letI := zeroPairKeepRegion.growth
  change Growth (fun k : ℕ =>
    k + 1 + OwnedTabulate.traverseWork zeroPairEntry zeroPairKeepRegion.plan (fun k => k) k)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zeroPairsTree : InvariantProgram zeroPairsPlan.kernel :=
  OwnedTabulate.tree zeroPairEntry zeroPairKeepRegion.plan (fun k => k)
    zeroPairKeepRegion.code zeroPairKeepTree zeroPairKeepBound
private noncomputable def zeroPairsTabRegion :
    VerifiedRegion (fun k : ℕ => (k, (List.range k).map (zeroPairEntry k))) :=
  VerifiedRegion.ofPlan zeroPairsPlan (compile_invariant_region(zeroPairsTree))

/-- Compiled `O(k + 1)` region returning `List.replicate k (0, 0)`. -/
noncomputable def zeroPairsRegion : VerifiedRegion (fun k : ℕ => List.replicate k (0, 0)) :=
  (zeroPairsTabRegion.thenDo (verified_action(fun z : ℕ × List (ℕ × ℕ) => z.2))).congr (fun k => by
    change (List.range k).map (fun _ => (0, 0)) = List.replicate k (0, 0)
    rw [List.map_const', List.length_range])

theorem zeroPairsRegion_cost (k : ℕ) :
    zeroPairsRegion.plan.cost k = 6 * k + 5 := by
  have hc : zeroPairsTabRegion.plan.cost k = 6 * k + 4 :=
    ownedTabulate_action_cost (fun k : ℕ => k) zeroPairEntry zeroPairKeepRegion.plan
      (fun _ => rfl) k
  change zeroPairsTabRegion.plan.cost k + 1 = 6 * k + 5
  omega

/-- Compiled `O(k + 1)` region returning `(1, 1, List.replicate k (0, 0), []) : Output`. -/
noncomputable def trivialZeroOutputRegion :
    VerifiedRegion (fun k : ℕ => ((1, 1, List.replicate k (0, 0), []) : Output)) :=
  (((zeroPairsRegion.thenDo (verified_action(fun fl : List (ℕ × ℕ) => (0, fl)))).thenDo
    (zeroPairsRegion.first (List (ℕ × ℕ)))).thenDo
    (verified_action(fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => ((1, 1, p.2, p.1) : Output)))).congr
    (fun _ => rfl)

theorem trivialZeroOutputRegion_cost (k : ℕ) :
    trivialZeroOutputRegion.plan.cost k = 6 * k + 12 := by
  change ((zeroPairsRegion.plan.cost k + 1) + zeroPairsRegion.plan.cost 0) + 1 = 6 * k + 12
  rw [zeroPairsRegion_cost, zeroPairsRegion_cost]

end BlockFlow.Word.Applications.Multi
