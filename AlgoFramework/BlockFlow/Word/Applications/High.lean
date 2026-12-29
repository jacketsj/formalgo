import BlockFlow.Word.Program.Core
import BlockFlow.Word.Applications.Transport
import BlockFlow.Word.Applications.High.Pipeline
import BlockFlow.Word.Applications.High.RawLoader

/-!
# WP7b: High-power scaling application (`THigh`, Lemma 7.1)

Exports:
1. `highSolverRegion (a : ℕ)`: the compiled small-word `VerifiedRegion` solving any
   valid `HighInput` from its flat encoded stream `Code.encode (PublicInput.encode x)`
   and binary tape `xs`, with unconditional soundness, `O((size x + xs.length + 1) * polylog R)`
   cost, polynomial output metric, and rejection probability `≤ 1 / R ^ a`.
2. `tHigh (a : ℕ) : THigh a`: purely relative `(1 + ε)OPT` high-power word-RAM theorem.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications

open Engine MachineKit.Control MachineKit.Portable Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word

private lemma highInput_raw_getD_four (x : HighInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD 4 0 = x.1.m := by
  change (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0 = x.1.m
  simp only [HighData.sections, CircData.sections, NetData.sections, List.cons_append,
    Code.encode, List.flatMap_cons, List.length_cons, List.length_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]

private lemma emptyOut_inputMetric_le (flag : ℕ) (hf : flag ≤ 1) :
    inputMetric ((flag, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output) ≤ 20 := by
  have h01 : flag = 0 ∨ flag = 1 := by omega
  rcases h01 with rfl | rfl
  · have hcode : Formalgo.Code.encode (Value := ℕ)
        ((0, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output) = [0, 1, 0, 0] := by
      simp [Code.encode]
    unfold inputMetric; rw [hcode]; decide
  · have hcode : Formalgo.Code.encode (Value := ℕ)
        ((1, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output) = [1, 1, 0, 0] := by
      simp [Code.encode]
    unfold inputMetric; rw [hcode]; decide

private noncomputable def constRejectCoreRegion :
    VerifiedRegion (fun _ : ℕ × ℕ × (High.BasePair × List ℕ) =>
      ((0, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)) :=
  (((verified_moving_action(fun _ : ℕ × ℕ × (High.BasePair × List ℕ) => (0 : ℕ))).thenDo
    BlockFlow.Word.Program.StartupImpl.EmptyEdge.region).thenDo
    (verified_moving_action(fun y : Formalgo.Algorithms.BlockConvexFlow.Word.Output =>
      ((0, y.2.1, y.2.2.1, y.2.2.2) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)))).congr
    (fun _ => rfl)

private theorem constRejectCoreRegion_cost_le (z : ℕ × ℕ × (High.BasePair × List ℕ)) :
    constRejectCoreRegion.plan.cost z ≤ 25 := by
  simp only [constRejectCoreRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  have h := BlockFlow.Word.Program.StartupImpl.EmptyEdge.region_cost 0
  omega

private noncomputable def constAcceptRawRegion :
    VerifiedRegion (fun _ : ℕ × (List ℕ × List ℕ) =>
      ((1, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)) :=
  ((verified_moving_action(fun _ : ℕ × (List ℕ × List ℕ) => (0 : ℕ))).thenDo
    BlockFlow.Word.Program.StartupImpl.EmptyEdge.region).congr (fun _ => rfl)

private theorem constAcceptRawRegion_cost_le (z : ℕ × (List ℕ × List ℕ)) :
    constAcceptRawRegion.plan.cost z ≤ 20 := by
  simp only [constAcceptRawRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  have h := BlockFlow.Word.Program.StartupImpl.EmptyEdge.region_cost 0
  omega

private noncomputable def highSolveCoreFn {a : ℕ} (B : High.HighBundle a)
    (q : High.BasePair × List ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  if q.1.1.deg < q.2.length + 2 then B.run q else (0, 1, [], [])

private noncomputable def highSolveCoreRegion {a : ℕ} (B : High.HighBundle a) :
    VerifiedRegion (highSolveCoreFn B) :=
  let s0 := verified_action(fun q : High.BasePair × List ℕ =>
    (q.1.1.2.2.1.2.1, q.2.length + 2, q))
  let s1 := VerifiedRegion.branch
    (fun z : ℕ × ℕ × (High.BasePair × List ℕ) => z.1 < z.2.1)
    (compile_checked_probe(fun z : ℕ × ℕ × (High.BasePair × List ℕ) => z.1 < z.2.1))
    ((verified_moving_action(fun z : ℕ × ℕ × (High.BasePair × List ℕ) => z.2.2)).thenDo B.region)
    constRejectCoreRegion
  (s0.thenDo s1).congr (fun q => by
    change (if q.1.1.deg < q.2.length + 2 then B.run q else (0, 1, [], [])) = highSolveCoreFn B q
    rfl)

private noncomputable def highSolveNonEmptyFn {a : ℕ} (B : High.HighBundle a)
    (p : List ℕ × List ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  highSolveCoreFn B (High.parseHigh (p.1, p.2.length + 2), p.2)

private noncomputable def highSolveNonEmptyRegion {a : ℕ} (B : High.HighBundle a) :
    VerifiedRegion (highSolveNonEmptyFn B) :=
  let s0 := verified_action(fun p : List ℕ × List ℕ => ((p.1, p.2.length + 2), p.2))
  let s1 := s0.thenDo (High.parseHighRegion.first (List ℕ))
  (s1.thenDo (highSolveCoreRegion B)).congr (fun _ => rfl)

private noncomputable def highSolveRunFn {a : ℕ} (B : High.HighBundle a)
    (p : List ℕ × List ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  if p.1.getD 4 0 = 0 then (1, 1, [], []) else highSolveNonEmptyFn B p

private noncomputable def highSolveRunRegion {a : ℕ} (B : High.HighBundle a) :
    VerifiedRegion (highSolveRunFn B) :=
  let s0 := verified_action(fun p : List ℕ × List ℕ => (p.1.getD 4 0, p))
  let s1 := VerifiedRegion.branch
    (fun z : ℕ × (List ℕ × List ℕ) => z.1 = 0)
    (compile_checked_probe(fun z : ℕ × (List ℕ × List ℕ) => z.1 = 0))
    constAcceptRawRegion
    ((verified_moving_action(fun z : ℕ × (List ℕ × List ℕ) => z.2)).thenDo (highSolveNonEmptyRegion B))
  (s0.thenDo s1).congr (fun p => by
    change (if p.1.getD 4 0 = 0 then (1, 1, [], []) else highSolveNonEmptyFn B p) = highSolveRunFn B p
    rfl)

private lemma highSolveCoreRegion_cost {a : ℕ} (B : High.HighBundle a)
    (q : High.BasePair × List ℕ) :
    (highSolveCoreRegion B).plan.cost q =
      1 + (1 + if q.1.1.deg < q.2.length + 2 then 1 + B.region.plan.cost q
        else constRejectCoreRegion.plan.cost (q.1.1.2.2.1.2.1, q.2.length + 2, q)) := by
  unfold highSolveCoreRegion
  dsimp only
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.branch_cost]
  by_cases h : q.1.1.deg < q.2.length + 2
  · have h' : q.1.1.2.2.1.2.1 < q.2.length + 2 := h
    rw [if_pos h', if_pos h, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  · have h' : ¬ (q.1.1.2.2.1.2.1 < q.2.length + 2) := h
    rw [if_neg h', if_neg h]

private lemma highSolveNonEmptyRegion_cost {a : ℕ} (B : High.HighBundle a)
    (p : List ℕ × List ℕ) :
    (highSolveNonEmptyRegion B).plan.cost p =
      1 + High.parseHighRegion.plan.cost (p.1, p.2.length + 2) +
        (highSolveCoreRegion B).plan.cost (High.parseHigh (p.1, p.2.length + 2), p.2) := by
  unfold highSolveNonEmptyRegion
  dsimp only
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.first_cost]

private lemma highSolveRunRegion_cost {a : ℕ} (B : High.HighBundle a) (p : List ℕ × List ℕ) :
    (highSolveRunRegion B).plan.cost p =
      1 + (1 + if p.1.getD 4 0 = 0 then constAcceptRawRegion.plan.cost (p.1.getD 4 0, p)
        else 1 + (highSolveNonEmptyRegion B).plan.cost p) := by
  unfold highSolveRunRegion
  dsimp only
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.branch_cost]
  by_cases h : p.1.getD 4 0 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]

/-- Compiled small-word `VerifiedRegion` solving any valid `HighInput` from its flat
encoded stream `Code.encode (PublicInput.encode x)` and binary tape `xs` (D83). -/
theorem highSolverRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Formalgo.Algorithms.BlockConvexFlow.Word.Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : HighInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ,
          (run (raw, xs)).1 = 1 → HighInput.accepts x (run (raw, xs))) ∧
        (∀ xs : List ℕ,
          (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
              1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  obtain ⟨B⟩ := High.mkHighBundle a
  obtain ⟨C_tape0, d_tape, _, hcompl⟩ := High.highCore_complete_and_rare B
  obtain ⟨C_cost0, d_cost, hcost⟩ := High.highCore_cost_le B
  refine ⟨highSolveRunFn B, highSolveRunRegion B,
    max 1 C_tape0, d_tape, C_cost0 + 700, d_cost, 32, 3200, fun x => ?_⟩
  intro raw tapeNeed
  have hm_raw : raw.getD 4 0 = x.1.m := highInput_raw_getD_four x
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hlog_pow : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
  have hsz1 : 1 ≤ PublicInput.size x := High.highInput_size_pos x
  have hm0_run : x.1.m = 0 → ∀ xs : List ℕ,
      B.run ((High.ParsedHigh.ofHighData x.1, High.highCircuitStore x.1.toCircData), xs) =
        (1, 1, [], []) := by
    intro hm0 xs
    change (if x.1.m = 0 then (1, 1, [], []) else _) = (1, 1, [], [])
    rw [if_pos hm0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Unconditional soundness
    intro xs h1
    unfold highSolveRunFn at h1 ⊢
    rw [hm_raw] at h1 ⊢
    by_cases hm0 : x.1.m = 0
    · rw [if_pos hm0] at h1 ⊢
      have hs := (High.highCore_sound B x []).1
      rw [hm0_run hm0 []] at hs
      exact hs rfl
    · rw [if_neg hm0] at h1 ⊢
      unfold highSolveNonEmptyFn highSolveCoreFn at h1 ⊢
      by_cases hlt : (High.parseHigh (raw, xs.length + 2)).1.deg < xs.length + 2
      · rw [if_pos hlt] at h1 ⊢
        have hpeq := High.parseHigh_eq_of_deg_lt x (xs.length + 2) (by omega) hlt
        rw [hpeq] at h1 ⊢
        exact (High.highCore_sound B x xs).1 h1
      · rw [if_neg hlt] at h1
        exact absurd h1 (by decide)
  · -- 2. Flag in `{0, 1}`
    intro xs
    unfold highSolveRunFn
    rw [hm_raw]
    by_cases hm0 : x.1.m = 0
    · rw [if_pos hm0]; exact Or.inr rfl
    · rw [if_neg hm0]
      unfold highSolveNonEmptyFn highSolveCoreFn
      by_cases hlt : (High.parseHigh (raw, xs.length + 2)).1.deg < xs.length + 2
      · rw [if_pos hlt]
        have hpeq := High.parseHigh_eq_of_deg_lt x (xs.length + 2) (by omega) hlt
        rw [hpeq]
        exact (High.highCore_sound B x xs).2.1
      · rw [if_neg hlt]; exact Or.inl rfl
  · -- 3. Unconditional near-linear cost
    intro xs
    rw [highSolveRunRegion_cost, hm_raw]
    split_ifs with hm0
    · have hc := constAcceptRawRegion_cost_le (x.1.m, (raw, xs))
      have h1 : 1 ≤ (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
        Nat.mul_pos (by omega) hlog_pow
      have h2 : 700 ≤ (C_cost0 + 700) * ((PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) :=
        (by omega : 700 ≤ C_cost0 + 700).trans (Nat.le_mul_of_pos_right _ h1)
      rw [Nat.mul_assoc]; omega
    · rw [highSolveNonEmptyRegion_cost, highSolveCoreRegion_cost]
      dsimp only
      have hparse : High.parseHighRegion.plan.cost (raw, xs.length + 2) ≤
          600 * PublicInput.size x :=
        High.parseHighRegion_cost_le x (xs.length + 2)
      by_cases hlt : (High.parseHigh (raw, xs.length + 2)).1.deg < xs.length + 2
      · rw [if_pos hlt]
        have hpeq := High.parseHigh_eq_of_deg_lt x (xs.length + 2) (by omega) hlt
        rw [hpeq]
        have hcore := hcost x xs
        have hcore' : B.region.plan.cost ((High.ParsedHigh.ofHighData x.1,
            High.highCircuitStore x.1.toCircData), xs) ≤
            C_cost0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
          hcore.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        have h600 : 600 * PublicInput.size x + 100 ≤
            700 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
          have : 600 * PublicInput.size x + 100 ≤ 700 * (PublicInput.size x + xs.length + 1) := by omega
          exact this.trans (Nat.le_mul_of_pos_right _ hlog_pow)
        rw [Nat.add_mul, Nat.add_mul]
        omega
      · rw [if_neg hlt]
        have hrej := constRejectCoreRegion_cost_le
          ((High.parseHigh (raw, xs.length + 2)).1.2.2.1.2.1, xs.length + 2,
            (High.parseHigh (raw, xs.length + 2), xs))
        have h600 : 600 * PublicInput.size x + 100 ≤
            700 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
          have : 600 * PublicInput.size x + 100 ≤ 700 * (PublicInput.size x + xs.length + 1) := by omega
          exact this.trans (Nat.le_mul_of_pos_right _ hlog_pow)
        rw [Nat.add_mul, Nat.add_mul]
        omega
  · -- 4. Polynomial output `inputMetric`
    intro xs
    have hpow_mono : (PublicInput.R x + 2) ^ 3200 ≤
        (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ 3200 :=
      Nat.pow_le_pow_left (by omega) 3200
    have hpos_pow : 1 ≤ (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ 3200 :=
      Nat.one_le_pow _ _ (by omega)
    unfold highSolveRunFn
    rw [hm_raw]
    by_cases hm0 : x.1.m = 0
    · rw [if_pos hm0]
      exact (emptyOut_inputMetric_le 1 le_rfl).trans
        ((by decide : 20 ≤ 32).trans (Nat.le_mul_of_pos_right _ hpos_pow))
    · rw [if_neg hm0]
      unfold highSolveNonEmptyFn highSolveCoreFn
      by_cases hlt : (High.parseHigh (raw, xs.length + 2)).1.deg < xs.length + 2
      · rw [if_pos hlt]
        have hpeq := High.parseHigh_eq_of_deg_lt x (xs.length + 2) (by omega) hlt
        rw [hpeq]
        exact (High.highCore_output_metric B x xs).trans (Nat.mul_le_mul_left 32 hpow_mono)
      · rw [if_neg hlt]
        exact (emptyOut_inputMetric_le 0 (by decide)).trans
          ((by decide : 20 ≤ 32).trans (Nat.le_mul_of_pos_right _ hpos_pow))
  · -- 5. Completeness and rarity for every `N ≥ tapeNeed`
    intro N hN
    have htape0 : C_tape0 * PublicInput.size x * (logScale x) ^ d_tape ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_tape0))).trans hN
    have hdeg_le_N : x.1.degree ≤ N := by
      have h1 : x.1.degree ≤ x.1.powerDegree := by
        unfold HighData.powerDegree
        exact Nat.le_mul_of_pos_left _ x.2.exponent
      have h2 : x.1.powerDegree ≤ PublicInput.size x := by
        change x.1.powerDegree ≤
          (x.1.n + x.1.m * blockArity x.1.block ^ 2 *
            (blockArity x.1.block ^ 2 +
              (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) +
            x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) + 1) *
          x.1.powerDegree * (Nat.sqrt (x.1.U / x.1.eps) + 1)
        have ha : 1 ≤ x.1.n + x.1.m * blockArity x.1.block ^ 2 *
            (blockArity x.1.block ^ 2 +
              (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) +
            x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) + 1 := by
          omega
        exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have h3 : PublicInput.size x ≤ tapeNeed := by
        dsimp only [tapeNeed]
        have hlt1 : 1 ≤ (logScale x) ^ d_tape := Nat.one_le_pow _ _ hlog1
        exact (Nat.le_mul_of_pos_left _ (le_max_left 1 C_tape0)).trans (Nat.le_mul_of_pos_right _ hlt1)
      exact (h1.trans h2).trans (h3.trans hN)
    obtain ⟨bad, hbad_frac, hbad_acc⟩ := hcompl x N htape0
    refine ⟨bad, hbad_frac, fun bs hbs hnb => ?_⟩
    unfold highSolveRunFn
    rw [hm_raw]
    by_cases hm0 : x.1.m = 0
    · rw [if_pos hm0]
    · rw [if_neg hm0]
      unfold highSolveNonEmptyFn highSolveCoreFn
      have hlen : (bs.map fun b => if b then 1 else 0).length = N := by simp [hbs]
      rw [hlen]
      have hpeq := High.parseHigh_eq x (N + 2) (by omega)
      rw [hpeq]
      have hdeg_lt : (High.ParsedHigh.ofHighData x.1).deg < N + 2 := by
        change x.1.degree < N + 2; omega
      rw [if_pos hdeg_lt]
      exact hbad_acc bs hbs hnb

/-- **T-high (Lemma 7.1 on the word RAM):** purely relative `(1 + ε)OPT` high-power
block-convex flow in near-linear word-RAM time with logarithmic words. -/
theorem tHigh (a : ℕ) : THigh a := by
  classical
  obtain ⟨run, R_reg, C_tape, d_tape, C_cost, d_cost, C_met, d_met, hspec⟩ := highSolverRegion a
  let bits : Budget := ⟨max 1 C_tape, d_tape⟩
  have hbits_ge : ∀ x : HighInput,
      C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ bits.eval x := fun x => by
    unfold Budget.eval bits
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_tape))
  let badMap : ∀ x : HighInput, List Bool → Prop := fun x =>
    Classical.choose ((hspec x).2.2.2.2 (bits.eval x) (hbits_ge x))
  have hbad_spec : ∀ x : HighInput,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction (bits.eval x) (badMap x) : ℝ) ≤
        1 / (PublicInput.R x : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = bits.eval x → ¬ badMap x bs →
        (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
          bs.map fun b => if b then 1 else 0)).1 = 1 := fun x =>
    Classical.choose_spec ((hspec x).2.2.2.2 (bits.eval x) (hbits_ge x))
  let badTrial : Trial HighInput bits.eval → Prop := fun t =>
    badMap t.input ((List.ofFn t.bits).map _root_.finTwoEquiv)
  have hmap_bits : ∀ t : Trial HighInput bits.eval,
      ((List.ofFn t.bits).map _root_.finTwoEquiv).map (fun b => if b then 1 else 0) =
        (List.ofFn t.bits).map Fin.val := fun t => by
    rw [List.map_map]
    congr 1
    funext v
    fin_cases v <;> decide
  obtain ⟨C_tr, htr⟩ := High.highInput_trial_metric_le bits
  have hlog1 : ∀ x : HighInput, 1 ≤ logScale x := fun x => by unfold logScale; omega
  let C_tot : ℕ := C_cost * (max 1 C_tape + 2) + max 1 C_tape + 81
  let d_tot : ℕ := d_cost + d_tape
  have hw : Nonempty (Witness HighInput HighInput.accepts a) :=
    High.RawLoader.witnessOfPublicRegion bits run R_reg badTrial
      (fun t h1 => (hspec t.input).1 _ h1)
      (fun t hne => by
        refine ⟨?_, ?_⟩
        · rcases (hspec t.input).2.1 ((List.ofFn t.bits).map Fin.val) with h0 | h1
          · exact h0
          · exact absurd h1 hne
        · by_contra hnb
          have hacc := (hbad_spec t.input).2 ((List.ofFn t.bits).map _root_.finTwoEquiv)
            (by simp) hnb
          rw [hmap_bits t] at hacc
          exact hne hacc)
      (fun x => by
        have hfp : failureProbability badTrial x =
            Formalgo.Algorithms.BlockConvexFlow.tapeFraction (bits.eval x) (badMap x) := by
          unfold failureProbability Formalgo.Algorithms.BlockConvexFlow.tapeFraction
          congr 2
        rw [hfp]
        have hr : ((Formalgo.Algorithms.BlockConvexFlow.tapeFraction (bits.eval x) (badMap x) : ℚ) : ℝ) ≤
            ((1 / (PublicInput.R x : ℚ) ^ a : ℚ) : ℝ) := by
          simpa using (hbad_spec x).1
        exact Rat.cast_le.mp hr)
      C_tot d_tot
      (fun t => by
        set x := t.input
        set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        set xs := (List.ofFn t.bits).map Fin.val
        have hxs_len : xs.length = bits.eval x := by simp [xs, x]
        have hraw_len : raw.length ≤ 80 * PublicInput.size x := High.highInput_encode_length_le_size x
        have hsz1 : 1 ≤ PublicInput.size x := High.highInput_size_pos x
        have hL_dt : 1 ≤ (logScale x) ^ d_tape := Nat.one_le_pow _ _ (hlog1 x)
        have hL_dc : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ (hlog1 x)
        have hL_tot : (logScale x) ^ d_tape ≤ (logScale x) ^ d_tot :=
          Nat.pow_le_pow_right (hlog1 x) (Nat.le_add_left d_tape d_cost)
        have hreg := (hspec x).2.2.1 xs
        have hsum_sz : PublicInput.size x + xs.length + 1 ≤
            (max 1 C_tape + 2) * PublicInput.size x * (logScale x) ^ d_tape := by
          rw [hxs_len]; dsimp only [Budget.eval, bits]
          have h1 : PublicInput.size x + 1 ≤ 2 * PublicInput.size x * (logScale x) ^ d_tape :=
            (by omega : PublicInput.size x + 1 ≤ 2 * PublicInput.size x).trans
              (Nat.le_mul_of_pos_right _ hL_dt)
          have hdist : (max 1 C_tape + 2) * PublicInput.size x * (logScale x) ^ d_tape =
              max 1 C_tape * PublicInput.size x * (logScale x) ^ d_tape +
              2 * PublicInput.size x * (logScale x) ^ d_tape := by ring
          omega
        have hreg' : R_reg.plan.cost (raw, xs) ≤
            C_cost * (max 1 C_tape + 2) * PublicInput.size x * (logScale x) ^ d_tot := by
          calc R_reg.plan.cost (raw, xs)
              ≤ C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := hreg
            _ ≤ C_cost * ((max 1 C_tape + 2) * PublicInput.size x * (logScale x) ^ d_tape) *
                  (logScale x) ^ d_cost :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_sz)
            _ = C_cost * (max 1 C_tape + 2) * PublicInput.size x *
                  ((logScale x) ^ d_cost * (logScale x) ^ d_tape) := by ring
            _ = C_cost * (max 1 C_tape + 2) * PublicInput.size x * (logScale x) ^ d_tot := by
                rw [← pow_add]
        have hrest : raw.length + xs.length + 1 ≤
            (max 1 C_tape + 81) * PublicInput.size x * (logScale x) ^ d_tot := by
          rw [hxs_len]; dsimp only [Budget.eval, bits]
          have h1 : raw.length + 1 ≤ 81 * PublicInput.size x * (logScale x) ^ d_tot :=
            (by omega : raw.length + 1 ≤ 81 * PublicInput.size x).trans
              (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (hlog1 x)))
          have h2 : max 1 C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤
              max 1 C_tape * PublicInput.size x * (logScale x) ^ d_tot :=
            Nat.mul_le_mul_left _ hL_tot
          have hdist : (max 1 C_tape + 81) * PublicInput.size x * (logScale x) ^ d_tot =
              max 1 C_tape * PublicInput.size x * (logScale x) ^ d_tot +
              81 * PublicInput.size x * (logScale x) ^ d_tot := by ring
          omega
        have htot_eq : C_tot * PublicInput.size x * (logScale x) ^ d_tot =
            C_cost * (max 1 C_tape + 2) * PublicInput.size x * (logScale x) ^ d_tot +
            (max 1 C_tape + 81) * PublicInput.size x * (logScale x) ^ d_tot := by
          dsimp only [C_tot]; ring
        change R_reg.plan.cost (raw, xs) + raw.length + xs.length + 1 ≤
          C_tot * PublicInput.size x * (logScale x) ^ d_tot
        omega)
      C_tr htr
  exact hw.elim Witness.solves

end BlockFlow.Word.Applications
