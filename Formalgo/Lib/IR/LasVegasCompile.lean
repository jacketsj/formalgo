import Formalgo.Lib.IR.ChannelCompile
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Verified Las Vegas Retry-Loop Compilation for `AlgoIR` Pipelines

LLM-generated; not checked by a human.

Compiles a zero-error 3-stage `AlgoIR` pipeline (`pre`, `solver`, `post` outputting
`Option Output`, failing with probability `≤ 1 / 2`) into a single Las Vegas program on
`TDWordRAM.withDivision.randomized` that loops with fresh i.i.d. random bits from the channel
until `post` returns `some y`, strips the `Option` tag, and halts with output `y` in expected
time `O(budget x)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Formalgo.Lib.IR.LasVegasCompile

open Formalgo MeasureTheory Formalgo.Lib.IR Formalgo.Lib.IR.AlgoIR Formalgo.Lib.IR.UniformBits
open Formalgo.Lib.IR.ChannelCompile

/-- Peel off `Tape.write` layers at `BitVec.ofNat w` addresses using `omega`. -/
local macro "tape_peel" : tactic =>
  `(tactic| repeat first
    | rw [read_wr_self]
    | rw [read_wr_nat_ne _ (by omega) (by omega) (by omega)])

/-! ## 1. General `Program.run`, Channel Shift, Measurability, and Expected-Time Helpers -/

private theorem program_run_add {PC Instruction Outcome Memory : Type*} [Fintype PC]
    [Fintype Outcome] (P : Program PC Instruction Outcome)
    (sem : Semantics Instruction Outcome Memory) :
    ∀ (a b : ℕ) {s s' : Program.State PC Memory},
      P.run sem a s = .running s' → P.run sem (a + b) s = P.run sem b s'
  | 0, _, _, _, h => by simp only [Program.run, Status.running.injEq] at h; subst h; simp only [Nat.zero_add]
  | a + 1, b, s, s', h => by
    rw [Nat.succ_add, Program.run]
    simp only [Program.run] at h
    cases hs : P.step sem s with
    | halted _ => rw [hs] at h; cases h
    | running mid => rw [hs] at h; exact program_run_add P sem a b h

private theorem program_run_running_of_le {PC Instruction Outcome Memory : Type*} [Fintype PC]
    [Fintype Outcome] (P : Program PC Instruction Outcome)
    (sem : Semantics Instruction Outcome Memory) :
    ∀ (k a : ℕ) {s s' : Program.State PC Memory},
      k ≤ a → P.run sem a s = .running s' → ∃ s'', P.run sem k s = .running s''
  | 0, _, s, _, _, _ => ⟨s, rfl⟩
  | k + 1, 0, _, _, hle, _ => by omega
  | k + 1, a + 1, s, s', hle, h => by
    simp only [Program.run] at h ⊢
    cases hs : P.step sem s with
    | halted _ => rw [hs] at h; cases h
    | running mid => rw [hs] at h; exact program_run_running_of_le P sem k a (by omega) h

private theorem cSem_exec_shift {w : ℕ} (ω : ℕ → ℕ → Bool) (d : ℕ) (ins : CInstr w)
    (t t' : Tape (BitVec w) (BitVec w)) (p p' : ℕ) (o : Option Bool)
    (he : (cSem w (fun i => ω (d + i))).exec ins ⟨t, p⟩ = (o, ⟨t', p'⟩)) :
    (cSem w ω).exec ins ⟨t, d + p⟩ = (o, ⟨t', d + p'⟩) := by
  cases ins with
  | base b =>
    dsimp only [cSem, TDWordRAM.withDivision, TDMachine.withWordChannel, TDMachine.withChannel,
      Semantics.withChannel, tdWordRAM] at he ⊢
    simp only [Prod.mk.injEq, Channel.Memory.mk.injEq] at he ⊢
    exact ⟨he.1, he.2.1, by omega⟩
  | receive dst =>
    simp only [cSem, TDWordRAM.withDivision, TDMachine.withWordChannel, TDMachine.withChannel,
      Semantics.withChannel, tdWordRAM, Prod.mk.injEq, Channel.Memory.mk.injEq] at he ⊢
    exact ⟨he.1, he.2.1, by omega⟩

theorem trace_shiftPos {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {f : CFrag w₀}
    {pc : Option f.PC} {t₁ t₂ : Tape (BitVec w) (BitVec w)} {p₁ p₂ d k : ℕ}
    (ht : f.Trace h (fun i => ω (d + i)) pc ⟨t₁, p₁⟩ ⟨t₂, p₂⟩ k) :
    f.Trace h ω pc ⟨t₁, d + p₁⟩ ⟨t₂, d + p₂⟩ k := by
  generalize hm1 : (⟨t₁, p₁⟩ : CMem w) = m₁ at ht
  generalize hm2 : (⟨t₂, p₂⟩ : CMem w) = m₂ at ht
  induction ht generalizing t₁ p₁ t₂ p₂ with
  | exit m =>
    subst hm1
    injection hm2 with ht_eq hp_eq
    subst ht_eq hp_eq
    exact .exit _
  | @step pc m mid out b k he _ ih =>
    subst hm1 hm2
    rcases mid with ⟨tm, pm⟩
    exact .step (cSem_exec_shift ω d _ t₁ tm p₁ pm (some b) he) (ih rfl rfl)

theorem runs_shiftPos {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {f : CFrag w₀}
    {t₁ t₂ : Tape (BitVec w) (BitVec w)} {p₁ p₂ d k : ℕ}
    (hr : f.Runs h (fun i => ω (d + i)) ⟨t₁, p₁⟩ ⟨t₂, p₂⟩ k) :
    f.Runs h ω ⟨t₁, d + p₁⟩ ⟨t₂, d + p₂⟩ k :=
  trace_shiftPos hr

private theorem trace_run_thenDo_left {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {f g : CFrag w₀} {pc : Option f.PC} {m₁ m₂ : CMem w} {k : ℕ}
    (ht : f.Trace h ω pc m₁ m₂ k) :
    let F := f.thenDo g
    letI : Fintype F.PC := F.finite
    (F.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).run
      (cSem w ω) k ⟨CFrag.leftPC f g pc, m₁⟩ = .running ⟨g.entry.map Sum.inr, m₂⟩ := by
  intro F
  letI : Fintype F.PC := F.finite
  induction ht with
  | exit m => rfl
  | @step pc m mid out b k he _ ih =>
    rw [Program.run.eq_def]
    dsimp only
    have hstep : (F.toProgram.map
        ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).step
        (cSem w ω) ⟨CFrag.leftPC f g (some pc), m⟩ = .running ⟨CFrag.leftPC f g (f.next pc b), mid⟩ := by
      dsimp only [F]
      simp only [Program.step, Program.map, CFrag.toProgram, CFrag.thenDo, CFrag.leftPC,
        liftCInstr_eq, Sum.elim_inl, he]
    rw [hstep]
    exact ih

private theorem trace_run_loop_body {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {pre body tail : CFrag w₀} {test : CInstr w₀}
    {pc : Option body.PC} {m₁ m₂ : CMem w} {k : ℕ}
    (ht : body.Trace h ω pc m₁ m₂ k) :
    let F := pre.thenDo ((CFrag.loopUntil test body).thenDo tail)
    letI : Fintype F.PC := F.finite
    (F.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).run
      (cSem w ω) k ⟨(CFrag.backPC body pc).map (Sum.inr ∘ Sum.inl), m₁⟩ =
      .running ⟨some (.inr (.inl (.inl ()))), m₂⟩ := by
  intro F
  letI : Fintype F.PC := F.finite
  induction ht with
  | exit m => rfl
  | @step pc m mid out b k he _ ih =>
    rw [Program.run.eq_def]
    dsimp only
    have hstep : (F.toProgram.map
        ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).step
        (cSem w ω) ⟨(CFrag.backPC body (some pc)).map (Sum.inr ∘ Sum.inl), m⟩ =
        .running ⟨(CFrag.backPC body (body.next pc b)).map (Sum.inr ∘ Sum.inl), mid⟩ := by
      dsimp only [F]
      simp only [Program.step, Program.map, CFrag.toProgram, CFrag.thenDo, CFrag.loopUntil,
        CFrag.backPC, Option.map_some, Function.comp_apply, liftCInstr_eq,
        Sum.elim_inl, Sum.elim_inr, he]
      cases body.next pc b <;> rfl
    rw [hstep]
    exact ih

private theorem run_loop_iter_false {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {pre body tail : CFrag w₀} {test : CInstr w₀}
    {m₁ m₂ m₃ : CMem w} {k : ℕ}
    (htest : (cSem w ω).exec (liftCInstr h test) m₁ = (some false, m₂))
    (hbody : body.Runs h ω m₂ m₃ k) :
    let F := pre.thenDo ((CFrag.loopUntil test body).thenDo tail)
    letI : Fintype F.PC := F.finite
    (F.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).run
      (cSem w ω) (k + 1) ⟨some (.inr (.inl (.inl ()))), m₁⟩ =
      .running ⟨some (.inr (.inl (.inl ()))), m₃⟩ := by
  intro F
  letI : Fintype F.PC := F.finite
  rw [Program.run.eq_def]
  dsimp only
  have hstep : (F.toProgram.map
      ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).step
      (cSem w ω) ⟨some (.inr (.inl (.inl ()))), m₁⟩ =
      .running ⟨(CFrag.backPC body body.entry).map (Sum.inr ∘ Sum.inl), m₂⟩ := by
    dsimp only [F]
    simp only [Program.step, Program.map, CFrag.toProgram, CFrag.thenDo, CFrag.loopUntil,
      liftCInstr_eq, Sum.elim_inr, Sum.elim_inl, htest, Bool.false_eq_true, ↓reduceIte]
    cases body.entry <;> rfl
  rw [hstep]
  exact trace_run_loop_body hbody

private theorem channelWord_eq_of_prefix (w : ℕ) {b₁ b₂ : ℕ → Bool}
    (hb : ∀ j < w, b₁ j = b₂ j) :
    channelWord w b₁ = channelWord w b₂ := by
  unfold channelWord
  congr 1
  have hgen : ∀ (m : ℕ) (f₁ f₂ : ℕ → Bool), (∀ j < m, f₁ j = f₂ j) →
      Fin.foldr m (fun i acc => 2 * acc + if f₁ i then 1 else 0) 0 =
      Fin.foldr m (fun i acc => 2 * acc + if f₂ i then 1 else 0) 0 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro f₁ f₂ hf
      rw [Fin.foldr_succ, Fin.foldr_succ]
      congr 1
      · exact congrArg (2 * ·) (ih (fun j => f₁ (j + 1)) (fun j => f₂ (j + 1)) fun j hj =>
          hf (j + 1) (by omega))
      · simp only [Fin.val_zero, hf 0 (Nat.zero_lt_succ m)]; rfl
  exact hgen w b₁ b₂ hb

private theorem channel_run_prefix_eq {PC : Type*} [Fintype PC] {w₀ w : ℕ}
    (P : Program PC (CInstr w₀) Bool) (hge : w₀ ≤ w) :
    ∀ (steps : ℕ) (pc : PC) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
      (ω₁ ω₂ : ℕ → ℕ → Bool),
      (∀ i < pos + steps, ∀ j < w, ω₁ i j = ω₂ i j) →
      (P.map ((TDWordRAM.withDivision.withWordChannel.on ω₁).lift hge)).run
        (cSem w ω₁) steps ⟨pc, ⟨t, pos⟩⟩ =
      (P.map ((TDWordRAM.withDivision.withWordChannel.on ω₂).lift hge)).run
        (cSem w ω₂) steps ⟨pc, ⟨t, pos⟩⟩
  | 0, _, _, _, _, _, _ => rfl
  | steps + 1, pc, t, pos, ω₁, ω₂, hEq => by
    rw [Program.run.eq_def, Program.run.eq_def]
    dsimp only
    cases hins : P.instruction pc with
    | base ins =>
      have hstep : (P.map ((TDWordRAM.withDivision.withWordChannel.on ω₁).lift hge)).step
          (cSem w ω₁) ⟨pc, ⟨t, pos⟩⟩ =
          (P.map ((TDWordRAM.withDivision.withWordChannel.on ω₂).lift hge)).step
          (cSem w ω₂) ⟨pc, ⟨t, pos⟩⟩ := by
        unfold Program.step Program.map cSem TDWordRAM.withDivision TDMachine.withWordChannel
          TDMachine.withChannel Semantics.withChannel tdWordRAM
        dsimp only
        rw [hins]
      rw [hstep]
      cases hst : (P.map ((TDWordRAM.withDivision.withWordChannel.on ω₂).lift hge)).step
          (cSem w ω₂) ⟨pc, ⟨t, pos⟩⟩ with
      | halted _ => rfl
      | running nxt =>
        have hpos_eq : nxt.memory.pos = pos := by
          unfold Program.step Program.map cSem TDWordRAM.withDivision TDMachine.withWordChannel
            TDMachine.withChannel Semantics.withChannel tdWordRAM at hst
          dsimp only at hst
          rw [hins] at hst
          dsimp only at hst
          split at hst
          · cases hst
          · cases hst
            rename_i heq
            exact congrArg (fun p : Option Bool × CMem w => p.2.pos) heq.symm
        rcases nxt with ⟨pc', ⟨t', pos'⟩⟩
        dsimp only at hpos_eq; subst pos'
        exact channel_run_prefix_eq P hge steps pc' t' pos ω₁ ω₂ fun i hi j hj =>
          hEq i (by omega) j hj
    | receive dst =>
      have hstep : ∀ ω, (P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).step
          (cSem w ω) ⟨pc, ⟨t, pos⟩⟩ =
          .running ⟨P.next pc true, ⟨t.write (dst.setWidth' hge) (channelWord w (ω pos)), pos + 1⟩⟩ := by
        intro ω
        simp only [Program.step, Program.map, hins, cSem,
          TDWordRAM.withDivision, TDMachine.withWordChannel, TDMachine.withChannel,
          Semantics.withChannel, tdWordRAM, channelWord]
      rw [hstep ω₁, hstep ω₂]
      dsimp only
      have hwEq : channelWord w (ω₁ pos) = channelWord w (ω₂ pos) :=
        channelWord_eq_of_prefix w fun j hj => hEq pos (by omega) j hj
      rw [hwEq]
      exact channel_run_prefix_eq P hge steps (P.next pc true) _ (pos + 1) ω₁ ω₂ fun i hi j hj =>
        hEq i (by omega) j hj

theorem channel_haltsWithin_measurable {PC Input Output : Type*} [Fintype PC]
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [Code Output ℕ] [∀ w, Code Output (BitVec w)]
    {w₀ : ℕ} (P : Program PC (CInstr w₀) Bool) (scale : ℕ) (x : Input) (k : ℕ) :
    let alg : TDAlgorithm CInstr PC Input Output :=
      ⟨w₀, P, fun i => scale * TDMachine.logInputSize i⟩
    MeasurableSet {ω | (Runnable.run alg TDWordRAM.withDivision.withWordChannel).HaltsWithin (x, ω) k} := by
  intro alg
  let w := alg.wordSize x
  apply measurableSet_of_dependsOn_prefix k w
  intro ω₁ ω₂ hEq
  have hge : w₀ ≤ w := le_sup_left
  have hrun := channel_run_prefix_eq P hge k P.init (TapeBridge.initial w x) 0 ω₁ ω₂
    fun i hi j hj => hEq i (by omega) j hj
  simp only [ExecutionTrace.HaltsWithin, Runnable.run, TDAlgorithm.atWordSize,
    TapeMemory.init, TDMachine.withWordChannel, TDMachine.withChannel]
  change (∃ st, Status.map (fun s => (ω₁, s)) (Status.map (fun s => (⟨w, s⟩ : Σ w', Program.State PC (CMem w')))
      ((P.map ((TDWordRAM.withDivision.withWordChannel.on ω₁).lift hge)).run
        (cSem w ω₁) k ⟨P.init, ⟨TapeBridge.initial w x, 0⟩⟩)) = .halted st) ↔
    (∃ st, Status.map (fun s => (ω₂, s)) (Status.map (fun s => (⟨w, s⟩ : Σ w', Program.State PC (CMem w')))
      ((P.map ((TDWordRAM.withDivision.withWordChannel.on ω₂).lift hge)).run
        (cSem w ω₂) k ⟨P.init, ⟨TapeBridge.initial w x, 0⟩⟩)) = .halted st)
  rw [hrun]
  cases ((P.map ((TDWordRAM.withDivision.withWordChannel.on ω₂).lift hge)).run
      (cSem w ω₂) k ⟨P.init, ⟨TapeBridge.initial w x, 0⟩⟩) with
  | running _ => simp [Status.map]
  | halted s => simp [Status.map]

private theorem channel_not_haltsWithin_of_running {PC Input Output : Type*} [Fintype PC]
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [Code Output ℕ] [∀ w, Code Output (BitVec w)]
    {w₀ : ℕ} (P : Program PC (CInstr w₀) Bool) (scale : ℕ) (x : Input) (ω : ℕ → ℕ → Bool)
    {w steps : ℕ}
    (hw : (⟨w₀, P, fun i => scale * TDMachine.logInputSize i⟩ : TDAlgorithm CInstr PC Input Output).wordSize x = w)
    (hge : w₀ ≤ w) {s' : Program.State PC (CMem w)}
    (hrun : (P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).run
      (cSem w ω) steps ⟨P.init, ⟨TapeBridge.initial w x, 0⟩⟩ = .running s') :
    ¬ (Runnable.run (⟨w₀, P, fun i => scale * TDMachine.logInputSize i⟩ : TDAlgorithm CInstr PC Input Output)
        TDWordRAM.withDivision.withWordChannel).HaltsWithin (x, ω) steps := by
  subst hw
  rintro ⟨st, hst⟩
  simp only [Runnable.run, TDAlgorithm.atWordSize,
    TapeMemory.init, TDMachine.withWordChannel, TDMachine.withChannel] at hst
  change Status.map (fun s => (ω, s))
      (Status.map (fun s => (⟨_, s⟩ : Σ w', Program.State PC (CMem w')))
        ((P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).run
          (cSem _ ω) steps ⟨P.init, ⟨TapeBridge.initial _ x, 0⟩⟩)) = .halted st at hst
  rw [hrun] at hst
  cases hst

private theorem tsum_geometric_block_le {g : ℕ → ENNReal} {T : ℕ} (hT : 1 ≤ T)
    (hg1 : ∀ k, g k ≤ 1)
    (hgTail : ∀ n k, (n + 1) * T ≤ k → g k ≤ (2⁻¹ : ENNReal) ^ n) :
    (∑' k : ℕ, g k) ≤ ENNReal.ofReal ((3 * T : ℕ) : ℝ) := by
  let e : ℕ × Fin T ≃ ℕ :=
    { toFun := fun p => p.1 * T + p.2.val
      invFun := fun k => (k / T, ⟨k % T, Nat.mod_lt k (by omega)⟩)
      left_inv := fun ⟨n, i⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_comm n T, Nat.mul_add_div (by omega : 0 < T), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_comm n T, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun k => by
        simpa [Nat.mul_comm] using Nat.div_add_mod k T }
  rw [← e.tsum_eq]
  rw [ENNReal.tsum_prod (f := fun (n : ℕ) (i : Fin T) => g (e (n, i)))]
  have hinner : ∀ n : ℕ, (∑' i : Fin T, g (e (n, i))) = ∑ i : Fin T, g (n * T + i.val) :=
    fun n => tsum_fintype _
  simp_rw [hinner]
  have hsplit : (∑' n : ℕ, ∑ i : Fin T, g (n * T + i.val)) =
      (∑ i : Fin T, g (0 * T + i.val)) + ∑' n : ℕ, ∑ i : Fin T, g ((n + 1) * T + i.val) := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    apply le_antisymm
    · refine iSup_le fun N => ?_
      cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ', add_comm]
        exact le_iSup (fun M => (∑ i : Fin T, g (0 * T + i.val)) +
          ∑ n ∈ Finset.range M, ∑ i : Fin T, g ((n + 1) * T + i.val)) N
    · refine iSup_le fun N => ?_
      calc (∑ i : Fin T, g (0 * T + i.val)) +
            ∑ n ∈ Finset.range N, ∑ i : Fin T, g ((n + 1) * T + i.val)
          = ∑ n ∈ Finset.range (N + 1), ∑ i : Fin T, g (n * T + i.val) := by
            rw [Finset.sum_range_succ', add_comm]
        _ ≤ _ := le_iSup (fun M => ∑ n ∈ Finset.range M, ∑ i : Fin T, g (n * T + i.val)) (N + 1)
  rw [hsplit]
  have h0 : (∑ i : Fin T, g (0 * T + i.val)) ≤ (T : ENNReal) := by
    calc (∑ i : Fin T, g (0 * T + i.val))
        ≤ ∑ _i : Fin T, (1 : ENNReal) := Finset.sum_le_sum fun i _ => hg1 _
      _ = (T : ENNReal) := by simp
  have htail : (∑' n : ℕ, ∑ i : Fin T, g ((n + 1) * T + i.val)) ≤
      (T : ENNReal) * ∑' n : ℕ, (2⁻¹ : ENNReal) ^ n := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    calc (∑ i : Fin T, g ((n + 1) * T + i.val))
        ≤ ∑ _i : Fin T, (2⁻¹ : ENNReal) ^ n :=
          Finset.sum_le_sum fun i _ => hgTail n ((n + 1) * T + i.val) (Nat.le_add_right _ _)
      _ = (T : ENNReal) * (2⁻¹ : ENNReal) ^ n := by simp
  have hgeom : (∑' n : ℕ, (2⁻¹ : ENNReal) ^ n) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := by
      have h1 : (2⁻¹ : ENNReal) + 2⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      exact ENNReal.sub_eq_of_eq_add (by norm_num) h1.symm
    rw [hsub, inv_inv]
  calc (∑ i : Fin T, g (0 * T + i.val)) + ∑' n : ℕ, ∑ i : Fin T, g ((n + 1) * T + i.val)
      ≤ (T : ENNReal) + (T : ENNReal) * 2 := by
        rw [← hgeom]; exact add_le_add h0 htail
    _ = ((3 * T : ℕ) : ENNReal) := by push_cast; ring
    _ = ENNReal.ofReal ((3 * T : ℕ) : ℝ) := (ENNReal.ofReal_natCast (3 * T)).symm

/-! ## 2. Las Vegas Glue Fragments (`glueCheckTag`, `glueFinishStrip1`, `glueResetForRetry`) -/

/-- Save `[0..9]`, compute `mid = 2^(w-1)` in `r9`, read `t[Ein2 + 1]` (the `Option` tag) into `r0`,
and set `r2 := 1`. Leaves `r8 = 2^w - 1`, `r9 = mid`, and `saved = t`. -/
private def glueCheckTag {w₀ : ℕ} : CFrag w₀ :=
  let loadAddr : CFrag w₀ := seqList
    [ ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1, ciConst 2 1, ciOp .add hAdd 1 1 2 ]
  (((saveLow10.thenDo computeMid).thenDo loadAddr).thenDo (readSaved 0 1)).thenDo
    (CFrag.single (ciConst 2 1))

private theorem glueCheckTag_runs {w₀ w Ein2 tag : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (pos : ℕ)
    (hEin2 : 3 ≤ Ein2) (hEin2B : Ein2 + 20 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w))
    (hHdr : t.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      t.read (BitVec.ofNat w 2) = BitVec.ofNat w 0)
    (hMidEin2 : t.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Ein2)
    (hTag : t.read (BitVec.ofNat w (Ein2 + 1)) = BitVec.ofNat w tag) :
    ∃ t' k, k ≤ 150 ∧
      (glueCheckTag (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 0) = BitVec.ofNat w tag ∧
      t'.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = BitVec.ofNat w (2 ^ (w - 1)) ∧
      (∀ a < 2 ^ w - 20, saved w t' a = t.read (BitVec.ofNat w a)) ∧
      (∀ c, 10 ≤ c → c < 2 ^ w - 20 → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := nat_pow_succ_sub (by omega)
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := nat_pow_succ_sub (by omega)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  obtain ⟨t1, k1, hk1, h1, h1r8, h1sv, _, _, _, h1mid⟩ :=
    saveLow10_runs hw₀ h ω t pos hHdr.1 hHdr.2.1 hHdr.2.2
  obtain ⟨t2, k2, hk2, h2, h2r8, h2r9, h2hi⟩ := computeMid_runs hw₀ h ω t1 pos h1r8
  have ht2_m : ∀ c, 10 ≤ c → c < 2 ^ w - 20 → t2.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c) :=
    fun c hc1 hc2 => (h2hi c hc1 (by omega)).trans (h1mid c hc1 hc2)
  have ht2_sv : ∀ a < 2 ^ w - 20, saved w t2 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; rw [h2hi _ (by omega) (by omega), h1sv a ha10]
    · simp only [saved, ha10, ↓reduceIte]; exact ht2_m a (by omega) ha
  let p1 := t2.write (BitVec.ofNat w 1) (BitVec.ofNat w 2)
  let p2 := p1.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 2))
  let p3 := p2.write (BitVec.ofNat w 1) (BitVec.ofNat w Ein2)
  let p4 := p3.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
  let p5 := p4.write (BitVec.ofNat w 1) (BitVec.ofNat w (Ein2 + 1))
  have hp1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 2)) ⟨t2, pos⟩ = (some true, ⟨p1, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 2 (by omega)) _ _ _
  have hp2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨p1, pos⟩ = (some true, ⟨p2, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [p2, p1]; tape_peel; rw [h2r9, bv_add]
  have hp3 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨p2, pos⟩ = (some true, ⟨p3, pos⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [ht2_m (mid + 2) (by omega) (by omega), hMidEin2]
  have hp4 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 1)) ⟨p3, pos⟩ = (some true, ⟨p4, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 1 (by omega)) _ _ _
  have hp5 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 2)) ⟨p4, pos⟩ = (some true, ⟨p5, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 2 (by omega))]
    dsimp only [p5, p4, p3]; tape_peel; rw [bv_add]
  have hload : (seqList (w₀ := w₀) [ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 1, ciOp .add hAdd 1 1 2]).Runs h ω ⟨t2, pos⟩ ⟨p5, pos⟩ 5 :=
    runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 <| runs_seqCons hp4 <|
      runs_seqCons hp5 (runs_seqNil _)
  obtain ⟨t3, k3, hk3, h3, h3r0, _, h3hi⟩ :=
    readSaved_runs (dst := 0) (addr := 1) (a := Ein2 + 1) hw₀ h ω (by omega) (by omega) (by omega)
      p5 pos (by dsimp only [p5]; tape_peel) (by dsimp only [p5, p4, p3, p2, p1]; tape_peel; exact h2r8)
  have hp5_sv : ∀ a < 2 ^ w - 20, saved w p5 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p5, p4, p3, p2, p1]; tape_peel
      simpa [saved, ha10] using ht2_sv a ha
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p5, p4, p3, p2, p1]; tape_peel
      exact ht2_m a (by omega) ha
  let t4 := t3.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
  have h4 : (CFrag.single (ciConst (w₀ := w₀) 2 1)).Runs h ω ⟨t3, pos⟩ ⟨t4, pos⟩ 1 :=
    CFrag.runs_single (exec_const h (hsm 2 (by omega)) (hsm 1 (by omega)) _ _ _)
  refine ⟨t4, (((k1 + k2) + 5) + k3) + 1, by omega,
    (((h1.thenDo h2).thenDo hload).thenDo h3).thenDo h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [t4]; tape_peel; rw [h3r0, hp5_sv (Ein2 + 1) (by omega), hTag]
  · dsimp only [t4]; tape_peel
  · dsimp only [t4]; tape_peel; rw [h3hi 8 (by omega) (by omega)]
    dsimp only [p5, p4, p3, p2, p1]; tape_peel; exact h2r8
  · dsimp only [t4]; tape_peel; rw [h3hi 9 (by omega) (by omega)]
    dsimp only [p5, p4, p3, p2, p1]; tape_peel; exact h2r9
  · intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [t4]; tape_peel
      rw [h3hi _ (by omega) (by omega)]; simpa [saved, ha10] using hp5_sv a ha
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [t4]; tape_peel
      rw [h3hi a (by omega) (by omega)]; simpa [saved, ha10] using hp5_sv a ha
  · intro c hc1 hc2; dsimp only [t4]; tape_peel
    rw [h3hi c (by omega) (by omega)]; dsimp only [p5, p4, p3, p2, p1]; tape_peel; exact ht2_m c hc1 hc2

/-- Finish from a post-`glueCheckTag` state when `pubOut = some y`: copies `enc3(y)` from
`Ein2 + 3` (stripping the leading `1` packet of `Option`) to `[E0 ..]` and restores `orig[0..E0-1]`. -/
private def glueFinishStrip1 {w₀ : ℕ} : CFrag w₀ :=
  let prep1 : CFrag w₀ := seqList
    [ ciLoad 0 9, ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 3, ciOp .add hAdd 1 1 2,
      ciOp .add hAdd 2 9 2, ciOp .add hAdd 2 2 0 ]
  let prep2 : CFrag w₀ := seqList
    [ ciConst 1 2, ciOp .add hAdd 1 9 1, ciStore 1 3,
      ciCopy 3 0, ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2 ]
  let prep3 : CFrag w₀ := seqList
    [ ciLoad 0 9, ciConst 2 3, ciOp .add hAdd 2 9 2, ciOp .add hAdd 2 2 0,
      ciConst 3 2, ciOp .add hAdd 3 9 3, ciLoad 3 3 ]
  ((((((prep1.thenDo copyPacketsToDirect).thenDo prep2).thenDo copyDirectToStaged).thenDo
    prep3).thenDo copyDirectToStaged).thenDo restoreLow10)

set_option maxHeartbeats 400000 in
-- Multi-stage tape copy and register staging proof.
private theorem glueFinishStrip1_runs {w₀ w E0 Ein2 : ℕ} (yWords : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (pos : ℕ)
    (hE0 : 3 ≤ E0) (hEin2 : 3 ≤ Ein2)
    (hBound : E0 + Ein2 + 3 + 3 * yWords.length + 30 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w)) (orig : ℕ → BitVec w)
    (hOrigHdr : orig 0 = BitVec.ofNat w 1 ∧ orig 1 = BitVec.ofNat w w ∧ orig 2 = BitVec.ofNat w 0)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1))
    (hr9 : t.read (BitVec.ofNat w 9) = BitVec.ofNat w (2 ^ (w - 1)))
    (hOut : ∀ j (hj : j < yWords.length),
      saved w t (Ein2 + 3 + 3 * j) = BitVec.ofNat w 1 ∧
      saved w t (Ein2 + 3 + 3 * j + 1) = BitVec.ofNat w yWords[j] ∧
      saved w t (Ein2 + 3 + 3 * j + 2) = BitVec.ofNat w 0)
    (hTail : saved w t (Ein2 + 3 + 3 * yWords.length) = 0)
    (hMidE0 : t.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0)
    (hMidEin2 : t.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Ein2)
    (hBackup : ∀ i < E0, t.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = orig i) :
    ∃ t' k, k ≤ 120 * yWords.length + 25 * E0 + 250 ∧
      (glueFinishStrip1 (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      (∀ i < E0, t'.read (BitVec.ofNat w i) = orig i) ∧
      (∀ j (hj : j < yWords.length),
        t'.read (BitVec.ofNat w (E0 + 3 * j)) = BitVec.ofNat w 1 ∧
        t'.read (BitVec.ofNat w (E0 + 3 * j + 1)) = BitVec.ofNat w yWords[j] ∧
        t'.read (BitVec.ofNat w (E0 + 3 * j + 2)) = BitVec.ofNat w 0) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := nat_pow_succ_sub (by omega)
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := nat_pow_succ_sub (by omega)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  let Lout := 3 * yWords.length
  let p1 := t.write (BitVec.ofNat w 0) (BitVec.ofNat w E0)
  let p2 := p1.write (BitVec.ofNat w 1) (BitVec.ofNat w 2)
  let p3 := p2.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 2))
  let p4 := p3.write (BitVec.ofNat w 1) (BitVec.ofNat w Ein2)
  let p5 := p4.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let p6 := p5.write (BitVec.ofNat w 1) (BitVec.ofNat w (Ein2 + 3))
  let p7 := p6.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  let p8 := p7.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3 + E0))
  have hp1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 0 9)) ⟨t, pos⟩ = (some true, ⟨p1, pos⟩) := by
    rw [exec_load h (hsm 0 (by omega)) (hsm 9 (by omega)), hr9, hMidE0]
  have hp2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 2)) ⟨p1, pos⟩ = (some true, ⟨p2, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 2 (by omega)) _ _ _
  have hp3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨p2, pos⟩ = (some true, ⟨p3, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [hr9, bv_add]
  have hp4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨p3, pos⟩ = (some true, ⟨p4, pos⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
    dsimp only [p4, p3, p2, p1]; tape_peel; rw [hMidEin2]
  have hp5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨p4, pos⟩ = (some true, ⟨p5, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hp6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 2)) ⟨p5, pos⟩ = (some true, ⟨p6, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 2 (by omega))]
    dsimp only [p6, p5, p4]; tape_peel; rw [bv_add]
  have hp7 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨p6, pos⟩ = (some true, ⟨p7, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel; rw [hr9, bv_add]
  have hp8 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 2 0)) ⟨p7, pos⟩ = (some true, ⟨p8, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 2 (by omega)) (hsm 0 (by omega))]
    dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel; rw [bv_add]
  have hprep1 : (seqList (w₀ := w₀) [ciLoad 0 9, ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 3, ciOp .add hAdd 1 1 2, ciOp .add hAdd 2 9 2, ciOp .add hAdd 2 2 0]).Runs
      h ω ⟨t, pos⟩ ⟨p8, pos⟩ 8 :=
    runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 <| runs_seqCons hp4 <|
      runs_seqCons hp5 <| runs_seqCons hp6 <| runs_seqCons hp7 <| runs_seqCons hp8 (runs_seqNil _)
  have hp8_sv : ∀ a < 2 ^ w - 20, saved w p8 a = saved w t a := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel
  obtain ⟨t3, k3, hk3, h3, h3r0, _, _, h3r3, h3r8, h3r9, h3pk, _, h3hi⟩ :=
    copyPacketsToDirect_runs (src := Ein2 + 3) (dstD := mid + 3 + E0) yWords hw₀ h ω
      (by omega) (by omega) (by omega) p8 pos
      (by dsimp only [p8, p7, p6]; tape_peel)
      (by dsimp only [p8]; tape_peel)
      (by dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel; exact hr8)
      (fun j hj => by rw [hp8_sv _ (by omega), hp8_sv _ (by omega)]; exact ⟨(hOut j hj).1, (hOut j hj).2.1⟩)
      (by rw [hp8_sv _ (by omega)]; exact hTail)
  have ht3_r0 : t3.read (BitVec.ofNat w 0) = BitVec.ofNat w E0 := by
    rw [h3r0]; dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel
  have ht3_r9 : t3.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h3r9]; dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel; exact hr9
  let q1 := t3.write (BitVec.ofNat w 1) (BitVec.ofNat w 2)
  let q2 := q1.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 2))
  let q3 := q2.write (BitVec.ofNat w (mid + 2)) (BitVec.ofNat w Lout)
  let q4 := q3.write (BitVec.ofNat w 3) (BitVec.ofNat w E0)
  let q5 := q4.write (BitVec.ofNat w 0) (BitVec.ofNat w 0)
  let q6 := q5.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let q7 := q6.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  have hq1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 2)) ⟨t3, pos⟩ = (some true, ⟨q1, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 2 (by omega)) _ _ _
  have hq2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨q1, pos⟩ = (some true, ⟨q2, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [q2, q1]; tape_peel; rw [ht3_r9, bv_add]
  have hq3 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 1 3)) ⟨q2, pos⟩ = (some true, ⟨q3, pos⟩) := by
    rw [exec_store h (hsm 1 (by omega)) (hsm 3 (by omega))]
    dsimp only [q3, q2, q1]; tape_peel; rw [h3r3]
  have hq4 : (cSem w ω).exec (liftCInstr h (ciCopy (w₀ := w₀) 3 0)) ⟨q3, pos⟩ = (some true, ⟨q4, pos⟩) := by
    rw [exec_copy h (hsm 3 (by omega)) (hsm 0 (by omega))]
    dsimp only [q4, q3, q2, q1]; tape_peel; rw [ht3_r0]
  have hq5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 0)) ⟨q4, pos⟩ = (some true, ⟨q5, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 0 (by omega)) _ _ _
  have hq6 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨q5, pos⟩ = (some true, ⟨q6, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hq7 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨q6, pos⟩ = (some true, ⟨q7, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel; rw [ht3_r9, bv_add]
  have hprep2 : (seqList (w₀ := w₀) [ciConst 1 2, ciOp .add hAdd 1 9 1, ciStore 1 3,
      ciCopy 3 0, ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2]).Runs
      h ω ⟨t3, pos⟩ ⟨q7, pos⟩ 7 :=
    runs_seqCons hq1 <| runs_seqCons hq2 <| runs_seqCons hq3 <| runs_seqCons hq4 <|
      runs_seqCons hq5 <| runs_seqCons hq6 <| runs_seqCons hq7 (runs_seqNil _)
  obtain ⟨t4, k4, hk4, h4, _, _, _, h4r8, h4r9, h4cp, h4co, h4hi⟩ :=
    copyDirectToStaged_runs (srcBase := mid + 3) (dstBase := 0) (count := E0) hw₀ h ω
      (by omega) (by omega) (by omega) q7 pos
      (by dsimp only [q7, q6, q5]; tape_peel)
      (by dsimp only [q7]; tape_peel)
      (by dsimp only [q7, q6, q5, q4]; tape_peel)
      (by dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel; exact h3r8)
  have hq7_bk : ∀ i < E0, q7.read (BitVec.ofNat w (mid + 3 + i)) = orig i := fun i hi => by
    dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel
    rw [h3hi _ (by omega) (by omega) (Or.inl (by omega))]
    dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel; exact hBackup i hi
  have ht4_r9 : t4.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h4r9]; dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel; exact ht3_r9
  have ht4_E0 : t4.read (BitVec.ofNat w mid) = BitVec.ofNat w E0 := by
    have hco := h4co mid (by omega) (Or.inr (by omega))
    simp only [staged, show ¬ mid < 10 by omega, ↓reduceIte] at hco
    rw [hco]; dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel
    rw [h3hi mid (by omega) (by omega) (Or.inl (by omega))]
    dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]; tape_peel; exact hMidE0
  have ht4_Lout : t4.read (BitVec.ofNat w (mid + 2)) = BitVec.ofNat w Lout := by
    have hco := h4co (mid + 2) (by omega) (Or.inr (by omega))
    simp only [staged, show ¬ mid + 2 < 10 by omega, ↓reduceIte] at hco
    rw [hco]; dsimp only [q7, q6, q5, q4, q3]; tape_peel
  let r1 := t4.write (BitVec.ofNat w 0) (BitVec.ofNat w E0)
  let r2 := r1.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let r3 := r2.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  let r4 := r3.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3 + E0))
  let r5 := r4.write (BitVec.ofNat w 3) (BitVec.ofNat w 2)
  let r6 := r5.write (BitVec.ofNat w 3) (BitVec.ofNat w (mid + 2))
  let r7 := r6.write (BitVec.ofNat w 3) (BitVec.ofNat w Lout)
  have hr1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 0 9)) ⟨t4, pos⟩ = (some true, ⟨r1, pos⟩) := by
    rw [exec_load h (hsm 0 (by omega)) (hsm 9 (by omega)), ht4_r9, ht4_E0]
  have hr2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨r1, pos⟩ = (some true, ⟨r2, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hr3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨r2, pos⟩ = (some true, ⟨r3, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [r3, r2, r1]; tape_peel; rw [ht4_r9, bv_add]
  have hr4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 2 0)) ⟨r3, pos⟩ = (some true, ⟨r4, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 2 (by omega)) (hsm 0 (by omega))]
    dsimp only [r4, r3, r2, r1]; tape_peel; rw [bv_add]
  have hr5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 3 2)) ⟨r4, pos⟩ = (some true, ⟨r5, pos⟩) :=
    exec_const h (hsm 3 (by omega)) (hsm 2 (by omega)) _ _ _
  have hr6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 3 9 3)) ⟨r5, pos⟩ = (some true, ⟨r6, pos⟩) := by
    rw [exec_op hAdd h (hsm 3 (by omega)) (hsm 9 (by omega)) (hsm 3 (by omega))]
    dsimp only [r6, r5, r4, r3, r2, r1]; tape_peel; rw [ht4_r9, bv_add]
  have hr7 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 3 3)) ⟨r6, pos⟩ = (some true, ⟨r7, pos⟩) := by
    rw [exec_load h (hsm 3 (by omega)) (hsm 3 (by omega))]
    dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel; rw [ht4_Lout]
  have hprep3 : (seqList (w₀ := w₀) [ciLoad 0 9, ciConst 2 3, ciOp .add hAdd 2 9 2,
      ciOp .add hAdd 2 2 0, ciConst 3 2, ciOp .add hAdd 3 9 3, ciLoad 3 3]).Runs
      h ω ⟨t4, pos⟩ ⟨r7, pos⟩ 7 :=
    runs_seqCons hr1 <| runs_seqCons hr2 <| runs_seqCons hr3 <| runs_seqCons hr4 <|
      runs_seqCons hr5 <| runs_seqCons hr6 <| runs_seqCons hr7 (runs_seqNil _)
  obtain ⟨t5, k5, hk5, h5, _, _, _, h5r8, _, h5cp, h5co, _⟩ :=
    copyDirectToStaged_runs (srcBase := mid + 3 + E0) (dstBase := E0) (count := Lout) hw₀ h ω
      (by omega) (by omega) (by omega) r7 pos
      (by dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel)
      (by dsimp only [r7, r6, r5, r4]; tape_peel)
      (by dsimp only [r7]; tape_peel)
      (by dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel; exact h4r8)
  have ht5_orig : ∀ i < E0, staged w t5 i = orig i := by
    intro i hi
    rw [h5co i (by omega) (Or.inl hi)]
    have hr7_st : staged w r7 i = staged w t4 i := by
      by_cases hi10 : i < 10
      · simp only [staged, hi10, ↓reduceIte]; dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel
      · simp only [staged, hi10, ↓reduceIte]; dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel
    rw [hr7_st, show i = 0 + i by omega, h4cp i hi, hq7_bk i hi]; simp
  have ht5_s0 : t5.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 := by
    have := ht5_orig 0 (by omega)
    simp only [staged, show (0 : ℕ) < 10 by omega, ↓reduceIte, Nat.sub_zero] at this
    rw [this, hOrigHdr.1]
  have ht5_s2 : t5.read (BitVec.ofNat w (2 ^ w - 13)) = BitVec.ofNat w 0 := by
    have := ht5_orig 2 (by omega)
    simp only [staged, show (2 : ℕ) < 10 by omega, ↓reduceIte] at this
    rw [show 2 ^ w - 13 = 2 ^ w - 11 - 2 by omega, this, hOrigHdr.2.2]
  obtain ⟨t6, k6, hk6, h6, h6lo, _⟩ := restoreLow10_runs hw₀ h ω t5 pos h5r8 ht5_s0 ht5_s2
  have hfull := (((((hprep1.thenDo h3).thenDo hprep2).thenDo h4).thenDo hprep3).thenDo h5).thenDo h6
  refine ⟨t6, (((((8 + k3) + 7) + k4) + 7) + k5) + k6,
    by dsimp only [Lout] at hk5; omega, hfull, fun i hi => (h6lo i (by omega)).trans (ht5_orig i hi), ?_⟩
  intro j hj
  have hread_r7 : ∀ d < 3, r7.read (BitVec.ofNat w (mid + 3 + E0 + (3 * j + d))) =
      t3.read (BitVec.ofNat w (mid + 3 + E0 + (3 * j + d))) := by
    intro d hd
    have hlt : mid + 3 + E0 + (3 * j + d) < 2 ^ w - 20 := by omega
    have hge : mid + 3 ≤ mid + 3 + E0 + (3 * j + d) := by omega
    dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel
    rw [h4hi _ hge hlt]
    dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel
  obtain ⟨o0, o1, o2⟩ := h3pk j hj
  have ha0 : mid + 3 + E0 + (3 * j + 0) = mid + 3 + E0 + 3 * j := by omega
  have ha1 : mid + 3 + E0 + (3 * j + 1) = mid + 3 + E0 + 3 * j + 1 := by omega
  have ha2 : mid + 3 + E0 + (3 * j + 2) = mid + 3 + E0 + 3 * j + 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h6lo _ (by omega), h5cp (3 * j) (by omega)]
    have h0 := hread_r7 0 (by omega)
    rw [ha0] at h0
    exact h0.trans o0
  · rw [h6lo _ (by omega), show E0 + 3 * j + 1 = E0 + (3 * j + 1) by omega, h5cp (3 * j + 1) (by omega)]
    have h1 := hread_r7 1 (by omega)
    rw [ha1] at h1
    exact h1.trans o1
  · rw [h6lo _ (by omega), show E0 + 3 * j + 2 = E0 + (3 * j + 2) by omega, h5cp (3 * j + 2) (by omega)]
    have h2 := hread_r7 2 (by omega)
    rw [ha2] at h2
    exact h2.trans o2

/-- Reset from a post-`glueCheckTag` state when `pubOut = none` back to the loop invariant
needed by `pre`: restores `orig[0..E0-1]`, zeroes `[E0 .. Ein2 + 10 - 1]` (leaving `[E0 .. mid - 1]`
all zero), and zeroes the `M_rst + 1` initial local-frame slots at the top of memory. -/
private def glueResetForRetry {w₀ : ℕ} (M_rst : ℕ) : CFrag w₀ :=
  let prepCopy : CFrag w₀ := seqList
    [ ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2, ciLoad 3 9 ]
  let prepZero : CFrag w₀ := seqList
    [ ciLoad 3 9, ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 10, ciOp .add hAdd 1 1 2 ]
  (((((prepCopy.thenDo copyDirectToStaged).thenDo prepZero).thenDo zeroStagedRange).thenDo
    (CFrag.single (ciConst 0 1))).thenDo (zeroDown M_rst)).thenDo restoreLow10

private theorem glueResetForRetry_runs {w₀ w M_rst E0 Ein2 : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (pos : ℕ)
    (hM : M_rst < 2 ^ w₀) (hE0 : 3 ≤ E0) (hEin2 : 3 ≤ Ein2)
    (hBound : E0 + Ein2 + 30 < 2 ^ (w - 2))
    (hMemB : M_rst + 30 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w)) (orig : ℕ → BitVec w)
    (hOrigHdr : orig 0 = BitVec.ofNat w 1 ∧ orig 1 = BitVec.ofNat w w ∧ orig 2 = BitVec.ofNat w 0)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1))
    (hr9 : t.read (BitVec.ofNat w 9) = BitVec.ofNat w (2 ^ (w - 1)))
    (hTail : ∀ i, Ein2 + 10 ≤ i → i < 2 ^ (w - 1) → t.read (BitVec.ofNat w i) = 0)
    (hMidE0 : t.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0)
    (hMidEin2 : t.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Ein2)
    (hBackup : ∀ i < E0, t.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = orig i) :
    ∃ t' k, k ≤ 25 * E0 + 25 * Ein2 + 5 * M_rst + 400 ∧
      (glueResetForRetry (w₀ := w₀) M_rst).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      (∀ i < E0, t'.read (BitVec.ofNat w i) = orig i) ∧
      (∀ i, E0 ≤ i → i < 2 ^ (w - 1) → t'.read (BitVec.ofNat w i) = 0) ∧
      t'.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0 ∧
      (∀ i < E0, t'.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = orig i) ∧
      (∀ a ≤ M_rst, t'.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := nat_pow_succ_sub (by omega)
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := nat_pow_succ_sub (by omega)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  -- Step 1: prepCopy + copyDirectToStaged
  let p1 := t.write (BitVec.ofNat w 0) (BitVec.ofNat w 0)
  let p2 := p1.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let p3 := p2.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  let p4 := p3.write (BitVec.ofNat w 3) (BitVec.ofNat w E0)
  have hp1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 0)) ⟨t, pos⟩ = (some true, ⟨p1, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 0 (by omega)) _ _ _
  have hp2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨p1, pos⟩ = (some true, ⟨p2, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hp3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨p2, pos⟩ = (some true, ⟨p3, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [hr9, bv_add]
  have hp4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 3 9)) ⟨p3, pos⟩ = (some true, ⟨p4, pos⟩) := by
    rw [exec_load h (hsm 3 (by omega)) (hsm 9 (by omega))]
    dsimp only [p4, p3, p2, p1]; tape_peel; rw [hr9]; tape_peel; rw [hMidE0]
  have hprepCopy : (seqList (w₀ := w₀) [ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2,
      ciLoad 3 9]).Runs h ω ⟨t, pos⟩ ⟨p4, pos⟩ 4 :=
    runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 <| runs_seqCons hp4 (runs_seqNil _)
  obtain ⟨t1, k1, hk1, h1, _, _, _, h1r8, h1r9, h1cp, h1co, h1hi⟩ :=
    copyDirectToStaged_runs (srcBase := mid + 3) (dstBase := 0) (count := E0) hw₀ h ω
      (by omega) (by omega) (by omega) p4 pos
      (by dsimp only [p4, p3, p2, p1]; tape_peel)
      (by dsimp only [p4, p3]; tape_peel)
      (by dsimp only [p4]; tape_peel)
      (by dsimp only [p4, p3, p2, p1]; tape_peel; exact hr8)
  have hp4_bk : ∀ i < E0, p4.read (BitVec.ofNat w (mid + 3 + i)) = orig i := fun i hi => by
    dsimp only [p4, p3, p2, p1]; tape_peel; exact hBackup i hi
  have ht1_orig : ∀ i < E0, staged w t1 i = orig i := fun i hi => by
    rw [show i = 0 + i by omega, h1cp i hi, hp4_bk i hi]; simp
  have ht1_r9 : t1.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h1r9]; dsimp only [p4, p3, p2, p1]; tape_peel; exact hr9
  have ht1_hi_t : ∀ c, max 10 E0 ≤ c → c < 2 ^ w - 20 →
      t1.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c) := fun c hc1 hc2 => by
    have h1eq := h1co c hc2 (Or.inr (by omega))
    simp only [staged, show ¬ c < 10 by omega, ↓reduceIte] at h1eq
    rw [h1eq]; dsimp only [p4, p3, p2, p1]; tape_peel
  -- Step 2: prepZero + zeroStagedRange
  let q1 := t1.write (BitVec.ofNat w 3) (BitVec.ofNat w E0)
  let q2 := q1.write (BitVec.ofNat w 1) (BitVec.ofNat w 2)
  let q3 := q2.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 2))
  let q4 := q3.write (BitVec.ofNat w 1) (BitVec.ofNat w Ein2)
  let q5 := q4.write (BitVec.ofNat w 2) (BitVec.ofNat w 10)
  let q6 := q5.write (BitVec.ofNat w 1) (BitVec.ofNat w (Ein2 + 10))
  have hq1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 3 9)) ⟨t1, pos⟩ = (some true, ⟨q1, pos⟩) := by
    rw [exec_load h (hsm 3 (by omega)) (hsm 9 (by omega)), ht1_r9, ht1_hi_t mid (by omega) (by omega), hMidE0]
  have hq2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 2)) ⟨q1, pos⟩ = (some true, ⟨q2, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 2 (by omega)) _ _ _
  have hq3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨q2, pos⟩ = (some true, ⟨q3, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [q3, q2, q1]; tape_peel; rw [ht1_r9, bv_add]
  have hq4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨q3, pos⟩ = (some true, ⟨q4, pos⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
    dsimp only [q4, q3, q2, q1]; tape_peel; rw [ht1_hi_t (mid + 2) (by omega) (by omega), hMidEin2]
  have hq5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 10)) ⟨q4, pos⟩ = (some true, ⟨q5, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 10 (by omega)) _ _ _
  have hq6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 2)) ⟨q5, pos⟩ = (some true, ⟨q6, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 2 (by omega))]
    dsimp only [q6, q5, q4]; tape_peel; rw [bv_add]
  have hprepZero : (seqList (w₀ := w₀) [ciLoad 3 9, ciConst 1 2, ciOp .add hAdd 1 9 1,
      ciLoad 1 1, ciConst 2 10, ciOp .add hAdd 1 1 2]).Runs h ω ⟨t1, pos⟩ ⟨q6, pos⟩ 6 :=
    runs_seqCons hq1 <| runs_seqCons hq2 <| runs_seqCons hq3 <| runs_seqCons hq4 <|
      runs_seqCons hq5 <| runs_seqCons hq6 (runs_seqNil _)
  obtain ⟨t2, k2, hk2, h2, _, h2r8, h2r9, h2z, h2o, h2hi⟩ :=
    zeroStagedRange_runs (dst := E0) (limit := Ein2 + 10) hw₀ h ω (by omega) (by omega) q6 pos
      (by dsimp only [q6]; tape_peel)
      (by dsimp only [q6, q5, q4, q3, q2, q1]; tape_peel)
      (by dsimp only [q6, q5, q4, q3, q2, q1]; tape_peel; exact h1r8)
  have hq6_st : ∀ b < 2 ^ w - 20, staged w q6 b = staged w t1 b := fun b hb => by
    by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]; dsimp only [q6, q5, q4, q3, q2, q1]; tape_peel
    · simp only [staged, hb10, ↓reduceIte]; dsimp only [q6, q5, q4, q3, q2, q1]; tape_peel
  have ht2_r9 : t2.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h2r9]; dsimp only [q6, q5, q4, q3, q2, q1]; tape_peel; exact ht1_r9
  have ht2_mid : ∀ c, mid ≤ c → c < 2 ^ w - 20 →
      t2.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c) := fun c hc1 hc2 => by
    rw [h2hi c (by omega) (by omega) hc2]
    dsimp only [q6, q5, q4, q3, q2, q1]; tape_peel; exact ht1_hi_t c (by omega) hc2
  -- Step 3: `ciConst 0 1` + `zeroDown M_rst`
  let t3 := t2.write (BitVec.ofNat w 0) (BitVec.ofNat w 1)
  have h3 : (CFrag.single (ciConst (w₀ := w₀) 0 1)).Runs h ω ⟨t2, pos⟩ ⟨t3, pos⟩ 1 :=
    CFrag.runs_single (exec_const h (hsm 0 (by omega)) (hsm 1 (by omega)) _ _ _)
  have h3r0 : t3.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 := by dsimp only [t3]; tape_peel
  have h3r8 : t3.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) := by
    dsimp only [t3]; tape_peel; exact h2r8
  have h3st : ∀ b < 2 ^ w - 20, staged w t3 b = staged w t2 b := fun b hb => by
    by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]; dsimp only [t3]; tape_peel
    · simp only [staged, hb10, ↓reduceIte]; dsimp only [t3]; tape_peel
  obtain ⟨t4, k4, hk4, h4, h4r8, h4zd, h4lo, h4top⟩ :=
    zeroDown_runs (mult := M_rst) (n := 1) hw₀ h ω hM (by omega) t3 pos h3r0 h3r8
  have ht4_st : ∀ b < 2 ^ w - 21 - M_rst, staged w t4 b = staged w t2 b := by
    intro b hb; by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]
      have := h4top (10 + b) (by omega)
      rw [show 2 ^ w - 1 - (10 + b) = 2 ^ w - 11 - b by omega] at this
      rw [this]; simpa [staged, hb10] using h3st b (by omega)
    · simp only [staged, hb10, ↓reduceIte]
      rw [h4lo b (by omega) (by omega)]; simpa [staged, hb10] using h3st b (by omega)
  have ht4_s0 : t4.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 := by
    have h0 : staged w t4 0 = BitVec.ofNat w 1 := by
      rw [ht4_st 0 (by omega), h2o 0 (by omega) (Or.inl (by omega)), hq6_st 0 (by omega),
        ht1_orig 0 (by omega), hOrigHdr.1]
    simpa only [staged, show (0 : ℕ) < 10 by omega, ↓reduceIte, Nat.sub_zero] using h0
  have ht4_s2 : t4.read (BitVec.ofNat w (2 ^ w - 13)) = BitVec.ofNat w 0 := by
    have h2' : staged w t4 2 = BitVec.ofNat w 0 := by
      rw [ht4_st 2 (by omega), h2o 2 (by omega) (Or.inl (by omega)), hq6_st 2 (by omega),
        ht1_orig 2 (by omega), hOrigHdr.2.2]
    have h13 : 2 ^ w - 11 - 2 = 2 ^ w - 13 := by omega
    simpa only [staged, show (2 : ℕ) < 10 by omega, ↓reduceIte, h13] using h2'
  obtain ⟨t5, k5, hk5, h5, h5lo, _⟩ := restoreLow10_runs hw₀ h ω t4 pos h4r8 ht4_s0 ht4_s2
  have hfull := (((((hprepCopy.thenDo h1).thenDo hprepZero).thenDo h2).thenDo h3).thenDo h4).thenDo h5
  have ht5_st : ∀ b < 2 ^ w - 21 - M_rst, t5.read (BitVec.ofNat w b) = staged w t2 b :=
    fun b hb => (h5lo b (by omega)).trans (ht4_st b hb)
  refine ⟨t5, (((((4 + k1) + 6) + k2) + 1) + k4) + k5,
    by simp only [Nat.mul_one] at hk4; omega, hfull, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [ht5_st i (by omega), h2o i (by omega) (Or.inl hi), hq6_st i (by omega), ht1_orig i hi]
  · intro i hi1 hi2
    rw [ht5_st i (by omega)]
    by_cases hlt : i < Ein2 + 10
    · exact h2z i hi1 hlt
    · rw [h2o i (by omega) (Or.inr (by omega)), hq6_st i (by omega)]
      have h10 : ¬ i < 10 := by omega
      have hco := h1co i (by omega) (Or.inr (by omega))
      simp only [staged, h10, ↓reduceIte] at hco ⊢
      rw [hco]
      dsimp only [p4, p3, p2, p1]; tape_peel
      exact hTail i (by omega) hi2
  · rw [ht5_st mid (by omega)]
    have hmid_eq := ht2_mid mid (le_refl _) (by omega)
    simp only [staged, show ¬ mid < 10 by omega, ↓reduceIte]
    rw [hmid_eq, hMidE0]
  · intro i hi
    rw [ht5_st (mid + 3 + i) (by omega)]
    have hbk_eq := ht2_mid (mid + 3 + i) (by omega) (by omega)
    simp only [staged, show ¬ mid + 3 + i < 10 by omega, ↓reduceIte]
    rw [hbk_eq, hBackup i hi]
  · intro a ha
    rw [h5lo _ (by omega)]
    simp only [staged, show ¬ 2 ^ w - 1 - (20 + a) < 10 by omega, ↓reduceIte]
    exact h4zd a (by simpa using ha)

/-- `run_nat_stage` generalized so only the `6 * initFrame` initial local-frame slots at the top
of memory need to be zero (independent of `maxMem` and runtime). -/
private theorem run_nat_stage_mem {w₀ w W maxMem maxTape : ℕ} (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (prog : Prog) (hwf : prog.wf) (hsup : (compileNat (compileBlock prog)).supported chanOps)
    (hw₀ : natProgWidth (compileNat (compileBlock prog)) ≤ w₀)
    {inS outS : List ℕ} {k : ℕ} {st : State}
    (hW1 : 1 ≤ W) (hW : W ≤ 2 ^ w)
    (hExec : Exec prog.procs W prog.main ⟨Env.empty, [], inS, []⟩ st k) (hInEmpty : st.inStream = []) (hOutEq : st.outStream = outS)
    {kb : ℕ} (hkb : kb = compileBlockStepFactor prog * k + 1)
    (hTape3 : 3 + 3 * inS.length + 3 * kb + 3 * k + 4 ≤ maxTape)
    (hTape20 : 20 ≤ maxTape)
    (hMem : compileNatMaxMem (compileBlock prog) kb ≤ maxMem)
    (hConst : natProgMaxConst (compileNat (compileBlock prog)) < 2 ^ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    (pt0 : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hHdr : pt0.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      pt0.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      pt0.read (BitVec.ofNat w 2) = BitVec.ofNat w 0)
    (hInPkt : ∀ i (hi : i < inS.length),
      pt0.read (BitVec.ofNat w (3 + 3 * i)) = BitVec.ofNat w 1 ∧
      pt0.read (BitVec.ofNat w (3 + 3 * i + 1)) = BitVec.ofNat w inS[i] ∧
      pt0.read (BitVec.ofNat w (3 + 3 * i + 2)) = BitVec.ofNat w 0)
    (hInLt : ∀ v ∈ inS, v < 2 ^ w)
    (hTail0 : ∀ i, 3 + 3 * inS.length ≤ i → i < maxTape → pt0.read (BitVec.ofNat w i) = 0)
    (hMem0 : ∀ a ≤ 6 * (compileBlock prog).initFrame + 5,
      pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) :
    let bp := compileBlock prog
    let np := compileNat bp
    let A := compileBlockStepFactor prog
    let S := compileNatStepFactor bp
    ∃ ptF steps,
      steps ≤ (6 * (S * (A + 1)) + 901) * (k + 1) ∧
      (CFrag.ofNatProg np hsup hw₀).Runs h ω ⟨pt0, pos⟩ ⟨ptF, pos⟩ steps ∧
      (∀ i < 3 + 3 * inS.length, ptF.read (BitVec.ofNat w i) = pt0.read (BitVec.ofNat w i)) ∧
      (∀ j (hj : j < outS.length),
        ptF.read (BitVec.ofNat w (3 + 3 * inS.length + 3 * j)) = BitVec.ofNat w 1 ∧
        ptF.read (BitVec.ofNat w (3 + 3 * inS.length + 3 * j + 1)) = BitVec.ofNat w outS[j] ∧
        ptF.read (BitVec.ofNat w (3 + 3 * inS.length + 3 * j + 2)) = BitVec.ofNat w 0) ∧
      (∀ i, 3 + 3 * inS.length + 3 * outS.length ≤ i → i < maxTape →
        ptF.read (BitVec.ofNat w i) = 0) ∧
      (∀ i, maxTape ≤ i → 20 ≤ i → i + 20 + maxMem < 2 ^ w - 1 →
        ptF.read (BitVec.ofNat w i) = pt0.read (BitVec.ofNat w i)) := by
  intro bp np A S
  have hw6 : 6 ≤ natProgWidth np := natProgWidth_ge_six np
  have hw1 : 1 ≤ w := by have := le_trans hw6 (le_trans hw₀ h); omega
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨bf, kb0, br, hkb0, _, hbi, hbo⟩ := compileBlock_sound hwf hExec
  have hkb_le : kb0 ≤ kb := by rw [hkb]; exact hkb0
  let initTape : ℕ → ℕ := fun i => (pt0.read (BitVec.ofNat w i)).toNat
  let initMem : ℕ → ℕ := fun a => (pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a)))).toNat
  have hInitHdr : initTape 0 = 1 ∧ initTape 1 = w ∧ initTape 2 = 0 := by
    simp only [initTape, hHdr.1, hHdr.2.1, hHdr.2.2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hwlt, Nat.zero_mod, and_self]
  have hInitPkt : ∀ i (hi : i < inS.length),
      initTape (3 + 3 * i) = 1 ∧ initTape (3 + 3 * i + 1) = inS[i] ∧ initTape (3 + 3 * i + 2) = 0 := by
    intro i hi
    obtain ⟨a0, a1, a2⟩ := hInPkt i hi
    have hv := hInLt _ (List.getElem_mem hi)
    simp only [initTape, a0, a1, a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
      Nat.mod_eq_of_lt hv, Nat.zero_mod, and_self]
  have hInitMem : ∀ a ≤ 6 * bp.initFrame + 5, initMem a = 0 := fun a ha => by
    simp only [initMem, hMem0 a ha]; rfl
  have hPtTape : ∀ i < maxTape, pt0.read (BitVec.ofNat w i) = BitVec.ofNat w (initTape i) :=
    fun i _ => by simp [initTape]
  have hPtMem : ∀ a < maxMem, pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = BitVec.ofNat w (initMem a) :=
    fun a _ => by simp [initMem]
  obtain ⟨_, hF, hframe⟩ := compileBlock_wfFrame prog hwf
  have hMem0' : compileNatMaxMem bp kb0 ≤ maxMem :=
    (by unfold compileNatMaxMem; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hkb_le) _ :
      compileNatMaxMem bp kb0 ≤ compileNatMaxMem bp kb).trans hMem
  obtain ⟨nf, kn, nr, hkn, _, hpre, hpost, htail⟩ :=
    compileNat_sound_mem bp hF hframe (compileBlock_targets_lt prog hwf)
      (compileBlock_retTable_lt prog) hW1 br initTape initMem hInitPkt hInitMem hW
      (by omega : maxMem ≤ 2 ^ w) (by omega : maxTape ≤ 2 ^ w) hConst hMem0' (by omega)
  obtain ⟨steps, ptF, hsteps, hrun, hfinal, hframeMid⟩ :=
    compileProgram_sound_frame_mem chanOps np hsup (le_trans hw₀ h) (by omega) (hW1.trans hW) le_rfl
      hBound initTape initMem hInitHdr pt0 hPtTape (fun _ h1 h2 => by omega) hPtMem nr
  obtain ⟨kC, hkC, hCrun⟩ := CFrag.ofNatProg_runs np hsup hw₀ hrun
  rw [hbi, hInEmpty, List.length_nil, Nat.sub_zero] at hpre hpost htail
  rw [hbo, hOutEq] at hpost htail
  have hk_step : kC ≤ (6 * (S * (A + 1)) + 901) * (k + 1) := by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hkb1 : kb0 ≤ (A + 1) * (k + 1) := by
      have : A * k + 1 ≤ (A + 1) * (k + 1) := by nlinarith
      exact hkb0.trans this
    have hS : S * kb0 ≤ S * (A + 1) * (k + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S hkb1
    have hkn' : kn ≤ S * (A + 1) * (k + 1) + 100 := hkn.trans (Nat.add_le_add_right hS 100)
    have hst : steps ≤ 6 * (S * (A + 1) * (k + 1)) + 900 := by omega
    have hfinal_le : 6 * (S * (A + 1) * (k + 1)) + 901 ≤ (6 * (S * (A + 1)) + 901) * (k + 1) := by
      nlinarith
    omega
  refine ⟨ptF, kC, hk_step, hCrun, ?_, ?_, ?_, hframeMid⟩
  · intro i hi
    rw [hfinal i (by omega), hpre i hi, ← hPtTape i (by omega)]
  · intro j hj
    have houtLen : outS.length ≤ k := by
      have := hExec.outStream_le; rw [hOutEq] at this
      simp only [List.length_nil, Nat.zero_add] at this; exact this
    obtain ⟨o0, o1, o2⟩ := hpost j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [hfinal _ (by omega), o0]
    · rw [hfinal _ (by omega), o1]
    · rw [hfinal _ (by omega), o2]
  · intro i hi1 hi2
    rw [hfinal i hi2]
    rcases htail i hi1 with hEq | hZ
    · rw [hEq, ← hPtTape i hi2, hTail0 i (by omega) hi2]
    · rw [hZ]; rfl

/-! ## 3. Las Vegas Retry-Loop Assembly and Soundness -/

/-- One attempt (`pre → gluePrepSolver → solver → gluePrepPost → post`). -/
def attemptFrag (pre solver post : Prog)
    (hPre : (compileNat (compileBlock pre)).supported chanOps)
    (hSol : (compileNat (compileBlock solver)).supported chanOps)
    (hPost : (compileNat (compileBlock post)).supported chanOps)
    (M_pre M_post : ℕ) : CFrag (pipelineWidth pre solver post M_pre M_post) :=
  let w₀ := pipelineWidth pre solver post M_pre M_post
  have hwPre : natProgWidth (compileNat (compileBlock pre)) ≤ w₀ :=
    pipelineWidth_pre_le pre solver post M_pre M_post
  have hwSol : natProgWidth (compileNat (compileBlock solver)) ≤ w₀ :=
    pipelineWidth_sol_le pre solver post M_pre M_post
  have hwPost : natProgWidth (compileNat (compileBlock post)) ≤ w₀ :=
    pipelineWidth_post_le pre solver post M_pre M_post
  ((((CFrag.ofNatProg _ hPre hwPre).thenDo (gluePrepSolver (w₀ := w₀) M_pre)).thenDo
    (CFrag.ofNatProg _ hSol hwSol)).thenDo (gluePrepPost (w₀ := w₀) M_post)).thenDo
      (CFrag.ofNatProg _ hPost hwPost)

/-- Las Vegas retry-loop `CFrag`: backs up input, runs attempts until `post` returns `some y`,
then strips the `Option` tag and writes `y` to the output tape. -/
def lasVegasFrag (pre solver post : Prog)
    (hPre : (compileNat (compileBlock pre)).supported chanOps)
    (hSol : (compileNat (compileBlock solver)).supported chanOps)
    (hPost : (compileNat (compileBlock post)).supported chanOps)
    (M_pre M_post : ℕ) : CFrag (pipelineWidth pre solver post M_pre M_post) :=
  let w₀ := pipelineWidth pre solver post M_pre M_post
  let att := attemptFrag pre solver post hPre hSol hPost M_pre M_post
  let init := (glueBackup (w₀ := w₀)).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
  let body := (glueResetForRetry (w₀ := w₀) M_pre).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
  init.thenDo ((CFrag.loopUntil (ciEq (w₀ := w₀) 0 2) body).thenDo (glueFinishStrip1 (w₀ := w₀)))

private theorem encode_option_none {α : Type*} [Code α ℕ] :
    Code.encode (Value := ℕ) (none : Option α) = [0] := rfl

private theorem encode_option_some {α : Type*} [Code α ℕ] (a : α) :
    Code.encode (Value := ℕ) (some a) = 1 :: Code.encode (Value := ℕ) a := by
  change Code.encode (Value := ℕ) ([a] : List α) = _
  change [1] ++ (Code.encode (Value := ℕ) a ++ []) = _
  simp

private theorem citer_arith (w₀ scale MPre MPost C_pre C_sol C_post cPre cPost : ℕ) :
    let Citer := 3000 + 20 * w₀ + 20 * scale + 12 * MPre * (w₀ + scale) +
      (C_pre + 600 + 25 * MPre) * (cPre + 2) + 2 * C_sol +
      (C_post + 600 + 25 * MPost) * (2 * cPost + 2)
    let A_b := Citer - 1000 - 25 * MPre - 240 * cPost - 350
    (C_pre * (cPre + 1) + (5 * MPre * 3 + 5 * MPre * (w₀ + scale) + 120 * cPre + 520) +
      2 * C_sol + (5 * MPost * 6 + 75 * cPre + 750) + C_post * (2 * cPost + 1) + 150 ≤ A_b) ∧
    (A_b + (240 * cPost + 350) + 1 ≤ Citer - 500) ∧
    (A_b + (5 * MPre + 700) + 1 ≤ Citer) ∧
    (400 + (Citer - 500) + 1 ≤ Citer) := by
  intro Citer A_b
  have e1 : (C_pre + 600 + 25 * MPre) * (cPre + 2) =
      C_pre * cPre + 2 * C_pre + 600 * cPre + 1200 + 25 * MPre * cPre + 50 * MPre := by ring
  have e2 : (C_post + 600 + 25 * MPost) * (2 * cPost + 2) =
      2 * (C_post * cPost) + 2 * C_post + 1200 * cPost + 1200 + 50 * MPost * cPost + 50 * MPost := by ring
  have e3 : C_pre * (cPre + 1) = C_pre * cPre + C_pre := by ring
  have e4 : C_post * (2 * cPost + 1) = 2 * (C_post * cPost) + C_post := by ring
  have e5 : 5 * MPre * 3 = 15 * MPre := by ring
  have e6 : 5 * MPost * 6 = 30 * MPost := by ring
  have e7 : 5 * MPre * (w₀ + scale) ≤ 12 * MPre * (w₀ + scale) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  dsimp only [A_b, Citer]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem lasVegas_loop_driver
    {Input Output : Type*}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)]
    {w₀ w scale MPre Citer A_b R_b F_b bx rx : ℕ}
    (hw₀20 : 20 ≤ w₀) (hw_ge_w0 : w₀ ≤ w) (hbx1 : 1 ≤ bx) (hT_pos : 1 ≤ Citer * bx)
    (hAF : A_b + F_b + 1 ≤ Citer - 500)
    (hAR : A_b + R_b + 1 ≤ Citer)
    (hBF : 400 + (Citer - 500) + 1 ≤ Citer)
    (att : CFrag w₀)
    (x : Input)
    (hw_def :
      let initFrag := (glueBackup (w₀ := w₀)).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
      let bodyFrag := (glueResetForRetry (w₀ := w₀) MPre).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
      let frag := initFrag.thenDo ((CFrag.loopUntil (ciEq (w₀ := w₀) 0 2) bodyFrag).thenDo
        (glueFinishStrip1 (w₀ := w₀)))
      letI : Fintype frag.PC := frag.finite
      ({ width := w₀, program := frag.toProgram,
         wordBits := fun i => scale * TDMachine.logInputSize i } :
        TDAlgorithm CInstr (Option frag.PC) Input Output).wordSize x = w)
    (LVInv : Tape (BitVec w) (BitVec w) → Prop)
    (pubOut : (Fin rx → Fin 2) → Option Output)
    (spec : IOSpec Input Output)
    (bad : (Fin rx → Fin 2) → Prop) [DecidablePred bad]
    (hSome : ∀ b, ¬ bad b → pubOut b ≠ none)
    (hSound : ∀ b y, pubOut b = some y → spec.valid x y)
    (hFailHalf : ((Finset.univ.filter (fun b : Fin rx → Fin 2 => bad b)).card : ℚ) /
      2 ^ rx ≤ (1 / 2 : ℚ))
    (hBackup_step : ∀ ω, ∃ t1 k1,
      k1 ≤ 400 * bx ∧
      (glueBackup (w₀ := w₀)).Runs hw_ge_w0 ω ⟨TapeBridge.initial w x, 0⟩ ⟨t1, 0⟩ k1 ∧
      LVInv t1)
    (hAttempt : ∀ (ω : ℕ → ℕ → Bool) (pos : ℕ) (t : Tape (BitVec w) (BitVec w)),
      LVInv t →
      ∃ tChk kAtt,
        kAtt ≤ A_b * bx ∧
        (att.thenDo (glueCheckTag (w₀ := w₀))).Runs hw_ge_w0 ω ⟨t, pos⟩ ⟨tChk, pos + rx⟩ kAtt ∧
        tChk.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 ∧
        tChk.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        tChk.read (BitVec.ofNat w 9) = BitVec.ofNat w (2 ^ (w - 1)) ∧
        match pubOut (extractBitsAt pos rx ω) with
        | none =>
          tChk.read (BitVec.ofNat w 0) = BitVec.ofNat w 0 ∧
          ∃ tNext kRst,
            kRst ≤ R_b * bx ∧
            (glueResetForRetry (w₀ := w₀) MPre).Runs hw_ge_w0 ω ⟨tChk, pos + rx⟩ ⟨tNext, pos + rx⟩ kRst ∧
            LVInv tNext
        | some y =>
          tChk.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
          ∃ tFin kFin,
            kFin ≤ F_b * bx ∧
            (glueFinishStrip1 (w₀ := w₀)).Runs hw_ge_w0 ω ⟨tChk, pos + rx⟩ ⟨tFin, pos + rx⟩ kFin ∧
            (TapeCoding.standard (Input := ℕ × Input) (Output := Output)).decode tFin = y) :
    let initFrag := (glueBackup (w₀ := w₀)).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
    let bodyFrag := (glueResetForRetry (w₀ := w₀) MPre).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
    let frag := initFrag.thenDo ((CFrag.loopUntil (ciEq (w₀ := w₀) 0 2) bodyFrag).thenDo
      (glueFinishStrip1 (w₀ := w₀)))
    letI : Fintype frag.PC := frag.finite
    let trace := Runnable.run
      ({ width := w₀, program := frag.toProgram,
         wordBits := fun i => scale * TDMachine.logInputSize i } :
        TDAlgorithm CInstr (Option frag.PC) Input Output)
      TDWordRAM.withDivision.withWordChannel
    (∀ (ω : ℕ → ℕ → Bool) (output : Output), trace.Outputs (x, ω) output → spec.valid x output) ∧
    (∀ k : ℕ, MeasurableSet {ω | trace.HaltsWithin (x, ω) k}) ∧
    (∑' k : ℕ, uniformWordStream {ω | ¬ trace.HaltsWithin (x, ω) k}) ≤
      ENNReal.ofReal ((3 * Citer * bx : ℕ) : ℝ) := by
  intro initFrag bodyFrag frag trace
  letI : Fintype frag.PC := frag.finite
  let pt0 := TapeBridge.initial w x
  let T : ℕ := Citer * bx
  have hw20 : 20 ≤ w := le_trans hw₀20 hw_ge_w0
  have h1ltW : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h01ne : BitVec.ofNat w 0 ≠ BitVec.ofNat w 1 := bv_ne (by omega) h1ltW (by decide)
  have hAF_bx : A_b * bx + F_b * bx + bx ≤ (Citer - 500) * bx := by
    calc A_b * bx + F_b * bx + bx = (A_b + F_b + 1) * bx := by ring
      _ ≤ (Citer - 500) * bx := Nat.mul_le_mul_right bx hAF
  have hAR_bx : A_b * bx + R_b * bx + bx ≤ Citer * bx := by
    calc A_b * bx + R_b * bx + bx = (A_b + R_b + 1) * bx := by ring
      _ ≤ Citer * bx := Nat.mul_le_mul_right bx hAR
  have hBF_bx : 400 * bx + (Citer - 500) * bx + bx ≤ Citer * bx := by
    calc 400 * bx + (Citer - 500) * bx + bx = (400 + (Citer - 500) + 1) * bx := by ring
      _ ≤ Citer * bx := Nat.mul_le_mul_right bx hBF
  have hHaltsAt : ∀ (ω : ℕ → ℕ → Bool) (J : ℕ) (y : Output),
      (∀ j < J, pubOut (extractBitsAt (j * rx) rx ω) = none) →
      pubOut (extractBitsAt (J * rx) rx ω) = some y →
      (∀ k, (J + 1) * T ≤ k → trace.HaltsWithin (x, ω) k) ∧
      (∀ out, trace.Outputs (x, ω) out ↔ out = y) := by
    intro ω J y hFailBefore hSuccJ
    obtain ⟨t1, k1, hk1, hR1, hInv1⟩ := hBackup_step ω
    have hLoop : ∀ (rem j : ℕ) (t : Tape (BitVec w) (BitVec w)),
        j + rem = J → LVInv t →
        ∃ tChk kA tExit kLoop tFin kFin,
          kA ≤ A_b * bx ∧
          (att.thenDo (glueCheckTag (w₀ := w₀))).Runs hw_ge_w0 ω ⟨t, j * rx⟩ ⟨tChk, (j + 1) * rx⟩ kA ∧
          (CFrag.loopUntil (ciEq (w₀ := w₀) 0 2) bodyFrag).Runs
            hw_ge_w0 ω ⟨tChk, (j + 1) * rx⟩ ⟨tExit, (J + 1) * rx⟩ kLoop ∧
          (glueFinishStrip1 (w₀ := w₀)).Runs
            hw_ge_w0 ω ⟨tExit, (J + 1) * rx⟩ ⟨tFin, (J + 1) * rx⟩ kFin ∧
          kA + kLoop + kFin ≤ rem * T + (Citer - 500) * bx ∧
          (TapeCoding.standard (Input := ℕ × Input) (Output := Output)).decode tFin = y := by
      intro rem
      induction rem with
      | zero =>
        intro j t hj hInv
        have hjJ : J = j := by omega
        rcases hjJ with rfl
        obtain ⟨tChk, kA, hkA, hRA, hChk2, _, _, hCase⟩ := hAttempt ω (J * rx) t hInv
        rw [hSuccJ] at hCase
        obtain ⟨hChk0, tFin, kFin, hkFin, hRFin, hDec⟩ := hCase
        have hposEq : J * rx + rx = (J + 1) * rx := by ring
        rw [hposEq] at hRA hRFin
        have htestT : (cSem w ω).exec (liftCInstr hw_ge_w0 (ciEq (w₀ := w₀) 0 2)) ⟨tChk, (J + 1) * rx⟩ =
            (some true, ⟨tChk, (J + 1) * rx⟩) := by
          rw [exec_eq hw_ge_w0 (small_lt_w0 hw₀20 (by omega)) (small_lt_w0 hw₀20 (by omega)), hChk0, hChk2]; simp
        have hStop := CFrag.loopUntil_stop (body := bodyFrag) htestT
        refine ⟨tChk, kA, tChk, 1, tFin, kFin, hkA, hRA, hStop, hRFin, ?_, hDec⟩
        omega
      | succ rem ih =>
        intro j t hj hInv
        obtain ⟨tChk, kA, hkA, hRA, hChk2, _, _, hCase⟩ := hAttempt ω (j * rx) t hInv
        rw [hFailBefore j (by omega)] at hCase
        obtain ⟨hChk0, tNext, kRst, hkRst, hRRst, hInvNext⟩ := hCase
        have hposEq : j * rx + rx = (j + 1) * rx := by ring
        rw [hposEq] at hRA hRRst
        obtain ⟨tChk', kA', tExit, kLoop', tFin, kFin, hkA', hRA', hRL', hRFin', hStep', hDec⟩ :=
          ih (j + 1) tNext (by omega) hInvNext
        have htestF : (cSem w ω).exec (liftCInstr hw_ge_w0 (ciEq (w₀ := w₀) 0 2)) ⟨tChk, (j + 1) * rx⟩ =
            (some false, ⟨tChk, (j + 1) * rx⟩) := by
          rw [exec_eq hw_ge_w0 (small_lt_w0 hw₀20 (by omega)) (small_lt_w0 hw₀20 (by omega)), hChk0, hChk2]
          simp [h01ne]
        have hBodyRun : bodyFrag.Runs hw_ge_w0 ω ⟨tChk, (j + 1) * rx⟩ ⟨tChk', (j + 1 + 1) * rx⟩ (kRst + kA') :=
          hRRst.thenDo hRA'
        have hLoopRun := CFrag.loopUntil_step htestF hBodyRun hRL'
        have hStepNew : kA + (kRst + kA' + kLoop' + 1) + kFin ≤ (rem + 1) * T + (Citer - 500) * bx := by
          have hT_eq : (rem + 1) * T = rem * T + Citer * bx := by dsimp only [T]; ring
          omega
        exact ⟨tChk, kA, tExit, kRst + kA' + kLoop' + 1, tFin, kFin, hkA, hRA, hLoopRun, hRFin', hStepNew, hDec⟩
    obtain ⟨tChk, kA, tExit, kLoop, tFin, kFin, _, hRA, hRL, hRFin, hStep, hDec⟩ :=
      hLoop J 0 t1 (Nat.zero_add J) hInv1
    have hInitRun : initFrag.Runs hw_ge_w0 ω ⟨pt0, 0⟩ ⟨tChk, 1 * rx⟩ (k1 + kA) := by
      have hRA0 : (att.thenDo (glueCheckTag (w₀ := w₀))).Runs hw_ge_w0 ω ⟨t1, 0⟩ ⟨tChk, 1 * rx⟩ kA := by
        simpa only [Nat.zero_mul, Nat.zero_add] using hRA
      exact hR1.thenDo hRA0
    have hAll : frag.Runs hw_ge_w0 ω ⟨pt0, 0⟩ ⟨tFin, (J + 1) * rx⟩ ((k1 + kA) + (kLoop + kFin)) :=
      hInitRun.thenDo (hRL.thenDo hRFin)
    have hTotalLe : (k1 + kA) + (kLoop + kFin) + 1 ≤ (J + 1) * T := by
      have hT_eq : (J + 1) * T = J * T + Citer * bx := by dsimp only [T]; ring
      omega
    have hHaltsFull := CFrag.run_halted_mono (CFrag.Trace.halts hAll) hTotalLe
    have hStatus : trace.status (x, ω) ((J + 1) * T) =
        .halted (ω, ⟨w, ⟨none, ⟨tFin, (J + 1) * rx⟩⟩⟩) :=
      channel_status_of_halts frag.toProgram scale x ω hw_def hw_ge_w0 hHaltsFull
    refine ⟨fun k hk => ⟨_, channel_status_of_halts frag.toProgram scale x ω hw_def hw_ge_w0
      (CFrag.run_halted_mono hHaltsFull hk)⟩, fun out => ⟨?_, ?_⟩⟩
    · rintro ⟨steps', st', hst', rfl⟩
      have hDet := channel_det_of_halts frag.toProgram scale x ω hw_def hw_ge_w0 hHaltsFull hst'
      rw [hDet]; exact hDec
    · rintro rfl
      exact ⟨(J + 1) * T, _, hStatus, hDec⟩
  have hNeverHalts : ∀ (ω : ℕ → ℕ → Bool),
      (∀ j : ℕ, pubOut (extractBitsAt (j * rx) rx ω) = none) →
      ∀ steps, ¬ trace.HaltsWithin (x, ω) steps := by
    intro ω hAllFail steps
    obtain ⟨t1, k1, _, hR1, hInv1⟩ := hBackup_step ω
    obtain ⟨tChk0, kA0, _, hRA0, hChk2_0, _, _, hCase0⟩ := hAttempt ω 0 t1 hInv1
    have hFail0 : pubOut (extractBitsAt 0 rx ω) = none := by
      simpa only [Nat.zero_mul] using hAllFail 0
    rw [hFail0] at hCase0
    obtain ⟨hChk0_0, tNext0, kRst0, _, hRRst0, hInvNext0⟩ := hCase0
    have hInitRun : initFrag.Runs hw_ge_w0 ω ⟨pt0, 0⟩ ⟨tChk0, 1 * rx⟩ (k1 + kA0) := by
      simpa only [Nat.zero_add, Nat.one_mul] using hR1.thenDo hRA0
    have hStartLoop : (frag.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hw_ge_w0)).run
        (cSem w ω) (k1 + kA0) ⟨frag.toProgram.init, ⟨pt0, 0⟩⟩ =
        .running ⟨some (.inr (.inl (.inl ()))), ⟨tChk0, 1 * rx⟩⟩ :=
      trace_run_thenDo_left (g := (CFrag.loopUntil (ciEq (w₀ := w₀) 0 2) bodyFrag).thenDo
        (glueFinishStrip1 (w₀ := w₀))) hInitRun
    have hIter : ∀ n : ℕ, ∃ (S : ℕ) (tChk : Tape (BitVec w) (BitVec w)) (tNext : Tape (BitVec w) (BitVec w)) (kRst : ℕ),
        n ≤ S ∧
        (frag.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hw_ge_w0)).run
          (cSem w ω) S ⟨frag.toProgram.init, ⟨pt0, 0⟩⟩ =
          .running ⟨some (.inr (.inl (.inl ()))), ⟨tChk, (n + 1) * rx⟩⟩ ∧
        tChk.read (BitVec.ofNat w 0) = BitVec.ofNat w 0 ∧
        tChk.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 ∧
        (glueResetForRetry (w₀ := w₀) MPre).Runs hw_ge_w0 ω ⟨tChk, (n + 1) * rx⟩ ⟨tNext, (n + 1) * rx⟩ kRst ∧
        LVInv tNext := by
      intro n
      induction n with
      | zero =>
        exact ⟨k1 + kA0, tChk0, tNext0, kRst0, Nat.zero_le _, by simpa using hStartLoop,
          hChk0_0, hChk2_0, by simpa using hRRst0, hInvNext0⟩
      | succ n ih =>
        obtain ⟨S, tChk, tNext, kRst, hSn, hRunS, hChk0, hChk2, hRRst, hInvNext⟩ := ih
        obtain ⟨tChk', kA', _, hRA', hChk2', _, _, hCase'⟩ := hAttempt ω ((n + 1) * rx) tNext hInvNext
        rw [hAllFail (n + 1)] at hCase'
        obtain ⟨hChk0', tNext', kRst', _, hRRst', hInvNext'⟩ := hCase'
        have hposEq : (n + 1) * rx + rx = (n + 1 + 1) * rx := by ring
        rw [hposEq] at hRA' hRRst'
        have htestF : (cSem w ω).exec (liftCInstr hw_ge_w0 (ciEq (w₀ := w₀) 0 2)) ⟨tChk, (n + 1) * rx⟩ =
            (some false, ⟨tChk, (n + 1) * rx⟩) := by
          rw [exec_eq hw_ge_w0 (small_lt_w0 hw₀20 (by omega)) (small_lt_w0 hw₀20 (by omega)), hChk0, hChk2]
          simp [h01ne]
        have hBodyRun : bodyFrag.Runs hw_ge_w0 ω ⟨tChk, (n + 1) * rx⟩ ⟨tChk', (n + 1 + 1) * rx⟩ (kRst + kA') :=
          hRRst.thenDo hRA'
        have hStepRun := run_loop_iter_false (pre := initFrag) (tail := glueFinishStrip1 (w₀ := w₀)) htestF hBodyRun
        have hRunNext : (frag.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hw_ge_w0)).run
            (cSem w ω) (S + (kRst + kA' + 1)) ⟨frag.toProgram.init, ⟨pt0, 0⟩⟩ =
            .running ⟨some (.inr (.inl (.inl ()))), ⟨tChk', (n + 1 + 1) * rx⟩⟩ :=
          (program_run_add _ _ S (kRst + kA' + 1) hRunS).trans hStepRun
        exact ⟨S + (kRst + kA' + 1), tChk', tNext', kRst', by omega, hRunNext, hChk0', hChk2', hRRst', hInvNext'⟩
    obtain ⟨S, _, _, _, hSge, hRunS, _, _, _, _⟩ := hIter steps
    obtain ⟨s', hs'⟩ := program_run_running_of_le _ _ steps S hSge hRunS
    exact channel_not_haltsWithin_of_running frag.toProgram scale x ω hw_def hw_ge_w0 hs'
  refine ⟨?_, ?_, ?_⟩
  · intro ω out hout
    by_cases hex : ∃ j : ℕ, pubOut (extractBitsAt (j * rx) rx ω) ≠ none
    · classical
      let J := Nat.find hex
      have hJ_ne : pubOut (extractBitsAt (J * rx) rx ω) ≠ none := Nat.find_spec hex
      have hBefore : ∀ j < J, pubOut (extractBitsAt (j * rx) rx ω) = none := fun j hj => by
        by_contra hne; exact Nat.find_min hex hj hne
      cases hpo : pubOut (extractBitsAt (J * rx) rx ω) with
      | none => exact (hJ_ne hpo).elim
      | some y =>
        have hEq := ((hHaltsAt ω J y hBefore hpo).2 out).mp hout
        rw [hEq]
        exact hSound (extractBitsAt (J * rx) rx ω) y hpo
    · push Not at hex
      rcases hout with ⟨steps, st, hst, _⟩
      exact (hNeverHalts ω hex steps ⟨st, hst⟩).elim
  · intro k
    exact channel_haltsWithin_measurable frag.toProgram scale x k
  · have hTail : ∀ n k, (n + 1) * T ≤ k →
        uniformWordStream {ω | ¬ trace.HaltsWithin (x, ω) k} ≤ (2⁻¹ : ENNReal) ^ n := by
      intro n k hk
      have hsub : {ω | ¬ trace.HaltsWithin (x, ω) k} ⊆
          {ω | ∀ j : Fin n, bad (extractBitsAt (j.val * rx) rx ω)} := by
        intro ω hnot j
        by_contra hgood
        have hne : pubOut (extractBitsAt (j.val * rx) rx ω) ≠ none :=
          hSome (extractBitsAt (j.val * rx) rx ω) hgood
        have hex : ∃ m : ℕ, pubOut (extractBitsAt (m * rx) rx ω) ≠ none := ⟨j.val, hne⟩
        classical
        let J := Nat.find hex
        have hJle : J ≤ j.val := Nat.find_min' hex hne
        have hJ_ne : pubOut (extractBitsAt (J * rx) rx ω) ≠ none := Nat.find_spec hex
        have hBefore : ∀ m < J, pubOut (extractBitsAt (m * rx) rx ω) = none := fun m hm => by
          by_contra h; exact Nat.find_min hex hm h
        cases hpo : pubOut (extractBitsAt (J * rx) rx ω) with
        | none => exact (hJ_ne hpo).elim
        | some y =>
          have hJ1 : (J + 1) * T ≤ k :=
            (Nat.mul_le_mul_right T (by omega : J + 1 ≤ n + 1)).trans hk
          exact hnot ((hHaltsAt ω J y hBefore hpo).1 k hJ1)
      have hmono := measure_mono (μ := uniformWordStream) hsub
      have hall := uniformWordStream_allBad_le (n := n) (r := rx) (bad := bad) (p := 1 / 2)
        (by norm_num) hFailHalf
      have hpowEq : ENNReal.ofReal (((1 / 2 : ℚ) : ℝ) ^ n) = (2⁻¹ : ENNReal) ^ n := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        congr 1
        push_cast
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      exact hmono.trans (hall.trans hpowEq.le)
    have hts := tsum_geometric_block_le hT_pos (fun k => prob_le_one) hTail
    simpa only [T, Nat.mul_assoc] using hts

set_option maxHeartbeats 800000 in
-- End-to-end Las Vegas retry-loop compilation proof.
/-- **Las Vegas Solvability via `LasVegasCompile`.**
Upgrades any zero-error 3-stage `AlgoIR` pipeline with failure probability `≤ 1 / 2` into a
`SolvableLasVegasWithin` theorem on `TDWordRAM.withDivision.randomized` with expected running
time `O(budget x)`. -/
theorem solvableLasVegas_of_algoIR
    {Input InnerIn InnerOut Output : Type*}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [WordCodeCompat Input]
    [Code InnerIn ℕ] [∀ w, Code InnerIn (BitVec w)] [WordCodeCompat InnerIn]
    [Code InnerOut ℕ] [∀ w, Code InnerOut (BitVec w)] [WordCodeCompat InnerOut]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)] [WordCodeCompat Output]
    (pre solver post : Prog)
    (hwfPre : pre.wf) (hwfSol : solver.wf) (hwfPost : post.wf)
    (r : Input → ℕ) (innerIn : Input → InnerIn)
    (innerOut : ∀ x, (Fin (r x) → Fin 2) → InnerOut)
    (pubOut : ∀ x, (Fin (r x) → Fin 2) → Option Output)
    (WPre TPre : Input → ℕ) (cPre : ℕ)
    (hWPre1 : ∀ x, 1 ≤ WPre x)
    (hTPreLin : ∀ x, TPre x ≤ cPre * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (hPreExec : ∀ x, ∃ st k,
      Exec pre.procs (WPre x) pre.main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ TPre x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (r x, innerIn x))
    (WSol TSol : Input → ℕ)
    (hWSol1 : ∀ x, 1 ≤ WSol x)
    (hSolExec : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec solver.procs (WSol x) solver.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val), []⟩ st k ∧
      k ≤ TSol x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (innerOut x bits))
    (WPost : Input → ℕ) (cPost : ℕ)
    (hWPost1 : ∀ x, 1 ≤ WPost x)
    (hPostExec : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec post.procs (WPost x) post.main ⟨Env.empty, [], Code.encode (Value := ℕ) (innerOut x bits), []⟩ st k ∧
      k ≤ cPost * ((Code.encode (Value := ℕ) (innerOut x bits)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (pubOut x bits))
    (hPoly : ∃ C d : ℕ, ∀ x,
      WPre x + WSol x + WPost x + TSol x + r x ≤ C * (inputMetric x + 2) ^ d)
    (budget : Input → ℕ)
    (hb : ∀ x, TSol x + (Code.encode (Value := ℕ) x).length + r x +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x)
    (spec : IOSpec Input Output) (p : Input → ℚ)
    (bad : ∀ x, (Fin (r x) → Fin 2) → Prop) [∀ x, DecidablePred (bad x)]
    (hSome : ∀ x b, ¬ bad x b → pubOut x b ≠ none)
    (hSound : ∀ x b y, pubOut x b = some y → spec.valid x y)
    (hFail : ∀ x, ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => bad x b)).card : ℚ) /
      2 ^ r x ≤ p x)
    (hHalf : ∀ x, p x ≤ 1 / 2) :
    ∃ C : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun x => ((C * budget x : ℕ) : ℝ)) := by
  have hSupPre : (compileNat (compileBlock pre)).supported chanOps :=
    compileNat_supported (compileBlock pre) chanOps hLess hAdd hSub (.inr ⟨hMul, hDiv⟩)
  have hSupSol : (compileNat (compileBlock solver)).supported chanOps :=
    compileNat_supported (compileBlock solver) chanOps hLess hAdd hSub (.inr ⟨hMul, hDiv⟩)
  have hSupPost : (compileNat (compileBlock post)).supported chanOps :=
    compileNat_supported (compileBlock post) chanOps hLess hAdd hSub (.inr ⟨hMul, hDiv⟩)
  let bpPre := compileBlock pre
  let bpSol := compileBlock solver
  let bpPost := compileBlock post
  let APre := compileBlockStepFactor pre
  let ASol := compileBlockStepFactor solver
  let APost := compileBlockStepFactor post
  let SPre := compileNatStepFactor bpPre
  let SSol := compileNatStepFactor bpSol
  let SPost := compileNatStepFactor bpPost
  let MPre := max (compileNatMemSlope bpPre * (APre * cPre + 1) + compileNatMemConst bpPre + 2)
    (max (6 * bpPre.initFrame + 5) (6 * bpSol.initFrame + 5))
  let MPost := max (compileNatMemSlope bpPost * (APost * cPost + 1) + compileNatMemConst bpPost + 2)
    (6 * bpPost.initFrame + 5)
  let w₀ := pipelineWidth pre solver post MPre MPost
  let att := attemptFrag pre solver post hSupPre hSupSol hSupPost MPre MPost
  let initFrag := (glueBackup (w₀ := w₀)).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
  let bodyFrag := (glueResetForRetry (w₀ := w₀) MPre).thenDo (att.thenDo (glueCheckTag (w₀ := w₀)))
  let frag := lasVegasFrag pre solver post hSupPre hSupSol hSupPost MPre MPost
  have hfrag_eq : frag = initFrag.thenDo ((CFrag.loopUntil (ciEq (w₀ := w₀) 0 2) bodyFrag).thenDo
      (glueFinishStrip1 (w₀ := w₀))) := rfl
  have hw₀20 : 20 ≤ w₀ := pipelineWidth_ge_20 pre solver post MPre MPost
  have hMPre_lt : MPre < 2 ^ w₀ := pipelineWidth_MPre_lt pre solver post MPre MPost
  have hMPost_lt : MPost < 2 ^ w₀ := pipelineWidth_MPost_lt pre solver post MPre MPost
  obtain ⟨Cp, dp, hPoly⟩ := hPoly
  let Kconst := natProgMaxConst (compileNat bpPre) + natProgMaxConst (compileNat bpSol) +
    natProgMaxConst (compileNat bpPost) + 100
  let F1 := 1 + cPre + cPost + MPre + MPost + APre + ASol + APost + compileNatMemSlope bpPre +
    compileNatMemSlope bpSol + compileNatMemSlope bpPost + compileNatMemConst bpPre +
    compileNatMemConst bpSol + compileNatMemConst bpPost + 20
  let F2 := cPre + cPost + APre + ASol + APost + MPre + MPost + 20
  let Bspace := 100 + Kconst + 20 * (Cp + 1) * F1 * F2
  have hK_pre : natProgMaxConst (compileNat bpPre) ≤ Kconst := by dsimp only [Kconst]; omega
  have hK_sol : natProgMaxConst (compileNat bpSol) ≤ Kconst := by dsimp only [Kconst]; omega
  have hK_post : natProgMaxConst (compileNat bpPost) ≤ Kconst := by dsimp only [Kconst]; omega
  have hB_K : 100 + Kconst ≤ Bspace := by dsimp only [Bspace]; omega
  have hB_prod : ∀ a b c, a ≤ Cp + 1 → b ≤ F1 → c ≤ F2 → 100 + 20 * a * b * c ≤ Bspace := by
    intro a b c ha hb hc
    have h1 : 20 * a * b * c ≤ 20 * (Cp + 1) * F1 * F2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20 ha) hb) hc
    dsimp only [Bspace]; omega
  have hB_cp : 100 + (Cp + 1) * 400 ≤ Bspace := by
    have := hB_prod (Cp + 1) 20 1 le_rfl (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    nlinarith only [this]
  have hB_pre : 100 + (cPre + 1) * (APre + 1) * 20 + MPre * 20 ≤ Bspace := by
    have := hB_prod 1 (cPre + 1 + MPre) (APre + 1) (by omega)
      (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    nlinarith only [this]
  have hB_mpre : 100 + MPre * 20 ≤ Bspace := by
    have := hB_prod 1 MPre 1 (by omega) (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    nlinarith only [this]
  have hB_solBnd : 100 + Cp * 20 + cPre * 20 ≤ Bspace := by
    have := hB_prod (Cp + 1) (cPre + 1) 1 le_rfl
      (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    nlinarith only [this]
  have hB_solSp : 100 + (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
      compileNatMemConst bpSol + 20) * (cPre + ASol + 20) ≤ Bspace := by
    have := hB_prod (Cp + 1) (1 + cPre + ASol + compileNatMemSlope bpSol +
      compileNatMemConst bpSol + 20) (cPre + ASol + 20) le_rfl
      (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    have h1 : (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
      compileNatMemConst bpSol + 20) * (cPre + ASol + 20) ≤
      20 * (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
      compileNatMemConst bpSol + 20) * (cPre + ASol + 20) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
    exact (Nat.add_le_add_left h1 100).trans this
  have hB_mpost : 100 + (Cp + 1) * MPost * 20 ≤ Bspace := by
    have := hB_prod (Cp + 1) MPost 1 le_rfl
      (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    nlinarith only [this]
  have hB_postSp : 100 + (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20) ≤ Bspace := by
    have := hB_prod (Cp + 1) (1 + cPost + MPost + APost + 20) (cPost + APost + MPost + 20) le_rfl
      (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    have h1 : (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20) ≤
      20 * (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
    exact (Nat.add_le_add_left h1 100).trans this
  have hB_fin : 100 + (Cp + 1) * (cPost + 20) * 20 ≤ Bspace := by
    have := hB_prod (Cp + 1) (cPost + 20) 1 le_rfl
      (by dsimp only [F1]; omega) (by dsimp only [F2]; omega)
    nlinarith only [this]
  obtain ⟨scale0, hscale0⟩ := oneScaleShift (200 * Bspace) (dp + 2)
  let scale := 2 * scale0 + 40
  letI : Fintype frag.PC := frag.finite
  let alg : TDAlgorithm CInstr (Option frag.PC) Input Output :=
    ⟨w₀, frag.toProgram, fun x => scale * TDMachine.logInputSize x⟩
  let C_pre := 6 * (SPre * (APre + 1)) + 901
  let C_sol := 6 * (SSol * (ASol + 1)) + 901
  let C_post := 6 * (SPost * (APost + 1)) + 901
  let Citer := 3000 + 20 * w₀ + 20 * scale + 12 * MPre * (w₀ + scale) +
    (C_pre + 600 + 25 * MPre) * (cPre + 2) +
    2 * C_sol + (C_post + 600 + 25 * MPost) * (2 * cPost + 2)
  refine ⟨3 * Citer, Option frag.PC, inferInstance, w₀, frag.toProgram, scale, ?_⟩
  dsimp only [TDMachine.randomized]
  intro x
  have hBgt := hb x
  have hbx1 : 1 ≤ budget x := by omega
  have hT_pos : 1 ≤ Citer * budget x := by
    have : 1 ≤ Citer := by dsimp only [Citer]; omega
    exact Nat.mul_le_mul this hbx1
  have hw_eq_raw : alg.wordSize x = max w₀ (scale * TDMachine.logInputSize x) :=
    tdAlg_wordSize_eq w₀ frag.toProgram scale x
  generalize hw_def : alg.wordSize x = w
  have hw_eq : w = max w₀ (scale * TDMachine.logInputSize x) := hw_def.symm.trans hw_eq_raw
  have hlog_eq : TDMachine.logInputSize x = Nat.log 2 (inputMetric x) + 1 := rfl
  have hw_ge_w0 : w₀ ≤ w := by rw [hw_eq]; exact Nat.le_max_left _ _
  have hw20 : 20 ≤ w := le_trans hw₀20 hw_ge_w0
  have hw_ge_sc : scale * (Nat.log 2 (inputMetric x) + 1) ≤ w := by
    rw [hw_eq, ← hlog_eq]; exact Nat.le_max_right _ _
  have hlog_le_w : TDMachine.logInputSize x ≤ w := by
    rw [hlog_eq]
    have h1 : 1 ≤ scale := by dsimp only [scale]; omega
    exact (Nat.le_mul_of_pos_left _ h1).trans hw_ge_sc
  have hpow3 : 2 ^ (w - 3) * 2 = 2 ^ (w - 2) := nat_pow_succ_sub (k := 2) (by omega)
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := nat_pow_succ_sub (k := 1) (by omega)
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := nat_pow_succ_sub (k := 0) (by omega)
  let m := inputMetric x
  let N := (m + 2) ^ (dp + 2)
  have hN1 : 1 ≤ N := Nat.pow_pos (by omega)
  have hBigW_mul : 200 * Bspace * N * w < 2 ^ (w - 3) := by
    let w' := w / 2
    have hw_sc_m : (2 * scale0 + 40) * (Nat.log 2 m + 1) ≤ w := hw_ge_sc
    have hw'_ge_sc : scale0 * (Nat.log 2 m + 1) ≤ w' := by
      have hmul : (2 * scale0 + 40) * (Nat.log 2 m + 1) =
          2 * (scale0 * (Nat.log 2 m + 1)) + 40 * (Nat.log 2 m + 1) := by ring
      dsimp only [w']; omega
    have hw'20 : 20 ≤ w' := by
      have hpos : 1 ≤ Nat.log 2 m + 1 := Nat.succ_pos _
      have h40 : 40 * (Nat.log 2 m + 1) ≤ (2 * scale0 + 40) * (Nat.log 2 m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [w']; omega
    have hBig0 : 200 * Bspace * N < 2 ^ (w' - 3) := hscale0 m w' hw'20 hw'_ge_sc
    calc 200 * Bspace * N * w
        < 2 ^ (w' - 3) * w := Nat.mul_lt_mul_of_pos_right hBig0 (by omega)
      _ ≤ 2 ^ (w' - 3) * 2 ^ w' := Nat.mul_le_mul_left _ (le_two_pow_half hw20)
      _ = 2 ^ (w' - 3 + w') := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (w - 3) := Nat.pow_le_pow_right (by decide) (by dsimp only [w']; omega)
  have hBig : 200 * Bspace * N < 2 ^ (w - 3) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega : 0 < w)) hBigW_mul
  have hm_le_N : m ≤ N := by
    have := Nat.pow_le_pow_right (show 0 < m + 2 by omega) (show 1 ≤ dp + 2 by omega)
    rw [Nat.pow_one] at this; omega
  have hlog_le_N : TDMachine.logInputSize x ≤ N := by
    have h1 : TDMachine.logInputSize x = Nat.log 2 m + 1 := rfl
    have h2 : Nat.log 2 m ≤ m := Nat.log_le_self 2 m
    have h3 : m + 2 ≤ N := by
      have := Nat.pow_le_pow_right (show 0 < m + 2 by omega) (show 1 ≤ dp + 2 by omega)
      rwa [Nat.pow_one] at this
    omega
  have hdp_le : (m + 2) ^ dp ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
  have hPolyN : WPre x + WSol x + WPost x + TSol x + r x ≤ Cp * N :=
    (hPoly x).trans (Nat.mul_le_mul_left Cp hdp_le)
  have hLenX : (Code.encode (Value := ℕ) x).length ≤ N := (length_le_inputMetric x).trans hm_le_N
  have hE0_le : 3 + 3 * (Code.encode (Value := ℕ) x).length ≤ 6 * N := by omega
  have hTPre_le : TPre x ≤ cPre * (3 * N) :=
    (hTPreLin x).trans (Nat.mul_le_mul_left cPre (by split_ifs <;> omega))
  obtain ⟨stPre, kPre, hexPre, hkPre, hPreIn, hPreOut⟩ := hPreExec x
  let inWords := Code.encode (Value := ℕ) (innerIn x)
  have hPreOut_eq : Code.encode (Value := ℕ) (r x, innerIn x) = r x :: inWords := rfl
  have hInWordsLen : inWords.length ≤ TPre x := by
    have h1 := hexPre.outStream_le; rw [hPreOut, hPreOut_eq] at h1
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1; omega
  have h2w3_lt : 2 ^ (w - 3) < 2 ^ w := by nlinarith only [hpow3, hpow2, hpow1, hBig]
  have hBigW : 200 * Bspace * N < 2 ^ w := hBig.trans h2w3_lt
  have hBigW2 : 200 * Bspace * N < 2 ^ (w - 2) := by nlinarith only [hBig, hpow3]
  have hCpN_lt : Cp * N < 2 ^ (w - 3) := by nlinarith only [hB_cp, hN1, hBig]
  have hxLt : ∀ v ∈ Code.encode (Value := ℕ) x, v < 2 ^ w := fun v hv => by
    have hvm := le_inputMetric x hv
    have hmB : m ≤ 200 * Bspace * N := by nlinarith only [hm_le_N, hB_K]
    exact lt_of_le_of_lt (hvm.trans hmB) hBigW
  have hWPreW : WPre x ≤ 2 ^ w := by nlinarith only [hPolyN, hCpN_lt, h2w3_lt]
  have hWSolW : WSol x ≤ 2 ^ w := by nlinarith only [hPolyN, hCpN_lt, h2w3_lt]
  have hWPostW : WPost x ≤ 2 ^ w := by nlinarith only [hPolyN, hCpN_lt, h2w3_lt]
  have hrLtW : r x < 2 ^ w := by nlinarith only [hPolyN, hCpN_lt, h2w3_lt]
  have hInLt : ∀ v ∈ inWords, v < 2 ^ w := fun v hv => by
    have : v ∈ stPre.outStream := by rw [hPreOut, hPreOut_eq]; exact List.mem_cons_of_mem _ hv
    exact (hexPre.outputBound (by simp) v this).trans_le hWPreW
  let pt0 := TapeBridge.initial w x
  let E0 := 3 + 3 * (Code.encode (Value := ℕ) x).length
  let zCnt := E0 + if r x = 0 then 0 else w
  have hE0_lt2 : E0 + 20 < 2 ^ (w - 2) := by dsimp only [E0]; nlinarith only [hE0_le, hB_K, hN1, hBigW2]
  obtain ⟨tInit, hInitHdr, hInitPkts, hPt0Lo, hPt0Hi⟩ :=
    TapeBridge.prepare x (by omega) hxLt (le_refl E0) (by nlinarith only [hE0_lt2, hpow2, hpow1])
  let xs0 := w :: Code.encode (Value := ℕ) x
  have hxs0_len : 3 * xs0.length = E0 := by dsimp only [xs0, E0]; simp; omega
  have hPt0_pkts : ∀ j (hj : j < xs0.length),
      pt0.read (BitVec.ofNat w (3 * j)) = BitVec.ofNat w 1 ∧
      pt0.read (BitVec.ofNat w (3 * j + 1)) = BitVec.ofNat w xs0[j] ∧
      pt0.read (BitVec.ofNat w (3 * j + 2)) = BitVec.ofNat w 0 := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, xs0, List.getElem_cons_zero]
      rw [hPt0Lo 0 (by omega), hPt0Lo 1 (by omega), hPt0Lo 2 (by omega),
        hInitHdr.1, hInitHdr.2.1, hInitHdr.2.2]; exact ⟨rfl, rfl, rfl⟩
    | succ j' =>
      have hj' : j' < (Code.encode (Value := ℕ) x).length := by dsimp only [xs0] at hj; simp at hj; omega
      obtain ⟨p0, p1, p2⟩ := hInitPkts j' hj'
      have hidx : 3 * (j' + 1) = 3 + 3 * j' := by omega
      simp only [xs0, List.getElem_cons_succ, hidx]
      rw [hPt0Lo _ (by omega), hPt0Lo _ (by omega), hPt0Lo _ (by omega), p0, p1, p2]
      exact ⟨rfl, rfl, rfl⟩
  have hPt0_0 : pt0.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      pt0.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      pt0.read (BitVec.ofNat w 2) = BitVec.ofNat w 0 := by
    have h0 := hPt0_pkts 0 (by simp [xs0])
    simpa only [Nat.mul_zero, Nat.zero_add, xs0, List.getElem_cons_zero] using h0
  -- Loop invariant at the start of any attempt (only `MPre` constant top slots need to be zero!)
  let LVInv (t : Tape (BitVec w) (BitVec w)) : Prop :=
    (∀ i < E0, t.read (BitVec.ofNat w i) = pt0.read (BitVec.ofNat w i)) ∧
    (∀ i, E0 ≤ i → i < 2 ^ (w - 1) → t.read (BitVec.ofNat w i) = 0) ∧
    t.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0 ∧
    (∀ i < E0, t.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = pt0.read (BitVec.ofNat w i)) ∧
    (∀ a ≤ MPre, t.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0)
  have hMPreZ_lt3 : MPre * zCnt + 30 < 2 ^ (w - 3) := by
    have h1 : zCnt ≤ 6 * N + w := by dsimp only [zCnt]; split_ifs <;> omega
    have h2 : MPre * zCnt ≤ MPre * 6 * N + MPre * w := by nlinarith only [h1]
    have h3 : MPre * 6 * N + 30 ≤ 100 * Bspace * N := by nlinarith only [hB_mpre, hN1]
    have h4 : MPre * w ≤ 100 * Bspace * N * w :=
      Nat.mul_le_mul_right w (by nlinarith only [hB_mpre, hN1])
    have h5 : 100 * Bspace * N ≤ 100 * Bspace * N * w := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [h2, h3, h4, h5, hBigW_mul]
  have hMPreZ_lt2 : MPre * zCnt + 30 < 2 ^ (w - 2) := by omega
  have h2w3_ge : 100 ≤ 2 ^ (w - 3) := by
    have : 2 ^ 7 ≤ 2 ^ (w - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at this; omega
  -- Shared budget bounds
  have hE0_b : E0 ≤ 3 * budget x := by dsimp only [E0]; omega
  have hw_le_B : w ≤ w₀ + scale * TDMachine.logInputSize x := by rw [hw_eq]; omega
  have hTPre_b : TPre x ≤ cPre * budget x := (hTPreLin x).trans (Nat.mul_le_mul_left cPre (by omega))
  have hInW_b : inWords.length ≤ cPre * budget x := hInWordsLen.trans hTPre_b
  have hzCnt_b : zCnt ≤ (3 + w₀ + scale) * budget x := by
    dsimp only [zCnt]
    by_cases hr0 : r x = 0
    · rw [if_pos hr0]; nlinarith only [hE0_b, hbx1]
    · rw [if_neg hr0]
      have hlog_b : TDMachine.logInputSize x ≤ budget x := by rw [if_neg hr0] at hBgt; omega
      have hw_b : w ≤ (w₀ + scale) * budget x := by nlinarith only [hw_le_B, hlog_b, hbx1]
      nlinarith only [hE0_b, hw_b]
  -- Stage 1 (once): glueBackup produces `LVInv t1`
  have hBackup_step : ∀ ω, ∃ t1 k1,
      k1 ≤ 400 * budget x ∧
      (glueBackup (w₀ := w₀)).Runs hw_ge_w0 ω ⟨pt0, 0⟩ ⟨t1, 0⟩ k1 ∧
      LVInv t1 := by
    intro ω
    obtain ⟨t1, k1, hk1, hR1, ht1_lo, ht1_z, ht1_midE0, _, ht1_bk, ht1_hi0⟩ :=
      glueBackup_runs xs0 hw₀20 hw_ge_w0 ω (by simp [xs0]) rfl (by rw [hxs0_len]; exact hE0_lt2) pt0 0
        hPt0_pkts (fun i hi1 hi2 => hPt0Hi i (by omega) hi2)
    rw [hxs0_len] at ht1_lo ht1_z ht1_midE0 ht1_bk ht1_hi0
    have hxs_b : xs0.length ≤ budget x := by dsimp only [xs0]; simp; omega
    refine ⟨t1, k1, by omega, hR1, ht1_lo, ht1_z, ht1_midE0, ht1_bk, fun a ha => ?_⟩
    have hMPre_le_z : MPre ≤ MPre * zCnt := Nat.le_mul_of_pos_right MPre (by dsimp only [zCnt, E0]; omega)
    exact ht1_hi0 (2 ^ w - 1 - (20 + a)) (by omega) (by omega)
  -- Per-attempt theorem: from `LVInv t` at `pos`, `att.thenDo glueCheckTag` runs and either
  -- succeeds (allowing `glueFinishStrip1` to decode `y`) or fails (allowing `glueResetForRetry` to restore `LVInv`)!
  have hAttempt : ∀ (ω : ℕ → ℕ → Bool) (pos : ℕ) (t : Tape (BitVec w) (BitVec w)),
      LVInv t →
      let bits := extractBitsAt pos (r x) ω
      ∃ tChk kAtt,
        kAtt ≤ (Citer - 1000 - 25 * MPre - 240 * cPost - 350) * budget x ∧
        (att.thenDo (glueCheckTag (w₀ := w₀))).Runs hw_ge_w0 ω ⟨t, pos⟩ ⟨tChk, pos + r x⟩ kAtt ∧
        tChk.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 ∧
        tChk.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        tChk.read (BitVec.ofNat w 9) = BitVec.ofNat w (2 ^ (w - 1)) ∧
        match pubOut x bits with
        | none =>
          tChk.read (BitVec.ofNat w 0) = BitVec.ofNat w 0 ∧
          ∃ tNext kRst,
            kRst ≤ (5 * MPre + 700) * budget x ∧
            (glueResetForRetry (w₀ := w₀) MPre).Runs hw_ge_w0 ω ⟨tChk, pos + r x⟩ ⟨tNext, pos + r x⟩ kRst ∧
            LVInv tNext
        | some y =>
          tChk.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
          ∃ tFin kFin,
            kFin ≤ (240 * cPost + 350) * budget x ∧
            (glueFinishStrip1 (w₀ := w₀)).Runs hw_ge_w0 ω ⟨tChk, pos + r x⟩ ⟨tFin, pos + r x⟩ kFin ∧
            (TapeCoding.standard (Input := ℕ × Input) (Output := Output)).decode tFin = y := by
    intro ω pos t ⟨ht_lo, ht_z, ht_midE0, ht_bk, ht_hi0⟩
    let ω' : ℕ → ℕ → Bool := fun i => ω (pos + i)
    let bits := extractBits (r x) ω'
    let bitsList := List.ofFn fun i : Fin (r x) => (bits i).val
    obtain ⟨stSol, kSol, hexSol, hkSol, hSolIn, hSolOut⟩ := hSolExec x bits
    obtain ⟨stPost, kPost, hexPost, hkPost, hPostIn, hPostOut⟩ := hPostExec x bits
    let solInWords := Code.encode (Value := ℕ) (innerIn x, bitsList)
    let outWords := Code.encode (Value := ℕ) (innerOut x bits)
    let pubWords := Code.encode (Value := ℕ) (pubOut x bits)
    change kPost ≤ cPost * (outWords.length + 1) at hkPost
    have hSolIn_eq : solInWords = inWords ++ (r x :: bitsList) := by
      change inWords ++ Code.encode (Value := ℕ) bitsList = _
      rw [encode_list_nat]; simp [bitsList]
    have hOutWordsLen : outWords.length ≤ TSol x := by
      have h1 := hexSol.outStream_le; rw [hSolOut] at h1
      simp only [List.length_nil, Nat.zero_add] at h1; exact h1.trans hkSol
    have hPubWordsLen : pubWords.length ≤ cPost * (outWords.length + 1) := by
      have h1 := hexPost.outStream_le; rw [hPostOut] at h1
      simp only [List.length_nil, Nat.zero_add] at h1; exact h1.trans hkPost
    have hSolInLt : ∀ v ∈ solInWords, v < 2 ^ w := fun v hv => by
      rw [hSolIn_eq, List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | hv
      · exact hInLt v hv
      · exact hrLtW
      · simp only [bitsList, List.mem_ofFn] at hv; obtain ⟨i, rfl⟩ := hv
        have := (bits i).isLt; have : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2; omega
    have hOutLt : ∀ v ∈ outWords, v < 2 ^ w := fun v hv => by
      have : v ∈ stSol.outStream := by rw [hSolOut]; exact hv
      exact (hexSol.outputBound (by simp) v this).trans_le hWSolW
    have hPubLt : ∀ v ∈ pubWords, v < 2 ^ w := fun v hv => by
      have : v ∈ stPost.outStream := by rw [hPostOut]; exact hv
      exact (hexPost.outputBound (by simp) v this).trans_le hWPostW
    -- Stage 2: pre (using `run_nat_stage_mem`!)
    let kbPre := APre * kPre + 1
    let maxTapePre := max 20 (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * kbPre + 3 * kPre + 4)
    let maxMemPre := compileNatMaxMem bpPre kbPre
    have hmaxMemPre_le : maxMemPre < MPre * zCnt := by
      have hk_le : kPre ≤ cPre * zCnt :=
        hkPre.trans ((hTPreLin x).trans (Nat.mul_le_mul_left cPre (by dsimp only [E0, zCnt]; split_ifs <;> omega)))
      have hkb_le : kbPre ≤ (APre * cPre + 1) * zCnt := by
        have h1 : APre * kPre ≤ APre * (cPre * zCnt) := Nat.mul_le_mul_left APre hk_le
        have h2 : 1 ≤ zCnt := by dsimp only [zCnt]; omega
        dsimp only [kbPre]; nlinarith only [h1, h2]
      have hm1 : compileNatMemSlope bpPre * kbPre ≤ compileNatMemSlope bpPre * ((APre * cPre + 1) * zCnt) :=
        Nat.mul_le_mul_left _ hkb_le
      have hE0_pos : 1 ≤ zCnt := by dsimp only [zCnt]; omega
      have hMP_ge : compileNatMemSlope bpPre * (APre * cPre + 1) + compileNatMemConst bpPre + 2 ≤ MPre := le_max_left _ _
      dsimp only [maxMemPre, compileNatMaxMem]; nlinarith only [hm1, hE0_pos, hMP_ge]
    have hPreBnd : maxTapePre < 2 ^ (w - 2) := by
      have hk1 : kPre ≤ cPre * (3 * N) := hkPre.trans hTPre_le
      have hkb1 : kbPre ≤ APre * (cPre * (3 * N)) + 1 := by dsimp only [kbPre]; nlinarith only [hk1]
      have h1 : maxTapePre ≤ 20 + 6 * N + 3 * (APre * (cPre * (3 * N)) + 1) + 3 * (cPre * (3 * N)) + 4 := by
        dsimp only [maxTapePre]; omega
      have h2 : 20 + 6 * N + 3 * (APre * (cPre * (3 * N)) + 1) + 3 * (cPre * (3 * N)) + 4 ≤ 200 * Bspace * N := by
        nlinarith only [hB_pre, hN1]
      exact lt_of_le_of_lt (h1.trans h2) hBigW2
    have hPreMemB : maxMemPre < 2 ^ (w - 3) := lt_of_lt_of_le hmaxMemPre_le (by omega)
    have hPreConst : natProgMaxConst (compileNat bpPre) < 2 ^ w := by nlinarith only [hK_pre, hB_K, hN1, hBigW]
    obtain ⟨t2, k2, hk2, hR2, ht2_lo, ht2_out, ht2_tail, ht2_frame⟩ :=
      run_nat_stage_mem (maxTape := maxTapePre) (maxMem := maxMemPre)
        hw_ge_w0 ω' pre hwfPre hSupPre (pipelineWidth_pre_le pre solver post MPre MPost)
        (hWPre1 x) hWPreW hexPre hPreIn hPreOut (kb := kbPre) rfl (le_max_right _ _) (le_max_left _ _)
        le_rfl hPreConst (by omega) t 0
        ⟨(ht_lo 0 (by omega)).trans hPt0_0.1, (ht_lo 1 (by omega)).trans hPt0_0.2.1,
         (ht_lo 2 (by omega)).trans hPt0_0.2.2⟩
        (fun i hi => by
          have hp := hPt0_pkts (i + 1) (by dsimp only [xs0]; simp; omega)
          have hidx : 3 * (i + 1) = 3 + 3 * i := by omega
          simp only [xs0, List.getElem_cons_succ, hidx] at hp
          exact ⟨(ht_lo _ (by omega)).trans hp.1, (ht_lo _ (by omega)).trans hp.2.1,
            (ht_lo _ (by omega)).trans hp.2.2⟩)
        hxLt (fun i hi1 hi2 => ht_z i hi1 (by omega))
        (fun a ha => ht_hi0 a (by
          have hfr : 6 * (compileBlock pre).initFrame + 5 ≤ MPre := le_trans (le_max_left _ _) (le_max_right _ _)
          omega))
    have ht2_mid : ∀ c, 2 ^ (w - 1) ≤ c → c < 2 ^ (w - 1) + 2 ^ (w - 2) →
        t2.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c) := fun c hc1 hc2 =>
      ht2_frame c (by omega) (by omega) (by omega)
    have ht2_tail2 : ∀ i, E0 + 3 + 3 * inWords.length ≤ i → i < 2 ^ (w - 1) → t2.read (BitVec.ofNat w i) = 0 := by
      intro i hi1 hi2
      by_cases hlt : i < maxTapePre
      · exact ht2_tail i (by dsimp only [E0] at hi1; rw [hPreOut_eq]; simp; omega) hlt
      · have h20 : 20 ≤ maxTapePre := le_max_left _ _
        rw [ht2_frame i (by omega) (by omega) (by omega)]
        exact ht_z i (by omega) hi2
    -- Stage 3: gluePrepSolver
    let Esol := 3 + 3 * inWords.length + 3 + 3 * r x
    have hSolBnd : E0 + 3 + 3 * inWords.length + 3 + 3 * r x + 30 < 2 ^ (w - 2) := by
      have h1 : inWords.length ≤ cPre * (3 * N) := hInWordsLen.trans hTPre_le
      have h2 : E0 + 3 + 3 * inWords.length + 3 + 3 * r x + 30 ≤ 6 * N + 9 * cPre * N + 3 * Cp * N + 36 := by
        dsimp only [E0]; nlinarith only [hE0_le, h1, hPolyN]
      have h3 : 6 * N + 9 * cPre * N + 3 * Cp * N + 36 ≤ 200 * Bspace * N := by nlinarith only [hB_solBnd, hN1]
      exact lt_of_le_of_lt (h2.trans h3) hBigW2
    obtain ⟨t3, k3, hk3, hR3, ht3_0, ht3_1, ht3_2, ht3_in, ht3_z, ht3_midEsol, ht3_mid, ht3_hi0, _⟩ :=
      gluePrepSolver_runs (M_pre := MPre) (E0 := E0) (r := r x) inWords hw₀20 hw_ge_w0 ω' hMPre_lt (by dsimp only [E0]; omega)
        hSolBnd hMPreZ_lt2 t2
        ⟨(ht2_lo 0 (by omega)).trans ((ht_lo 0 (by omega)).trans hPt0_0.1),
         (ht2_lo 1 (by omega)).trans ((ht_lo 1 (by omega)).trans hPt0_0.2.1),
         (ht2_lo 2 (by omega)).trans ((ht_lo 2 (by omega)).trans hPt0_0.2.2)⟩
        (by have h0 := ht2_out 0 (by rw [hPreOut_eq]; simp)
            simpa only [Nat.mul_zero, Nat.add_zero, hPreOut_eq, List.getElem_cons_zero] using h0)
        (fun j hj => by
          have hj' := ht2_out (j + 1) (by rw [hPreOut_eq]; simp; omega)
          have hidx : 3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * (j + 1) = E0 + 3 + 3 * j := by dsimp only [E0]; omega
          simpa only [hPreOut_eq, List.getElem_cons_succ, hidx] using hj')
        ht2_tail2 ((ht2_mid _ (le_refl _) (by omega)).trans ht_midE0)
    -- Stage 4: solver (using `run_nat_stage_mem`! Only `6 * bpSol.initFrame ≤ MPre ≤ MPre * zCnt` zeroed!)
    let kbSol := ASol * kSol + 1
    let maxTapeSol := max 20 (3 + 3 * solInWords.length + 3 * kbSol + 3 * kSol + 4)
    let maxMemSol := compileNatMaxMem bpSol kbSol
    have hSolSp : maxTapeSol + maxMemSol + 64 < 2 ^ (w - 3) := by
      have hk1 : kSol ≤ Cp * N := hkSol.trans (by omega)
      have hkb1 : kbSol ≤ ASol * (Cp * N) + 1 := by dsimp only [kbSol]; nlinarith only [hk1]
      have hInL : solInWords.length ≤ cPre * (3 * N) + 1 + Cp * N := by
        rw [hSolIn_eq]; simp only [List.length_append, List.length_cons, bitsList, List.length_ofFn]
        have := hInWordsLen.trans hTPre_le; omega
      have h1 : maxTapeSol + maxMemSol + 64 ≤
          100 + 9 * cPre * N + 3 * Cp * N + (3 + compileNatMemSlope bpSol) * (ASol * (Cp * N) + 1) +
            3 * (Cp * N) + compileNatMemConst bpSol := by
        dsimp only [maxTapeSol, maxMemSol, compileNatMaxMem]
        have hmul : compileNatMemSlope bpSol * kbSol ≤ compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) :=
          Nat.mul_le_mul_left _ hkb1
        have hdist : (3 + compileNatMemSlope bpSol) * (ASol * (Cp * N) + 1) =
            3 * (ASol * (Cp * N) + 1) + compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) := by ring
        have h3in : 3 * solInWords.length ≤ 9 * cPre * N + 3 + 3 * Cp * N := by nlinarith only [hInL]
        have h3cp : 3 * (Cp * N) = 3 * Cp * N := by ring
        omega
      have h2 : 100 + 9 * cPre * N + 3 * Cp * N + (3 + compileNatMemSlope bpSol) * (ASol * (Cp * N) + 1) +
            3 * (Cp * N) + compileNatMemConst bpSol ≤ 200 * Bspace * N := by
        have hsub1 : compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) ≤
            (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) * N := by
          have hL : compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) =
              Cp * compileNatMemSlope bpSol * ASol * N + compileNatMemSlope bpSol := by ring
          have hR : (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) * N =
              (Cp * compileNatMemSlope bpSol * ASol + Cp * compileNatMemSlope bpSol +
              Cp * ASol + Cp + compileNatMemSlope bpSol * ASol + compileNatMemSlope bpSol + ASol + 1) * N := by ring
          have hmn : compileNatMemSlope bpSol ≤ compileNatMemSlope bpSol * N := Nat.le_mul_of_pos_right _ hN1
          have hdist : (Cp * compileNatMemSlope bpSol * ASol + Cp * compileNatMemSlope bpSol +
              Cp * ASol + Cp + compileNatMemSlope bpSol * ASol + compileNatMemSlope bpSol + ASol + 1) * N =
              Cp * compileNatMemSlope bpSol * ASol * N +
              (Cp * compileNatMemSlope bpSol + Cp * ASol + Cp + compileNatMemSlope bpSol * ASol + ASol + 1) * N +
              compileNatMemSlope bpSol * N := by ring
          rw [hL, hR, hdist]; omega
        have hsub2 : (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) ≤
            (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
              compileNatMemConst bpSol + 20) * (cPre + ASol + 20) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        have hsub3 : (Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20) ≤
            (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
              compileNatMemConst bpSol + 20) * (cPre + ASol + 20) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) le_rfl
        have hsub4 : 100 + 9 * cPre + 6 * Cp + 3 * (ASol * Cp) + 3 + compileNatMemConst bpSol ≤
            20 * ((Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20)) := by
          have hR : (Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20) =
              400 + 20 * cPre + 400 * Cp + 20 * (ASol * Cp) + 20 * compileNatMemConst bpSol +
              (Cp * compileNatMemConst bpSol * cPre + Cp * compileNatMemConst bpSol * ASol +
              Cp * compileNatMemConst bpSol * 20 + Cp * 20 * cPre +
              compileNatMemConst bpSol * cPre + compileNatMemConst bpSol * ASol + 20 * ASol) := by ring
          rw [hR]; omega
        set X := (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
          compileNatMemConst bpSol + 20) * (cPre + ASol + 20)
        have hsub2N : (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) * N ≤ X * N :=
          Nat.mul_le_mul_right N hsub2
        have hsub4X : (100 + 9 * cPre + 6 * Cp + 3 * (ASol * Cp) + 3 + compileNatMemConst bpSol) * N ≤
            20 * (X * N) := by
          have h1' : (100 + 9 * cPre + 6 * Cp + 3 * (ASol * Cp) + 3 + compileNatMemConst bpSol) ≤ 20 * X :=
            hsub4.trans (Nat.mul_le_mul_left 20 hsub3)
          calc _ ≤ (20 * X) * N := Nat.mul_le_mul_right N h1'
            _ = 20 * (X * N) := by ring
        have hBspN : X * N ≤ Bspace * N := Nat.mul_le_mul_right N (Nat.le_trans (Nat.le_add_left X 100) hB_solSp)
        have hdist : (3 + compileNatMemSlope bpSol) * (ASol * (Cp * N) + 1) =
            3 * (ASol * Cp) * N + 3 + compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) := by ring
        have hN_lin : 100 + 9 * cPre * N + 3 * Cp * N + (3 * (ASol * Cp) * N + 3) + 3 * (Cp * N) +
            compileNatMemConst bpSol ≤
            (100 + 9 * cPre + 6 * Cp + 3 * (ASol * Cp) + 3 + compileNatMemConst bpSol) * N := by
          have h103 : 103 + compileNatMemConst bpSol ≤ (103 + compileNatMemConst bpSol) * N :=
            Nat.le_mul_of_pos_right _ hN1
          have hR : (100 + 9 * cPre + 6 * Cp + 3 * (ASol * Cp) + 3 + compileNatMemConst bpSol) * N =
              (103 + compileNatMemConst bpSol) * N + 9 * cPre * N + 6 * Cp * N + 3 * (ASol * Cp) * N := by ring
          have h6cp : 3 * Cp * N + 3 * (Cp * N) = 6 * Cp * N := by ring
          rw [hR]; omega
        have h200 : 200 * Bspace * N = 200 * (Bspace * N) := by ring
        have hstep1 : 100 + 9 * cPre * N + 3 * Cp * N +
            (3 * (ASol * Cp) * N + 3 + compileNatMemSlope bpSol * (ASol * (Cp * N) + 1)) +
            3 * (Cp * N) + compileNatMemConst bpSol =
            (100 + 9 * cPre * N + 3 * Cp * N + (3 * (ASol * Cp) * N + 3) + 3 * (Cp * N) +
              compileNatMemConst bpSol) + compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) := by ring
        rw [hdist, hstep1, h200]
        calc _ ≤ 20 * (X * N) + X * N := Nat.add_le_add (hN_lin.trans hsub4X) (hsub1.trans hsub2N)
          _ = 21 * (X * N) := by ring
          _ ≤ 200 * (Bspace * N) := by omega
      exact lt_of_le_of_lt (h1.trans h2) hBig
    have hSolConst : natProgMaxConst (compileNat bpSol) < 2 ^ w := by nlinarith only [hK_sol, hB_K, hN1, hBigW]
    have hSolLen_eq : 3 + 3 * solInWords.length = Esol := by
      rw [hSolIn_eq]; simp only [List.length_append, List.length_cons, bitsList, List.length_ofFn]
      dsimp only [Esol]; omega
    obtain ⟨t4, k4, hk4, hR4, ht4_lo, ht4_out, ht4_tail, ht4_frame⟩ :=
      run_nat_stage_mem (maxTape := maxTapeSol) (maxMem := maxMemSol)
        hw_ge_w0 ω' solver hwfSol hSupSol (pipelineWidth_sol_le pre solver post MPre MPost)
        (hWSol1 x) hWSolW hexSol hSolIn hSolOut (kb := kbSol) rfl (le_max_right _ _) (le_max_left _ _)
        le_rfl hSolConst (by omega) t3 (r x)
        ⟨ht3_0, ht3_1, ht3_2⟩
        (fun i hi => by
          have hj := ht3_in i (by rw [← hSolIn_eq]; exact hi)
          have heq : (inWords ++ r x :: bitsList)[i]'(by rw [← hSolIn_eq]; exact hi) = solInWords[i] := by
            congr 1; exact hSolIn_eq.symm
          exact ⟨hj.1, hj.2.1.trans (congrArg (BitVec.ofNat w) heq), hj.2.2⟩)
        hSolInLt
        (fun i hi1 hi2 => ht3_z i (by dsimp only [Esol, solInWords, bitsList] at hSolLen_eq; omega) (by omega))
        (fun a ha => ht3_hi0 a (by
          have h1 : 6 * (compileBlock solver).initFrame + 5 ≤ MPre := le_trans (le_max_right _ _) (le_max_right _ _)
          have h2 : MPre ≤ MPre * zCnt := Nat.le_mul_of_pos_right MPre (by dsimp only [zCnt, E0]; omega)
          change a ≤ MPre * zCnt; omega))
    -- Stage 5: gluePrepPost
    let Ein2 := 3 + 3 * outWords.length
    have hPostBnd : Esol + 3 * outWords.length + 30 < 2 ^ (w - 2) := by
      have h1 : inWords.length ≤ cPre * (3 * N) := hInWordsLen.trans hTPre_le
      have h2 : Esol + 3 * outWords.length + 30 ≤ 6 + 9 * cPre * N + 6 * Cp * N + 30 := by
        dsimp only [Esol]; nlinarith only [h1, hOutWordsLen, hPolyN]
      have h3 : 6 + 9 * cPre * N + 6 * Cp * N + 30 ≤ 200 * Bspace * N := by nlinarith only [hB_solBnd, hN1]
      exact lt_of_le_of_lt (h2.trans h3) hBigW2
    have hMPostB : MPost * Ein2 + 30 < 2 ^ (w - 2) := by
      have hEin2_le : Ein2 ≤ 3 + 3 * (Cp * N) := by dsimp only [Ein2]; omega
      nlinarith only [hEin2_le, hB_mpost, hN1, hBigW2]
    obtain ⟨t5, k5, hk5, hR5, ht5_0, ht5_1, ht5_2, ht5_in, ht5_z, ht5_midEin2, ht5_midP, ht5_zd⟩ :=
      gluePrepPost_runs (M_post := MPost) (Esol := Esol) outWords hw₀20 hw_ge_w0 ω' (r x)
        hMPost_lt (by dsimp only [Esol]; omega) hPostBnd hMPostB t4
        ⟨(ht4_lo 0 (by omega)).trans ht3_0, (ht4_lo 1 (by omega)).trans ht3_1,
         (ht4_lo 2 (by omega)).trans ht3_2⟩
        (fun j hj => by rw [← hSolLen_eq]; exact ht4_out j hj)
        (fun i hi1 hi2 => by
          by_cases hlt : i < maxTapeSol
          · exact ht4_tail i (by rw [hSolLen_eq]; exact hi1) hlt
          · have h20 : 20 ≤ maxTapeSol := le_max_left _ _
            rw [ht4_frame i (by omega) (by omega) (by omega)]
            exact ht3_z i (by dsimp only [Esol] at hi1; omega) hi2)
        (by rw [ht4_frame (2 ^ (w - 1) + 2) (by omega) (by omega) (by omega)]
            exact ht3_midEsol)
    -- Stage 6: post (using `run_nat_stage_mem`!)
    let kbPost := APost * kPost + 1
    let maxTapePost := max 20 (3 + 3 * outWords.length + 3 * kbPost + 3 * kPost + 4)
    let maxMemPost := compileNatMaxMem bpPost kbPost
    have hPostSp : maxTapePost + maxMemPost + 64 < 2 ^ (w - 3) := by
      have hEin2_le : Ein2 ≤ 3 + 3 * (Cp * N) := by dsimp only [Ein2]; omega
      have hk1 : kPost ≤ cPost * (Cp * N + 1) := hkPost.trans (Nat.mul_le_mul_left cPost (by omega))
      have hkb1 : kbPost ≤ APost * (cPost * (Cp * N + 1)) + 1 := by dsimp only [kbPost]; nlinarith only [hk1]
      have hmem1 : maxMemPost ≤ MPost * Ein2 := by
        have hk_e : kPost ≤ cPost * Ein2 := hkPost.trans (Nat.mul_le_mul_left cPost (by dsimp only [Ein2]; omega))
        have hkb_e : kbPost ≤ (APost * cPost + 1) * Ein2 := by
          have h1 : APost * kPost ≤ APost * (cPost * Ein2) := Nat.mul_le_mul_left APost hk_e
          have h2 : 1 ≤ Ein2 := by dsimp only [Ein2]; omega
          dsimp only [kbPost]; nlinarith only [h1, h2]
        have hm1 : compileNatMemSlope bpPost * kbPost ≤ compileNatMemSlope bpPost * ((APost * cPost + 1) * Ein2) :=
          Nat.mul_le_mul_left _ hkb_e
        have hMP_ge : compileNatMemSlope bpPost * (APost * cPost + 1) + compileNatMemConst bpPost + 2 ≤ MPost := le_max_left _ _
        have h2 : 1 ≤ Ein2 := by dsimp only [Ein2]; omega
        dsimp only [maxMemPost, compileNatMaxMem]; nlinarith only [hm1, h2, hMP_ge]
      have h1 : maxTapePost + maxMemPost + 64 ≤
          100 + 3 * Cp * N + 3 * (APost * (cPost * (Cp * N + 1)) + 1) + 3 * (cPost * (Cp * N + 1)) +
          MPost * (3 + 3 * Cp * N) := by
        have hmax : maxTapePost ≤ 20 + (3 + 3 * outWords.length + 3 * kbPost + 3 * kPost + 4) := by
          dsimp only [maxTapePost]; omega
        nlinarith only [hmax, hmem1, hEin2_le, hkb1, hk1, hOutWordsLen, hPolyN]
      have h2 : 100 + 3 * Cp * N + 3 * (APost * (cPost * (Cp * N + 1)) + 1) + 3 * (cPost * (Cp * N + 1)) +
          MPost * (3 + 3 * Cp * N) ≤ 200 * Bspace * N := by
        set Y := (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20)
        have hR : Cp * (3 * APost * cPost + 3 * cPost + 3 * MPost + 3) +
            (3 * APost * cPost + 3 * cPost + 3 * MPost + 103) ≤ 2 * Y := by
          have hExp : 2 * Y =
              Cp * (4 * APost * cPost + 82 * cPost + 82 * MPost + 840) +
              (4 * APost * cPost + 82 * cPost + 82 * MPost + 840) +
              (Cp * (2 * cPost * cPost + 4 * cPost * MPost + 2 * APost * APost + 4 * APost * MPost +
                82 * APost + 2 * MPost * MPost) +
              (2 * cPost * cPost + 4 * cPost * MPost + 2 * APost * APost + 4 * APost * MPost +
                82 * APost + 2 * MPost * MPost)) := by dsimp only [Y]; ring
          have h34 : 3 * APost * cPost ≤ 4 * APost * cPost := by
            have h3 : 3 * APost * cPost = 3 * (APost * cPost) := by ring
            have h4 : 4 * APost * cPost = 4 * (APost * cPost) := by ring
            omega
          have h1' : Cp * (3 * APost * cPost + 3 * cPost + 3 * MPost + 3) ≤
              Cp * (4 * APost * cPost + 82 * cPost + 82 * MPost + 840) :=
            Nat.mul_le_mul_left Cp (by omega)
          rw [hExp]; omega
        have hRN : Cp * (3 * APost * cPost + 3 * cPost + 3 * MPost + 3) * N +
            (3 * APost * cPost + 3 * cPost + 3 * MPost + 103) * N ≤ 2 * (Y * N) := by
          calc _ = (Cp * (3 * APost * cPost + 3 * cPost + 3 * MPost + 3) +
                (3 * APost * cPost + 3 * cPost + 3 * MPost + 103)) * N := (Nat.add_mul _ _ _).symm
            _ ≤ (2 * Y) * N := Nat.mul_le_mul_right N hR
            _ = 2 * (Y * N) := by ring
        have hYN : Y * N ≤ Bspace * N := Nat.mul_le_mul_right N (Nat.le_trans (Nat.le_add_left Y 100) hB_postSp)
        have h3 : 100 + 3 * Cp * N + 3 * (APost * (cPost * (Cp * N + 1)) + 1) + 3 * (cPost * (Cp * N + 1)) +
            MPost * (3 + 3 * Cp * N) =
            Cp * (3 * APost * cPost + 3 * cPost + 3 * MPost + 3) * N +
            (3 * APost * cPost + 3 * cPost + 3 * MPost + 103) := by ring
        have h4 : 3 * APost * cPost + 3 * cPost + 3 * MPost + 103 ≤
            (3 * APost * cPost + 3 * cPost + 3 * MPost + 103) * N := Nat.le_mul_of_pos_right _ hN1
        have h200 : 200 * Bspace * N = 200 * (Bspace * N) := by ring
        rw [h3, h200]; omega
      exact lt_of_le_of_lt (h1.trans h2) hBig
    have hPostConst : natProgMaxConst (compileNat bpPost) < 2 ^ w := by nlinarith only [hK_post, hB_K, hN1, hBigW]
    obtain ⟨t6, k6, hk6, hR6, ht6_lo, ht6_out, ht6_tail, ht6_frame⟩ :=
      run_nat_stage_mem (maxTape := maxTapePost) (maxMem := maxMemPost)
        hw_ge_w0 ω' post hwfPost hSupPost (pipelineWidth_post_le pre solver post MPre MPost)
        (hWPost1 x) hWPostW hexPost hPostIn hPostOut (kb := kbPost) rfl (le_max_right _ _) (le_max_left _ _)
        le_rfl hPostConst (by omega) t5 (r x)
        ⟨ht5_0, ht5_1, ht5_2⟩ ht5_in hOutLt
        (fun i hi1 hi2 => ht5_z i hi1 (by omega))
        (fun a ha => ht5_zd a (by
          have h1 : 6 * (compileBlock post).initFrame + 5 ≤ MPost := le_max_right _ _
          have h2 : MPost ≤ MPost * Ein2 := Nat.le_mul_of_pos_right MPost (by dsimp only [Ein2]; omega)
          change a ≤ MPost * Ein2; omega))
    have ht6_midE0 : t6.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0 := by
      rw [ht6_frame _ (by omega) (by omega) (by omega),
        ht5_midP _ (le_refl _) (by omega) (by omega),
        ht4_frame _ (by omega) (by omega) (by omega),
        ht3_mid _ (le_refl _) (by omega) (by omega) (by omega),
        ht2_mid _ (le_refl _) (by omega), ht_midE0]
    have ht6_midEin2 : t6.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Ein2 := by
      rw [ht6_frame _ (by omega) (by omega) (by omega)]
      exact ht5_midEin2
    have ht6_bk : ∀ i < E0, t6.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = pt0.read (BitVec.ofNat w i) := fun i hi => by
      rw [ht6_frame _ (by omega) (by omega) (by omega),
        ht5_midP _ (by omega) (by omega) (by omega),
        ht4_frame _ (by omega) (by omega) (by omega),
        ht3_mid _ (by omega) (by omega) (by omega) (by omega),
        ht2_mid _ (by omega) (by omega), ht_bk i hi]
    have ht6_tail2 : ∀ i, Ein2 + 3 * pubWords.length ≤ i → i < 2 ^ (w - 1) → t6.read (BitVec.ofNat w i) = 0 := by
      intro i hi1 hi2
      by_cases hlt : i < maxTapePost
      · exact ht6_tail i hi1 hlt
      · have h20 : 20 ≤ maxTapePost := le_max_left _ _
        rw [ht6_frame i (by omega) (by omega) (by omega)]
        exact ht5_z i (by omega) hi2
    -- Tag value at `Ein2 + 1`
    let tag : ℕ := match pubOut x bits with | none => 0 | some _ => 1
    have htag_lem : ∀ (o : Option Output),
        0 < (Code.encode (Value := ℕ) o).length ∧
        (Code.encode (Value := ℕ) o)[0]? = some (match o with | none => 0 | some _ => 1) := by
      intro o; cases o <;> simp [encode_option_none, encode_option_some]
    have hpub0 : 0 < pubWords.length := (htag_lem (pubOut x bits)).1
    have htag_eq : pubWords[0]'hpub0 = tag := by
      have hq := (htag_lem (pubOut x bits)).2
      change pubWords[0]? = some tag at hq
      rw [List.getElem?_eq_getElem hpub0, Option.some.injEq] at hq
      exact hq
    have ht6_tag : t6.read (BitVec.ofNat w (Ein2 + 1)) = BitVec.ofNat w tag := by
      have h0 := (ht6_out 0 hpub0).2.1
      change t6.read (BitVec.ofNat w (Ein2 + 3 * 0 + 1)) = BitVec.ofNat w (pubWords[0]'hpub0) at h0
      simpa only [Nat.mul_zero, Nat.add_zero, htag_eq] using h0
    -- Stage 6b: glueCheckTag
    obtain ⟨tChk, kChk, hkChk, hRChk, hChk0, hChk2, hChk8, hChk9, hChkSv, hChkHi⟩ :=
      glueCheckTag_runs (Ein2 := Ein2) (tag := tag) hw₀20 hw_ge_w0 ω' (r x)
        (by dsimp only [Ein2]; omega) (by dsimp only [Ein2, Esol] at hPostBnd hSolBnd ⊢; omega) t6
        ⟨(ht6_lo 0 (by omega)).trans ht5_0, (ht6_lo 1 (by omega)).trans ht5_1,
         (ht6_lo 2 (by omega)).trans ht5_2⟩ ht6_midEin2 ht6_tag
    -- Combine stages 2..6b and shift `pos` by `pos`!
    have hAttRun' : (att.thenDo (glueCheckTag (w₀ := w₀))).Runs hw_ge_w0 ω' ⟨t, 0⟩ ⟨tChk, r x⟩
        (((((k2 + k3) + k4) + k5) + k6) + kChk) :=
      ((((hR2.thenDo hR3).thenDo hR4).thenDo hR5).thenDo hR6).thenDo hRChk
    have hAttRun : (att.thenDo (glueCheckTag (w₀ := w₀))).Runs hw_ge_w0 ω ⟨t, pos⟩ ⟨tChk, pos + r x⟩
        (((((k2 + k3) + k4) + k5) + k6) + kChk) := by
      simpa only [Nat.add_zero] using runs_shiftPos (d := pos) hAttRun'
    -- Step bound for `att.thenDo glueCheckTag`
    have hkAtt_le : (((((k2 + k3) + k4) + k5) + k6) + kChk) ≤
        (Citer - 1000 - 25 * MPre - 240 * cPost - 350) * budget x := by
      have hr_b : r x ≤ budget x := by omega
      have hEsol_b : Esol ≤ (3 * cPre + 9) * budget x := by
        dsimp only [Esol]; nlinarith only [hInW_b, hr_b, hbx1]
      have hOutW_b : outWords.length ≤ budget x := hOutWordsLen.trans (by omega)
      have hEin2_b : Ein2 ≤ 6 * budget x := by dsimp only [Ein2]; omega
      have hkPost_b : kPost ≤ 2 * cPost * budget x :=
        hkPost.trans ((Nat.mul_le_mul_left cPost (show outWords.length + 1 ≤ 2 * budget x by omega)).trans_eq (by ring))
      have hk2_b : k2 ≤ C_pre * (cPre + 1) * budget x := by
        have : kPre + 1 ≤ (cPre + 1) * budget x := by nlinarith only [hkPre, hTPre_b, hbx1]
        have := hk2.trans (Nat.mul_le_mul_left C_pre this); rwa [← Nat.mul_assoc] at this
      have hk3_b : k3 ≤ (5 * MPre * 3 + 5 * MPre * (w₀ + scale) + 120 * cPre + 520) * budget x := by
        have hME : 5 * MPre * (E0 + if r x = 0 then 0 else w) ≤
            (5 * MPre * 3 + 5 * MPre * (w₀ + scale)) * budget x := by
          change 5 * MPre * zCnt ≤ _; nlinarith only [hzCnt_b]
        nlinarith only [hk3, hME, hE0_b, hInW_b, hr_b, hbx1]
      have hk4_b : k4 ≤ 2 * C_sol * budget x := by
        have hk4' : k4 ≤ C_sol * (kSol + 1) := hk4
        have : kSol + 1 ≤ 2 * budget x := by omega
        nlinarith only [hk4', this]
      have hk5_b : k5 ≤ (5 * MPost * 6 + 75 * cPre + 750) * budget x := by
        have hME : 5 * MPost * (3 + 3 * outWords.length) ≤ 5 * MPost * 6 * budget x := by
          change 5 * MPost * Ein2 ≤ _; nlinarith only [hEin2_b]
        nlinarith only [hk5, hME, hEsol_b, hOutW_b, hbx1]
      have hk6_b : k6 ≤ C_post * (2 * cPost + 1) * budget x := by
        have : kPost + 1 ≤ (2 * cPost + 1) * budget x := by nlinarith only [hkPost_b, hbx1]
        have := hk6.trans (Nat.mul_le_mul_left C_post this); rwa [← Nat.mul_assoc] at this
      have hkChk_b : kChk ≤ 150 * budget x := by nlinarith only [hkChk, hbx1]
      have hsum_c : C_pre * (cPre + 1) + (5 * MPre * 3 + 5 * MPre * (w₀ + scale) + 120 * cPre + 520) +
          2 * C_sol + (5 * MPost * 6 + 75 * cPre + 750) + C_post * (2 * cPost + 1) + 150 ≤
          Citer - 1000 - 25 * MPre - 240 * cPost - 350 :=
        (citer_arith w₀ scale MPre MPost C_pre C_sol C_post cPre cPost).1
      nlinarith only [hk2_b, hk3_b, hk4_b, hk5_b, hk6_b, hkChk_b, hsum_c, hbx1]
    refine ⟨tChk, _, hkAtt_le, hAttRun, hChk2, hChk8, hChk9, ?_⟩
    change match pubOut x bits with
      | none => _
      | some y => _
    cases hpo : pubOut x bits with
    | none =>
      have htag0 : tag = 0 := by simp [tag, hpo]
      rw [htag0] at hChk0
      refine ⟨hChk0, ?_⟩
      have hpubLen1 : pubWords.length = 1 := by simp [pubWords, hpo, encode_option_none]
      have hMPre_le_z : MPre ≤ MPre * zCnt := Nat.le_mul_of_pos_right MPre (by dsimp only [zCnt, E0]; omega)
      have hRstBnd : E0 + Ein2 + 30 < 2 ^ (w - 2) := by
        have h1 : E0 + Ein2 + 30 ≤ 6 * N + 3 + 3 * Cp * N + 30 := by
          dsimp only [E0, Ein2]; nlinarith only [hE0_le, hOutWordsLen, hPolyN]
        have h2 : 6 * N + 3 + 3 * Cp * N + 30 ≤ 200 * Bspace * N := by nlinarith only [hB_solBnd, hN1]
        exact lt_of_le_of_lt (h1.trans h2) hBigW2
      obtain ⟨tNext, kRst, hkRst, hRRst, hN_lo, hN_z, hN_midE0, hN_bk, hN_hi0⟩ :=
        glueResetForRetry_runs (M_rst := MPre) (E0 := E0) (Ein2 := Ein2) hw₀20 hw_ge_w0 ω (pos + r x)
          hMPre_lt (by dsimp only [E0]; omega) (by dsimp only [Ein2]; omega)
          hRstBnd (by omega)
          tChk (fun i => pt0.read (BitVec.ofNat w i)) hPt0_0 hChk8 hChk9
          (fun i hi1 hi2 => by
            have h10 : 10 ≤ i := by dsimp only [Ein2] at hi1; omega
            rw [hChkHi i h10 (by omega)]
            exact ht6_tail2 i (by omega) hi2)
          ((hChkHi _ (by omega) (by omega)).trans ht6_midE0)
          ((hChkHi _ (by omega) (by omega)).trans ht6_midEin2)
          (fun i hi => (hChkHi _ (by omega) (by omega)).trans (ht6_bk i hi))
      have hEin2_b : Ein2 ≤ 6 * budget x := by dsimp only [Ein2]; omega
      refine ⟨tNext, kRst, by nlinarith only [hkRst, hE0_b, hEin2_b, hbx1], hRRst,
        hN_lo, hN_z, hN_midE0, hN_bk, hN_hi0⟩
    | some y =>
      have htag1 : tag = 1 := by simp [tag, hpo]
      rw [htag1] at hChk0
      refine ⟨hChk0, ?_⟩
      let yWords := Code.encode (Value := ℕ) y
      have hpub_eq : pubWords = 1 :: yWords := by simp [pubWords, yWords, hpo, encode_option_some]
      have hyLen : yWords.length ≤ cPost * (outWords.length + 1) := by
        have := hPubWordsLen; rw [hpub_eq] at this; simp at this; omega
      have hyLt : ∀ v ∈ yWords, v < 2 ^ w := fun v hv => hPubLt v (by rw [hpub_eq]; exact List.mem_cons_of_mem _ hv)
      have hFinBnd : E0 + Ein2 + 3 + 3 * yWords.length + 30 < 2 ^ (w - 2) := by
        have hy1 : yWords.length ≤ cPost * (Cp * N + 1) :=
          hyLen.trans (Nat.mul_le_mul_left cPost (by omega))
        have h1 : E0 + Ein2 + 3 + 3 * yWords.length + 30 ≤ 6 * N + 3 + 3 * Cp * N + 3 + 3 * (cPost * (Cp * N + 1)) + 30 := by
          dsimp only [E0, Ein2]; nlinarith only [hE0_le, hOutWordsLen, hPolyN, hy1]
        have h2 : 6 * N + 3 + 3 * Cp * N + 3 + 3 * (cPost * (Cp * N + 1)) + 30 ≤ 200 * Bspace * N := by
          have hfinN := Nat.mul_le_mul_right N hB_fin
          have h3 : 6 * N + 3 + 3 * Cp * N + 3 + 3 * (cPost * (Cp * N + 1)) + 30 =
              (6 + 3 * Cp + 3 * cPost * Cp) * N + (3 * cPost + 36) := by ring
          have h4 : 3 * cPost + 36 ≤ (3 * cPost + 36) * N := Nat.le_mul_of_pos_right _ hN1
          have h5 : 6 + 3 * Cp + 3 * cPost * Cp + (3 * cPost + 36) ≤
              200 * (100 + (Cp + 1) * (cPost + 20) * 20) := by
            have hR : (Cp + 1) * (cPost + 20) * 20 = 20 * Cp * cPost + 400 * Cp + 20 * cPost + 400 := by ring
            have hcomm : cPost * Cp = Cp * cPost := Nat.mul_comm _ _
            nlinarith only [hR, hcomm]
          have h5N := Nat.mul_le_mul_right N h5
          rw [h3]; nlinarith only [h4, h5N, hfinN]
        exact lt_of_le_of_lt (h1.trans h2) hBigW2
      obtain ⟨tFin, kFin, hkFin, hRFin, hF_orig, hF_out⟩ :=
        glueFinishStrip1_runs (E0 := E0) (Ein2 := Ein2) yWords hw₀20 hw_ge_w0 ω (pos + r x)
          (by dsimp only [E0]; omega) (by dsimp only [Ein2]; omega) hFinBnd
          tChk (fun i => pt0.read (BitVec.ofNat w i)) hPt0_0 hChk8 hChk9
          (fun j hj => by
            have hj1 : j + 1 < pubWords.length := by rw [hpub_eq]; simp; omega
            have hj' := ht6_out (j + 1) hj1
            have hidx : Ein2 + 3 + 3 * j = Ein2 + 3 * (j + 1) := by omega
            change t6.read (BitVec.ofNat w (Ein2 + 3 * (j + 1))) = BitVec.ofNat w 1 ∧
              t6.read (BitVec.ofNat w (Ein2 + 3 * (j + 1) + 1)) = BitVec.ofNat w (pubWords[j + 1]'hj1) ∧
              t6.read (BitVec.ofNat w (Ein2 + 3 * (j + 1) + 2)) = BitVec.ofNat w 0 at hj'
            simp only [hpub_eq, List.getElem_cons_succ] at hj'
            rw [hChkSv _ (by omega), hChkSv _ (by omega), hChkSv _ (by omega), hidx]
            exact hj')
          (by rw [hChkSv _ (by omega)]
              exact ht6_tail2 _ (by rw [hpub_eq]; simp; omega) (by omega))
          ((hChkHi _ (by omega) (by omega)).trans ht6_midE0)
          ((hChkHi _ (by omega) (by omega)).trans ht6_midEin2)
          (fun i hi => (hChkHi _ (by omega) (by omega)).trans (ht6_bk i hi))
      have hDecode : (TapeCoding.standard (Input := ℕ × Input) (Output := Output)).decode tFin = y := by
        let sizeF := E0 + 3 * yWords.length
        let tF_nat : ℕ → ℕ := fun i => (tFin.read (BitVec.ofNat w i)).toNat
        have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
        exact TapeBridge.finish x y (by omega) hxLt hyLt tFin (size := sizeF)
          (by dsimp only [sizeF, E0, yWords]; omega)
          (by dsimp only [sizeF]; nlinarith only [hFinBnd, hpow2, hpow1])
          (t := fun i => (pt0.read (BitVec.ofNat w i)).toNat)
          (t' := tF_nat)
          (fun _ _ => by simp [pt0]) (fun _ _ => by simp [tF_nat])
          (fun i hi => by simp only [tF_nat, hF_orig i hi])
          (fun j hj => by
            obtain ⟨o0, o1, o2⟩ := hF_out j hj
            have hv := hyLt _ (List.getElem_mem hj)
            simp only [tF_nat, E0, yWords] at o0 o1 o2 ⊢
            rw [o0, o1, o2]
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hv])
      have hyW_b : yWords.length ≤ 2 * cPost * budget x :=
        hyLen.trans ((Nat.mul_le_mul_left cPost (show outWords.length + 1 ≤ 2 * budget x by omega)).trans_eq (by ring))
      refine ⟨tFin, kFin, by nlinarith only [hkFin, hyW_b, hE0_b, hbx1], hRFin, hDecode⟩
  have hca := citer_arith w₀ scale MPre MPost C_pre C_sol C_post cPre cPost
  exact lasVegas_loop_driver hw₀20 hw_ge_w0 hbx1 hT_pos hca.2.1 hca.2.2.1 hca.2.2.2
    att x hw_def LVInv (pubOut x) spec (bad x) (hSome x) (hSound x)
    ((hFail x).trans (hHalf x)) hBackup_step hAttempt

end Formalgo.Lib.IR.LasVegasCompile

