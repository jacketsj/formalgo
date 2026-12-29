import Formalgo.Lib.IR.Compile
import Formalgo.Lib.IR.UniformBits

/-!
# Verified Compilation of Randomized `AlgoIR` Pipelines to `tdWordRAM.withChannel`

LLM-generated; not checked by a human.

Isolates **all** interaction with `Formalgo.Core.Channel` and `Formalgo.Core.Randomized`
(`tdWordRAM.withChannel`, `uniformWordStream`, `MachineFamily.SolvableZeroError`,
`MachineFamily.SolvableMonteCarlo`) in this single module.

Given three `AlgoIR.Prog`s:
* `pre` : converts public `Input` into `(InnerIn, r)` (where `r` is the number of fair bits),
* `solver` : runs the existing deterministic solver on `(InnerIn, bits : List ℕ)` → `InnerOut`,
* `post` : converts `InnerOut` into public `Output` (e.g. `Option PubOut` for zero-error or
  `PubOut` for Monte Carlo),

`compileChannel_sound` produces ONE single program on `tdWordRAM.withChannel` using
`compileProgram_sound_frame` as a black box, with
`O(T_pre + T_solver + T_post + |in| + r + |out| + w)` total steps.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Formalgo.Lib.IR.ChannelCompile

open Formalgo MeasureTheory Formalgo.Lib.IR Formalgo.Lib.IR.AlgoIR Formalgo.Lib.IR.UniformBits

/-- Fixed arithmetic operation set used by compiled `AlgoIR` channel programs. -/
abbrev chanOps : List WordRAM.Operation := [.less, .add, .sub, .mul, .div]

/-- Channel-extended `w`-bit word-RAM instruction. -/
abbrev CInstr (w : ℕ) :=
  Channel.Instruction (WInstr chanOps w) (BitVec w)

/-- Channel-extended `w`-bit word-RAM memory (`tape` + channel read position `pos`). -/
abbrev CMem (w : ℕ) := Channel.Memory (BitVec w) (BitVec w)

/-- Semantics of `TDWordRAM.withDivision.withWordChannel.on ω` at word size `w`. -/
def cSem (w : ℕ) (ω : ℕ → ℕ → Bool) : Semantics (CInstr w) Bool (CMem w) :=
  (TDWordRAM.withDivision.withWordChannel.on ω).semantics w

/-- Lift a `w₀`-bit channel instruction to `w ≥ w₀`. -/
def liftCInstr {w₀ w : ℕ} (h : w₀ ≤ w) : CInstr w₀ → CInstr w
  | .base ins => .base (WordRAM.liftInstruction h ins)
  | .receive dst => .receive (dst.setWidth' h)

theorem liftCInstr_eq {w₀ w : ℕ} (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (ins : CInstr w₀) :
    (TDWordRAM.withDivision.withWordChannel.on ω).lift h ins = liftCInstr h ins := by
  cases ins <;> rfl

/-! ## 1. Compositional Channel Code Fragments (`CFrag`) -/

/-- Finite-control fragment over `w₀`-bit channel instructions with distinguished exit `none`. -/
structure CFrag (w₀ : ℕ) where
  PC : Type
  finite : Fintype PC
  entry : Option PC
  instruction : PC → CInstr w₀
  next : PC → Bool → Option PC

namespace CFrag

inductive Trace {w₀ w : ℕ} (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (f : CFrag w₀) :
    Option f.PC → CMem w → CMem w → ℕ → Prop
  | exit (m : CMem w) : Trace h ω f none m m 0
  | step {pc : f.PC} {m mid out : CMem w} {b : Bool} {k : ℕ}
      (he : (cSem w ω).exec (liftCInstr h (f.instruction pc)) m = (some b, mid))
      (tail : Trace h ω f (f.next pc b) mid out k) :
      Trace h ω f (some pc) m out (k + 1)

def Runs {w₀ w : ℕ} (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (f : CFrag w₀)
    (m₁ m₂ : CMem w) (k : ℕ) : Prop :=
  f.Trace h ω f.entry m₁ m₂ k

def toProgram {w₀ : ℕ} (f : CFrag w₀) :
    @Program (Option f.PC) (CInstr w₀) Bool (letI := f.finite; inferInstance) _ := by
  letI := f.finite
  exact
    { init := f.entry
      instruction := fun pc => match pc with | none => .base .halt | some pc => f.instruction pc
      next := fun pc b => match pc with | none => none | some pc => f.next pc b }

theorem Trace.halts {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {f : CFrag w₀}
    {m₁ m₂ : CMem w} {pc : Option f.PC} {k : ℕ} (ht : f.Trace h ω pc m₁ m₂ k) :
    letI := f.finite
    (f.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).run
      (cSem w ω) (k + 1) ⟨pc, m₁⟩ = .halted ⟨none, m₂⟩ := by
  letI := f.finite
  induction ht with
  | exit m =>
    simp [Program.run, Program.step, Program.map, toProgram, cSem, TDWordRAM.withDivision,
      TDMachine.withWordChannel, TDMachine.withChannel, Semantics.withChannel, tdWordRAM,
      wordRAM, RAM.semantics, WordRAM.liftInstruction, RAM.Instruction.map]
  | @step pc m mid out b k he tail ih =>
    rw [Program.run]
    have hstep : (f.toProgram.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift h)).step
        (cSem w ω) ⟨some pc, m⟩ = .running ⟨f.next pc b, mid⟩ := by
      simp only [Program.step, Program.map, toProgram, liftCInstr_eq, he]
    rw [hstep]
    exact ih

theorem run_halted_mono {PC : Type*} [Fintype PC] {w : ℕ} {ω : ℕ → ℕ → Bool}
    {P : Program PC (CInstr w) Bool} {s f : Program.State PC (CMem w)} {n m : ℕ}
    (h : P.run (cSem w ω) n s = .halted f) (hle : n ≤ m) :
    P.run (cSem w ω) m s = .halted f := by
  induction n generalizing s m with
  | zero => simp [Program.run] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Program.run] at h ⊢
      cases hs : P.step (cSem w ω) s with
      | halted _ => rw [hs] at h; exact h
      | running _ => rw [hs] at h; exact ih h (by omega)

def single {w₀ : ℕ} (ins : CInstr w₀) : CFrag w₀ where
  PC := Unit
  finite := inferInstance
  entry := some ()
  instruction _ := ins
  next _ _ := none

theorem runs_single {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {ins : CInstr w₀}
    {m₁ m₂ : CMem w} {b : Bool}
    (he : (cSem w ω).exec (liftCInstr h ins) m₁ = (some b, m₂)) :
    (single ins).Runs h ω m₁ m₂ 1 :=
  Trace.step he (Trace.exit _)

def leftPC {w₀ : ℕ} (f g : CFrag w₀) : Option f.PC → Option (f.PC ⊕ g.PC)
  | none => g.entry.map Sum.inr
  | some pc => some (.inl pc)

def thenDo {w₀ : ℕ} (f g : CFrag w₀) : CFrag w₀ where
  PC := f.PC ⊕ g.PC
  finite := letI := f.finite; letI := g.finite; inferInstance
  entry := leftPC f g f.entry
  instruction := Sum.elim f.instruction g.instruction
  next pc b := match pc with
    | .inl pc => leftPC f g (f.next pc b)
    | .inr pc => (g.next pc b).map Sum.inr

private theorem seq_right {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {f g : CFrag w₀}
    {pc : Option g.PC} {m₁ m₂ : CMem w} {k : ℕ} (hg : g.Trace h ω pc m₁ m₂ k) :
    (f.thenDo g).Trace h ω (pc.map Sum.inr) m₁ m₂ k := by
  induction hg with
  | exit m => exact .exit m
  | step he _ ih => exact .step he ih

private theorem seq_left {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {f g : CFrag w₀}
    {pc : Option f.PC} {m₁ m₂ m₃ : CMem w} {k l : ℕ}
    (hf : f.Trace h ω pc m₁ m₂ k) (hg : g.Runs h ω m₂ m₃ l) :
    (f.thenDo g).Trace h ω (leftPC f g pc) m₁ m₃ (k + l) := by
  induction hf with
  | exit m => rw [Nat.zero_add]; exact seq_right hg
  | @step pc m mid out b k he _ ih =>
    rw [Nat.add_right_comm k 1 l]
    exact Trace.step he (ih hg)

theorem Runs.thenDo {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} {f g : CFrag w₀}
    {m₁ m₂ m₃ : CMem w} {k l : ℕ}
    (hf : f.Runs h ω m₁ m₂ k) (hg : g.Runs h ω m₂ m₃ l) :
    (f.thenDo g).Runs h ω m₁ m₃ (k + l) :=
  seq_left hf hg

def backPC {w₀ : ℕ} (f : CFrag w₀) : Option f.PC → Option (Unit ⊕ f.PC)
  | none => some (.inl ())
  | some pc => some (.inr pc)

/-- Repeat `body` while `test` returns `false` (exit when `test` returns `true`, i.e., `equal`). -/
def loopUntil {w₀ : ℕ} (test : CInstr w₀) (body : CFrag w₀) : CFrag w₀ where
  PC := Unit ⊕ body.PC
  finite := letI := body.finite; inferInstance
  entry := some (.inl ())
  instruction := Sum.elim (fun _ => test) body.instruction
  next pc b := match pc with
    | .inl _ => if b then none else backPC body body.entry
    | .inr pc => backPC body (body.next pc b)

private theorem loopUntil_body {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {body : CFrag w₀}
    {pc : Option body.PC} {m₁ m₂ m₃ : CMem w} {k l : ℕ}
    (hb : body.Trace h ω pc m₁ m₂ k) (ht : (loopUntil test body).Runs h ω m₂ m₃ l) :
    (loopUntil test body).Trace h ω (backPC body pc) m₁ m₃ (k + l) := by
  induction hb with
  | exit m => rw [Nat.zero_add]; exact ht
  | @step pc m mid out b k he _ ih =>
    rw [Nat.add_right_comm k 1 l]
    exact Trace.step he (ih ht)

theorem loopUntil_stop {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {body : CFrag w₀} {m₁ m₂ : CMem w}
    (ht : (cSem w ω).exec (liftCInstr h test) m₁ = (some true, m₂)) :
    (loopUntil test body).Runs h ω m₁ m₂ 1 :=
  Trace.step ht (Trace.exit _)

theorem loopUntil_step {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {body : CFrag w₀} {m₁ m₂ m₃ m₄ : CMem w} {k l : ℕ}
    (ht : (cSem w ω).exec (liftCInstr h test) m₁ = (some false, m₂))
    (hb : body.Runs h ω m₂ m₃ k) (tail : (loopUntil test body).Runs h ω m₃ m₄ l) :
    (loopUntil test body).Runs h ω m₁ m₄ (k + l + 1) :=
  Trace.step ht (loopUntil_body hb tail)

/-- Branch: if `test` returns `true`, run `yes`; if `false`, run `no`. -/
def choose {w₀ : ℕ} (test : CInstr w₀) (yes no : CFrag w₀) : CFrag w₀ where
  PC := Unit ⊕ (yes.PC ⊕ no.PC)
  finite := letI := yes.finite; letI := no.finite; inferInstance
  entry := some (.inl ())
  instruction := Sum.elim (fun _ => test) (Sum.elim yes.instruction no.instruction)
  next pc b := match pc with
    | .inl _ => if b then yes.entry.map (Sum.inr ∘ Sum.inl) else no.entry.map (Sum.inr ∘ Sum.inr)
    | .inr (.inl pc) => (yes.next pc b).map (Sum.inr ∘ Sum.inl)
    | .inr (.inr pc) => (no.next pc b).map (Sum.inr ∘ Sum.inr)

private theorem choose_yes {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {yes no : CFrag w₀} {pc : Option yes.PC} {m₁ m₂ : CMem w} {k : ℕ}
    (hy : yes.Trace h ω pc m₁ m₂ k) :
    (choose test yes no).Trace h ω (pc.map (Sum.inr ∘ Sum.inl)) m₁ m₂ k := by
  induction hy with
  | exit m => exact .exit m
  | step he _ ih => exact .step he ih

private theorem choose_no {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {yes no : CFrag w₀} {pc : Option no.PC} {m₁ m₂ : CMem w} {k : ℕ}
    (hn : no.Trace h ω pc m₁ m₂ k) :
    (choose test yes no).Trace h ω (pc.map (Sum.inr ∘ Sum.inr)) m₁ m₂ k := by
  induction hn with
  | exit m => exact .exit m
  | step he _ ih => exact .step he ih

theorem Runs.choose_true {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {yes no : CFrag w₀} {m₁ m₂ m₃ : CMem w} {k : ℕ}
    (ht : (cSem w ω).exec (liftCInstr h test) m₁ = (some true, m₂))
    (hy : yes.Runs h ω m₂ m₃ k) :
    (choose test yes no).Runs h ω m₁ m₃ (k + 1) :=
  Trace.step ht (choose_yes hy)

theorem Runs.choose_false {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {test : CInstr w₀} {yes no : CFrag w₀} {m₁ m₂ m₃ : CMem w} {k : ℕ}
    (ht : (cSem w ω).exec (liftCInstr h test) m₁ = (some false, m₂))
    (hn : no.Runs h ω m₂ m₃ k) :
    (choose test yes no).Runs h ω m₁ m₃ (k + 1) :=
  Trace.step ht (choose_no hn)

/-- Embed ANY compiled `NatProg` (`compileProgram chanOps prog hsup`) as a `CFrag` that exits
at its halt instruction without touching the channel position `pos`. -/
def ofNatProg {w₀ : ℕ} (prog : NatProg) (hsup : prog.supported chanOps)
    (hw₀ : natProgWidth prog ≤ w₀) : CFrag w₀ :=
  let P := compileProgram chanOps prog hsup
  let haltPC : Fin (totalPCs prog.length) :=
    ⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩
  { PC := Fin (totalPCs prog.length)
    finite := inferInstance
    entry := some P.init
    instruction := fun pc =>
      if pc = haltPC then .base (.copy 0 0)
      else .base (WordRAM.liftInstruction hw₀ (P.instruction pc))
    next := fun pc b =>
      if pc = haltPC then none else some (P.next pc b) }

private theorem liftInstruction_comp {w₁ w₂ w₃ : ℕ} (h1 : w₁ ≤ w₂) (h2 : w₂ ≤ w₃)
    (ins : WInstr chanOps w₁) :
    WordRAM.liftInstruction h2 (WordRAM.liftInstruction h1 ins) =
      WordRAM.liftInstruction (le_trans h1 h2) ins := by
  have hsw : ∀ x : BitVec w₁, (x.setWidth w₂).setWidth w₃ = x.setWidth w₃ := by
    intro x
    apply BitVec.eq_of_toNat_eq
    have hlt1 : x.toNat < 2 ^ w₁ := x.isLt
    have hlt2 : x.toNat < 2 ^ w₂ :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide : 0 < 2) h1)
    have hlt3 : x.toNat < 2 ^ w₃ :=
      lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
    simp [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
  cases ins with
  | const d v => simp [WordRAM.liftInstruction, RAM.Instruction.map, hsw]
  | copy d s => simp [WordRAM.liftInstruction, RAM.Instruction.map, hsw]
  | load d p => simp [WordRAM.liftInstruction, RAM.Instruction.map, hsw]
  | store p s => simp [WordRAM.liftInstruction, RAM.Instruction.map, hsw]
  | halt => simp [WordRAM.liftInstruction, RAM.Instruction.map]
  | extension e =>
    cases e with
    | equal l r =>
      simp [WordRAM.liftInstruction, RAM.Instruction.map, RAM.Arithmetic.map, hsw]
    | apply op d l r =>
      simp [WordRAM.liftInstruction, RAM.Instruction.map, RAM.Arithmetic.map, hsw]

theorem ofNatProg_runs {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    (prog : NatProg) (hsup : prog.supported chanOps) (hw₀ : natProgWidth prog ≤ w₀)
    {steps : ℕ} {pt ptFinal : Tape (BitVec w) (BitVec w)} {pos : ℕ}
    (hrun : ((compileProgram chanOps prog hsup).map
        (WordRAM.liftInstruction (le_trans hw₀ h))).run
      (wordRAM w chanOps).semantics steps
      ⟨(compileProgram chanOps prog hsup).init, pt⟩ =
      .halted ⟨⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩, ptFinal⟩) :
    ∃ k ≤ steps + 1, (ofNatProg prog hsup hw₀).Runs h ω ⟨pt, pos⟩ ⟨ptFinal, pos⟩ k := by
  let P := compileProgram chanOps prog hsup
  let haltPC : Fin (totalPCs prog.length) :=
    ⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩
  have hgen : ∀ (n : ℕ) (pc : Fin (totalPCs prog.length)) (t : Tape (BitVec w) (BitVec w)),
      (P.map (WordRAM.liftInstruction (le_trans hw₀ h))).run (wordRAM w chanOps).semantics n ⟨pc, t⟩ =
        .halted ⟨haltPC, ptFinal⟩ →
      ∃ k ≤ n + 1, (ofNatProg prog hsup hw₀).Trace h ω (some pc) ⟨t, pos⟩ ⟨ptFinal, pos⟩ k := by
    intro n
    induction n with
    | zero => intro pc t h0; simp [Program.run] at h0
    | succ n ih =>
      intro pc t hn
      by_cases heq : pc = haltPC
      · subst heq
        have hhalt_ins : (P.map (WordRAM.liftInstruction (le_trans hw₀ h))).instruction haltPC =
            .halt := by
          have hsz := compileSteps_size chanOps prog hsup
          have hlt : epiloguePC prog.length + 24 < (compileSteps chanOps prog hsup).size := by
            rw [hsz]; unfold totalPCs epilogueLen; omega
          have h1 : (compileSteps chanOps prog hsup)[epiloguePC prog.length + 24]'hlt =
              { instr := .halt, nextT := epiloguePC prog.length + 24,
                nextF := epiloguePC prog.length + 24 } := by
            unfold compileSteps
            simp only [List.getElem_toArray, List.append_assoc]
            have hgo : ∀ (i : ℕ) (rest : List NatInstr) (hr : ∀ ins ∈ rest, ins.supported chanOps),
                (compileSteps.go chanOps prog hsup.1 hsup.2.2.1 i rest hr).length =
                  slotStride * rest.length := by
              intro i rest hr
              induction rest generalizing i with
              | nil => simp [compileSteps.go]
              | cons x xs ixs =>
                simp only [compileSteps.go, List.length_append, List.length_cons]
                have hcl : (compileInstr chanOps prog.length i hsup.1 hsup.2.2.1 x
                  (hr x List.mem_cons_self) (w₀ := natProgWidth prog)).length = slotStride := by
                  cases x <;> rfl
                rw [hcl, ixs (i + 1) _]; unfold slotStride; omega
            have hpro : (buildPrologue chanOps hsup.1 hsup.2.1 hsup.2.2.1
                (w₀ := natProgWidth prog)).length = prologueLen := rfl
            have hepi : (buildEpilogue chanOps (epiloguePC prog.length)
                hsup.1 hsup.2.1 hsup.2.2.1 (w₀ := natProgWidth prog)).length = epilogueLen := rfl
            rw [List.getElem_append_right (by rw [hpro]; unfold epiloguePC; omega)]
            rw [List.getElem_append_right (by rw [hpro, hgo]; unfold epiloguePC; omega)]
            have hidx2 : epiloguePC prog.length + 24 -
                (buildPrologue chanOps hsup.1 hsup.2.1 hsup.2.2.1
                    (w₀ := natProgWidth prog)).length -
                (compileSteps.go chanOps prog hsup.1 hsup.2.2.1 0 prog hsup.2.2.2).length = 24 := by
              rw [hpro, hgo]; unfold epiloguePC; omega
            have h24 : 24 < (buildEpilogue chanOps (epiloguePC prog.length)
                hsup.1 hsup.2.1 hsup.2.2.1 (w₀ := natProgWidth prog)).length := by
              rw [hepi]; unfold epilogueLen; omega
            have hget : (buildEpilogue chanOps (epiloguePC prog.length)
                hsup.1 hsup.2.1 hsup.2.2.1 (w₀ := natProgWidth prog))[
                epiloguePC prog.length + 24 -
                (buildPrologue chanOps hsup.1 hsup.2.1 hsup.2.2.1
                    (w₀ := natProgWidth prog)).length -
                (compileSteps.go chanOps prog hsup.1 hsup.2.2.1 0 prog hsup.2.2.2).length]'(by
                rw [hidx2]; exact h24) =
                (buildEpilogue chanOps (epiloguePC prog.length)
                  hsup.1 hsup.2.1 hsup.2.2.1 (w₀ := natProgWidth prog))[24]'h24 := by
              congr 1
            exact hget
          change WordRAM.liftInstruction (le_trans hw₀ h)
            ((compileSteps chanOps prog hsup)[epiloguePC prog.length + 24]'hlt).instr = .halt
          rw [h1]; rfl
        have hstep : (P.map (WordRAM.liftInstruction (le_trans hw₀ h))).step
            (wordRAM w chanOps).semantics ⟨haltPC, t⟩ = .halted ⟨haltPC, t⟩ := by
          simp [Program.step, hhalt_ins, wordRAM, RAM.semantics]
        simp only [Program.run, hstep, Status.halted.injEq, Program.State.mk.injEq, true_and] at hn
        subst hn
        refine ⟨1, by omega, ?_⟩
        have hcopy : (cSem w ω).exec (liftCInstr h ((ofNatProg prog hsup hw₀).instruction haltPC))
            ⟨t, pos⟩ = (some true, ⟨t, pos⟩) := by
          have hwr : t.write (BitVec.ofNat w 0) (t.read (BitVec.ofNat w 0)) = t := by
            cases t with
            | mk r =>
              simp only [Tape.write]
              congr 1; funext a
              split_ifs with ha
              · rw [ha]
              · rfl
          simp [ofNatProg, haltPC, liftCInstr, cSem, TDWordRAM.withDivision,
            TDMachine.withWordChannel, TDMachine.withChannel, Semantics.withChannel, tdWordRAM,
            wordRAM, RAM.semantics, WordRAM.liftInstruction, RAM.Instruction.map, hwr]
        have hnext : (ofNatProg prog hsup hw₀).next haltPC true = none := by
          simp [ofNatProg, haltPC]
        refine Trace.step hcopy ?_
        rw [hnext]
        exact Trace.exit _
      · simp only [Program.run, Program.step] at hn
        cases hex : (wordRAM w chanOps).semantics.exec
            ((P.map (WordRAM.liftInstruction (le_trans hw₀ h))).instruction pc) t with
        | mk out t' =>
          rw [hex] at hn
          cases out with
          | none =>
            simp only [Status.halted.injEq, Program.State.mk.injEq] at hn
            exact (heq hn.1).elim
          | some b =>
            obtain ⟨k, hk, htr⟩ := ih (P.next pc b) t' hn
            refine ⟨k + 1, by omega, ?_⟩
            have hcex : (cSem w ω).exec (liftCInstr h ((ofNatProg prog hsup hw₀).instruction pc))
                ⟨t, pos⟩ = (some b, ⟨t', pos⟩) := by
              have hne' : pc ≠ ⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩ := heq
              simp only [ofNatProg, hne', ↓reduceIte, liftCInstr, liftInstruction_comp, cSem,
                TDWordRAM.withDivision, TDMachine.withWordChannel, TDMachine.withChannel,
                Semantics.withChannel, tdWordRAM]
              have hinst : WordRAM.liftInstruction (le_trans hw₀ h) (P.instruction pc) =
                  (P.map (WordRAM.liftInstruction (le_trans hw₀ h))).instruction pc := rfl
              rw [hinst]
              have h1 := congrArg Prod.fst hex
              have h2 := congrArg Prod.snd hex
              exact Prod.ext h1 (congrArg (fun tp => Channel.Memory.mk tp pos) h2)
            have hnext : (ofNatProg prog hsup hw₀).next pc b = some (P.next pc b) := by
              have hne' : pc ≠ ⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩ := heq
              simp [ofNatProg, P, hne']
            refine Trace.step hcex ?_
            rw [hnext]
            exact htr
  exact hgen steps P.init pt hrun

end CFrag

/-! ## 2. Basic `BitVec` Helpers and Elementary Channel Instructions -/

def ciConst {w₀ : ℕ} (d v : ℕ) : CInstr w₀ :=
  .base (.const (BitVec.ofNat w₀ d) (BitVec.ofNat w₀ v))

def ciCopy {w₀ : ℕ} (d s : ℕ) : CInstr w₀ :=
  .base (.copy (BitVec.ofNat w₀ d) (BitVec.ofNat w₀ s))

def ciLoad {w₀ : ℕ} (d p : ℕ) : CInstr w₀ :=
  .base (.load (BitVec.ofNat w₀ d) (BitVec.ofNat w₀ p))

def ciStore {w₀ : ℕ} (p s : ℕ) : CInstr w₀ :=
  .base (.store (BitVec.ofNat w₀ p) (BitVec.ofNat w₀ s))

def ciOp {w₀ : ℕ} (op : WordRAM.Operation) (hop : op ∈ chanOps) (d l r : ℕ) : CInstr w₀ :=
  .base (.extension (.apply ⟨op, hop⟩ (BitVec.ofNat w₀ d) (BitVec.ofNat w₀ l) (BitVec.ofNat w₀ r)))

def ciEq {w₀ : ℕ} (l r : ℕ) : CInstr w₀ :=
  .base (.extension (.equal (BitVec.ofNat w₀ l) (BitVec.ofNat w₀ r)))

def ciRecv {w₀ : ℕ} (d : ℕ) : CInstr w₀ :=
  .receive (BitVec.ofNat w₀ d)

theorem sw_ofNat {w₀ w n : ℕ} (h : w₀ ≤ w) (hn : n < 2 ^ w₀) :
    (BitVec.ofNat w₀ n).setWidth w = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  have hlt : n < 2 ^ w := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlt]

theorem exec_const {w₀ w d v : ℕ} (h : w₀ ≤ w) (hd : d < 2 ^ w₀) (hv : v < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) d v)) ⟨t, pos⟩ =
      (some true, ⟨t.write (BitVec.ofNat w d) (BitVec.ofNat w v), pos⟩) := by
  simp [cSem, liftCInstr, ciConst, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, wordRAM, RAM.semantics,
    WordRAM.liftInstruction, RAM.Instruction.map, sw_ofNat h hd, sw_ofNat h hv]

theorem exec_copy {w₀ w d s : ℕ} (h : w₀ ≤ w) (hd : d < 2 ^ w₀) (hs : s < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciCopy (w₀ := w₀) d s)) ⟨t, pos⟩ =
      (some true, ⟨t.write (BitVec.ofNat w d) (t.read (BitVec.ofNat w s)), pos⟩) := by
  simp [cSem, liftCInstr, ciCopy, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, wordRAM, RAM.semantics,
    WordRAM.liftInstruction, RAM.Instruction.map, sw_ofNat h hd, sw_ofNat h hs]

theorem exec_load {w₀ w d p : ℕ} (h : w₀ ≤ w) (hd : d < 2 ^ w₀) (hp : p < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) d p)) ⟨t, pos⟩ =
      (some true, ⟨t.write (BitVec.ofNat w d) (t.read (t.read (BitVec.ofNat w p))), pos⟩) := by
  simp [cSem, liftCInstr, ciLoad, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, wordRAM, RAM.semantics,
    WordRAM.liftInstruction, RAM.Instruction.map, sw_ofNat h hd, sw_ofNat h hp]

theorem exec_store {w₀ w p s : ℕ} (h : w₀ ≤ w) (hp : p < 2 ^ w₀) (hs : s < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) p s)) ⟨t, pos⟩ =
      (some true, ⟨t.write (t.read (BitVec.ofNat w p)) (t.read (BitVec.ofNat w s)), pos⟩) := by
  simp [cSem, liftCInstr, ciStore, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, wordRAM, RAM.semantics,
    WordRAM.liftInstruction, RAM.Instruction.map, sw_ofNat h hp, sw_ofNat h hs]

theorem exec_op {w₀ w d l r : ℕ} {op : WordRAM.Operation} (hop : op ∈ chanOps)
    (h : w₀ ≤ w) (hd : d < 2 ^ w₀) (hl : l < 2 ^ w₀) (hr : r < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) op hop d l r)) ⟨t, pos⟩ =
      let f : BitVec w → BitVec w → BitVec w := match op with
        | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·)
        | .mod => (· % ·) | .less => fun a b => if a < b then 1 else 0
        | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)
        | .shiftLeft => (· <<< ·) | .shiftRight => (· >>> ·)
      (some true, ⟨t.write (BitVec.ofNat w d)
        (f (t.read (BitVec.ofNat w l)) (t.read (BitVec.ofNat w r))), pos⟩) := by
  cases op <;> simp [cSem, liftCInstr, ciOp, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, wordRAM, RAM.semantics,
    RAM.arithmetic, WordRAM.liftInstruction, RAM.Instruction.map, RAM.Arithmetic.map,
    sw_ofNat h hd, sw_ofNat h hl, sw_ofNat h hr]

theorem exec_eq {w₀ w l r : ℕ} (h : w₀ ≤ w) (hl : l < 2 ^ w₀) (hr : r < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) l r)) ⟨t, pos⟩ =
      (some (decide (t.read (BitVec.ofNat w l) = t.read (BitVec.ofNat w r))), ⟨t, pos⟩) := by
  simp [cSem, liftCInstr, ciEq, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, wordRAM, RAM.semantics,
    RAM.arithmetic, WordRAM.liftInstruction, RAM.Instruction.map, RAM.Arithmetic.map,
    sw_ofNat h hl, sw_ofNat h hr]

theorem exec_recv {w₀ w d : ℕ} (h : w₀ ≤ w) (hd : d < 2 ^ w₀)
    (ω : ℕ → ℕ → Bool) (t : Tape (BitVec w) (BitVec w)) (pos : ℕ) :
    (cSem w ω).exec (liftCInstr h (ciRecv (w₀ := w₀) d)) ⟨t, pos⟩ =
      (some true, ⟨t.write (BitVec.ofNat w d) (channelWord w (ω pos)), pos + 1⟩) := by
  simp [cSem, liftCInstr, ciRecv, channelWord, TDWordRAM.withDivision, TDMachine.withWordChannel,
    TDMachine.withChannel, Semantics.withChannel, tdWordRAM, sw_ofNat h hd]

/-! ## 3. BitVec / Tape Helpers and Glue Primitives -/

theorem hAdd : WordRAM.Operation.add ∈ chanOps := by simp [chanOps]
theorem hSub : WordRAM.Operation.sub ∈ chanOps := by simp [chanOps]
theorem hMul : WordRAM.Operation.mul ∈ chanOps := by simp [chanOps]
theorem hDiv : WordRAM.Operation.div ∈ chanOps := by simp [chanOps]
theorem hLess : WordRAM.Operation.less ∈ chanOps := by simp [chanOps]

theorem bv_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hne h

theorem bv_add {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem bv_sub {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ w)]
  have h1 : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv_sub_zero_one {w : ℕ} (hw : 1 ≤ w) :
    BitVec.ofNat w 0 - BitVec.ofNat w 1 = BitVec.ofNat w (2 ^ w - 1) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)]
  simp [Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)]

private theorem bv_mul {w a b : ℕ} :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]

private theorem bv_div {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a / BitVec.ofNat w b = BitVec.ofNat w (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt ((Nat.div_le_self a b).trans_lt ha)]

private theorem bv_less {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (if BitVec.ofNat w a < BitVec.ofNat w b then (1 : BitVec w) else 0) =
      BitVec.ofNat w (if a < b then 1 else 0) := by
  have hlt : (BitVec.ofNat w a < BitVec.ofNat w b) ↔ a < b := by
    change (BitVec.ofNat w a).toNat < (BitVec.ofNat w b).toNat ↔ a < b
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · rw [if_pos (hlt.mpr h), if_pos h]; rfl
  · rw [if_neg (mt hlt.mp h), if_neg h]; rfl

theorem read_wr_self {w : ℕ} (t : Tape (BitVec w) (BitVec w)) (a v : BitVec w) :
    (t.write a v).read a = v := by
  simp [Tape.write]

private theorem read_wr_ne {w : ℕ} (t : Tape (BitVec w) (BitVec w)) {a b : BitVec w}
    (hne : a ≠ b) (v : BitVec w) : (t.write a v).read b = t.read b := by
  simp [Tape.write, hne.symm]

theorem read_wr_nat_ne {w a b : ℕ} (t : Tape (BitVec w) (BitVec w))
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) (v : BitVec w) :
    (t.write (BitVec.ofNat w a) v).read (BitVec.ofNat w b) = t.read (BitVec.ofNat w b) :=
  read_wr_ne t (bv_ne ha hb hne) v

/-- Peel off `Tape.write` layers at `BitVec.ofNat w` addresses using `omega`. -/
local macro "tape_peel" : tactic =>
  `(tactic| repeat first
    | rw [read_wr_self]
    | rw [read_wr_nat_ne _ (by omega) (by omega) (by omega)])

theorem small_lt_w0 {w₀ n : ℕ} (hw₀ : 20 ≤ w₀) (hn : n < 100) : n < 2 ^ w₀ := by
  have h20 : 100 ≤ 2 ^ 20 := by decide
  exact lt_of_lt_of_le hn (le_trans h20 (Nat.pow_le_pow_right (by decide : 0 < 2) hw₀))

/-- Snapshot view of `T_before[a]` during a glue stage (`a < 2^w - 20`). -/
def saved (w : ℕ) (t : Tape (BitVec w) (BitVec w)) (a : ℕ) : BitVec w :=
  if a < 10 then t.read (BitVec.ofNat w (2 ^ w - 1 - a)) else t.read (BitVec.ofNat w a)

/-- Output-buffer view of `T_after[a]` during a glue stage (`a < 2^w - 20`). -/
def staged (w : ℕ) (t : Tape (BitVec w) (BitVec w)) (a : ℕ) : BitVec w :=
  if a < 10 then t.read (BitVec.ofNat w (2 ^ w - 11 - a)) else t.read (BitVec.ofNat w a)

def seqList {w₀ : ℕ} : List (CInstr w₀) → CFrag w₀
  | [] => { PC := Empty, finite := inferInstance, entry := none,
            instruction := Empty.elim, next := Empty.elim }
  | ins :: rest => (CFrag.single ins).thenDo (seqList rest)

theorem runs_seqNil {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool} (m : CMem w) :
    (seqList (w₀ := w₀) []).Runs h ω m m 0 :=
  CFrag.Trace.exit m

theorem runs_seqCons {w₀ w : ℕ} {h : w₀ ≤ w} {ω : ℕ → ℕ → Bool}
    {ins : CInstr w₀} {rest : List (CInstr w₀)} {m₁ m₂ m₃ : CMem w} {b : Bool} {k : ℕ}
    (he : (cSem w ω).exec (liftCInstr h ins) m₁ = (some b, m₂))
    (hr : (seqList rest).Runs h ω m₂ m₃ k) :
    (seqList (ins :: rest)).Runs h ω m₁ m₃ (1 + k) :=
  CFrag.Runs.thenDo (CFrag.runs_single he) hr

/-- Helper: decrement `r0` by `r2 (= 1)` and store `reg` at `T[r0]`. -/
private def decStore {w₀ : ℕ} (reg : ℕ) : CFrag w₀ :=
  seqList [ciOp .sub hSub 0 0 2, ciStore 0 reg]

private theorem decStore_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    {reg addr : ℕ} (hreg : 3 ≤ reg) (hreg9 : reg ≤ 9) (haddr : 20 ≤ addr) (haddrW : addr < 2 ^ w)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr0 : t.read (BitVec.ofNat w 0) = BitVec.ofNat w addr)
    (hr2 : t.read (BitVec.ofNat w 2) = BitVec.ofNat w 1) :
    ∃ t', (decStore (w₀ := w₀) reg).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ 2 ∧
      t'.read (BitVec.ofNat w 0) = BitVec.ofNat w (addr - 1) ∧
      t'.read (BitVec.ofNat w (addr - 1)) = t.read (BitVec.ofNat w reg) ∧
      (∀ a < 2 ^ w, a ≠ 0 → a ≠ addr - 1 → t'.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let t1 := t.write (BitVec.ofNat w 0) (BitVec.ofNat w (addr - 1))
  let t2 := t1.write (BitVec.ofNat w (addr - 1)) (t.read (BitVec.ofNat w reg))
  have h1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 0 2)) ⟨t, pos⟩ =
      (some true, ⟨t1, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 2 (by omega))]
    dsimp only [t1]; rw [hr0, hr2, bv_sub (by omega) haddrW]
  have h2 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 reg)) ⟨t1, pos⟩ =
      (some true, ⟨t2, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm reg (by omega))]
    dsimp only [t2, t1]; tape_peel
  refine ⟨t2, runs_seqCons h1 (runs_seqCons h2 (runs_seqNil _)), ?_, ?_, ?_⟩
  · dsimp only [t2, t1]; tape_peel
  · dsimp only [t2, t1]; tape_peel
  · intro a ha hne0 hne1; dsimp only [t2, t1]; tape_peel

/-- Save `T[0..9]` to `T[2^w - 1 .. 2^w - 10]`, initialize `staged[0..9]` to `[1, w, 0, ..., 0]`,
and set `r8 = 2^w - 1`. -/
def saveLow10 {w₀ : ℕ} : CFrag w₀ :=
  let head : CFrag w₀ := seqList
    [ ciOp .sub hSub 0 2 0, ciConst 2 1, ciStore 0 2,
      ciOp .sub hSub 0 0 2, ciStore 0 1,
      ciOp .sub hSub 0 0 2, ciConst 1 0, ciStore 0 1 ]
  let tail : CFrag w₀ := seqList
    [ ciOp .sub hSub 0 0 2, ciStore 0 2,
      ciOp .sub hSub 8 1 2, ciOp .sub hSub 3 8 2, ciLoad 4 3,
      ciOp .sub hSub 0 0 2, ciStore 0 4,
      ciConst 3 0, ciConst 4 8 ]
  let zeroBody : CFrag w₀ := seqList
    [ ciOp .sub hSub 0 0 2, ciStore 0 1, ciOp .add hAdd 3 3 2 ]
  ((((((((head.thenDo (decStore 3)).thenDo (decStore 4)).thenDo (decStore 5))
    |>.thenDo (decStore 6)).thenDo (decStore 7)).thenDo (decStore 8))
    |>.thenDo (decStore 9)).thenDo tail).thenDo (CFrag.loopUntil (ciEq 3 4) zeroBody)

theorem saveLow10_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (h0 : t.read (BitVec.ofNat w 0) = BitVec.ofNat w 1)
    (h1 : t.read (BitVec.ofNat w 1) = BitVec.ofNat w w)
    (h2 : t.read (BitVec.ofNat w 2) = BitVec.ofNat w 0) :
    ∃ t' k, k ≤ 80 ∧
      (saveLow10 (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      (∀ i < 10, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w i)) ∧
      t'.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 ∧
      t'.read (BitVec.ofNat w (2 ^ w - 12)) = BitVec.ofNat w w ∧
      (∀ i, 2 ≤ i → i < 10 → t'.read (BitVec.ofNat w (2 ^ w - 11 - i)) = BitVec.ofNat w 0) ∧
      (∀ a, 10 ≤ a → a < 2 ^ w - 20 → t'.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  -- Stage A: save T[0..2] (8 instructions)
  let s1 := t.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 1))
  let s2 := s1.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
  let s3 := s2.write (BitVec.ofNat w (2 ^ w - 1)) (BitVec.ofNat w 1)
  let s4 := s3.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 2))
  let s5 := s4.write (BitVec.ofNat w (2 ^ w - 2)) (BitVec.ofNat w w)
  let s6 := s5.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 3))
  let s7 := s6.write (BitVec.ofNat w 1) (BitVec.ofNat w 0)
  let s8 := s7.write (BitVec.ofNat w (2 ^ w - 3)) (BitVec.ofNat w 0)
  have hs1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 2 0)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 2 (by omega)) (hsm 0 (by omega))]
    dsimp only [s1]; rw [h2, h0, bv_sub_zero_one (by omega)]
  have hs2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 1)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 1 (by omega)) _ _ _
  have hs3 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 2)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 2 (by omega))]; dsimp only [s3, s2, s1]; tape_peel
  have hs4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 0 2)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 2 (by omega))]
    dsimp only [s4, s3, s2, s1]; tape_peel
    rw [bv_sub (by omega : 1 ≤ 2 ^ w - 1) (by omega)]; rfl
  have hs5 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 1)) ⟨s4, pos⟩ = (some true, ⟨s5, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 1 (by omega))]
    dsimp only [s5, s4, s3, s2, s1]; tape_peel; rw [h1]
  have hs6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 0 2)) ⟨s5, pos⟩ = (some true, ⟨s6, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 2 (by omega))]
    dsimp only [s6, s5, s4, s3, s2, s1]; tape_peel
    rw [bv_sub (by omega : 1 ≤ 2 ^ w - 2) (by omega)]; rfl
  have hs7 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 0)) ⟨s6, pos⟩ = (some true, ⟨s7, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 0 (by omega)) _ _ _
  have hs8 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 1)) ⟨s7, pos⟩ = (some true, ⟨s8, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 1 (by omega))]
    dsimp only [s8, s7, s6]; tape_peel
  have hhead : (seqList (w₀ := w₀) [ciOp .sub hSub 0 2 0, ciConst 2 1, ciStore 0 2,
      ciOp .sub hSub 0 0 2, ciStore 0 1, ciOp .sub hSub 0 0 2, ciConst 1 0, ciStore 0 1]).Runs
      h ω ⟨t, pos⟩ ⟨s8, pos⟩ 8 :=
    runs_seqCons hs1 <| runs_seqCons hs2 <| runs_seqCons hs3 <| runs_seqCons hs4 <|
      runs_seqCons hs5 <| runs_seqCons hs6 <| runs_seqCons hs7 <| runs_seqCons hs8 (runs_seqNil _)
  have h8_0 : s8.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 3) := by dsimp only [s8, s7, s6]; tape_peel
  have h8_1 : s8.read (BitVec.ofNat w 1) = BitVec.ofNat w 0 := by dsimp only [s8, s7]; tape_peel
  have h8_2 : s8.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 := by dsimp only [s8, s7, s6, s5, s4, s3, s2]; tape_peel
  have h8_hi : ∀ i < 3, s8.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w i) := by
    intro i hi; interval_cases i
    · dsimp only [s8, s7, s6, s5, s4, s3]; rw [Nat.sub_zero]; tape_peel; exact h0.symm
    · dsimp only [s8, s7, s6, s5]; rw [show 2 ^ w - 1 - 1 = 2 ^ w - 2 by omega]; tape_peel; exact h1.symm
    · dsimp only [s8]; rw [show 2 ^ w - 1 - 2 = 2 ^ w - 3 by omega]; tape_peel; exact h2.symm
  have h8_mid : ∀ a, 3 ≤ a → a < 2 ^ w - 3 → s8.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a) := by
    intro a ha1 ha2; dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]; tape_peel
  -- Stage B: save T[3..9] via 7 opaque `decStore_runs` calls
  have hstep : ∀ (k : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      3 ≤ k → k ≤ 9 →
      cur.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - k) →
      cur.read (BitVec.ofNat w 1) = BitVec.ofNat w 0 →
      cur.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 →
      (∀ i < k, cur.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w i)) →
      (∀ a, 3 ≤ a → a < 2 ^ w - k → cur.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) →
      ∃ nxt, (decStore (w₀ := w₀) k).Runs h ω ⟨cur, pos⟩ ⟨nxt, pos⟩ 2 ∧
        nxt.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - (k + 1)) ∧
        nxt.read (BitVec.ofNat w 1) = BitVec.ofNat w 0 ∧
        nxt.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 ∧
        (∀ i < k + 1, nxt.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w i)) ∧
        (∀ a, 3 ≤ a → a < 2 ^ w - (k + 1) → nxt.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
    intro k cur hk3 hk9 c0 c1 c2 chi cmid
    obtain ⟨nxt, hrun, n0, nsv, noth⟩ := decStore_runs hw₀ h ω hk3 hk9 (by omega) (by omega) cur pos c0 c2
    have hkeq : 2 ^ w - k - 1 = 2 ^ w - (k + 1) := by omega
    refine ⟨nxt, hrun, by rwa [← hkeq],
      (noth 1 (by omega) (by omega) (by omega)).trans c1,
      (noth 2 (by omega) (by omega) (by omega)).trans c2, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik; rw [show 2 ^ w - 1 - i = 2 ^ w - i - 1 by omega, nsv, cmid i hk3 (by omega)]
      · exact (noth _ (by omega) (by omega) (by omega)).trans (chi i (by omega))
    · intro a ha1 ha2
      exact (noth a (by omega) (by omega) (by omega)).trans (cmid a ha1 (by omega))
  obtain ⟨u3, hu3, u3_0, u3_1, u3_2, u3_hi, u3_m⟩ := hstep 3 s8 (by omega) (by omega) h8_0 h8_1 h8_2 h8_hi h8_mid
  obtain ⟨u4, hu4, u4_0, u4_1, u4_2, u4_hi, u4_m⟩ := hstep 4 u3 (by omega) (by omega) u3_0 u3_1 u3_2 u3_hi u3_m
  obtain ⟨u5, hu5, u5_0, u5_1, u5_2, u5_hi, u5_m⟩ := hstep 5 u4 (by omega) (by omega) u4_0 u4_1 u4_2 u4_hi u4_m
  obtain ⟨u6, hu6, u6_0, u6_1, u6_2, u6_hi, u6_m⟩ := hstep 6 u5 (by omega) (by omega) u5_0 u5_1 u5_2 u5_hi u5_m
  obtain ⟨u7, hu7, u7_0, u7_1, u7_2, u7_hi, u7_m⟩ := hstep 7 u6 (by omega) (by omega) u6_0 u6_1 u6_2 u6_hi u6_m
  obtain ⟨u8, hu8, u8_0, u8_1, u8_2, u8_hi, u8_m⟩ := hstep 8 u7 (by omega) (by omega) u7_0 u7_1 u7_2 u7_hi u7_m
  obtain ⟨u9, hu9, u9_0, u9_1, u9_2, u9_hi, u9_m⟩ := hstep 9 u8 (by omega) (by omega) u8_0 u8_1 u8_2 u8_hi u8_m
  -- Stage C: initialize staged[0..1], r8 = 2^w - 1, r3 = 0, r4 = 8 (9 instructions)
  let v1 := u9.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 11))
  let v2 := v1.write (BitVec.ofNat w (2 ^ w - 11)) (BitVec.ofNat w 1)
  let v3 := v2.write (BitVec.ofNat w 8) (BitVec.ofNat w (2 ^ w - 1))
  let v4 := v3.write (BitVec.ofNat w 3) (BitVec.ofNat w (2 ^ w - 2))
  let v5 := v4.write (BitVec.ofNat w 4) (BitVec.ofNat w w)
  let v6 := v5.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 12))
  let v7 := v6.write (BitVec.ofNat w (2 ^ w - 12)) (BitVec.ofNat w w)
  let v8 := v7.write (BitVec.ofNat w 3) (BitVec.ofNat w 0)
  let v9 := v8.write (BitVec.ofNat w 4) (BitVec.ofNat w 8)
  have hu9_w : u9.read (BitVec.ofNat w (2 ^ w - 2)) = BitVec.ofNat w w := by
    have := u9_hi 1 (by omega); rw [show 2 ^ w - 1 - 1 = 2 ^ w - 2 by omega, h1] at this; exact this
  have hv1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 0 2)) ⟨u9, pos⟩ = (some true, ⟨v1, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 2 (by omega))]
    dsimp only [v1]; rw [u9_0, u9_2, bv_sub (by omega : 1 ≤ 2 ^ w - 10) (by omega)]; rfl
  have hv2 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 2)) ⟨v1, pos⟩ = (some true, ⟨v2, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 2 (by omega))]; dsimp only [v2, v1]; tape_peel; rw [u9_2]
  have hv3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 8 1 2)) ⟨v2, pos⟩ = (some true, ⟨v3, pos⟩) := by
    rw [exec_op hSub h (hsm 8 (by omega)) (hsm 1 (by omega)) (hsm 2 (by omega))]
    dsimp only [v3, v2, v1]; tape_peel; rw [u9_1, u9_2, bv_sub_zero_one (by omega)]
  have hv4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 3 8 2)) ⟨v3, pos⟩ = (some true, ⟨v4, pos⟩) := by
    rw [exec_op hSub h (hsm 3 (by omega)) (hsm 8 (by omega)) (hsm 2 (by omega))]
    dsimp only [v4, v3, v2, v1]; tape_peel; rw [u9_2, bv_sub (by omega : 1 ≤ 2 ^ w - 1) (by omega)]; rfl
  have hv5 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 4 3)) ⟨v4, pos⟩ = (some true, ⟨v5, pos⟩) := by
    rw [exec_load h (hsm 4 (by omega)) (hsm 3 (by omega))]
    dsimp only [v5, v4, v3, v2, v1]; tape_peel; rw [hu9_w]
  have hv6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 0 2)) ⟨v5, pos⟩ = (some true, ⟨v6, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 2 (by omega))]
    dsimp only [v6, v5, v4, v3, v2, v1]; tape_peel
    rw [u9_2, bv_sub (by omega : 1 ≤ 2 ^ w - 11) (by omega)]; rfl
  have hv7 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 4)) ⟨v6, pos⟩ = (some true, ⟨v7, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 4 (by omega))]; dsimp only [v7, v6, v5]; tape_peel
  have hv8 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 3 0)) ⟨v7, pos⟩ = (some true, ⟨v8, pos⟩) :=
    exec_const h (hsm 3 (by omega)) (hsm 0 (by omega)) _ _ _
  have hv9 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 4 8)) ⟨v8, pos⟩ = (some true, ⟨v9, pos⟩) :=
    exec_const h (hsm 4 (by omega)) (hsm 8 (by omega)) _ _ _
  have htail : (seqList (w₀ := w₀) [ciOp .sub hSub 0 0 2, ciStore 0 2,
      ciOp .sub hSub 8 1 2, ciOp .sub hSub 3 8 2, ciLoad 4 3,
      ciOp .sub hSub 0 0 2, ciStore 0 4, ciConst 3 0, ciConst 4 8]).Runs
      h ω ⟨u9, pos⟩ ⟨v9, pos⟩ 9 :=
    runs_seqCons hv1 <| runs_seqCons hv2 <| runs_seqCons hv3 <| runs_seqCons hv4 <|
      runs_seqCons hv5 <| runs_seqCons hv6 <| runs_seqCons hv7 <| runs_seqCons hv8 <|
      runs_seqCons hv9 (runs_seqNil _)
  -- Stage D: 8-iteration zeroing loop for staged[2..9]
  let zeroBody : CFrag w₀ := seqList
    [ ciOp .sub hSub 0 0 2, ciStore 0 1, ciOp .add hAdd 3 3 2 ]
  have hloop : ∀ (rem : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem ≤ 8 →
      cur.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 12 - (8 - rem)) →
      cur.read (BitVec.ofNat w 1) = BitVec.ofNat w 0 →
      cur.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 →
      cur.read (BitVec.ofNat w 3) = BitVec.ofNat w (8 - rem) →
      cur.read (BitVec.ofNat w 4) = BitVec.ofNat w 8 →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      (∀ i < 10, cur.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w i)) →
      cur.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 →
      cur.read (BitVec.ofNat w (2 ^ w - 12)) = BitVec.ofNat w w →
      (∀ i, 2 ≤ i → i < 2 + (8 - rem) → cur.read (BitVec.ofNat w (2 ^ w - 11 - i)) = BitVec.ofNat w 0) →
      (∀ a, 10 ≤ a → a < 2 ^ w - 20 → cur.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) →
      ∃ t' k, k ≤ 4 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 3 4) zeroBody).Runs h ω ⟨cur, pos⟩ ⟨t', pos⟩ k ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        (∀ i < 10, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w i)) ∧
        t'.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 ∧
        t'.read (BitVec.ofNat w (2 ^ w - 12)) = BitVec.ofNat w w ∧
        (∀ i, 2 ≤ i → i < 10 → t'.read (BitVec.ofNat w (2 ^ w - 11 - i)) = BitVec.ofNat w 0) ∧
        (∀ a, 10 ≤ a → a < 2 ^ w - 20 → t'.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ _ _ _ hc3 hc4 hc8 hcs hcs0 hcs1 hcz hcm
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc8, hcs, hcs0, hcs1,
        fun i hi1 hi2 => hcz i hi1 (by omega), hcm⟩
      rw [exec_eq h (hsm 3 (by omega)) (hsm 4 (by omega)), hc3, hc4]; simp
    | succ rem' ih =>
      intro cur hrem hc0 hc1 hc2 hc3 hc4 hc8 hcs hcs0 hcs1 hcz hcm
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 3 4)) ⟨cur, pos⟩ =
          (some false, ⟨cur, pos⟩) := by
        rw [exec_eq h (hsm 3 (by omega)) (hsm 4 (by omega)), hc3, hc4]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne (by omega : 8 - (rem' + 1) < 2 ^ w) (by omega : 8 < 2 ^ w) (by omega)
      let addr := 2 ^ w - 12 - (8 - rem')
      have haddrB : 2 ^ w - 20 ≤ addr ∧ addr < 2 ^ w - 12 := by dsimp only [addr]; omega
      let c1 := cur.write (BitVec.ofNat w 0) (BitVec.ofNat w addr)
      let c2 := c1.write (BitVec.ofNat w addr) (BitVec.ofNat w 0)
      let c3 := c2.write (BitVec.ofNat w 3) (BitVec.ofNat w (8 - rem'))
      have hb1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 0 2)) ⟨cur, pos⟩ =
          (some true, ⟨c1, pos⟩) := by
        rw [exec_op hSub h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 2 (by omega))]
        dsimp only [c1]; rw [hc0, hc2, bv_sub (by omega) (by omega)]
        have : 2 ^ w - 12 - (8 - (rem' + 1)) - 1 = addr := by dsimp only [addr]; omega
        rw [this]
      have hb2 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 1)) ⟨c1, pos⟩ =
          (some true, ⟨c2, pos⟩) := by
        rw [exec_store h (hsm 0 (by omega)) (hsm 1 (by omega))]; dsimp only [c2, c1]; tape_peel; rw [hc1]
      have hb3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 3 3 2)) ⟨c2, pos⟩ =
          (some true, ⟨c3, pos⟩) := by
        rw [exec_op hAdd h (hsm 3 (by omega)) (hsm 3 (by omega)) (hsm 2 (by omega))]
        dsimp only [c3, c2, c1]; tape_peel; rw [hc3, hc2, bv_add]
        have : 8 - (rem' + 1) + 1 = 8 - rem' := by omega
        rw [this]
      have hbody : zeroBody.Runs h ω ⟨cur, pos⟩ ⟨c3, pos⟩ 3 :=
        runs_seqCons hb1 <| runs_seqCons hb2 <| runs_seqCons hb3 (runs_seqNil _)
      obtain ⟨t', k', hk', hlp, ht8, hts, hts0, hts1, htz, htm⟩ := ih c3 (by omega)
        (by dsimp only [c3, c2, c1]; tape_peel)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc1)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc2)
        (by dsimp only [c3]; tape_peel)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc4)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc8)
        (fun i hi => by dsimp only [c3, c2, c1]; tape_peel; exact hcs i hi)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hcs0)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hcs1)
        (fun i hi1 hi2 => by
          by_cases hcur : i = 2 + (8 - (rem' + 1))
          · have ha : 2 ^ w - 11 - i = addr := by dsimp only [addr]; omega
            rw [ha]; dsimp only [c3, c2]; tape_peel
          · have hne : addr ≠ 2 ^ w - 11 - i := by dsimp only [addr]; omega
            dsimp only [c3, c2, c1]; tape_peel; exact hcz i hi1 (by omega))
        (fun a ha1 ha2 => by dsimp only [c3, c2, c1]; tape_peel; exact hcm a ha1 ha2)
      exact ⟨t', 3 + k' + 1, by omega, CFrag.loopUntil_step htest hbody hlp,
        ht8, hts, hts0, hts1, htz, htm⟩
  obtain ⟨t', k2, hk2, hrun2, ht8, hts, hts0, hts1, htz, htm⟩ := hloop 8 v9 (le_refl _)
    (by dsimp only [v9, v8, v7, v6]; tape_peel; simp)
    (by dsimp only [v9, v8, v7, v6, v5, v4, v3, v2, v1]; tape_peel; exact u9_1)
    (by dsimp only [v9, v8, v7, v6, v5, v4, v3, v2, v1]; tape_peel; exact u9_2)
    (by dsimp only [v9, v8]; tape_peel)
    (by dsimp only [v9]; tape_peel)
    (by dsimp only [v9, v8, v7, v6, v5, v4, v3]; tape_peel)
    (fun i hi => by dsimp only [v9, v8, v7, v6, v5, v4, v3, v2, v1]; tape_peel; exact u9_hi i hi)
    (by dsimp only [v9, v8, v7, v6, v5, v4, v3, v2]; tape_peel)
    (by dsimp only [v9, v8, v7]; tape_peel)
    (fun i hi1 hi2 => by omega)
    (fun a ha1 ha2 => by dsimp only [v9, v8, v7, v6, v5, v4, v3, v2, v1]; tape_peel; exact u9_m a (by omega) (by omega))
  have hpre := (((((((hhead.thenDo hu3).thenDo hu4).thenDo hu5).thenDo hu6).thenDo hu7).thenDo hu8).thenDo hu9).thenDo htail
  exact ⟨t', _, by omega, hpre.thenDo hrun2, ht8, hts, hts0, hts1, htz, htm⟩

/-- Compute `mid = 2^(w - 1)` into `r9` in `O(1)` time from `r8 = 2^w - 1`, preserving `r8`
and all cells `≥ 10`. -/
def computeMid {w₀ : ℕ} : CFrag w₀ :=
  seqList [ ciConst 0 2, ciOp .div hDiv 9 8 0, ciConst 0 1, ciOp .add hAdd 9 9 0 ]

theorem computeMid_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 4 ∧
      (computeMid (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = BitVec.ofNat w (2 ^ (w - 1)) ∧
      (∀ a, 10 ≤ a → a < 2 ^ w → t'.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  have hdiv : (2 ^ w - 1) / 2 = 2 ^ (w - 1) - 1 := by omega
  let s1 := t.write (BitVec.ofNat w 0) (BitVec.ofNat w 2)
  let s2 := s1.write (BitVec.ofNat w 9) (BitVec.ofNat w (2 ^ (w - 1) - 1))
  let s3 := s2.write (BitVec.ofNat w 0) (BitVec.ofNat w 1)
  let s4 := s3.write (BitVec.ofNat w 9) (BitVec.ofNat w (2 ^ (w - 1)))
  have hs1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 2)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 2 (by omega)) _ _ _
  have hs2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .div hDiv 9 8 0)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) := by
    rw [exec_op hDiv h (hsm 9 (by omega)) (hsm 8 (by omega)) (hsm 0 (by omega))]
    dsimp only [s2, s1]; tape_peel
    rw [hr8, bv_div (by omega) (by omega), hdiv]
  have hs3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 1)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 1 (by omega)) _ _ _
  have hs4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 9 9 0)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
    rw [exec_op hAdd h (hsm 9 (by omega)) (hsm 9 (by omega)) (hsm 0 (by omega))]
    dsimp only [s4, s3, s2, s1]; tape_peel
    rw [bv_add, show 2 ^ (w - 1) - 1 + 1 = 2 ^ (w - 1) by omega]
  refine ⟨s4, 4, le_rfl,
    runs_seqCons hs1 <| runs_seqCons hs2 <| runs_seqCons hs3 <| runs_seqCons hs4 (runs_seqNil _),
    by dsimp only [s4, s3, s2, s1]; tape_peel; exact hr8,
    by dsimp only [s4]; tape_peel,
    fun a ha1 ha2 => by dsimp only [s4, s3, s2, s1]; tape_peel⟩

/-- Helper: load `T[r0]` into `reg` and increment `r0` by `r1 (= 1)`. -/
private def stepLoad {w₀ : ℕ} (reg : ℕ) : CFrag w₀ :=
  seqList [ciLoad reg 0, ciOp .add hAdd 0 0 1]

private theorem stepLoad_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    {reg addr : ℕ} (hreg : 3 ≤ reg) (hreg9 : reg ≤ 9) (_haddr : 20 ≤ addr) (_haddrW : addr + 1 < 2 ^ w)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr0 : t.read (BitVec.ofNat w 0) = BitVec.ofNat w addr)
    (hr1 : t.read (BitVec.ofNat w 1) = BitVec.ofNat w 1) :
    ∃ t', (stepLoad (w₀ := w₀) reg).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ 2 ∧
      t'.read (BitVec.ofNat w 0) = BitVec.ofNat w (addr + 1) ∧
      t'.read (BitVec.ofNat w reg) = t.read (BitVec.ofNat w addr) ∧
      (∀ a < 2 ^ w, a ≠ 0 → a ≠ reg → t'.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let t1 := t.write (BitVec.ofNat w reg) (t.read (BitVec.ofNat w addr))
  let t2 := t1.write (BitVec.ofNat w 0) (BitVec.ofNat w (addr + 1))
  have h1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) reg 0)) ⟨t, pos⟩ = (some true, ⟨t1, pos⟩) := by
    rw [exec_load h (hsm reg (by omega)) (hsm 0 (by omega)), hr0]
  have h2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 0 0 1)) ⟨t1, pos⟩ =
      (some true, ⟨t2, pos⟩) := by
    rw [exec_op hAdd h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 1 (by omega))]
    dsimp only [t2, t1]; tape_peel; rw [hr0, hr1, bv_add]
  refine ⟨t2, runs_seqCons h1 (runs_seqCons h2 (runs_seqNil _)), ?_, ?_, ?_⟩
  · dsimp only [t2]; tape_peel
  · dsimp only [t2, t1]; tape_peel
  · intro a ha hne0 hner; dsimp only [t2, t1]; tape_peel

/-- Restore `T[0..9]` from `staged[0..9]` (`T[2^w - 11 .. 2^w - 20]`), assuming `r8 = 2^w - 1`,
`staged[0] = 1`, `staged[2] = 0`, and preserving `[10, 2^w)`. -/
def restoreLow10 {w₀ : ℕ} : CFrag w₀ :=
  let head : CFrag w₀ := seqList [ciConst 0 19, ciOp .sub hSub 0 8 0, ciConst 1 1]
  let tail : CFrag w₀ := seqList [ciOp .add hAdd 0 0 1, ciLoad 1 0, ciConst 2 0, ciConst 0 1]
  (((((((head.thenDo (stepLoad 9)).thenDo (stepLoad 8)).thenDo (stepLoad 7))
    |>.thenDo (stepLoad 6)).thenDo (stepLoad 5)).thenDo (stepLoad 4))
    |>.thenDo (stepLoad 3)).thenDo tail

theorem restoreLow10_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1))
    (hs0 : t.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1)
    (hs2 : t.read (BitVec.ofNat w (2 ^ w - 13)) = BitVec.ofNat w 0) :
    ∃ t' k, k ≤ 30 ∧
      (restoreLow10 (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      (∀ a < 2 ^ w - 20, t'.read (BitVec.ofNat w a) = staged w t a) ∧
      (∀ a, 2 ^ w - 20 ≤ a → a < 2 ^ w → t'.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let s1 := t.write (BitVec.ofNat w 0) (BitVec.ofNat w 19)
  let s2 := s1.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 20))
  let s3 := s2.write (BitVec.ofNat w 1) (BitVec.ofNat w 1)
  have hx1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 19)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 19 (by omega)) _ _ _
  have hx2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 0 8 0)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) := by
    rw [exec_op hSub h (hsm 0 (by omega)) (hsm 8 (by omega)) (hsm 0 (by omega))]
    dsimp only [s2, s1]; tape_peel; rw [hr8, bv_sub (by omega : 19 ≤ 2 ^ w - 1) (by omega)]; rfl
  have hx3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 1)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 1 (by omega)) _ _ _
  have hhead : (seqList (w₀ := w₀) [ciConst 0 19, ciOp .sub hSub 0 8 0, ciConst 1 1]).Runs
      h ω ⟨t, pos⟩ ⟨s3, pos⟩ 3 := runs_seqCons hx1 <| runs_seqCons hx2 <| runs_seqCons hx3 (runs_seqNil _)
  have hstep : ∀ (reg : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      3 ≤ reg → reg ≤ 9 →
      cur.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 11 - reg) →
      cur.read (BitVec.ofNat w 1) = BitVec.ofNat w 1 →
      (∀ r, reg < r → r < 10 → cur.read (BitVec.ofNat w r) = t.read (BitVec.ofNat w (2 ^ w - 11 - r))) →
      (∀ a, 10 ≤ a → a < 2 ^ w → cur.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) →
      ∃ nxt, (stepLoad (w₀ := w₀) reg).Runs h ω ⟨cur, pos⟩ ⟨nxt, pos⟩ 2 ∧
        nxt.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 11 - (reg - 1)) ∧
        nxt.read (BitVec.ofNat w 1) = BitVec.ofNat w 1 ∧
        (∀ r, reg - 1 < r → r < 10 → nxt.read (BitVec.ofNat w r) = t.read (BitVec.ofNat w (2 ^ w - 11 - r))) ∧
        (∀ a, 10 ≤ a → a < 2 ^ w → nxt.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a)) := by
    intro reg cur hr3 hr9 c0 c1 clow chi
    obtain ⟨nxt, hrun, n0, nr, noth⟩ := stepLoad_runs hw₀ h ω hr3 hr9 (by omega) (by omega) cur pos c0 c1
    refine ⟨nxt, hrun, by rw [n0, show 2 ^ w - 11 - reg + 1 = 2 ^ w - 11 - (reg - 1) by omega],
      (noth 1 (by omega) (by omega) (by omega)).trans c1, ?_, ?_⟩
    · intro r hr1 hr2
      by_cases hrr : r = reg
      · subst hrr; exact nr.trans (chi _ (by omega) (by omega))
      · exact (noth r (by omega) (by omega) hrr).trans (clow r (by omega) hr2)
    · intro a ha1 ha2
      exact (noth a ha2 (by omega) (by omega)).trans (chi a ha1 ha2)
  have hs3_0 : s3.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 11 - 9) := by
    dsimp only [s3, s2]; tape_peel; rfl
  have hs3_1 : s3.read (BitVec.ofNat w 1) = BitVec.ofNat w 1 := by dsimp only [s3]; tape_peel
  have hs3_hi : ∀ a, 10 ≤ a → a < 2 ^ w → s3.read (BitVec.ofNat w a) = t.read (BitVec.ofNat w a) := by
    intro a ha1 ha2; dsimp only [s3, s2, s1]; tape_peel
  obtain ⟨u9, hu9, u9_0, u9_1, u9_lo, u9_hi⟩ := hstep 9 s3 (by omega) (by omega) hs3_0 hs3_1 (fun _ h1 h2 => by omega) hs3_hi
  obtain ⟨u8, hu8, u8_0, u8_1, u8_lo, u8_hi⟩ := hstep 8 u9 (by omega) (by omega) u9_0 u9_1 u9_lo u9_hi
  obtain ⟨u7, hu7, u7_0, u7_1, u7_lo, u7_hi⟩ := hstep 7 u8 (by omega) (by omega) u8_0 u8_1 u8_lo u8_hi
  obtain ⟨u6, hu6, u6_0, u6_1, u6_lo, u6_hi⟩ := hstep 6 u7 (by omega) (by omega) u7_0 u7_1 u7_lo u7_hi
  obtain ⟨u5, hu5, u5_0, u5_1, u5_lo, u5_hi⟩ := hstep 5 u6 (by omega) (by omega) u6_0 u6_1 u6_lo u6_hi
  obtain ⟨u4, hu4, u4_0, u4_1, u4_lo, u4_hi⟩ := hstep 4 u5 (by omega) (by omega) u5_0 u5_1 u5_lo u5_hi
  obtain ⟨u3, hu3, u3_0, u3_1, u3_lo, u3_hi⟩ := hstep 3 u4 (by omega) (by omega) u4_0 u4_1 u4_lo u4_hi
  let v1 := u3.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 12))
  let v2 := v1.write (BitVec.ofNat w 1) (t.read (BitVec.ofNat w (2 ^ w - 12)))
  let v3 := v2.write (BitVec.ofNat w 2) (BitVec.ofNat w 0)
  let v4 := v3.write (BitVec.ofNat w 0) (BitVec.ofNat w 1)
  have hv1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 0 0 1)) ⟨u3, pos⟩ = (some true, ⟨v1, pos⟩) := by
    rw [exec_op hAdd h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 1 (by omega))]
    dsimp only [v1]; rw [u3_0, u3_1, bv_add]
    have : 2 ^ w - 11 - (3 - 1) + 1 = 2 ^ w - 12 := by omega
    rw [this]
  have hv2 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 0)) ⟨v1, pos⟩ = (some true, ⟨v2, pos⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 0 (by omega))]
    dsimp only [v2, v1]; tape_peel; rw [u3_hi _ (by omega) (by omega)]
  have hv3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 0)) ⟨v2, pos⟩ = (some true, ⟨v3, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 0 (by omega)) _ _ _
  have hv4 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 1)) ⟨v3, pos⟩ = (some true, ⟨v4, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 1 (by omega)) _ _ _
  have htail : (seqList (w₀ := w₀) [ciOp .add hAdd 0 0 1, ciLoad 1 0, ciConst 2 0, ciConst 0 1]).Runs
      h ω ⟨u3, pos⟩ ⟨v4, pos⟩ 4 :=
    runs_seqCons hv1 <| runs_seqCons hv2 <| runs_seqCons hv3 <| runs_seqCons hv4 (runs_seqNil _)
  have hfull := (((((((hhead.thenDo hu9).thenDo hu8).thenDo hu7).thenDo hu6).thenDo hu5).thenDo hu4).thenDo hu3).thenDo htail
  refine ⟨v4, _, by omega, hfull, ?_, ?_⟩
  · intro a ha
    by_cases ha10 : a < 10
    · simp only [staged, ha10, ↓reduceIte]
      by_cases ha3 : 3 ≤ a
      · dsimp only [v4, v3, v2, v1]; tape_peel; exact u3_lo a (by omega) ha10
      · interval_cases a
        · dsimp only [v4]; tape_peel; exact hs0.symm
        · dsimp only [v4, v3, v2]; tape_peel; rfl
        · dsimp only [v4, v3]; tape_peel; exact hs2.symm
    · simp only [staged, ha10, ↓reduceIte]; dsimp only [v4, v3, v2, v1]; tape_peel
      exact u3_hi a (by omega) (by omega)
  · intro a ha1 ha2; dsimp only [v4, v3, v2, v1]; tape_peel; exact u3_hi a (by omega) ha2

/-- Read `saved w t a` (where `a` is in register `addr < 6`) into register `dst < 6`,
using only scratch registers `6, 7` and `r8 = 2^w - 1`. -/
def readSaved {w₀ : ℕ} (dst addr : ℕ) : CFrag w₀ :=
  (seqList [ciConst 6 10, ciOp .less hLess 7 addr 6, ciConst 6 1]).thenDo
    (CFrag.choose (ciEq 7 6)
      (seqList [ciOp .sub hSub 6 8 addr, ciLoad dst 6])
      (CFrag.single (ciLoad dst addr)))

theorem readSaved_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    {dst addr a : ℕ} (hdst : dst < 6) (haddr : addr < 6) (ha : a < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hA : t.read (BitVec.ofNat w addr) = BitVec.ofNat w a)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 8 ∧
      (readSaved (w₀ := w₀) dst addr).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w dst) = saved w t a ∧
      (∀ r < 6, r ≠ dst → t'.read (BitVec.ofNat w r) = t.read (BitVec.ofNat w r)) ∧
      (∀ c, 8 ≤ c → c < 2 ^ w → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let s1 := t.write (BitVec.ofNat w 6) (BitVec.ofNat w 10)
  let b := if a < 10 then 1 else 0
  let s2 := s1.write (BitVec.ofNat w 7) (BitVec.ofNat w b)
  let s3 := s2.write (BitVec.ofNat w 6) (BitVec.ofNat w 1)
  have h1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 10)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 6 (by omega)) (hsm 10 (by omega)) _ _ _
  have h2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .less hLess 7 addr 6)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) := by
    rw [exec_op hLess h (hsm 7 (by omega)) (hsm addr (by omega)) (hsm 6 (by omega))]
    dsimp only [s2, s1, b]; tape_peel; rw [hA, bv_less (by omega) (by omega)]
  have h3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 1)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) :=
    exec_const h (hsm 6 (by omega)) (hsm 1 (by omega)) _ _ _
  have hpre : (seqList (w₀ := w₀) [ciConst 6 10, ciOp .less hLess 7 addr 6, ciConst 6 1]).Runs
      h ω ⟨t, pos⟩ ⟨s3, pos⟩ 3 := runs_seqCons h1 <| runs_seqCons h2 <| runs_seqCons h3 (runs_seqNil _)
  by_cases ha10 : a < 10
  · have hb : b = 1 := if_pos ha10
    have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 7 6)) ⟨s3, pos⟩ = (some true, ⟨s3, pos⟩) := by
      rw [exec_eq h (hsm 7 (by omega)) (hsm 6 (by omega))]
      dsimp only [s3, s2]; tape_peel; simp [hb]
    let s4 := s3.write (BitVec.ofNat w 6) (BitVec.ofNat w (2 ^ w - 1 - a))
    let s5 := s4.write (BitVec.ofNat w dst) (t.read (BitVec.ofNat w (2 ^ w - 1 - a)))
    have h4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 6 8 addr)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
      rw [exec_op hSub h (hsm 6 (by omega)) (hsm 8 (by omega)) (hsm addr (by omega))]
      dsimp only [s4, s3, s2, s1]; tape_peel; rw [hr8, hA, bv_sub (by omega) (by omega)]
    have h5 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) dst 6)) ⟨s4, pos⟩ = (some true, ⟨s5, pos⟩) := by
      rw [exec_load h (hsm dst (by omega)) (hsm 6 (by omega))]
      dsimp only [s5, s4, s3, s2, s1]; tape_peel
    refine ⟨s5, 3 + (2 + 1), by omega,
      hpre.thenDo (CFrag.Runs.choose_true htest (runs_seqCons h4 <| runs_seqCons h5 (runs_seqNil _))),
      by simp only [saved, ha10, ↓reduceIte]; dsimp only [s5]; tape_peel,
      fun r hr6 hrne => by dsimp only [s5, s4, s3, s2, s1]; tape_peel,
      fun c hc1 hc2 => by dsimp only [s5, s4, s3, s2, s1]; tape_peel⟩
  · have hb : b = 0 := if_neg ha10
    have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 7 6)) ⟨s3, pos⟩ = (some false, ⟨s3, pos⟩) := by
      rw [exec_eq h (hsm 7 (by omega)) (hsm 6 (by omega))]
      dsimp only [s3, s2]; tape_peel; simp [hb, bv_ne (by omega : 0 < 2 ^ w) (by omega : 1 < 2 ^ w) (by omega)]
    let s4 := s3.write (BitVec.ofNat w dst) (t.read (BitVec.ofNat w a))
    have h4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) dst addr)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
      rw [exec_load h (hsm dst (by omega)) (hsm addr (by omega))]
      dsimp only [s4, s3, s2, s1]; tape_peel; rw [hA]; tape_peel
    refine ⟨s4, 3 + (1 + 1), by omega,
      hpre.thenDo (CFrag.Runs.choose_false htest (CFrag.runs_single h4)),
      by simp only [saved, ha10, ↓reduceIte]; dsimp only [s4]; tape_peel,
      fun r hr6 hrne => by dsimp only [s4, s3, s2, s1]; tape_peel,
      fun c hc1 hc2 => by dsimp only [s4, s3, s2, s1]; tape_peel⟩

/-- Write `T[val]` to `staged w _ a` (where `a` is in `addr < 6` and `val < 6`),
using only scratch registers `6, 7` and `r8 = 2^w - 1`. -/
private def writeOut {w₀ : ℕ} (addr val : ℕ) : CFrag w₀ :=
  (seqList [ciConst 6 10, ciOp .less hLess 7 addr 6, ciConst 6 1]).thenDo
    (CFrag.choose (ciEq 7 6)
      (seqList [ciOp .sub hSub 6 8 addr, ciConst 7 10, ciOp .sub hSub 6 6 7, ciStore 6 val])
      (CFrag.single (ciStore addr val)))

private theorem writeOut_runs {w₀ w : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    {addr val a : ℕ} (haddr : addr < 6) (hval : val < 6) (ha : a < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hA : t.read (BitVec.ofNat w addr) = BitVec.ofNat w a)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 10 ∧
      (writeOut (w₀ := w₀) addr val).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      staged w t' a = t.read (BitVec.ofNat w val) ∧
      (∀ b < 2 ^ w - 20, b ≠ a → staged w t' b = staged w t b) ∧
      (∀ r < 6, t'.read (BitVec.ofNat w r) = t.read (BitVec.ofNat w r)) ∧
      t'.read (BitVec.ofNat w 8) = t.read (BitVec.ofNat w 8) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ i < 10, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) ∧
      (∀ b, 10 ≤ b → b < 2 ^ w - 20 → b ≠ a → t'.read (BitVec.ofNat w b) = t.read (BitVec.ofNat w b)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let s1 := t.write (BitVec.ofNat w 6) (BitVec.ofNat w 10)
  let b := if a < 10 then 1 else 0
  let s2 := s1.write (BitVec.ofNat w 7) (BitVec.ofNat w b)
  let s3 := s2.write (BitVec.ofNat w 6) (BitVec.ofNat w 1)
  have h1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 10)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 6 (by omega)) (hsm 10 (by omega)) _ _ _
  have h2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .less hLess 7 addr 6)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) := by
    rw [exec_op hLess h (hsm 7 (by omega)) (hsm addr (by omega)) (hsm 6 (by omega))]
    dsimp only [s2, s1, b]; tape_peel; rw [hA, bv_less (by omega) (by omega)]
  have h3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 1)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) :=
    exec_const h (hsm 6 (by omega)) (hsm 1 (by omega)) _ _ _
  have hpre : (seqList (w₀ := w₀) [ciConst 6 10, ciOp .less hLess 7 addr 6, ciConst 6 1]).Runs
      h ω ⟨t, pos⟩ ⟨s3, pos⟩ 3 := runs_seqCons h1 <| runs_seqCons h2 <| runs_seqCons h3 (runs_seqNil _)
  by_cases ha10 : a < 10
  · have hb : b = 1 := if_pos ha10
    have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 7 6)) ⟨s3, pos⟩ = (some true, ⟨s3, pos⟩) := by
      rw [exec_eq h (hsm 7 (by omega)) (hsm 6 (by omega))]
      dsimp only [s3, s2]; tape_peel; simp [hb]
    let s4 := s3.write (BitVec.ofNat w 6) (BitVec.ofNat w (2 ^ w - 1 - a))
    let s5 := s4.write (BitVec.ofNat w 7) (BitVec.ofNat w 10)
    let s6 := s5.write (BitVec.ofNat w 6) (BitVec.ofNat w (2 ^ w - 11 - a))
    let s7 := s6.write (BitVec.ofNat w (2 ^ w - 11 - a)) (t.read (BitVec.ofNat w val))
    have h4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 6 8 addr)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
      rw [exec_op hSub h (hsm 6 (by omega)) (hsm 8 (by omega)) (hsm addr (by omega))]
      dsimp only [s4, s3, s2, s1]; tape_peel; rw [hr8, hA, bv_sub (by omega) (by omega)]
    have h5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 7 10)) ⟨s4, pos⟩ = (some true, ⟨s5, pos⟩) :=
      exec_const h (hsm 7 (by omega)) (hsm 10 (by omega)) _ _ _
    have h6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 6 6 7)) ⟨s5, pos⟩ = (some true, ⟨s6, pos⟩) := by
      rw [exec_op hSub h (hsm 6 (by omega)) (hsm 6 (by omega)) (hsm 7 (by omega))]
      dsimp only [s6, s5, s4]; tape_peel; rw [bv_sub (by omega) (by omega)]
      have : 2 ^ w - 1 - a - 10 = 2 ^ w - 11 - a := by omega
      rw [this]
    have h7 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 6 val)) ⟨s6, pos⟩ = (some true, ⟨s7, pos⟩) := by
      rw [exec_store h (hsm 6 (by omega)) (hsm val (by omega))]
      dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel
    refine ⟨s7, 3 + (4 + 1), by omega,
      hpre.thenDo (CFrag.Runs.choose_true htest
        (runs_seqCons h4 <| runs_seqCons h5 <| runs_seqCons h6 <| runs_seqCons h7 (runs_seqNil _))),
      by simp only [staged, ha10, ↓reduceIte]; dsimp only [s7]; tape_peel,
      fun c hc hne => by
        by_cases hc10 : c < 10
        · simp only [staged, hc10, ↓reduceIte]; dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel
        · simp only [staged, hc10, ↓reduceIte]; dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel,
      fun r hr => by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel,
      by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel,
      by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel,
      fun i hi => by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel,
      fun c hc1 hc2 _ => by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel⟩
  · have hb : b = 0 := if_neg ha10
    have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 7 6)) ⟨s3, pos⟩ = (some false, ⟨s3, pos⟩) := by
      rw [exec_eq h (hsm 7 (by omega)) (hsm 6 (by omega))]
      dsimp only [s3, s2]; tape_peel; simp [hb, bv_ne (by omega : 0 < 2 ^ w) (by omega : 1 < 2 ^ w) (by omega)]
    let s4 := s3.write (BitVec.ofNat w a) (t.read (BitVec.ofNat w val))
    have h4 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) addr val)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
      rw [exec_store h (hsm addr (by omega)) (hsm val (by omega))]
      dsimp only [s4, s3, s2, s1]; tape_peel; rw [hA]
    refine ⟨s4, 3 + (1 + 1), by omega,
      hpre.thenDo (CFrag.Runs.choose_false htest (CFrag.runs_single h4)),
      by simp only [staged, ha10, ↓reduceIte]; dsimp only [s4]; tape_peel,
      fun c hc hne => by
        by_cases hc10 : c < 10
        · simp only [staged, hc10, ↓reduceIte]; dsimp only [s4, s3, s2, s1]; tape_peel
        · simp only [staged, hc10, ↓reduceIte]; dsimp only [s4, s3, s2, s1]; tape_peel,
      fun r hr => by dsimp only [s4, s3, s2, s1]; tape_peel,
      by dsimp only [s4, s3, s2, s1]; tape_peel,
      by dsimp only [s4, s3, s2, s1]; tape_peel,
      fun i hi => by dsimp only [s4, s3, s2, s1]; tape_peel,
      fun c hc1 hc2 hne => by dsimp only [s4, s3, s2, s1]; tape_peel⟩

/-- Zero `T[2^w - 21 - a]` for `a = 0 .. mult * r0`, using regs `4, 5, 6, 7` and `r8 = 2^w - 1`. -/
def zeroDown {w₀ : ℕ} (mult : ℕ) : CFrag w₀ :=
  let init : CFrag w₀ := seqList
    [ ciConst 4 mult, ciOp .mul hMul 4 4 0, ciConst 7 1, ciOp .add hAdd 4 4 7,
      ciConst 6 20, ciOp .sub hSub 5 8 6, ciConst 6 0 ]
  let body : CFrag w₀ := seqList
    [ ciStore 5 6, ciOp .sub hSub 5 5 7, ciOp .sub hSub 4 4 7 ]
  init.thenDo (CFrag.loopUntil (ciEq 4 6) body)

theorem zeroDown_runs {w₀ w mult n : ℕ} (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hmult : mult < 2 ^ w₀) (hbound : mult * n + 30 < 2 ^ w)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr0 : t.read (BitVec.ofNat w 0) = BitVec.ofNat w n)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 4 * (mult * n + 1) + 10 ∧
      (zeroDown (w₀ := w₀) mult).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      (∀ a ≤ mult * n, t'.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) ∧
      (∀ c, 10 ≤ c → c < 2 ^ w - 21 - mult * n → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) ∧
      (∀ i < 20, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ m < 100, m < 2 ^ w₀ := fun _ hm => small_lt_w0 hw₀ hm
  let N := mult * n + 1
  let s1 := t.write (BitVec.ofNat w 4) (BitVec.ofNat w mult)
  let s2 := s1.write (BitVec.ofNat w 4) (BitVec.ofNat w (mult * n))
  let s3 := s2.write (BitVec.ofNat w 7) (BitVec.ofNat w 1)
  let s4 := s3.write (BitVec.ofNat w 4) (BitVec.ofNat w N)
  let s5 := s4.write (BitVec.ofNat w 6) (BitVec.ofNat w 20)
  let s6 := s5.write (BitVec.ofNat w 5) (BitVec.ofNat w (2 ^ w - 21))
  let s7 := s6.write (BitVec.ofNat w 6) (BitVec.ofNat w 0)
  have h1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 4 mult)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 4 (by omega)) hmult _ _ _
  have h2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .mul hMul 4 4 0)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) := by
    rw [exec_op hMul h (hsm 4 (by omega)) (hsm 4 (by omega)) (hsm 0 (by omega))]
    dsimp only [s2, s1]; tape_peel; rw [hr0, bv_mul]
  have h3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 7 1)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) :=
    exec_const h (hsm 7 (by omega)) (hsm 1 (by omega)) _ _ _
  have h4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 4 4 7)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
    rw [exec_op hAdd h (hsm 4 (by omega)) (hsm 4 (by omega)) (hsm 7 (by omega))]
    dsimp only [s4, s3, s2, N]; tape_peel; rw [bv_add]
  have h5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 20)) ⟨s4, pos⟩ = (some true, ⟨s5, pos⟩) :=
    exec_const h (hsm 6 (by omega)) (hsm 20 (by omega)) _ _ _
  have h6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 5 8 6)) ⟨s5, pos⟩ = (some true, ⟨s6, pos⟩) := by
    rw [exec_op hSub h (hsm 5 (by omega)) (hsm 8 (by omega)) (hsm 6 (by omega))]
    dsimp only [s6, s5, s4, s3, s2, s1]; tape_peel; rw [hr8, bv_sub (by omega : 20 ≤ 2 ^ w - 1) (by omega)]; rfl
  have h7 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 0)) ⟨s6, pos⟩ = (some true, ⟨s7, pos⟩) :=
    exec_const h (hsm 6 (by omega)) (hsm 0 (by omega)) _ _ _
  have hinit : (seqList (w₀ := w₀) [ciConst 4 mult, ciOp .mul hMul 4 4 0, ciConst 7 1,
      ciOp .add hAdd 4 4 7, ciConst 6 20, ciOp .sub hSub 5 8 6, ciConst 6 0]).Runs
      h ω ⟨t, pos⟩ ⟨s7, pos⟩ 7 :=
    runs_seqCons h1 <| runs_seqCons h2 <| runs_seqCons h3 <| runs_seqCons h4 <|
      runs_seqCons h5 <| runs_seqCons h6 <| runs_seqCons h7 (runs_seqNil _)
  let body : CFrag w₀ := seqList [ciStore 5 6, ciOp .sub hSub 5 5 7, ciOp .sub hSub 4 4 7]
  have hloop : ∀ (rem : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem ≤ N →
      cur.read (BitVec.ofNat w 4) = BitVec.ofNat w rem →
      cur.read (BitVec.ofNat w 5) = BitVec.ofNat w (2 ^ w - 21 - (N - rem)) →
      cur.read (BitVec.ofNat w 6) = BitVec.ofNat w 0 →
      cur.read (BitVec.ofNat w 7) = BitVec.ofNat w 1 →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      (∀ a < N - rem, cur.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) →
      (∀ c, 10 ≤ c → c < 2 ^ w - 21 - mult * n → cur.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) →
      (∀ i < 20, cur.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) →
      ∃ t' k, k ≤ 4 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 4 6) body).Runs h ω ⟨cur, pos⟩ ⟨t', pos⟩ k ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        (∀ a ≤ mult * n, t'.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) ∧
        (∀ c, 10 ≤ c → c < 2 ^ w - 21 - mult * n → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) ∧
        (∀ i < 20, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ hc4 _ hc6 _ hc8 hcz hcm hci
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc8,
        fun a ha => hcz a (by dsimp only [N]; omega), hcm, hci⟩
      rw [exec_eq h (hsm 4 (by omega)) (hsm 6 (by omega)), hc4, hc6]; simp
    | succ rem' ih =>
      intro cur hrem hc4 hc5 hc6 hc7 hc8 hcz hcm hci
      have hNlt : rem' + 1 < 2 ^ w := by dsimp only [N] at hrem; omega
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 4 6)) ⟨cur, pos⟩ =
          (some false, ⟨cur, pos⟩) := by
        rw [exec_eq h (hsm 4 (by omega)) (hsm 6 (by omega)), hc4, hc6]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne hNlt (by omega : 0 < 2 ^ w) (by omega)
      let addr := 2 ^ w - 21 - (N - (rem' + 1))
      have haddrB : 2 ^ w - 21 - mult * n ≤ addr ∧ addr < 2 ^ w - 20 := by dsimp only [addr, N] at *; omega
      let c1 := cur.write (BitVec.ofNat w addr) (BitVec.ofNat w 0)
      let c2 := c1.write (BitVec.ofNat w 5) (BitVec.ofNat w (2 ^ w - 21 - (N - rem')))
      let c3 := c2.write (BitVec.ofNat w 4) (BitVec.ofNat w rem')
      have hb1 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 5 6)) ⟨cur, pos⟩ = (some true, ⟨c1, pos⟩) := by
        rw [exec_store h (hsm 5 (by omega)) (hsm 6 (by omega)), hc5, hc6]
      have hb2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 5 5 7)) ⟨c1, pos⟩ = (some true, ⟨c2, pos⟩) := by
        rw [exec_op hSub h (hsm 5 (by omega)) (hsm 5 (by omega)) (hsm 7 (by omega))]
        dsimp only [c2, c1]; tape_peel; rw [hc5, hc7, bv_sub (by dsimp only [N] at hrem; omega) (by dsimp only [N] at hrem; omega)]
        have : 2 ^ w - 21 - (N - (rem' + 1)) - 1 = 2 ^ w - 21 - (N - rem') := by omega
        rw [this]
      have hb3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 4 4 7)) ⟨c2, pos⟩ = (some true, ⟨c3, pos⟩) := by
        rw [exec_op hSub h (hsm 4 (by omega)) (hsm 4 (by omega)) (hsm 7 (by omega))]
        dsimp only [c3, c2, c1]; tape_peel; rw [hc4, hc7, bv_sub (by omega : 1 ≤ rem' + 1) hNlt]; rfl
      have hbody : body.Runs h ω ⟨cur, pos⟩ ⟨c3, pos⟩ 3 :=
        runs_seqCons hb1 <| runs_seqCons hb2 <| runs_seqCons hb3 (runs_seqNil _)
      obtain ⟨t', k', hk', hlp, ht8, htz, htm, hti⟩ := ih c3 (by omega)
        (by dsimp only [c3]; tape_peel)
        (by dsimp only [c3, c2]; tape_peel)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc6)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc7)
        (by dsimp only [c3, c2, c1]; tape_peel; exact hc8)
        (fun a ha => by
          by_cases hcur : a = N - (rem' + 1)
          · have ha' : 2 ^ w - 1 - (20 + a) = addr := by dsimp only [addr]; omega
            rw [ha']; dsimp only [c3, c2, c1]; tape_peel; rfl
          · have hne : addr ≠ 2 ^ w - 1 - (20 + a) := by dsimp only [addr]; omega
            dsimp only [c3, c2, c1]; tape_peel; exact hcz a (by omega))
        (fun c hc1 hc2 => by dsimp only [c3, c2, c1]; tape_peel; exact hcm c hc1 hc2)
        (fun i hi => by dsimp only [c3, c2, c1]; tape_peel; exact hci i hi)
      exact ⟨t', 3 + k' + 1, by omega, CFrag.loopUntil_step htest hbody hlp, ht8, htz, htm, hti⟩
  obtain ⟨t', k2, hk2, hrun2, ht8, htz, htm, hti⟩ := hloop N s7 (le_refl _)
    (by dsimp only [s7, s6, s5, s4]; tape_peel)
    (by dsimp only [s7, s6]; tape_peel; simp)
    (by dsimp only [s7]; tape_peel)
    (by dsimp only [s7, s6, s5, s4, s3]; tape_peel)
    (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel; exact hr8)
    (fun a ha => by omega)
    (fun c hc1 hc2 => by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel)
    (fun i hi => by dsimp only [s7, s6, s5, s4, s3, s2, s1]; tape_peel)
  exact ⟨t', 7 + k2, by omega, hinit.thenDo hrun2, ht8, htz, htm, hti⟩

/-! ## 4. Shared Loop Primitives and the Four Glue Stages -/

/-- Write packet `[1, T[valR], 0]` to `staged[dst .. dst+2]` and advance `dstR` by `3`. -/
private def writeStagedPacket {w₀ : ℕ} (dstR valR tmpR : ℕ) : CFrag w₀ :=
  (((((((CFrag.single (ciConst tmpR 1)).thenDo (writeOut dstR tmpR))
    |>.thenDo (CFrag.single (ciOp .add hAdd dstR dstR tmpR))).thenDo (writeOut dstR valR))
    |>.thenDo (CFrag.single (ciOp .add hAdd dstR dstR tmpR))).thenDo (CFrag.single (ciConst tmpR 0)))
    |>.thenDo (writeOut dstR tmpR)).thenDo (seqList [ciConst tmpR 1, ciOp .add hAdd dstR dstR tmpR])

private theorem writeStagedPacket_runs {w₀ w dstR valR tmpR dst : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hd : dstR < 6) (hv : valR < 6) (ht : tmpR < 6)
    (hdv : dstR ≠ valR) (hdt : dstR ≠ tmpR) (hvt : valR ≠ tmpR)
    (hdst : dst + 3 < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hD : t.read (BitVec.ofNat w dstR) = BitVec.ofNat w dst)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 40 ∧
      (writeStagedPacket (w₀ := w₀) dstR valR tmpR).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w dstR) = BitVec.ofNat w (dst + 3) ∧
      staged w t' dst = BitVec.ofNat w 1 ∧
      staged w t' (dst + 1) = t.read (BitVec.ofNat w valR) ∧
      staged w t' (dst + 2) = BitVec.ofNat w 0 ∧
      (∀ b < 2 ^ w - 20, b ≠ dst → b ≠ dst + 1 → b ≠ dst + 2 → staged w t' b = staged w t b) ∧
      (∀ r < 6, r ≠ dstR → r ≠ tmpR → t'.read (BitVec.ofNat w r) = t.read (BitVec.ofNat w r)) ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ i < 10, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) ∧
      (∀ b, 10 ≤ b → b < 2 ^ w - 20 → b ≠ dst → b ≠ dst + 1 → b ≠ dst + 2 →
        t'.read (BitVec.ofNat w b) = t.read (BitVec.ofNat w b)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  -- Step 1: tmpR := 1
  let t1 := t.write (BitVec.ofNat w tmpR) (BitVec.ofNat w 1)
  have h1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) tmpR 1)) ⟨t, pos⟩ = (some true, ⟨t1, pos⟩) :=
    exec_const h (hsm tmpR (by omega)) (hsm 1 (by omega)) _ _ _
  -- Step 2: writeOut dstR tmpR (staged[dst] := 1)
  obtain ⟨t2, k2, hk2, h2, h2s, h2so, h2r, h28, h29, h2sv, h2hi⟩ :=
    writeOut_runs (a := dst) hw₀ h ω hd ht (by omega) t1 pos
      (by dsimp only [t1]; tape_peel; exact hD)
      (by dsimp only [t1]; tape_peel; exact hr8)
  -- Step 3: dstR := dst + 1
  let t3 := t2.write (BitVec.ofNat w dstR) (BitVec.ofNat w (dst + 1))
  have h3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd dstR dstR tmpR)) ⟨t2, pos⟩ =
      (some true, ⟨t3, pos⟩) := by
    rw [exec_op hAdd h (hsm dstR (by omega)) (hsm dstR (by omega)) (hsm tmpR (by omega))]
    dsimp only [t3]; rw [h2r dstR hd, h2r tmpR ht]; dsimp only [t1]; tape_peel; rw [hD, bv_add]
  -- Step 4: writeOut dstR valR (staged[dst+1] := val)
  obtain ⟨t4, k4, hk4, h4, h4s, h4so, h4r, h48, h49, h4sv, h4hi⟩ :=
    writeOut_runs (a := dst + 1) hw₀ h ω hd hv (by omega) t3 pos
      (by dsimp only [t3]; tape_peel)
      (by dsimp only [t3]; tape_peel; rw [h28]; dsimp only [t1]; tape_peel; exact hr8)
  -- Step 5: dstR := dst + 2
  let t5 := t4.write (BitVec.ofNat w dstR) (BitVec.ofNat w (dst + 2))
  have h5 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd dstR dstR tmpR)) ⟨t4, pos⟩ =
      (some true, ⟨t5, pos⟩) := by
    rw [exec_op hAdd h (hsm dstR (by omega)) (hsm dstR (by omega)) (hsm tmpR (by omega))]
    dsimp only [t5]; rw [h4r dstR hd, h4r tmpR ht]; dsimp only [t3]; tape_peel
    rw [h2r tmpR ht]; dsimp only [t1]; tape_peel; rw [bv_add]
  -- Step 6: tmpR := 0
  let t6 := t5.write (BitVec.ofNat w tmpR) (BitVec.ofNat w 0)
  have h6 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) tmpR 0)) ⟨t5, pos⟩ = (some true, ⟨t6, pos⟩) :=
    exec_const h (hsm tmpR (by omega)) (hsm 0 (by omega)) _ _ _
  -- Step 7: writeOut dstR tmpR (staged[dst+2] := 0)
  obtain ⟨t7, k7, hk7, h7, h7s, h7so, h7r, h78, h79, h7sv, h7hi⟩ :=
    writeOut_runs (a := dst + 2) hw₀ h ω hd ht (by omega) t6 pos
      (by dsimp only [t6, t5]; tape_peel)
      (by dsimp only [t6, t5]; tape_peel; rw [h48]; dsimp only [t3]; tape_peel; rw [h28]; dsimp only [t1]; tape_peel; exact hr8)
  -- Step 8: tmpR := 1; dstR := dst + 3
  let t8 := t7.write (BitVec.ofNat w tmpR) (BitVec.ofNat w 1)
  let t9 := t8.write (BitVec.ofNat w dstR) (BitVec.ofNat w (dst + 3))
  have h8 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) tmpR 1)) ⟨t7, pos⟩ = (some true, ⟨t8, pos⟩) :=
    exec_const h (hsm tmpR (by omega)) (hsm 1 (by omega)) _ _ _
  have h9 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd dstR dstR tmpR)) ⟨t8, pos⟩ =
      (some true, ⟨t9, pos⟩) := by
    rw [exec_op hAdd h (hsm dstR (by omega)) (hsm dstR (by omega)) (hsm tmpR (by omega))]
    dsimp only [t9, t8]; tape_peel; rw [h7r dstR hd]; dsimp only [t6, t5]; tape_peel; rw [bv_add]
  have hst_wr_lt6 : ∀ (s : Tape (BitVec w) (BitVec w)) (r : ℕ) (v : BitVec w) (b : ℕ),
      r < 6 → b < 2 ^ w - 20 → staged w (s.write (BitVec.ofNat w r) v) b = staged w s b := by
    intro s r v b hr hb
    by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
  have hrun := (((((((CFrag.runs_single h1).thenDo h2).thenDo (CFrag.runs_single h3)).thenDo h4)
    |>.thenDo (CFrag.runs_single h5)).thenDo (CFrag.runs_single h6)).thenDo h7).thenDo
      (runs_seqCons h8 (runs_seqCons h9 (runs_seqNil _)))
  refine ⟨t9, _, by omega, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [t9]; tape_peel
  · rw [hst_wr_lt6 _ dstR _ _ hd (by omega), hst_wr_lt6 _ tmpR _ _ ht (by omega),
      h7so dst (by omega) (by omega), hst_wr_lt6 _ tmpR _ _ ht (by omega),
      hst_wr_lt6 _ dstR _ _ hd (by omega), h4so dst (by omega) (by omega),
      hst_wr_lt6 _ dstR _ _ hd (by omega), h2s]; dsimp only [t1]; tape_peel
  · rw [hst_wr_lt6 _ dstR _ _ hd (by omega), hst_wr_lt6 _ tmpR _ _ ht (by omega),
      h7so (dst + 1) (by omega) (by omega), hst_wr_lt6 _ tmpR _ _ ht (by omega),
      hst_wr_lt6 _ dstR _ _ hd (by omega), h4s]; dsimp only [t3]; tape_peel
    rw [h2r valR hv]; dsimp only [t1]; tape_peel
  · rw [hst_wr_lt6 _ dstR _ _ hd (by omega), hst_wr_lt6 _ tmpR _ _ ht (by omega), h7s]
    dsimp only [t6]; tape_peel
  · intro b hb hne0 hne1 hne2
    rw [hst_wr_lt6 _ dstR _ _ hd hb, hst_wr_lt6 _ tmpR _ _ ht hb,
      h7so b hb hne2, hst_wr_lt6 _ tmpR _ _ ht hb, hst_wr_lt6 _ dstR _ _ hd hb,
      h4so b hb hne1, hst_wr_lt6 _ dstR _ _ hd hb, h2so b hb hne0, hst_wr_lt6 _ tmpR _ _ ht hb]
  · intro r hr hnd hnt
    dsimp only [t9, t8]; tape_peel; rw [h7r r hr]; dsimp only [t6, t5]; tape_peel
    rw [h4r r hr]; dsimp only [t3]; tape_peel; rw [h2r r hr]; dsimp only [t1]; tape_peel
  · dsimp only [t9, t8]; tape_peel; rw [h78]; dsimp only [t6, t5]; tape_peel
    rw [h48]; dsimp only [t3]; tape_peel; rw [h28]; dsimp only [t1]; tape_peel; exact hr8
  · dsimp only [t9, t8]; tape_peel; rw [h79]; dsimp only [t6, t5]; tape_peel
    rw [h49]; dsimp only [t3]; tape_peel; rw [h29]; dsimp only [t1]; tape_peel
  · intro i hi
    dsimp only [t9, t8]; tape_peel; rw [h7sv i hi]; dsimp only [t6, t5]; tape_peel
    rw [h4sv i hi]; dsimp only [t3]; tape_peel; rw [h2sv i hi]; dsimp only [t1]; tape_peel
  · intro b hb1 hb2 hne0 hne1 hne2
    dsimp only [t9, t8]; tape_peel; rw [h7hi b hb1 hb2 hne2]; dsimp only [t6, t5]; tape_peel
    rw [h4hi b hb1 hb2 hne1]; dsimp only [t3]; tape_peel; rw [h2hi b hb1 hb2 hne0]
    dsimp only [t1]; tape_peel

/-- Write packet `[1, T[valR], 0]` directly to `T[dst..dst+2]` (`10 ≤ dst`) and advance `dstR` by 3. -/
private def writeDirectPacket {w₀ : ℕ} (dstR valR tmpR : ℕ) : CFrag w₀ :=
  seqList
    [ ciConst tmpR 1, ciStore dstR tmpR, ciOp .add hAdd dstR dstR tmpR,
      ciStore dstR valR, ciOp .add hAdd dstR dstR tmpR,
      ciConst tmpR 0, ciStore dstR tmpR,
      ciConst tmpR 1, ciOp .add hAdd dstR dstR tmpR ]

private theorem writeDirectPacket_runs {w₀ w dstR valR tmpR dst : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hd : dstR < 6) (hv : valR < 6) (ht : tmpR < 6)
    (hdv : dstR ≠ valR) (hdt : dstR ≠ tmpR) (hvt : valR ≠ tmpR)
    (hdst1 : 10 ≤ dst) (hdst2 : dst + 3 < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hD : t.read (BitVec.ofNat w dstR) = BitVec.ofNat w dst) :
    ∃ t', (writeDirectPacket (w₀ := w₀) dstR valR tmpR).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ 9 ∧
      t'.read (BitVec.ofNat w dstR) = BitVec.ofNat w (dst + 3) ∧
      t'.read (BitVec.ofNat w dst) = BitVec.ofNat w 1 ∧
      t'.read (BitVec.ofNat w (dst + 1)) = t.read (BitVec.ofNat w valR) ∧
      t'.read (BitVec.ofNat w (dst + 2)) = BitVec.ofNat w 0 ∧
      (∀ r < 6, r ≠ dstR → r ≠ tmpR → t'.read (BitVec.ofNat w r) = t.read (BitVec.ofNat w r)) ∧
      (∀ b, 8 ≤ b → b < 2 ^ w → b ≠ dst → b ≠ dst + 1 → b ≠ dst + 2 →
        t'.read (BitVec.ofNat w b) = t.read (BitVec.ofNat w b)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let s1 := t.write (BitVec.ofNat w tmpR) (BitVec.ofNat w 1)
  let s2 := s1.write (BitVec.ofNat w dst) (BitVec.ofNat w 1)
  let s3 := s2.write (BitVec.ofNat w dstR) (BitVec.ofNat w (dst + 1))
  let s4 := s3.write (BitVec.ofNat w (dst + 1)) (t.read (BitVec.ofNat w valR))
  let s5 := s4.write (BitVec.ofNat w dstR) (BitVec.ofNat w (dst + 2))
  let s6 := s5.write (BitVec.ofNat w tmpR) (BitVec.ofNat w 0)
  let s7 := s6.write (BitVec.ofNat w (dst + 2)) (BitVec.ofNat w 0)
  let s8 := s7.write (BitVec.ofNat w tmpR) (BitVec.ofNat w 1)
  let s9 := s8.write (BitVec.ofNat w dstR) (BitVec.ofNat w (dst + 3))
  have h1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) tmpR 1)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm tmpR (by omega)) (hsm 1 (by omega)) _ _ _
  have h2 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) dstR tmpR)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) := by
    rw [exec_store h (hsm dstR (by omega)) (hsm tmpR (by omega))]; dsimp only [s2, s1]; tape_peel; rw [hD]
  have h3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd dstR dstR tmpR)) ⟨s2, pos⟩ = (some true, ⟨s3, pos⟩) := by
    rw [exec_op hAdd h (hsm dstR (by omega)) (hsm dstR (by omega)) (hsm tmpR (by omega))]
    dsimp only [s3, s2, s1]; tape_peel; rw [hD, bv_add]
  have h4 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) dstR valR)) ⟨s3, pos⟩ = (some true, ⟨s4, pos⟩) := by
    rw [exec_store h (hsm dstR (by omega)) (hsm valR (by omega))]; dsimp only [s4, s3, s2, s1]; tape_peel
  have h5 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd dstR dstR tmpR)) ⟨s4, pos⟩ = (some true, ⟨s5, pos⟩) := by
    rw [exec_op hAdd h (hsm dstR (by omega)) (hsm dstR (by omega)) (hsm tmpR (by omega))]
    dsimp only [s5, s4, s3, s2, s1]; tape_peel; rw [bv_add]
  have h6 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) tmpR 0)) ⟨s5, pos⟩ = (some true, ⟨s6, pos⟩) :=
    exec_const h (hsm tmpR (by omega)) (hsm 0 (by omega)) _ _ _
  have h7 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) dstR tmpR)) ⟨s6, pos⟩ = (some true, ⟨s7, pos⟩) := by
    rw [exec_store h (hsm dstR (by omega)) (hsm tmpR (by omega))]; dsimp only [s7, s6, s5]; tape_peel
  have h8 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) tmpR 1)) ⟨s7, pos⟩ = (some true, ⟨s8, pos⟩) :=
    exec_const h (hsm tmpR (by omega)) (hsm 1 (by omega)) _ _ _
  have h9 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd dstR dstR tmpR)) ⟨s8, pos⟩ = (some true, ⟨s9, pos⟩) := by
    rw [exec_op hAdd h (hsm dstR (by omega)) (hsm dstR (by omega)) (hsm tmpR (by omega))]
    dsimp only [s9, s8, s7, s6, s5]; tape_peel; rw [bv_add]
  refine ⟨s9, runs_seqCons h1 <| runs_seqCons h2 <| runs_seqCons h3 <| runs_seqCons h4 <|
    runs_seqCons h5 <| runs_seqCons h6 <| runs_seqCons h7 <| runs_seqCons h8 <|
    runs_seqCons h9 (runs_seqNil _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s9]; tape_peel
  · dsimp only [s9, s8, s7, s6, s5, s4, s3, s2]; tape_peel
  · dsimp only [s9, s8, s7, s6, s5, s4]; tape_peel
  · dsimp only [s9, s8, s7]; tape_peel
  · intro r hr hnd hnt; dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]; tape_peel
  · intro b hb1 hb2 hne0 hne1 hne2; dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]; tape_peel

/-- Copy `L` packets `(1, vs[j], 0)` from `saved(r1)` (`r1 = src`) to `staged(r3)` (`r3 = dst`),
where `dst < src` (`dst + 3 * L ≤ src + 3 * L < mid`) and `saved(src + 3 * L) = 0`.
Preserves `r0`, `r2`, `r8 = 2^w - 1`, `r9`, and all cells `≥ src + 3 * L`. -/
private def copyPacketsToStaged {w₀ : ℕ} : CFrag w₀ :=
  let init : CFrag w₀ := (readSaved 4 1).thenDo (CFrag.single (ciConst 5 0))
  let body : CFrag w₀ :=
    (((seqList [ciConst 5 1, ciOp .add hAdd 1 1 5]).thenDo (readSaved 4 1))
      |>.thenDo (writeStagedPacket 3 4 5)).thenDo
        ((seqList [ciConst 5 2, ciOp .add hAdd 1 1 5]).thenDo
          ((readSaved 4 1).thenDo (CFrag.single (ciConst 5 0))))
  init.thenDo (CFrag.loopUntil (ciEq 4 5) body)

private theorem copyPacketsToStaged_runs {w₀ w src dst : ℕ} (vs : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hds : dst < src) (hsrcW : src + 3 * vs.length + 3 < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr1 : t.read (BitVec.ofNat w 1) = BitVec.ofNat w src)
    (hr3 : t.read (BitVec.ofNat w 3) = BitVec.ofNat w dst)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1))
    (hpk : ∀ j (hj : j < vs.length),
      saved w t (src + 3 * j) = BitVec.ofNat w 1 ∧
      saved w t (src + 3 * j + 1) = BitVec.ofNat w vs[j])
    (hend : saved w t (src + 3 * vs.length) = BitVec.ofNat w 0) :
    ∃ t' k, k ≤ 70 * vs.length + 20 ∧
      (copyPacketsToStaged (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) ∧
      t'.read (BitVec.ofNat w 1) = BitVec.ofNat w (src + 3 * vs.length) ∧
      t'.read (BitVec.ofNat w 2) = t.read (BitVec.ofNat w 2) ∧
      t'.read (BitVec.ofNat w 3) = BitVec.ofNat w (dst + 3 * vs.length) ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ j (hj : j < vs.length),
        staged w t' (dst + 3 * j) = BitVec.ofNat w 1 ∧
        staged w t' (dst + 3 * j + 1) = BitVec.ofNat w vs[j] ∧
        staged w t' (dst + 3 * j + 2) = BitVec.ofNat w 0) ∧
      (∀ b < 2 ^ w - 20, b < dst ∨ dst + 3 * vs.length ≤ b → staged w t' b = staged w t b) ∧
      (∀ c, 10 ≤ c → src + 3 * vs.length ≤ c → c < 2 ^ w - 20 →
        t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) ∧
      (∀ i < 10, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  obtain ⟨t1, k1, hk1, h1, h1r4, h1r, h1hi⟩ :=
    readSaved_runs (a := src) hw₀ h ω (by omega : 4 < 6) (by omega : 1 < 6) (by omega) t pos hr1 hr8
  let t2 := t1.write (BitVec.ofNat w 5) (BitVec.ofNat w 0)
  have h2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 0)) ⟨t1, pos⟩ = (some true, ⟨t2, pos⟩) :=
    exec_const h (hsm 5 (by omega)) (hsm 0 (by omega)) _ _ _
  have hinit : ((readSaved (w₀ := w₀) 4 1).thenDo (CFrag.single (ciConst 5 0))).Runs
      h ω ⟨t, pos⟩ ⟨t2, pos⟩ (k1 + 1) := h1.thenDo (CFrag.runs_single h2)
  let body : CFrag w₀ :=
    (((seqList [ciConst 5 1, ciOp .add hAdd 1 1 5]).thenDo (readSaved 4 1))
      |>.thenDo (writeStagedPacket 3 4 5)).thenDo
        ((seqList [ciConst 5 2, ciOp .add hAdd 1 1 5]).thenDo
          ((readSaved 4 1).thenDo (CFrag.single (ciConst 5 0))))
  have hloop : ∀ (rem : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem ≤ vs.length →
      let idx := vs.length - rem
      cur.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) →
      cur.read (BitVec.ofNat w 1) = BitVec.ofNat w (src + 3 * idx) →
      cur.read (BitVec.ofNat w 2) = t.read (BitVec.ofNat w 2) →
      cur.read (BitVec.ofNat w 3) = BitVec.ofNat w (dst + 3 * idx) →
      cur.read (BitVec.ofNat w 4) = saved w cur (src + 3 * idx) →
      cur.read (BitVec.ofNat w 5) = BitVec.ofNat w 0 →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      cur.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) →
      (∀ c, src + 3 * idx ≤ c → c < 2 ^ w - 20 → saved w cur c = saved w t c) →
      (∀ j, j < idx → ∀ hj : j < vs.length,
        staged w cur (dst + 3 * j) = BitVec.ofNat w 1 ∧
        staged w cur (dst + 3 * j + 1) = BitVec.ofNat w vs[j] ∧
        staged w cur (dst + 3 * j + 2) = BitVec.ofNat w 0) →
      (∀ b < 2 ^ w - 20, b < dst ∨ dst + 3 * idx ≤ b → staged w cur b = staged w t b) →
      (∀ c, 10 ≤ c → src + 3 * vs.length ≤ c → c < 2 ^ w - 20 →
        cur.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) →
      (∀ i < 10, cur.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) →
      ∃ t' k, k ≤ 70 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 4 5) body).Runs h ω ⟨cur, pos⟩ ⟨t', pos⟩ k ∧
        t'.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) ∧
        t'.read (BitVec.ofNat w 1) = BitVec.ofNat w (src + 3 * vs.length) ∧
        t'.read (BitVec.ofNat w 2) = t.read (BitVec.ofNat w 2) ∧
        t'.read (BitVec.ofNat w 3) = BitVec.ofNat w (dst + 3 * vs.length) ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
        (∀ j (hj : j < vs.length),
          staged w t' (dst + 3 * j) = BitVec.ofNat w 1 ∧
          staged w t' (dst + 3 * j + 1) = BitVec.ofNat w vs[j] ∧
          staged w t' (dst + 3 * j + 2) = BitVec.ofNat w 0) ∧
        (∀ b < 2 ^ w - 20, b < dst ∨ dst + 3 * vs.length ≤ b → staged w t' b = staged w t b) ∧
        (∀ c, 10 ≤ c → src + 3 * vs.length ≤ c → c < 2 ^ w - 20 →
          t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) ∧
        (∀ i < 10, t'.read (BitVec.ofNat w (2 ^ w - 1 - i)) = t.read (BitVec.ofNat w (2 ^ w - 1 - i))) := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ idx hc0 hc1 hc2 hc3 hc4 hc5 hc8 hc9 hcsv hcp hco hchi hci
      have hidx : idx = vs.length := by dsimp only [idx]; omega
      rw [hidx] at hc1 hc3 hc4 hcp hco
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc0, hc1, hc2, hc3, hc8, hc9,
        fun j hj => hcp j hj hj, hco, hchi, hci⟩
      rw [exec_eq h (hsm 4 (by omega)) (hsm 5 (by omega)), hc4, hc5,
        hcsv _ (by dsimp only [idx]; omega) (by omega), hend]; simp
    | succ rem' ih =>
      intro cur hrem idx hc0 hc1 hc2 hc3 hc4 hc5 hc8 hc9 hcsv hcp hco hchi hci
      have hidx_lt : idx < vs.length := by dsimp only [idx]; omega
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 4 5)) ⟨cur, pos⟩ =
          (some false, ⟨cur, pos⟩) := by
        rw [exec_eq h (hsm 4 (by omega)) (hsm 5 (by omega)), hc4, hc5,
          hcsv _ (le_refl _) (by omega), (hpk idx hidx_lt).1]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne (by omega : 1 < 2 ^ w) (by omega : 0 < 2 ^ w) (by omega)
      let c1 := cur.write (BitVec.ofNat w 5) (BitVec.ofNat w 1)
      let c2 := c1.write (BitVec.ofNat w 1) (BitVec.ofNat w (src + 3 * idx + 1))
      have hb1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 1)) ⟨cur, pos⟩ = (some true, ⟨c1, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 1 (by omega)) _ _ _
      have hb2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 5)) ⟨c1, pos⟩ = (some true, ⟨c2, pos⟩) := by
        rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 5 (by omega))]
        dsimp only [c2, c1]; tape_peel; rw [hc1, bv_add]
      have hc2_sv : ∀ a < 2 ^ w - 20, saved w c2 a = saved w cur a := by
        intro a ha; by_cases ha10 : a < 10
        · simp only [saved, ha10, ↓reduceIte]; dsimp only [c2, c1]; tape_peel
        · simp only [saved, ha10, ↓reduceIte]; dsimp only [c2, c1]; tape_peel
      have hc2_st : ∀ a < 2 ^ w - 20, staged w c2 a = staged w cur a := by
        intro a ha; by_cases ha10 : a < 10
        · simp only [staged, ha10, ↓reduceIte]; dsimp only [c2, c1]; tape_peel
        · simp only [staged, ha10, ↓reduceIte]; dsimp only [c2, c1]; tape_peel
      obtain ⟨c3, k3, hk3, hb3, h3r4, h3r, h3hi⟩ :=
        readSaved_runs (a := src + 3 * idx + 1) hw₀ h ω (by omega : 4 < 6) (by omega : 1 < 6) (by omega) c2 pos
          (by dsimp only [c2]; tape_peel)
          (by dsimp only [c2, c1]; tape_peel; exact hc8)
      have h3_v : c3.read (BitVec.ofNat w 4) = BitVec.ofNat w vs[idx] := by
        rw [h3r4, hc2_sv _ (by omega), hcsv _ (by omega) (by omega), (hpk idx hidx_lt).2]
      have h3_st : ∀ a < 2 ^ w - 20, staged w c3 a = staged w cur a := by
        intro a ha; by_cases ha10 : a < 10
        · simp only [staged, ha10, ↓reduceIte]; rw [h3hi _ (by omega) (by omega)]
          have := hc2_st a ha; simpa [staged, ha10] using this
        · simp only [staged, ha10, ↓reduceIte]; rw [h3hi a (by omega) (by omega)]
          have := hc2_st a ha; simpa [staged, ha10] using this
      obtain ⟨c4, k4, hk4, hb4, h4r3, h4s0, h4s1, h4s2, h4so, h4r, h48, h49, h4sv, h4hi⟩ :=
        writeStagedPacket_runs (dst := dst + 3 * idx) hw₀ h ω (by omega : 3 < 6) (by omega : 4 < 6) (by omega : 5 < 6)
          (by omega) (by omega) (by omega) (by omega) c3 pos
          (by rw [h3r 3 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc3)
          (by rw [h3hi 8 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc8)
      let c5 := c4.write (BitVec.ofNat w 5) (BitVec.ofNat w 2)
      let c6 := c5.write (BitVec.ofNat w 1) (BitVec.ofNat w (src + 3 * (idx + 1)))
      have hb5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 2)) ⟨c4, pos⟩ = (some true, ⟨c5, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 2 (by omega)) _ _ _
      have hb6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 5)) ⟨c5, pos⟩ = (some true, ⟨c6, pos⟩) := by
        rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 5 (by omega))]
        dsimp only [c6, c5]; tape_peel
        rw [h4r 1 (by omega) (by omega) (by omega), h3r 1 (by omega) (by omega)]
        dsimp only [c2]; tape_peel; rw [bv_add, show src + 3 * idx + 1 + 2 = src + 3 * (idx + 1) by omega]
      obtain ⟨c7, k7, hk7, hb7, h7r4, h7r, h7hi⟩ :=
        readSaved_runs (a := src + 3 * (idx + 1)) hw₀ h ω (by omega : 4 < 6) (by omega : 1 < 6) (by omega) c6 pos
          (by dsimp only [c6]; tape_peel)
          (by dsimp only [c6, c5]; tape_peel; exact h48)
      let c8 := c7.write (BitVec.ofNat w 5) (BitVec.ofNat w 0)
      have hb8 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 0)) ⟨c7, pos⟩ = (some true, ⟨c8, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 0 (by omega)) _ _ _
      have hbody : body.Runs h ω ⟨cur, pos⟩ ⟨c8, pos⟩ (((2 + k3) + k4) + (2 + (k7 + 1))) :=
        (((runs_seqCons hb1 (runs_seqCons hb2 (runs_seqNil _))).thenDo hb3).thenDo hb4).thenDo
          ((runs_seqCons hb5 (runs_seqCons hb6 (runs_seqNil _))).thenDo
            (hb7.thenDo (CFrag.runs_single hb8)))
      have hidx' : vs.length - rem' = idx + 1 := by dsimp only [idx]; omega
      have hc8_st : ∀ b < 2 ^ w - 20, staged w c8 b = staged w c4 b := by
        intro b hb
        by_cases hb10 : b < 10
        · simp only [staged, hb10, ↓reduceIte]; dsimp only [c8]; tape_peel
          rw [h7hi _ (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
        · simp only [staged, hb10, ↓reduceIte]; dsimp only [c8]; tape_peel
          rw [h7hi _ (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
      have hc8_sv : ∀ b < 2 ^ w - 20, b ≠ dst + 3 * idx → b ≠ dst + 3 * idx + 1 →
          b ≠ dst + 3 * idx + 2 → saved w c8 b = saved w cur b := by
        intro b hb hne0 hne1 hne2
        by_cases hb10 : b < 10
        · simp only [saved, hb10, ↓reduceIte]; dsimp only [c8]; tape_peel
          rw [h7hi _ (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
          rw [h4sv b hb10, h3hi _ (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel
        · simp only [saved, hb10, ↓reduceIte]; dsimp only [c8]; tape_peel
          rw [h7hi b (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
          rw [h4hi b (by omega) hb hne0 hne1 hne2, h3hi b (by omega) (by omega)]
          dsimp only [c2, c1]; tape_peel
      obtain ⟨t', k', hk', hlp, ht0, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi, hti⟩ := ih c8 (by omega)
        (by dsimp only [c8]; tape_peel; rw [h7r 0 (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
            rw [h4r 0 (by omega) (by omega) (by omega), h3r 0 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc0)
        (by rw [hidx']; dsimp only [c8]; tape_peel; rw [h7r 1 (by omega) (by omega)]; dsimp only [c6]; tape_peel)
        (by dsimp only [c8]; tape_peel; rw [h7r 2 (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
            rw [h4r 2 (by omega) (by omega) (by omega), h3r 2 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc2)
        (by rw [hidx']; dsimp only [c8]; tape_peel; rw [h7r 3 (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
            rw [h4r3, show dst + 3 * idx + 3 = dst + 3 * (idx + 1) by omega])
        (by rw [hidx']; dsimp only [c8]; tape_peel; rw [h7r4]
            by_cases ha10 : src + 3 * (idx + 1) < 10
            · simp only [saved, ha10, ↓reduceIte]; symm
              rw [read_wr_nat_ne _ (by omega) (by omega) (by omega)]
              exact h7hi (2 ^ w - 1 - (src + 3 * (idx + 1))) (by omega) (by omega)
            · simp only [saved, ha10, ↓reduceIte]; symm
              rw [read_wr_nat_ne _ (by omega) (by omega) (by omega)]
              exact h7hi (src + 3 * (idx + 1)) (by omega) (by omega))
        (by dsimp only [c8]; tape_peel)
        (by dsimp only [c8]; tape_peel; rw [h7hi 8 (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel; exact h48)
        (by dsimp only [c8]; tape_peel; rw [h7hi 9 (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
            rw [h49, h3hi 9 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc9)
        (fun c hc1 hc2 => by
          rw [hidx'] at hc1
          rw [hc8_sv c hc2 (by omega) (by omega) (by omega), hcsv c (by omega) hc2])
        (fun j hj hj' => by
          rw [hidx'] at hj
          by_cases hjeq : j = idx
          · subst hjeq
            rw [hc8_st _ (by omega), hc8_st _ (by omega), hc8_st _ (by omega), h4s0, h4s1, h4s2, h3_v]
            exact ⟨rfl, rfl, rfl⟩
          · rw [hc8_st _ (by omega), hc8_st _ (by omega), hc8_st _ (by omega),
              h4so _ (by omega) (by omega) (by omega) (by omega),
              h4so _ (by omega) (by omega) (by omega) (by omega),
              h4so _ (by omega) (by omega) (by omega) (by omega),
              h3_st _ (by omega), h3_st _ (by omega), h3_st _ (by omega)]
            exact hcp j (by omega) hj')
        (fun b hb hbor => by
          rw [hidx'] at hbor
          rw [hc8_st b hb, h4so b hb (by omega) (by omega) (by omega), h3_st b hb]
          exact hco b hb (by omega))
        (fun c hc10 hc1 hc2 => by
          have := hc8_sv c hc2 (by omega) (by omega) (by omega)
          have hnot : ¬ c < 10 := by omega
          simp only [saved, hnot, ↓reduceIte] at this
          exact this.trans (hchi c hc10 hc1 hc2))
        (fun i hi => by
          dsimp only [c8]; tape_peel; rw [h7hi _ (by omega) (by omega)]; dsimp only [c6, c5]; tape_peel
          rw [h4sv i hi, h3hi _ (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hci i hi)
      exact ⟨t', _, by omega, CFrag.loopUntil_step htest hbody hlp,
        ht0, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi, hti⟩
  obtain ⟨t', k2, hk2, hrun2, ht0, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi, hti⟩ := hloop vs.length t2 (le_refl _)
    (by dsimp only [t2]; tape_peel; exact h1r 0 (by omega) (by omega))
    (by simp only [tsub_self, mul_zero, add_zero]; dsimp only [t2]; tape_peel; rw [h1r 1 (by omega) (by omega), hr1])
    (by dsimp only [t2]; tape_peel; exact h1r 2 (by omega) (by omega))
    (by simp only [tsub_self, mul_zero, add_zero]; dsimp only [t2]; tape_peel; rw [h1r 3 (by omega) (by omega), hr3])
    (by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; dsimp only [t2]; tape_peel; rw [h1r4]
        by_cases ha10 : src < 10
        · simp only [saved, ha10, ↓reduceIte]; change _ = t2.read _; dsimp only [t2]; tape_peel; rw [h1hi _ (by omega) (by omega)]
        · simp only [saved, ha10, ↓reduceIte]; change _ = t2.read _; dsimp only [t2]; tape_peel; rw [h1hi _ (by omega) (by omega)])
    (by dsimp only [t2]; tape_peel)
    (by dsimp only [t2]; tape_peel; rw [h1hi 8 (by omega) (by omega), hr8])
    (by dsimp only [t2]; tape_peel; exact h1hi 9 (by omega) (by omega))
    (fun c hc1 hc2 => by
      by_cases hc10 : c < 10
      · simp only [saved, hc10, ↓reduceIte]; dsimp only [t2]; tape_peel; exact h1hi _ (by omega) (by omega)
      · simp only [saved, hc10, ↓reduceIte]; dsimp only [t2]; tape_peel; exact h1hi c (by omega) (by omega))
    (fun j hj => by omega)
    (fun b hb _ => by
      by_cases hb10 : b < 10
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [t2]; tape_peel; exact h1hi _ (by omega) (by omega)
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [t2]; tape_peel; exact h1hi b (by omega) (by omega))
    (fun c hc10 hc1 hc2 => by
      dsimp only [t2]; tape_peel; exact h1hi c (by omega) (by omega))
    (fun i hi => by dsimp only [t2]; tape_peel; exact h1hi _ (by omega) (by omega))
  exact ⟨t', _, by omega, hinit.thenDo hrun2, ht0, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi, hti⟩

/-- Zero `staged[r3 .. r1 - 1]` (does 0 iterations if `r1 ≤ r3`). Preserves `r0, r8, r9`,
`staged[< dst]`, `staged[≥ limit]`, and `[max dst limit, 2^w - 20)`. -/
def zeroStagedRange {w₀ : ℕ} : CFrag w₀ :=
  let init : CFrag w₀ := seqList [ciOp .less hLess 4 3 1, ciConst 5 0]
  let body : CFrag w₀ :=
    ((CFrag.single (ciConst 4 0)).thenDo (writeOut 3 4)).thenDo
      (seqList [ciConst 4 1, ciOp .add hAdd 3 3 4, ciOp .less hLess 4 3 1, ciConst 5 0])
  init.thenDo (CFrag.loopUntil (ciEq 4 5) body)

theorem zeroStagedRange_runs {w₀ w dst limit : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hdstW : dst < 2 ^ w - 20) (hlimW : limit < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr1 : t.read (BitVec.ofNat w 1) = BitVec.ofNat w limit)
    (hr3 : t.read (BitVec.ofNat w 3) = BitVec.ofNat w dst)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 20 * (limit - dst) + 10 ∧
      (zeroStagedRange (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ b, dst ≤ b → b < limit → staged w t' b = 0) ∧
      (∀ b < 2 ^ w - 20, b < dst ∨ limit ≤ b → staged w t' b = staged w t b) ∧
      (∀ c, 10 ≤ c → max dst limit ≤ c → c < 2 ^ w - 20 →
        t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let b0 := if dst < limit then 1 else 0
  let s1 := t.write (BitVec.ofNat w 4) (BitVec.ofNat w b0)
  let s2 := s1.write (BitVec.ofNat w 5) (BitVec.ofNat w 0)
  have h1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .less hLess 4 3 1)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) := by
    rw [exec_op hLess h (hsm 4 (by omega)) (hsm 3 (by omega)) (hsm 1 (by omega))]
    dsimp only [s1, b0]; rw [hr3, hr1, bv_less (by omega) (by omega)]
  have h2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 0)) ⟨s1, pos⟩ = (some true, ⟨s2, pos⟩) :=
    exec_const h (hsm 5 (by omega)) (hsm 0 (by omega)) _ _ _
  have hinit : (seqList (w₀ := w₀) [ciOp .less hLess 4 3 1, ciConst 5 0]).Runs h ω ⟨t, pos⟩ ⟨s2, pos⟩ 2 :=
    runs_seqCons h1 (runs_seqCons h2 (runs_seqNil _))
  let body : CFrag w₀ :=
    ((CFrag.single (ciConst 4 0)).thenDo (writeOut 3 4)).thenDo
      (seqList [ciConst 4 1, ciOp .add hAdd 3 3 4, ciOp .less hLess 4 3 1, ciConst 5 0])
  have hst_wr_lt6 : ∀ (s : Tape (BitVec w) (BitVec w)) (r : ℕ) (v : BitVec w) (b : ℕ),
      r < 6 → b < 2 ^ w - 20 → staged w (s.write (BitVec.ofNat w r) v) b = staged w s b := by
    intro s r v b hr hb
    by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
  have hloop : ∀ (rem : ℕ) (p : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem = limit - p → dst ≤ p → p ≤ max dst limit → p < 2 ^ w - 20 →
      cur.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) →
      cur.read (BitVec.ofNat w 1) = BitVec.ofNat w limit →
      cur.read (BitVec.ofNat w 3) = BitVec.ofNat w p →
      cur.read (BitVec.ofNat w 4) = BitVec.ofNat w (if p < limit then 1 else 0) →
      cur.read (BitVec.ofNat w 5) = BitVec.ofNat w 0 →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      cur.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) →
      (∀ b, dst ≤ b → b < p → staged w cur b = 0) →
      (∀ b < 2 ^ w - 20, b < dst ∨ p ≤ b → staged w cur b = staged w t b) →
      (∀ c, 10 ≤ c → max dst limit ≤ c → c < 2 ^ w - 20 →
        cur.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) →
      ∃ t' k, k ≤ 20 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 4 5) body).Runs h ω ⟨cur, pos⟩ ⟨t', pos⟩ k ∧
        t'.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
        (∀ b, dst ≤ b → b < limit → staged w t' b = 0) ∧
        (∀ b < 2 ^ w - 20, b < dst ∨ limit ≤ b → staged w t' b = staged w t b) ∧
        (∀ c, 10 ≤ c → max dst limit ≤ c → c < 2 ^ w - 20 →
          t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
    intro rem
    induction rem with
    | zero =>
      intro p cur hrem hdp hple _ hc0 _ _ hc4 hc5 hc8 hc9 hcz hco hchi
      have hnot : ¬ p < limit := by omega
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc0, hc8, hc9,
        fun b hb1 hb2 => hcz b hb1 (by omega),
        fun b hb hbor => hco b hb (by omega),
        hchi⟩
      rw [exec_eq h (hsm 4 (by omega)) (hsm 5 (by omega)), hc4, hc5, if_neg hnot]; simp
    | succ rem' ih =>
      intro p cur hrem hdp hple hpW hc0 hc1 hc3 hc4 hc5 hc8 hc9 hcz hco hchi
      have hplt : p < limit := by omega
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 4 5)) ⟨cur, pos⟩ = (some false, ⟨cur, pos⟩) := by
        rw [exec_eq h (hsm 4 (by omega)) (hsm 5 (by omega)), hc4, hc5, if_pos hplt]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne (by omega : 1 < 2 ^ w) (by omega : 0 < 2 ^ w) (by omega)
      let c1 := cur.write (BitVec.ofNat w 4) (BitVec.ofNat w 0)
      have hb1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 4 0)) ⟨cur, pos⟩ = (some true, ⟨c1, pos⟩) :=
        exec_const h (hsm 4 (by omega)) (hsm 0 (by omega)) _ _ _
      obtain ⟨c2, k2, hk2, hb2, h2s, h2so, h2r, h28, h29, _, h2hi⟩ :=
        writeOut_runs (a := p) hw₀ h ω (by omega : 3 < 6) (by omega : 4 < 6) hpW c1 pos
          (by dsimp only [c1]; tape_peel; exact hc3)
          (by dsimp only [c1]; tape_peel; exact hc8)
      let c3 := c2.write (BitVec.ofNat w 4) (BitVec.ofNat w 1)
      let c4 := c3.write (BitVec.ofNat w 3) (BitVec.ofNat w (p + 1))
      let c5 := c4.write (BitVec.ofNat w 4) (BitVec.ofNat w (if p + 1 < limit then 1 else 0))
      let c6 := c5.write (BitVec.ofNat w 5) (BitVec.ofNat w 0)
      have hb3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 4 1)) ⟨c2, pos⟩ = (some true, ⟨c3, pos⟩) :=
        exec_const h (hsm 4 (by omega)) (hsm 1 (by omega)) _ _ _
      have hb4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 3 3 4)) ⟨c3, pos⟩ = (some true, ⟨c4, pos⟩) := by
        rw [exec_op hAdd h (hsm 3 (by omega)) (hsm 3 (by omega)) (hsm 4 (by omega))]
        dsimp only [c4, c3]; tape_peel; rw [h2r 3 (by omega)]; dsimp only [c1]; tape_peel; rw [hc3, bv_add]
      have hb5 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .less hLess 4 3 1)) ⟨c4, pos⟩ = (some true, ⟨c5, pos⟩) := by
        rw [exec_op hLess h (hsm 4 (by omega)) (hsm 3 (by omega)) (hsm 1 (by omega))]
        dsimp only [c5, c4, c3]; tape_peel; rw [h2r 1 (by omega)]; dsimp only [c1]; tape_peel
        rw [hc1, bv_less (by omega) (by omega)]
      have hb6 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 0)) ⟨c5, pos⟩ = (some true, ⟨c6, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 0 (by omega)) _ _ _
      have hbody : body.Runs h ω ⟨cur, pos⟩ ⟨c6, pos⟩ ((1 + k2) + 4) :=
        ((CFrag.runs_single hb1).thenDo hb2).thenDo
          (runs_seqCons hb3 <| runs_seqCons hb4 <| runs_seqCons hb5 <| runs_seqCons hb6 (runs_seqNil _))
      have hc6_st : ∀ b < 2 ^ w - 20, staged w c6 b = staged w c2 b := fun b hb => by
        rw [hst_wr_lt6 _ 5 _ b (by omega) hb, hst_wr_lt6 _ 4 _ b (by omega) hb,
          hst_wr_lt6 _ 3 _ b (by omega) hb, hst_wr_lt6 _ 4 _ b (by omega) hb]
      obtain ⟨t', k', hk', hlp, ht0, ht8, ht9, htz, hto, hthi⟩ := ih (p + 1) c6 (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [c6, c5, c4, c3]; tape_peel; rw [h2r 0 (by omega)]; dsimp only [c1]; tape_peel; exact hc0)
        (by dsimp only [c6, c5, c4, c3]; tape_peel; rw [h2r 1 (by omega)]; dsimp only [c1]; tape_peel; exact hc1)
        (by dsimp only [c6, c5, c4]; tape_peel)
        (by dsimp only [c6, c5]; tape_peel)
        (by dsimp only [c6]; tape_peel)
        (by dsimp only [c6, c5, c4, c3]; tape_peel; rw [h28]; dsimp only [c1]; tape_peel; exact hc8)
        (by dsimp only [c6, c5, c4, c3]; tape_peel; rw [h29]; dsimp only [c1]; tape_peel; exact hc9)
        (fun b hb1 hb2 => by
          rw [hc6_st b (by omega)]
          by_cases hbp : b = p
          · subst hbp; rw [h2s]; dsimp only [c1]; tape_peel; rfl
          · rw [h2so b (by omega) hbp, hst_wr_lt6 _ 4 _ b (by omega) (by omega)]
            exact hcz b hb1 (by omega))
        (fun b hb hbor => by
          rw [hc6_st b hb, h2so b hb (by omega), hst_wr_lt6 _ 4 _ b (by omega) hb]
          exact hco b hb (by omega))
        (fun c hc10 hc1' hc2' => by
          dsimp only [c6, c5, c4, c3]; tape_peel
          rw [h2hi c hc10 hc2' (by omega)]; dsimp only [c1]; tape_peel; exact hchi c hc10 hc1' hc2')
      exact ⟨t', _, by omega, CFrag.loopUntil_step htest hbody hlp, ht0, ht8, ht9, htz, hto, hthi⟩
  obtain ⟨t', k2, hk2, hrun2, ht0, ht8, ht9, htz, hto, hthi⟩ := hloop (limit - dst) dst s2 rfl (le_refl _) (le_max_left _ _) hdstW
    (by dsimp only [s2, s1]; tape_peel)
    (by dsimp only [s2, s1]; tape_peel; exact hr1)
    (by dsimp only [s2, s1]; tape_peel; exact hr3)
    (by dsimp only [s2, s1]; tape_peel)
    (by dsimp only [s2]; tape_peel)
    (by dsimp only [s2, s1]; tape_peel; exact hr8)
    (by dsimp only [s2, s1]; tape_peel)
    (fun b hb1 hb2 => by omega)
    (fun b hb _ => by rw [hst_wr_lt6 _ 5 _ b (by omega) hb, hst_wr_lt6 _ 4 _ b (by omega) hb])
    (fun c hc10 _ hc2 => by dsimp only [s2, s1]; tape_peel)
  exact ⟨t', _, by omega, hinit.thenDo hrun2, ht0, ht8, ht9, htz, hto, hthi⟩

/-- Receive `r` channel words from `ω` starting at `pos = 0`, extract each LSB via
`x - 2 * (x / 2)`, write `[1, b_i, 0]` to `staged[r3 ..]` (`r3 = dst`), and advance `r3` by `3 * r`.
Expects `r2 = r`, `r8 = 2^w - 1`. Preserves `r1, r2, r8, r9`, `staged[< dst]`, `staged[≥ dst + 3*r]`,
and `[max 10 (dst + 3*r), 2^w - 20)`. Uses `r0, r4, r5, r6, r7`. -/
private def recvBitsLoop {w₀ : ℕ} : CFrag w₀ :=
  let init : CFrag w₀ := CFrag.single (ciConst 4 0)
  let body : CFrag w₀ :=
    (seqList [ciRecv 5, ciConst 6 2, ciOp .div hDiv 7 5 6, ciOp .mul hMul 7 6 7,
      ciOp .sub hSub 5 5 7]).thenDo
      ((writeStagedPacket 3 5 0).thenDo (seqList [ciConst 0 1, ciOp .add hAdd 4 4 0]))
  init.thenDo (CFrag.loopUntil (ciEq 4 2) body)

private theorem recvBitsLoop_runs {w₀ w r dst : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hdstW : dst + 3 * r + 3 < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr2 : t.read (BitVec.ofNat w 2) = BitVec.ofNat w r)
    (hr3 : t.read (BitVec.ofNat w 3) = BitVec.ofNat w dst)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 55 * r + 10 ∧
      (recvBitsLoop (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos + r⟩ k ∧
      t'.read (BitVec.ofNat w 1) = t.read (BitVec.ofNat w 1) ∧
      t'.read (BitVec.ofNat w 2) = BitVec.ofNat w r ∧
      t'.read (BitVec.ofNat w 3) = BitVec.ofNat w (dst + 3 * r) ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ i < r,
        staged w t' (dst + 3 * i) = BitVec.ofNat w 1 ∧
        staged w t' (dst + 3 * i + 1) = BitVec.ofNat w (if ω (pos + i) 0 then 1 else 0) ∧
        staged w t' (dst + 3 * i + 2) = BitVec.ofNat w 0) ∧
      (∀ b < 2 ^ w - 20, b < dst ∨ dst + 3 * r ≤ b → staged w t' b = staged w t b) ∧
      (∀ c, 10 ≤ c → dst + 3 * r ≤ c → c < 2 ^ w - 20 →
        t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  have hst_wr_lt8 : ∀ (s : Tape (BitVec w) (BitVec w)) (reg : ℕ) (v : BitVec w) (b : ℕ),
      reg < 8 → b < 2 ^ w - 20 → staged w (s.write (BitVec.ofNat w reg) v) b = staged w s b := by
    intro s reg v b hreg hb
    by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
  let s1 := t.write (BitVec.ofNat w 4) (BitVec.ofNat w 0)
  have hs1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 4 0)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 4 (by omega)) (hsm 0 (by omega)) _ _ _
  let body : CFrag w₀ :=
    (seqList [ciRecv 5, ciConst 6 2, ciOp .div hDiv 7 5 6, ciOp .mul hMul 7 6 7,
      ciOp .sub hSub 5 5 7]).thenDo
      ((writeStagedPacket 3 5 0).thenDo (seqList [ciConst 0 1, ciOp .add hAdd 4 4 0]))
  have hloop : ∀ (rem : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem ≤ r →
      let idx := r - rem
      cur.read (BitVec.ofNat w 1) = t.read (BitVec.ofNat w 1) →
      cur.read (BitVec.ofNat w 2) = BitVec.ofNat w r →
      cur.read (BitVec.ofNat w 3) = BitVec.ofNat w (dst + 3 * idx) →
      cur.read (BitVec.ofNat w 4) = BitVec.ofNat w idx →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      cur.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) →
      (∀ i < idx,
        staged w cur (dst + 3 * i) = BitVec.ofNat w 1 ∧
        staged w cur (dst + 3 * i + 1) = BitVec.ofNat w (if ω (pos + i) 0 then 1 else 0) ∧
        staged w cur (dst + 3 * i + 2) = BitVec.ofNat w 0) →
      (∀ b < 2 ^ w - 20, b < dst ∨ dst + 3 * idx ≤ b → staged w cur b = staged w t b) →
      (∀ c, 10 ≤ c → dst + 3 * r ≤ c → c < 2 ^ w - 20 →
        cur.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) →
      ∃ t' k, k ≤ 55 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 4 2) body).Runs h ω ⟨cur, pos + idx⟩ ⟨t', pos + r⟩ k ∧
        t'.read (BitVec.ofNat w 1) = t.read (BitVec.ofNat w 1) ∧
        t'.read (BitVec.ofNat w 2) = BitVec.ofNat w r ∧
        t'.read (BitVec.ofNat w 3) = BitVec.ofNat w (dst + 3 * r) ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
        (∀ i < r,
          staged w t' (dst + 3 * i) = BitVec.ofNat w 1 ∧
          staged w t' (dst + 3 * i + 1) = BitVec.ofNat w (if ω (pos + i) 0 then 1 else 0) ∧
          staged w t' (dst + 3 * i + 2) = BitVec.ofNat w 0) ∧
        (∀ b < 2 ^ w - 20, b < dst ∨ dst + 3 * r ≤ b → staged w t' b = staged w t b) ∧
        (∀ c, 10 ≤ c → dst + 3 * r ≤ c → c < 2 ^ w - 20 →
          t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ idx hc1 hc2 hc3 hc4 hc8 hc9 hcp hco hchi
      have hidx : idx = r := by dsimp only [idx]; omega
      rw [hidx] at hc3 hc4 hcp hco ⊢
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc1, hc2, hc3, hc8, hc9, hcp, hco, hchi⟩
      rw [exec_eq h (hsm 4 (by omega)) (hsm 2 (by omega)), hc4, hc2]; simp
    | succ rem' ih =>
      intro cur hrem idx hc1 hc2 hc3 hc4 hc8 hc9 hcp hco hchi
      have hidx_lt : idx < r := by dsimp only [idx]; omega
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 4 2)) ⟨cur, pos + idx⟩ =
          (some false, ⟨cur, pos + idx⟩) := by
        rw [exec_eq h (hsm 4 (by omega)) (hsm 2 (by omega)), hc4, hc2]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne (by omega : idx < 2 ^ w) (by omega : r < 2 ^ w) (by omega)
      let x := channelWord w (ω (pos + idx))
      let bval := BitVec.ofNat w (if ω (pos + idx) 0 then 1 else 0)
      let c1 := cur.write (BitVec.ofNat w 5) x
      let c2 := c1.write (BitVec.ofNat w 6) (BitVec.ofNat w 2)
      let c3 := c2.write (BitVec.ofNat w 7) (x / BitVec.ofNat w 2)
      let c4 := c3.write (BitVec.ofNat w 7) (BitVec.ofNat w 2 * (x / BitVec.ofNat w 2))
      let c5 := c4.write (BitVec.ofNat w 5) bval
      have hb1 : (cSem w ω).exec (liftCInstr h (ciRecv (w₀ := w₀) 5)) ⟨cur, pos + idx⟩ =
          (some true, ⟨c1, pos + idx + 1⟩) := exec_recv h (hsm 5 (by omega)) ω cur (pos + idx)
      have hb2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 6 2)) ⟨c1, pos + idx + 1⟩ =
          (some true, ⟨c2, pos + idx + 1⟩) := exec_const h (hsm 6 (by omega)) (hsm 2 (by omega)) _ _ _
      have hb3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .div hDiv 7 5 6)) ⟨c2, pos + idx + 1⟩ =
          (some true, ⟨c3, pos + idx + 1⟩) := by
        rw [exec_op hDiv h (hsm 7 (by omega)) (hsm 5 (by omega)) (hsm 6 (by omega))]
        dsimp only [c3, c2, c1]; tape_peel
      have hb4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .mul hMul 7 6 7)) ⟨c3, pos + idx + 1⟩ =
          (some true, ⟨c4, pos + idx + 1⟩) := by
        rw [exec_op hMul h (hsm 7 (by omega)) (hsm 6 (by omega)) (hsm 7 (by omega))]
        dsimp only [c4, c3, c2]; tape_peel
      have hb5 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 5 5 7)) ⟨c4, pos + idx + 1⟩ =
          (some true, ⟨c5, pos + idx + 1⟩) := by
        rw [exec_op hSub h (hsm 5 (by omega)) (hsm 5 (by omega)) (hsm 7 (by omega))]
        dsimp only [c5, c4, c3, c2, c1]; tape_peel
        have hlsb := channelWord_lsb (w := w) (by omega) (ω (pos + idx))
        dsimp only [x, bval]; rw [hlsb]
      have hc5_st : ∀ b < 2 ^ w - 20, staged w c5 b = staged w cur b := fun b hb => by
        rw [hst_wr_lt8 _ 5 _ b (by omega) hb, hst_wr_lt8 _ 7 _ b (by omega) hb,
          hst_wr_lt8 _ 7 _ b (by omega) hb, hst_wr_lt8 _ 6 _ b (by omega) hb,
          hst_wr_lt8 _ 5 _ b (by omega) hb]
      obtain ⟨c6, k6, hk6, hb6, h6r3, h6s0, h6s1, h6s2, h6so, h6r, h68, h69, _, h6hi⟩ :=
        writeStagedPacket_runs (dst := dst + 3 * idx) hw₀ h ω (by omega : 3 < 6) (by omega : 5 < 6)
          (by omega : 0 < 6) (by omega) (by omega) (by omega) (by omega) c5 (pos + idx + 1)
          (by dsimp only [c5, c4, c3, c2, c1]; tape_peel; exact hc3)
          (by dsimp only [c5, c4, c3, c2, c1]; tape_peel; exact hc8)
      let c7 := c6.write (BitVec.ofNat w 0) (BitVec.ofNat w 1)
      let c8 := c7.write (BitVec.ofNat w 4) (BitVec.ofNat w (idx + 1))
      have hb7 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 1)) ⟨c6, pos + idx + 1⟩ =
          (some true, ⟨c7, pos + idx + 1⟩) := exec_const h (hsm 0 (by omega)) (hsm 1 (by omega)) _ _ _
      have hb8 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 4 4 0)) ⟨c7, pos + idx + 1⟩ =
          (some true, ⟨c8, pos + idx + 1⟩) := by
        rw [exec_op hAdd h (hsm 4 (by omega)) (hsm 4 (by omega)) (hsm 0 (by omega))]
        dsimp only [c8, c7]; tape_peel; rw [h6r 4 (by omega) (by omega) (by omega)]
        dsimp only [c5, c4, c3, c2, c1]; tape_peel; rw [hc4, bv_add]
      have hbody : body.Runs h ω ⟨cur, pos + idx⟩ ⟨c8, pos + idx + 1⟩ (5 + (k6 + 2)) :=
        (runs_seqCons hb1 <| runs_seqCons hb2 <| runs_seqCons hb3 <| runs_seqCons hb4 <|
          runs_seqCons hb5 (runs_seqNil _)).thenDo
          (hb6.thenDo (runs_seqCons hb7 (runs_seqCons hb8 (runs_seqNil _))))
      have hidx' : r - rem' = idx + 1 := by dsimp only [idx]; omega
      have hpos' : pos + idx + 1 = pos + (r - rem') := by omega
      have hc8_st : ∀ b < 2 ^ w - 20, staged w c8 b = staged w c6 b := fun b hb => by
        rw [hst_wr_lt8 _ 4 _ b (by omega) hb, hst_wr_lt8 _ 0 _ b (by omega) hb]
      obtain ⟨t', k', hk', hlp, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi⟩ := ih c8 (by omega)
        (by dsimp only [c8, c7]; tape_peel; rw [h6r 1 (by omega) (by omega) (by omega)]
            dsimp only [c5, c4, c3, c2, c1]; tape_peel; exact hc1)
        (by dsimp only [c8, c7]; tape_peel; rw [h6r 2 (by omega) (by omega) (by omega)]
            dsimp only [c5, c4, c3, c2, c1]; tape_peel; exact hc2)
        (by rw [hidx']; dsimp only [c8, c7]; tape_peel; rw [h6r3, show dst + 3 * idx + 3 = dst + 3 * (idx + 1) by omega])
        (by rw [hidx']; dsimp only [c8]; tape_peel)
        (by dsimp only [c8, c7]; tape_peel; exact h68)
        (by dsimp only [c8, c7]; tape_peel; rw [h69]; dsimp only [c5, c4, c3, c2, c1]; tape_peel; exact hc9)
        (fun i hi => by
          rw [hidx'] at hi
          by_cases hieq : i = idx
          · subst hieq
            rw [hc8_st _ (by omega), hc8_st _ (by omega), hc8_st _ (by omega), h6s0, h6s1, h6s2]
            dsimp only [c5]; tape_peel; exact ⟨rfl, rfl, rfl⟩
          · rw [hc8_st _ (by omega), hc8_st _ (by omega), hc8_st _ (by omega),
              h6so _ (by omega) (by omega) (by omega) (by omega),
              h6so _ (by omega) (by omega) (by omega) (by omega),
              h6so _ (by omega) (by omega) (by omega) (by omega),
              hc5_st _ (by omega), hc5_st _ (by omega), hc5_st _ (by omega)]
            exact hcp i (by omega))
        (fun b hb hbor => by
          rw [hidx'] at hbor
          rw [hc8_st b hb, h6so b hb (by omega) (by omega) (by omega), hc5_st b hb]
          exact hco b hb (by omega))
        (fun c hc10 hc1' hc2' => by
          dsimp only [c8, c7]; tape_peel
          rw [h6hi c hc10 hc2' (by omega) (by omega) (by omega)]
          dsimp only [c5, c4, c3, c2, c1]; tape_peel; exact hchi c hc10 hc1' hc2')
      rw [hpos'] at hbody
      exact ⟨t', _, by omega, CFrag.loopUntil_step htest hbody hlp, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi⟩
  obtain ⟨t', k2, hk2, hrun2, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi⟩ := hloop r s1 (le_refl _)
    (by dsimp only [s1]; tape_peel)
    (by dsimp only [s1]; tape_peel; exact hr2)
    (by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; dsimp only [s1]; tape_peel; exact hr3)
    (by simp only [Nat.sub_self]; dsimp only [s1]; tape_peel)
    (by dsimp only [s1]; tape_peel; exact hr8)
    (by dsimp only [s1]; tape_peel)
    (fun i hi => by omega)
    (fun b hb _ => hst_wr_lt8 _ 4 _ b (by omega) hb)
    (fun c hc10 _ hc2 => by dsimp only [s1]; tape_peel)
  rw [Nat.sub_self, Nat.add_zero] at hrun2
  exact ⟨t', _, by omega, (CFrag.runs_single hs1).thenDo hrun2, ht1, ht2, ht3, ht8, ht9, htp, hto, hthi⟩

/-- Copy `count` direct cells `T[srcBase .. srcBase + count - 1]` (`10 ≤ srcBase`) into
`staged[dstBase .. dstBase + count - 1]` (`dstBase + count ≤ srcBase`).
Expects `r0 = dstBase`, `r2 = srcBase`, `r3 = count`, `r8 = 2^w - 1`. -/
def copyDirectToStaged {w₀ : ℕ} : CFrag w₀ :=
  let init : CFrag w₀ := CFrag.single (ciConst 4 0)
  let body : CFrag w₀ :=
    (seqList [ciOp .add hAdd 5 2 4, ciLoad 5 5, ciOp .add hAdd 1 0 4]).thenDo
      ((writeOut 1 5).thenDo (seqList [ciConst 1 1, ciOp .add hAdd 4 4 1]))
  init.thenDo (CFrag.loopUntil (ciEq 4 3) body)

theorem copyDirectToStaged_runs {w₀ w srcBase dstBase count : ℕ}
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hsrc10 : 10 ≤ srcBase) (hdisj : dstBase + count ≤ srcBase) (hsrcW : srcBase + count < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr0 : t.read (BitVec.ofNat w 0) = BitVec.ofNat w dstBase)
    (hr2 : t.read (BitVec.ofNat w 2) = BitVec.ofNat w srcBase)
    (hr3 : t.read (BitVec.ofNat w 3) = BitVec.ofNat w count)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1)) :
    ∃ t' k, k ≤ 20 * count + 10 ∧
      (copyDirectToStaged (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 0) = BitVec.ofNat w dstBase ∧
      t'.read (BitVec.ofNat w 2) = BitVec.ofNat w srcBase ∧
      t'.read (BitVec.ofNat w 3) = BitVec.ofNat w count ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ i < count, staged w t' (dstBase + i) = t.read (BitVec.ofNat w (srcBase + i))) ∧
      (∀ b < 2 ^ w - 20, b < dstBase ∨ dstBase + count ≤ b → staged w t' b = staged w t b) ∧
      (∀ c, srcBase ≤ c → c < 2 ^ w - 20 → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  have hst_wr_lt6 : ∀ (s : Tape (BitVec w) (BitVec w)) (r : ℕ) (v : BitVec w) (b : ℕ),
      r < 6 → b < 2 ^ w - 20 → staged w (s.write (BitVec.ofNat w r) v) b = staged w s b := by
    intro s r v b hr hb
    by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
    · simp only [staged, hb10, ↓reduceIte]; tape_peel
  let s1 := t.write (BitVec.ofNat w 4) (BitVec.ofNat w 0)
  have hs1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 4 0)) ⟨t, pos⟩ = (some true, ⟨s1, pos⟩) :=
    exec_const h (hsm 4 (by omega)) (hsm 0 (by omega)) _ _ _
  let body : CFrag w₀ :=
    (seqList [ciOp .add hAdd 5 2 4, ciLoad 5 5, ciOp .add hAdd 1 0 4]).thenDo
      ((writeOut 1 5).thenDo (seqList [ciConst 1 1, ciOp .add hAdd 4 4 1]))
  have hloop : ∀ (rem : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem ≤ count →
      let idx := count - rem
      cur.read (BitVec.ofNat w 0) = BitVec.ofNat w dstBase →
      cur.read (BitVec.ofNat w 2) = BitVec.ofNat w srcBase →
      cur.read (BitVec.ofNat w 3) = BitVec.ofNat w count →
      cur.read (BitVec.ofNat w 4) = BitVec.ofNat w idx →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      cur.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) →
      (∀ i < idx, staged w cur (dstBase + i) = t.read (BitVec.ofNat w (srcBase + i))) →
      (∀ b < 2 ^ w - 20, b < dstBase ∨ dstBase + idx ≤ b → staged w cur b = staged w t b) →
      (∀ c, srcBase ≤ c → c < 2 ^ w - 20 → cur.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) →
      ∃ t' k, k ≤ 20 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 4 3) body).Runs h ω ⟨cur, pos⟩ ⟨t', pos⟩ k ∧
        t'.read (BitVec.ofNat w 0) = BitVec.ofNat w dstBase ∧
        t'.read (BitVec.ofNat w 2) = BitVec.ofNat w srcBase ∧
        t'.read (BitVec.ofNat w 3) = BitVec.ofNat w count ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
        (∀ i < count, staged w t' (dstBase + i) = t.read (BitVec.ofNat w (srcBase + i))) ∧
        (∀ b < 2 ^ w - 20, b < dstBase ∨ dstBase + count ≤ b → staged w t' b = staged w t b) ∧
        (∀ c, srcBase ≤ c → c < 2 ^ w - 20 → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ idx hc0 hc2 hc3 hc4 hc8 hc9 hcp hco hchi
      have hidx : idx = count := by dsimp only [idx]; omega
      rw [hidx] at hc4 hcp hco
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc0, hc2, hc3, hc8, hc9, hcp, hco, hchi⟩
      rw [exec_eq h (hsm 4 (by omega)) (hsm 3 (by omega)), hc4, hc3]; simp
    | succ rem' ih =>
      intro cur hrem idx hc0 hc2 hc3 hc4 hc8 hc9 hcp hco hchi
      have hidx_lt : idx < count := by dsimp only [idx]; omega
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 4 3)) ⟨cur, pos⟩ = (some false, ⟨cur, pos⟩) := by
        rw [exec_eq h (hsm 4 (by omega)) (hsm 3 (by omega)), hc4, hc3]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne (by omega : idx < 2 ^ w) (by omega : count < 2 ^ w) (by omega)
      let c1 := cur.write (BitVec.ofNat w 5) (BitVec.ofNat w (srcBase + idx))
      let c2 := c1.write (BitVec.ofNat w 5) (t.read (BitVec.ofNat w (srcBase + idx)))
      let c3 := c2.write (BitVec.ofNat w 1) (BitVec.ofNat w (dstBase + idx))
      have hb1 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 5 2 4)) ⟨cur, pos⟩ = (some true, ⟨c1, pos⟩) := by
        rw [exec_op hAdd h (hsm 5 (by omega)) (hsm 2 (by omega)) (hsm 4 (by omega))]
        dsimp only [c1]; rw [hc2, hc4, bv_add]
      have hb2 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 5 5)) ⟨c1, pos⟩ = (some true, ⟨c2, pos⟩) := by
        rw [exec_load h (hsm 5 (by omega)) (hsm 5 (by omega))]
        dsimp only [c2, c1]; tape_peel; rw [hchi _ (by omega) (by omega)]
      have hb3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 0 4)) ⟨c2, pos⟩ = (some true, ⟨c3, pos⟩) := by
        rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 0 (by omega)) (hsm 4 (by omega))]
        dsimp only [c3, c2, c1]; tape_peel; rw [hc0, hc4, bv_add]
      have hc3_st : ∀ b < 2 ^ w - 20, staged w c3 b = staged w cur b := fun b hb => by
        rw [hst_wr_lt6 _ 1 _ b (by omega) hb, hst_wr_lt6 _ 5 _ b (by omega) hb,
          hst_wr_lt6 _ 5 _ b (by omega) hb]
      obtain ⟨c4, k4, hk4, hb4, h4s, h4so, h4r, h48, h49, _, h4hi⟩ :=
        writeOut_runs (a := dstBase + idx) hw₀ h ω (by omega : 1 < 6) (by omega : 5 < 6) (by omega) c3 pos
          (by dsimp only [c3]; tape_peel)
          (by dsimp only [c3, c2, c1]; tape_peel; exact hc8)
      let c5 := c4.write (BitVec.ofNat w 1) (BitVec.ofNat w 1)
      let c6 := c5.write (BitVec.ofNat w 4) (BitVec.ofNat w (idx + 1))
      have hb5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 1)) ⟨c4, pos⟩ = (some true, ⟨c5, pos⟩) :=
        exec_const h (hsm 1 (by omega)) (hsm 1 (by omega)) _ _ _
      have hb6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 4 4 1)) ⟨c5, pos⟩ = (some true, ⟨c6, pos⟩) := by
        rw [exec_op hAdd h (hsm 4 (by omega)) (hsm 4 (by omega)) (hsm 1 (by omega))]
        dsimp only [c6, c5]; tape_peel; rw [h4r 4 (by omega)]; dsimp only [c3, c2, c1]; tape_peel; rw [hc4, bv_add]
      have hbody : body.Runs h ω ⟨cur, pos⟩ ⟨c6, pos⟩ (3 + (k4 + 2)) :=
        (runs_seqCons hb1 <| runs_seqCons hb2 <| runs_seqCons hb3 (runs_seqNil _)).thenDo
          (hb4.thenDo (runs_seqCons hb5 (runs_seqCons hb6 (runs_seqNil _))))
      have hidx' : count - rem' = idx + 1 := by dsimp only [idx]; omega
      have hc6_st : ∀ b < 2 ^ w - 20, staged w c6 b = staged w c4 b := fun b hb => by
        rw [hst_wr_lt6 _ 4 _ b (by omega) hb, hst_wr_lt6 _ 1 _ b (by omega) hb]
      obtain ⟨t', k', hk', hlp, ht0, ht2, ht3, ht8, ht9, htp, hto, hthi⟩ := ih c6 (by omega)
        (by dsimp only [c6, c5]; tape_peel; rw [h4r 0 (by omega)]; dsimp only [c3, c2, c1]; tape_peel; exact hc0)
        (by dsimp only [c6, c5]; tape_peel; rw [h4r 2 (by omega)]; dsimp only [c3, c2, c1]; tape_peel; exact hc2)
        (by dsimp only [c6, c5]; tape_peel; rw [h4r 3 (by omega)]; dsimp only [c3, c2, c1]; tape_peel; exact hc3)
        (by rw [hidx']; dsimp only [c6]; tape_peel)
        (by dsimp only [c6, c5]; tape_peel; rw [h48]; dsimp only [c3, c2, c1]; tape_peel; exact hc8)
        (by dsimp only [c6, c5]; tape_peel; rw [h49]; dsimp only [c3, c2, c1]; tape_peel; exact hc9)
        (fun i hi => by
          rw [hidx'] at hi
          by_cases hieq : i = idx
          · subst hieq; rw [hc6_st _ (by omega), h4s]; dsimp only [c3, c2]; tape_peel
          · rw [hc6_st _ (by omega), h4so _ (by omega) (by omega), hc3_st _ (by omega)]
            exact hcp i (by omega))
        (fun b hb hbor => by
          rw [hidx'] at hbor
          rw [hc6_st b hb, h4so b hb (by omega), hc3_st b hb]
          exact hco b hb (by omega))
        (fun c hc1' hc2' => by
          dsimp only [c6, c5]; tape_peel; rw [h4hi c (by omega) hc2' (by omega)]
          dsimp only [c3, c2, c1]; tape_peel; exact hchi c hc1' hc2')
      exact ⟨t', _, by omega, CFrag.loopUntil_step htest hbody hlp, ht0, ht2, ht3, ht8, ht9, htp, hto, hthi⟩
  obtain ⟨t', k2, hk2, hrun2, ht0, ht2, ht3, ht8, ht9, htp, hto, hthi⟩ := hloop count s1 (le_refl _)
    (by dsimp only [s1]; tape_peel; exact hr0)
    (by dsimp only [s1]; tape_peel; exact hr2)
    (by dsimp only [s1]; tape_peel; exact hr3)
    (by simp only [Nat.sub_self]; dsimp only [s1]; tape_peel)
    (by dsimp only [s1]; tape_peel; exact hr8)
    (by dsimp only [s1]; tape_peel)
    (fun i hi => by omega)
    (fun b hb _ => hst_wr_lt6 _ 4 _ b (by omega) hb)
    (fun c hc1' hc2' => by dsimp only [s1]; tape_peel)
  exact ⟨t', _, by omega, (CFrag.runs_single hs1).thenDo hrun2, ht0, ht2, ht3, ht8, ht9, htp, hto, hthi⟩

/-- Copy `L` packets `(1, vs[j], 0)` from `saved(r1)` (`r1 = src`) directly into
`T[r2 .. r2 + 3 * L - 1]` (`r2 = dstDirect ≥ max 10 (src + 3 * L + 1)`), recording `3 * L` in `r3`.
Preserves `r0, r8, r9`, `saved[< dstDirect]`, `staged[< dstDirect]`, and `[dstDirect + 3*L, 2^w - 20)`. -/
def copyPacketsToDirect {w₀ : ℕ} : CFrag w₀ :=
  let init : CFrag w₀ := (readSaved 4 1).thenDo (seqList [ciConst 3 0, ciConst 5 0])
  let body : CFrag w₀ :=
    (((seqList [ciConst 5 1, ciOp .add hAdd 1 1 5]).thenDo (readSaved 4 1))
      |>.thenDo (writeDirectPacket 2 4 5)).thenDo
        ((seqList [ciConst 5 2, ciOp .add hAdd 1 1 5, ciConst 5 3, ciOp .add hAdd 3 3 5]).thenDo
          ((readSaved 4 1).thenDo (CFrag.single (ciConst 5 0))))
  init.thenDo (CFrag.loopUntil (ciEq 4 5) body)

theorem copyPacketsToDirect_runs {w₀ w src dstD : ℕ} (vs : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (h10 : 10 ≤ dstD) (hdisj : src + 3 * vs.length < dstD) (hdstW : dstD + 3 * vs.length + 3 < 2 ^ w - 20)
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hr1 : t.read (BitVec.ofNat w 1) = BitVec.ofNat w src)
    (hr2 : t.read (BitVec.ofNat w 2) = BitVec.ofNat w dstD)
    (hr8 : t.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1))
    (hpk : ∀ j (hj : j < vs.length),
      saved w t (src + 3 * j) = BitVec.ofNat w 1 ∧
      saved w t (src + 3 * j + 1) = BitVec.ofNat w vs[j])
    (hend : saved w t (src + 3 * vs.length) = BitVec.ofNat w 0) :
    ∃ t' k, k ≤ 40 * vs.length + 20 ∧
      (copyPacketsToDirect (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) ∧
      t'.read (BitVec.ofNat w 1) = BitVec.ofNat w (src + 3 * vs.length) ∧
      t'.read (BitVec.ofNat w 2) = BitVec.ofNat w (dstD + 3 * vs.length) ∧
      t'.read (BitVec.ofNat w 3) = BitVec.ofNat w (3 * vs.length) ∧
      t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
      (∀ j (hj : j < vs.length),
        t'.read (BitVec.ofNat w (dstD + 3 * j)) = BitVec.ofNat w 1 ∧
        t'.read (BitVec.ofNat w (dstD + 3 * j + 1)) = BitVec.ofNat w vs[j] ∧
        t'.read (BitVec.ofNat w (dstD + 3 * j + 2)) = BitVec.ofNat w 0) ∧
      (∀ b < dstD, staged w t' b = staged w t b) ∧
      (∀ c, 10 ≤ c → c < 2 ^ w → (c < dstD ∨ dstD + 3 * vs.length ≤ c) →
        t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow : 1000 ≤ 2 ^ w := le_trans (by decide : 1000 ≤ 2 ^ 20)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw20)
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  obtain ⟨t1, k1, hk1, h1, h1r4, h1r, h1hi⟩ :=
    readSaved_runs (a := src) hw₀ h ω (by omega : 4 < 6) (by omega : 1 < 6) (by omega) t pos hr1 hr8
  let t2 := t1.write (BitVec.ofNat w 3) (BitVec.ofNat w 0)
  let t3 := t2.write (BitVec.ofNat w 5) (BitVec.ofNat w 0)
  have h2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 3 0)) ⟨t1, pos⟩ = (some true, ⟨t2, pos⟩) :=
    exec_const h (hsm 3 (by omega)) (hsm 0 (by omega)) _ _ _
  have h3 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 0)) ⟨t2, pos⟩ = (some true, ⟨t3, pos⟩) :=
    exec_const h (hsm 5 (by omega)) (hsm 0 (by omega)) _ _ _
  have hinit : ((readSaved (w₀ := w₀) 4 1).thenDo (seqList [ciConst 3 0, ciConst 5 0])).Runs
      h ω ⟨t, pos⟩ ⟨t3, pos⟩ (k1 + 2) := h1.thenDo (runs_seqCons h2 (runs_seqCons h3 (runs_seqNil _)))
  let body : CFrag w₀ :=
    (((seqList [ciConst 5 1, ciOp .add hAdd 1 1 5]).thenDo (readSaved 4 1))
      |>.thenDo (writeDirectPacket 2 4 5)).thenDo
        ((seqList [ciConst 5 2, ciOp .add hAdd 1 1 5, ciConst 5 3, ciOp .add hAdd 3 3 5]).thenDo
          ((readSaved 4 1).thenDo (CFrag.single (ciConst 5 0))))
  have hloop : ∀ (rem : ℕ) (cur : Tape (BitVec w) (BitVec w)),
      rem ≤ vs.length →
      let idx := vs.length - rem
      cur.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) →
      cur.read (BitVec.ofNat w 1) = BitVec.ofNat w (src + 3 * idx) →
      cur.read (BitVec.ofNat w 2) = BitVec.ofNat w (dstD + 3 * idx) →
      cur.read (BitVec.ofNat w 3) = BitVec.ofNat w (3 * idx) →
      cur.read (BitVec.ofNat w 4) = saved w cur (src + 3 * idx) →
      cur.read (BitVec.ofNat w 5) = BitVec.ofNat w 0 →
      cur.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) →
      cur.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) →
      (∀ c < dstD, saved w cur c = saved w t c) →
      (∀ j, j < idx → ∀ hj : j < vs.length,
        cur.read (BitVec.ofNat w (dstD + 3 * j)) = BitVec.ofNat w 1 ∧
        cur.read (BitVec.ofNat w (dstD + 3 * j + 1)) = BitVec.ofNat w vs[j] ∧
        cur.read (BitVec.ofNat w (dstD + 3 * j + 2)) = BitVec.ofNat w 0) →
      (∀ b < dstD, staged w cur b = staged w t b) →
      (∀ c, 10 ≤ c → c < 2 ^ w → (c < dstD ∨ dstD + 3 * idx ≤ c) →
        cur.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) →
      ∃ t' k, k ≤ 40 * rem + 1 ∧
        (CFrag.loopUntil (ciEq 4 5) body).Runs h ω ⟨cur, pos⟩ ⟨t', pos⟩ k ∧
        t'.read (BitVec.ofNat w 0) = t.read (BitVec.ofNat w 0) ∧
        t'.read (BitVec.ofNat w 1) = BitVec.ofNat w (src + 3 * vs.length) ∧
        t'.read (BitVec.ofNat w 2) = BitVec.ofNat w (dstD + 3 * vs.length) ∧
        t'.read (BitVec.ofNat w 3) = BitVec.ofNat w (3 * vs.length) ∧
        t'.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
        t'.read (BitVec.ofNat w 9) = t.read (BitVec.ofNat w 9) ∧
        (∀ j (hj : j < vs.length),
          t'.read (BitVec.ofNat w (dstD + 3 * j)) = BitVec.ofNat w 1 ∧
          t'.read (BitVec.ofNat w (dstD + 3 * j + 1)) = BitVec.ofNat w vs[j] ∧
          t'.read (BitVec.ofNat w (dstD + 3 * j + 2)) = BitVec.ofNat w 0) ∧
        (∀ b < dstD, staged w t' b = staged w t b) ∧
        (∀ c, 10 ≤ c → c < 2 ^ w → (c < dstD ∨ dstD + 3 * vs.length ≤ c) →
          t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ idx hc0 hc1 hc2 hc3 hc4 hc5 hc8 hc9 hcsv hcp hst hchi
      have hidx : idx = vs.length := by dsimp only [idx]; omega
      rw [hidx] at hc1 hc2 hc3 hc4 hcp hchi
      refine ⟨cur, 1, by omega, CFrag.loopUntil_stop ?_, hc0, hc1, hc2, hc3, hc8, hc9,
        fun j hj => hcp j hj hj, hst, hchi⟩
      rw [exec_eq h (hsm 4 (by omega)) (hsm 5 (by omega)), hc4, hc5, hcsv _ (by omega), hend]; simp
    | succ rem' ih =>
      intro cur hrem idx hc0 hc1 hc2 hc3 hc4 hc5 hc8 hc9 hcsv hcp hst hchi
      have hidx_lt : idx < vs.length := by dsimp only [idx]; omega
      have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 4 5)) ⟨cur, pos⟩ = (some false, ⟨cur, pos⟩) := by
        rw [exec_eq h (hsm 4 (by omega)) (hsm 5 (by omega)), hc4, hc5,
          hcsv _ (by omega), (hpk idx hidx_lt).1]
        simp only [Prod.mk.injEq, Option.some.injEq, decide_eq_false_iff_not, and_true]
        exact bv_ne (by omega : 1 < 2 ^ w) (by omega : 0 < 2 ^ w) (by omega)
      let c1 := cur.write (BitVec.ofNat w 5) (BitVec.ofNat w 1)
      let c2 := c1.write (BitVec.ofNat w 1) (BitVec.ofNat w (src + 3 * idx + 1))
      have hb1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 1)) ⟨cur, pos⟩ = (some true, ⟨c1, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 1 (by omega)) _ _ _
      have hb2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 5)) ⟨c1, pos⟩ = (some true, ⟨c2, pos⟩) := by
        rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 5 (by omega))]
        dsimp only [c2, c1]; tape_peel; rw [hc1, bv_add]
      obtain ⟨c3, k3, hk3, hb3, h3r4, h3r, h3hi⟩ :=
        readSaved_runs (a := src + 3 * idx + 1) hw₀ h ω (by omega : 4 < 6) (by omega : 1 < 6) (by omega) c2 pos
          (by dsimp only [c2]; tape_peel)
          (by dsimp only [c2, c1]; tape_peel; exact hc8)
      have h3_v : c3.read (BitVec.ofNat w 4) = BitVec.ofNat w vs[idx] := by
        rw [h3r4]
        have hsv : saved w c2 (src + 3 * idx + 1) = saved w cur (src + 3 * idx + 1) := by
          by_cases ha10 : src + 3 * idx + 1 < 10
          · simp only [saved, ha10, ↓reduceIte]; dsimp only [c2, c1]; tape_peel
          · simp only [saved, ha10, ↓reduceIte]; dsimp only [c2, c1]; tape_peel
        rw [hsv, hcsv _ (by omega), (hpk idx hidx_lt).2]
      obtain ⟨c4, hb4, h4r2, h4d0, h4d1, h4d2, h4r, h4hi⟩ :=
        writeDirectPacket_runs (dst := dstD + 3 * idx) hw₀ h ω (by omega : 2 < 6) (by omega : 4 < 6)
          (by omega : 5 < 6) (by omega) (by omega) (by omega) (by omega) (by omega) c3 pos
          (by rw [h3r 2 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc2)
      let c5 := c4.write (BitVec.ofNat w 5) (BitVec.ofNat w 2)
      let c6 := c5.write (BitVec.ofNat w 1) (BitVec.ofNat w (src + 3 * (idx + 1)))
      let c7 := c6.write (BitVec.ofNat w 5) (BitVec.ofNat w 3)
      let c8 := c7.write (BitVec.ofNat w 3) (BitVec.ofNat w (3 * (idx + 1)))
      have hb5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 2)) ⟨c4, pos⟩ = (some true, ⟨c5, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 2 (by omega)) _ _ _
      have hb6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 1 5)) ⟨c5, pos⟩ = (some true, ⟨c6, pos⟩) := by
        rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 1 (by omega)) (hsm 5 (by omega))]
        dsimp only [c6, c5]; tape_peel; rw [h4r 1 (by omega) (by omega) (by omega), h3r 1 (by omega) (by omega)]
        dsimp only [c2]; tape_peel; rw [bv_add, show src + 3 * idx + 1 + 2 = src + 3 * (idx + 1) by omega]
      have hb7 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 3)) ⟨c6, pos⟩ = (some true, ⟨c7, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 3 (by omega)) _ _ _
      have hb8 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 3 3 5)) ⟨c7, pos⟩ = (some true, ⟨c8, pos⟩) := by
        rw [exec_op hAdd h (hsm 3 (by omega)) (hsm 3 (by omega)) (hsm 5 (by omega))]
        dsimp only [c8, c7, c6, c5]; tape_peel; rw [h4r 3 (by omega) (by omega) (by omega), h3r 3 (by omega) (by omega)]
        dsimp only [c2, c1]; tape_peel; rw [hc3, bv_add, show 3 * idx + 3 = 3 * (idx + 1) by omega]
      obtain ⟨c9, k9, hk9, hb9, h9r4, h9r, h9hi⟩ :=
        readSaved_runs (a := src + 3 * (idx + 1)) hw₀ h ω (by omega : 4 < 6) (by omega : 1 < 6) (by omega) c8 pos
          (by dsimp only [c8, c7, c6]; tape_peel)
          (by dsimp only [c8, c7, c6, c5]; tape_peel
              rw [h4hi 8 (by omega) (by omega) (by omega) (by omega) (by omega), h3hi 8 (by omega) (by omega)]
              dsimp only [c2, c1]; tape_peel; exact hc8)
      let c10 := c9.write (BitVec.ofNat w 5) (BitVec.ofNat w 0)
      have hb10 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 5 0)) ⟨c9, pos⟩ = (some true, ⟨c10, pos⟩) :=
        exec_const h (hsm 5 (by omega)) (hsm 0 (by omega)) _ _ _
      have hbody : body.Runs h ω ⟨cur, pos⟩ ⟨c10, pos⟩ (((2 + k3) + 9) + (4 + (k9 + 1))) :=
        (((runs_seqCons hb1 (runs_seqCons hb2 (runs_seqNil _))).thenDo hb3).thenDo hb4).thenDo
          ((runs_seqCons hb5 <| runs_seqCons hb6 <| runs_seqCons hb7 <| runs_seqCons hb8 (runs_seqNil _)).thenDo
            (hb9.thenDo (CFrag.runs_single hb10)))
      have hidx' : vs.length - rem' = idx + 1 := by dsimp only [idx]; omega
      have hc10_hi : ∀ c, 8 ≤ c → c < 2 ^ w → c ≠ dstD + 3 * idx → c ≠ dstD + 3 * idx + 1 →
          c ≠ dstD + 3 * idx + 2 → c10.read (BitVec.ofNat w c) = cur.read (BitVec.ofNat w c) := by
        intro c hc1' hc2' hne0 hne1 hne2
        dsimp only [c10]; tape_peel; rw [h9hi c hc1' hc2']; dsimp only [c8, c7, c6, c5]; tape_peel
        rw [h4hi c hc1' hc2' hne0 hne1 hne2, h3hi c hc1' hc2']; dsimp only [c2, c1]; tape_peel
      obtain ⟨t', k', hk', hlp, ht0, ht1, ht2, ht3, ht8, ht9, htp, htst, hthi⟩ := ih c10 (by omega)
        (by dsimp only [c10]; tape_peel; rw [h9r 0 (by omega) (by omega)]; dsimp only [c8, c7, c6, c5]; tape_peel
            rw [h4r 0 (by omega) (by omega) (by omega), h3r 0 (by omega) (by omega)]; dsimp only [c2, c1]; tape_peel; exact hc0)
        (by rw [hidx']; dsimp only [c10]; tape_peel; rw [h9r 1 (by omega) (by omega)]; dsimp only [c8, c7, c6]; tape_peel)
        (by rw [hidx']; dsimp only [c10]; tape_peel; rw [h9r 2 (by omega) (by omega)]; dsimp only [c8, c7, c6, c5]; tape_peel
            rw [h4r2, show dstD + 3 * idx + 3 = dstD + 3 * (idx + 1) by omega])
        (by rw [hidx']; dsimp only [c10]; tape_peel; rw [h9r 3 (by omega) (by omega)]; dsimp only [c8]; tape_peel)
        (by rw [hidx']; dsimp only [c10]; tape_peel; rw [h9r4]
            by_cases ha10 : src + 3 * (idx + 1) < 10
            · simp only [saved, ha10, ↓reduceIte]; symm
              rw [read_wr_nat_ne _ (by omega) (by omega) (by omega)]
              exact h9hi (2 ^ w - 1 - (src + 3 * (idx + 1))) (by omega) (by omega)
            · simp only [saved, ha10, ↓reduceIte]; symm
              rw [read_wr_nat_ne _ (by omega) (by omega) (by omega)]
              exact h9hi (src + 3 * (idx + 1)) (by omega) (by omega))
        (by dsimp only [c10]; tape_peel)
        (by rw [hc10_hi 8 (by omega) (by omega) (by omega) (by omega) (by omega), hc8])
        (by rw [hc10_hi 9 (by omega) (by omega) (by omega) (by omega) (by omega), hc9])
        (fun c hc => by
          by_cases hc10' : c < 10
          · simp only [saved, hc10', ↓reduceIte]
            rw [hc10_hi _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            have := hcsv c hc; simpa [saved, hc10'] using this
          · simp only [saved, hc10', ↓reduceIte]
            rw [hc10_hi c (by omega) (by omega) (by omega) (by omega) (by omega)]
            have := hcsv c hc; simpa [saved, hc10'] using this)
        (fun j hj hj' => by
          rw [hidx'] at hj
          by_cases hjeq : j = idx
          · subst hjeq
            have hr0 : c10.read (BitVec.ofNat w (dstD + 3 * idx)) = c4.read (BitVec.ofNat w (dstD + 3 * idx)) := by
              dsimp only [c10]; tape_peel; rw [h9hi _ (by omega) (by omega)]; dsimp only [c8, c7, c6, c5]; tape_peel
            have hr1' : c10.read (BitVec.ofNat w (dstD + 3 * idx + 1)) = c4.read (BitVec.ofNat w (dstD + 3 * idx + 1)) := by
              dsimp only [c10]; tape_peel; rw [h9hi _ (by omega) (by omega)]; dsimp only [c8, c7, c6, c5]; tape_peel
            have hr2' : c10.read (BitVec.ofNat w (dstD + 3 * idx + 2)) = c4.read (BitVec.ofNat w (dstD + 3 * idx + 2)) := by
              dsimp only [c10]; tape_peel; rw [h9hi _ (by omega) (by omega)]; dsimp only [c8, c7, c6, c5]; tape_peel
            rw [hr0, hr1', hr2', h4d0, h4d1, h4d2, h3_v]; exact ⟨rfl, rfl, rfl⟩
          · rw [hc10_hi _ (by omega) (by omega) (by omega) (by omega) (by omega),
              hc10_hi _ (by omega) (by omega) (by omega) (by omega) (by omega),
              hc10_hi _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hcp j (by omega) hj')
        (fun b hb => by
          by_cases hb10 : b < 10
          · simp only [staged, hb10, ↓reduceIte]
            rw [hc10_hi _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            have := hst b hb; simpa [staged, hb10] using this
          · simp only [staged, hb10, ↓reduceIte]
            rw [hc10_hi b (by omega) (by omega) (by omega) (by omega) (by omega)]
            have := hst b hb; simpa [staged, hb10] using this)
        (fun c hc10' hcW hcor => by
          rw [hidx'] at hcor
          rw [hc10_hi c (by omega) hcW (by omega) (by omega) (by omega)]
          exact hchi c hc10' hcW (by omega))
      exact ⟨t', _, by omega, CFrag.loopUntil_step htest hbody hlp, ht0, ht1, ht2, ht3, ht8, ht9, htp, htst, hthi⟩
  obtain ⟨t', k2, hk2, hrun2, ht0, ht1, ht2, ht3, ht8, ht9, htp, htst, hthi⟩ := hloop vs.length t3 (le_refl _)
    (by dsimp only [t3, t2]; tape_peel; exact h1r 0 (by omega) (by omega))
    (by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; dsimp only [t3, t2]; tape_peel
        rw [h1r 1 (by omega) (by omega), hr1])
    (by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; dsimp only [t3, t2]; tape_peel
        rw [h1r 2 (by omega) (by omega), hr2])
    (by simp only [Nat.sub_self, Nat.mul_zero]; dsimp only [t3, t2]; tape_peel)
    (by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; dsimp only [t3, t2]; tape_peel; rw [h1r4]
        by_cases ha10 : src < 10
        · simp only [saved, ha10, ↓reduceIte]; symm; tape_peel
          exact h1hi (2 ^ w - 1 - src) (by omega) (by omega)
        · simp only [saved, ha10, ↓reduceIte]; symm; tape_peel
          exact h1hi src (by omega) (by omega))
    (by dsimp only [t3]; tape_peel)
    (by dsimp only [t3, t2]; tape_peel; rw [h1hi 8 (by omega) (by omega), hr8])
    (by dsimp only [t3, t2]; tape_peel; exact h1hi 9 (by omega) (by omega))
    (fun c hc => by
      by_cases hc10 : c < 10
      · simp only [saved, hc10, ↓reduceIte]; dsimp only [t3, t2]; tape_peel; exact h1hi _ (by omega) (by omega)
      · simp only [saved, hc10, ↓reduceIte]; dsimp only [t3, t2]; tape_peel; exact h1hi c (by omega) (by omega))
    (fun j hj => by omega)
    (fun b hb => by
      by_cases hb10 : b < 10
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [t3, t2]; tape_peel; exact h1hi _ (by omega) (by omega)
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [t3, t2]; tape_peel; exact h1hi b (by omega) (by omega))
    (fun c hc10 hcW _ => by dsimp only [t3, t2]; tape_peel; exact h1hi c (by omega) hcW)
  exact ⟨t', _, by omega, hinit.thenDo hrun2, ht0, ht1, ht2, ht3, ht8, ht9, htp, htst, hthi⟩

/-! ### The Four Glue Stages -/

/-- Stage 1: Back up `[1, w, 0] ++ enc3(x)` (length `E₀ = 3 * xs.length`) to `T[mid + 3 ..]`
and record `T[mid] = E₀`, `T[mid + 1] = w`, preserving `[0, mid)` and `[mid + 3 + E₀, 2^w - 20)`. -/
def glueBackup {w₀ : ℕ} : CFrag w₀ :=
  let prep : CFrag w₀ := seqList [ciConst 1 0, ciConst 2 3, ciOp .add hAdd 2 9 2]
  let saveMeta : CFrag w₀ := seqList
    [ ciStore 9 3, ciConst 1 1, ciOp .sub hSub 2 8 1, ciLoad 2 2,
      ciOp .add hAdd 1 9 1, ciStore 1 2, ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2 ]
  (((((saveLow10.thenDo computeMid).thenDo prep).thenDo copyPacketsToDirect).thenDo
    saveMeta).thenDo copyDirectToStaged).thenDo restoreLow10

theorem glueBackup_runs {w₀ w : ℕ} (xs : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hxs_ne : 1 ≤ xs.length) (hxs0 : xs[0]'(by omega) = w)
    (hlen : 3 * xs.length + 20 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w)) (pos : ℕ)
    (hpk : ∀ j (hj : j < xs.length),
      t.read (BitVec.ofNat w (3 * j)) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w (3 * j + 1)) = BitVec.ofNat w xs[j] ∧
      t.read (BitVec.ofNat w (3 * j + 2)) = BitVec.ofNat w 0)
    (hzero : ∀ i, 3 * xs.length ≤ i → i < 2 ^ w → t.read (BitVec.ofNat w i) = 0) :
    ∃ t' k, k ≤ 110 * xs.length + 200 ∧
      (glueBackup (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      (∀ i < 3 * xs.length, t'.read (BitVec.ofNat w i) = t.read (BitVec.ofNat w i)) ∧
      (∀ i, 3 * xs.length ≤ i → i < 2 ^ (w - 1) → t'.read (BitVec.ofNat w i) = 0) ∧
      t'.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w (3 * xs.length) ∧
      t'.read (BitVec.ofNat w (2 ^ (w - 1) + 1)) = BitVec.ofNat w w ∧
      (∀ i < 3 * xs.length,
        t'.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = t.read (BitVec.ofNat w i)) ∧
      (∀ i, 2 ^ (w - 1) + 3 + 3 * xs.length ≤ i → i < 2 ^ w - 20 →
        t'.read (BitVec.ofNat w i) = 0) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := by rw [← Nat.pow_succ]; congr 1; omega
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hq : 250 ≤ 2 ^ (w - 2) := le_trans (by decide : 250 ≤ 2 ^ 18)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  let E0 := 3 * xs.length
  have h012 := hpk 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, hxs0] at h012
  obtain ⟨t1, k1, hk1, h1, h1r8, h1sv, h1st0, h1st1, h1stz, h1mid⟩ :=
    saveLow10_runs hw₀ h ω t pos h012.1 h012.2.1 h012.2.2
  have h1w : t1.read (BitVec.ofNat w (2 ^ w - 2)) = BitVec.ofNat w w := by
    have := h1sv 1 (by omega); rw [show 2 ^ w - 1 - 1 = 2 ^ w - 2 by omega, h012.2.1] at this; exact this
  obtain ⟨t2, k2, hk2, h2, h2r8, h2r9, h2hi⟩ := computeMid_runs hw₀ h ω t1 pos h1r8
  let p1 := t2.write (BitVec.ofNat w 1) (BitVec.ofNat w 0)
  let p2 := p1.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let p3 := p2.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  have hp1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 0)) ⟨t2, pos⟩ = (some true, ⟨p1, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 0 (by omega)) _ _ _
  have hp2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨p1, pos⟩ = (some true, ⟨p2, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hp3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨p2, pos⟩ = (some true, ⟨p3, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [h2r9, bv_add]
  have hprep : (seqList (w₀ := w₀) [ciConst 1 0, ciConst 2 3, ciOp .add hAdd 2 9 2]).Runs
      h ω ⟨t2, pos⟩ ⟨p3, pos⟩ 3 := runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 (runs_seqNil _)
  have hp3_sv : ∀ a < 2 ^ w - 20, saved w p3 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p3, p2, p1]; tape_peel
      rw [h2hi _ (by omega) (by omega), h1sv a ha10]
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p3, p2, p1]; tape_peel
      rw [h2hi a (by omega) (by omega), h1mid a (by omega) ha]
  obtain ⟨t3, k3, hk3, h3, _, _, _, h3r3, h3r8, h3r9, h3pk, _, h3hi⟩ :=
    copyPacketsToDirect_runs (src := 0) (dstD := mid + 3) xs hw₀ h ω (by omega) (by omega) (by omega) p3 pos
      (by dsimp only [p3, p2, p1]; tape_peel)
      (by dsimp only [p3]; tape_peel)
      (by dsimp only [p3, p2, p1]; tape_peel; exact h2r8)
      (fun j hj => by
        rw [Nat.zero_add, hp3_sv _ (by omega), hp3_sv _ (by omega)]
        exact ⟨(hpk j hj).1, (hpk j hj).2.1⟩)
      (by rw [Nat.zero_add, hp3_sv _ (by omega), hzero _ (le_refl _) (by omega)]; rfl)
  have ht3_w : t3.read (BitVec.ofNat w (2 ^ w - 2)) = BitVec.ofNat w w := by
    rw [h3hi _ (by omega) (by omega) (Or.inr (by omega))]; dsimp only [p3, p2, p1]; tape_peel
    rw [h2hi _ (by omega) (by omega), h1w]
  have ht3_r9 : t3.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h3r9]; dsimp only [p3, p2, p1]; tape_peel; exact h2r9
  let m1 := t3.write (BitVec.ofNat w mid) (BitVec.ofNat w E0)
  let m2 := m1.write (BitVec.ofNat w 1) (BitVec.ofNat w 1)
  let m3 := m2.write (BitVec.ofNat w 2) (BitVec.ofNat w (2 ^ w - 2))
  let m4 := m3.write (BitVec.ofNat w 2) (BitVec.ofNat w w)
  let m5 := m4.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 1))
  let m6 := m5.write (BitVec.ofNat w (mid + 1)) (BitVec.ofNat w w)
  let m7 := m6.write (BitVec.ofNat w 0) (BitVec.ofNat w 0)
  let m8 := m7.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let m9 := m8.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  have hm1 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 9 3)) ⟨t3, pos⟩ = (some true, ⟨m1, pos⟩) := by
    rw [exec_store h (hsm 9 (by omega)) (hsm 3 (by omega)), ht3_r9, h3r3]
  have hm2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 1)) ⟨m1, pos⟩ = (some true, ⟨m2, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 1 (by omega)) _ _ _
  have hm3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 2 8 1)) ⟨m2, pos⟩ = (some true, ⟨m3, pos⟩) := by
    rw [exec_op hSub h (hsm 2 (by omega)) (hsm 8 (by omega)) (hsm 1 (by omega))]
    dsimp only [m3, m2, m1]; tape_peel; rw [h3r8, bv_sub (by omega : 1 ≤ 2 ^ w - 1) (by omega)]; rfl
  have hm4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 2 2)) ⟨m3, pos⟩ = (some true, ⟨m4, pos⟩) := by
    rw [exec_load h (hsm 2 (by omega)) (hsm 2 (by omega))]
    dsimp only [m4, m3, m2, m1]; tape_peel; rw [ht3_w]
  have hm5 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨m4, pos⟩ = (some true, ⟨m5, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [m5, m4, m3, m2, m1]; tape_peel; rw [ht3_r9, bv_add]
  have hm6 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 1 2)) ⟨m5, pos⟩ = (some true, ⟨m6, pos⟩) := by
    rw [exec_store h (hsm 1 (by omega)) (hsm 2 (by omega))]; dsimp only [m6, m5, m4]; tape_peel
  have hm7 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 0)) ⟨m6, pos⟩ = (some true, ⟨m7, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 0 (by omega)) _ _ _
  have hm8 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨m7, pos⟩ = (some true, ⟨m8, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hm9 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨m8, pos⟩ = (some true, ⟨m9, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel; rw [ht3_r9, bv_add]
  have hmeta : (seqList (w₀ := w₀) [ciStore 9 3, ciConst 1 1, ciOp .sub hSub 2 8 1, ciLoad 2 2,
      ciOp .add hAdd 1 9 1, ciStore 1 2, ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2]).Runs
      h ω ⟨t3, pos⟩ ⟨m9, pos⟩ 9 :=
    runs_seqCons hm1 <| runs_seqCons hm2 <| runs_seqCons hm3 <| runs_seqCons hm4 <|
      runs_seqCons hm5 <| runs_seqCons hm6 <| runs_seqCons hm7 <| runs_seqCons hm8 <|
      runs_seqCons hm9 (runs_seqNil _)
  obtain ⟨t4, k4, hk4, h4, _, _, _, h4r8, _, h4cp, h4co, h4hi⟩ :=
    copyDirectToStaged_runs (srcBase := mid + 3) (dstBase := 0) (count := E0) hw₀ h ω
      (by omega) (by omega) (by omega) m9 pos
      (by dsimp only [m9, m8, m7]; tape_peel)
      (by dsimp only [m9]; tape_peel)
      (by dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel; exact h3r3)
      (by dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel; exact h3r8)
  have hm9_bk : ∀ i < E0, m9.read (BitVec.ofNat w (mid + 3 + i)) = t.read (BitVec.ofNat w i) := by
    intro i hi
    dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel
    have hq' : i / 3 < xs.length := by omega
    have hmod : i % 3 < 3 := Nat.mod_lt i (by decide)
    obtain ⟨a0, a1, a2⟩ := h3pk (i / 3) hq'
    obtain ⟨b0, b1, b2⟩ := hpk (i / 3) hq'
    interval_cases hrm : i % 3
    · have hi' : i = 3 * (i / 3) := by omega
      rw [hi']; exact a0.trans b0.symm
    · have hi' : i = 3 * (i / 3) + 1 := by omega
      rw [hi', show mid + 3 + (3 * (i / 3) + 1) = mid + 3 + 3 * (i / 3) + 1 by omega]
      exact a1.trans b1.symm
    · have hi' : i = 3 * (i / 3) + 2 := by omega
      rw [hi', show mid + 3 + (3 * (i / 3) + 2) = mid + 3 + 3 * (i / 3) + 2 by omega]
      exact a2.trans b2.symm
  have ht4_s0 : t4.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 := by
    have := h4cp 0 (by omega)
    simp only [Nat.add_zero, staged, show (0 : ℕ) < 10 by omega, ↓reduceIte, Nat.sub_zero] at this
    rw [this, hm9_bk 0 (by omega), h012.1]
  have ht4_s2 : t4.read (BitVec.ofNat w (2 ^ w - 13)) = BitVec.ofNat w 0 := by
    have := h4cp 2 (by omega)
    simp only [Nat.zero_add, staged, show (2 : ℕ) < 10 by omega, ↓reduceIte] at this
    rw [show 2 ^ w - 13 = 2 ^ w - 11 - 2 by omega, this, hm9_bk 2 (by omega), h012.2.2]
  obtain ⟨t5, k5, hk5, h5, h5lo, _⟩ := restoreLow10_runs hw₀ h ω t4 pos h4r8 ht4_s0 ht4_s2
  have hfull := (((((h1.thenDo h2).thenDo hprep).thenDo h3).thenDo hmeta).thenDo h4).thenDo h5
  refine ⟨t5, (((((k1 + k2) + 3) + k3) + 9) + k4) + k5, by dsimp only [E0] at hk4; omega, hfull, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h5lo i (by omega), show i = 0 + i by omega, h4cp i hi, hm9_bk i hi]; simp
  · intro i hi1 hi2
    rw [h5lo i (by omega), h4co i (by omega) (Or.inr (by omega))]
    by_cases hi10 : i < 10
    · simp only [staged, hi10, ↓reduceIte]
      dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel
      rw [h3hi _ (by omega) (by omega) (Or.inr (by omega))]
      dsimp only [p3, p2, p1]; tape_peel
      rw [h2hi _ (by omega) (by omega), h1stz i (by omega) hi10]; rfl
    · simp only [staged, hi10, ↓reduceIte]
      dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel
      rw [h3hi i (by omega) (by omega) (Or.inl (by omega))]
      dsimp only [p3, p2, p1]; tape_peel
      rw [h2hi i (by omega) (by omega), h1mid i (by omega) (by omega), hzero i hi1 (by omega)]
  · rw [h5lo mid (by omega), h4co mid (by omega) (Or.inr (by omega))]
    simp only [staged, show ¬ mid < 10 by omega, ↓reduceIte]
    dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel
  · rw [h5lo (mid + 1) (by omega), h4co (mid + 1) (by omega) (Or.inr (by omega))]
    simp only [staged, show ¬ mid + 1 < 10 by omega, ↓reduceIte]
    dsimp only [m9, m8, m7, m6]; tape_peel
  · intro i hi
    rw [h5lo (mid + 3 + i) (by omega)]
    simp only [staged, show ¬ mid + 3 + i < 10 by omega, ↓reduceIte]
    rw [h4hi (mid + 3 + i) (by omega) (by omega), hm9_bk i hi]
  · intro i hi1 hi2
    rw [h5lo i (by omega)]
    simp only [staged, show ¬ i < 10 by omega, ↓reduceIte]
    rw [h4hi i (by omega) hi2]
    dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; tape_peel
    rw [h3hi i (by omega) (by omega) (Or.inr (by omega))]
    dsimp only [p3, p2, p1]; tape_peel
    rw [h2hi i (by omega) (by omega), h1mid i (by omega) hi2, hzero i (by omega) (by omega)]

/-- Stage 3: Prepare tape for `solver` after `pre` outputs `(r, innerIn)`, receive `r` bits
from the channel, zero leftover tape `[E_sol .. src_end - 1]`, and zero
`M_pre * (E₀ + if r = 0 then 0 else w) + 1` downward memory cells. -/
def gluePrepSolver {w₀ : ℕ} (M_pre : ℕ) : CFrag w₀ :=
  let prep : CFrag w₀ :=
    ((seqList [ciLoad 0 9, ciConst 1 1, ciOp .add hAdd 1 0 1]).thenDo (readSaved 2 1)).thenDo
      (seqList [ciConst 3 1, ciOp .add hAdd 3 9 3, ciStore 3 2, ciConst 3 3, ciOp .add hAdd 1 0 3])
  let storeEsol : CFrag w₀ := seqList [ciConst 0 2, ciOp .add hAdd 0 9 0, ciStore 0 3]
  let addW : CFrag w₀ := seqList
    [ciConst 1 11, ciOp .sub hSub 1 8 1, ciLoad 1 1, ciOp .add hAdd 0 0 1]
  let reloadZeroCnt : CFrag w₀ :=
    (seqList [ciLoad 0 9, ciConst 1 1, ciOp .add hAdd 1 9 1, ciLoad 1 1, ciConst 2 0]).thenDo
      (CFrag.choose (ciEq 1 2) (seqList []) addW)
  (((((((((saveLow10.thenDo computeMid).thenDo prep).thenDo copyPacketsToStaged).thenDo
    (writeStagedPacket 3 2 0)).thenDo recvBitsLoop).thenDo storeEsol).thenDo
      zeroStagedRange).thenDo reloadZeroCnt).thenDo (zeroDown M_pre)).thenDo restoreLow10

set_option maxHeartbeats 400000 in
-- Large bitvector tape composition proof needs extra heartbeats.
theorem gluePrepSolver_runs {w₀ w M_pre E0 r : ℕ} (inWords : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
    (hM : M_pre < 2 ^ w₀) (hE0 : 3 ≤ E0)
    (hBound : E0 + 3 + 3 * inWords.length + 3 + 3 * r + 30 < 2 ^ (w - 2))
    (hMemB : M_pre * (E0 + if r = 0 then 0 else w) + 30 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w))
    (hHdr : t.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      t.read (BitVec.ofNat w 2) = BitVec.ofNat w 0)
    (hrPkt : t.read (BitVec.ofNat w E0) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w (E0 + 1)) = BitVec.ofNat w r ∧
      t.read (BitVec.ofNat w (E0 + 2)) = BitVec.ofNat w 0)
    (hIn : ∀ j (hj : j < inWords.length),
      t.read (BitVec.ofNat w (E0 + 3 + 3 * j)) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w (E0 + 3 + 3 * j + 1)) = BitVec.ofNat w inWords[j] ∧
      t.read (BitVec.ofNat w (E0 + 3 + 3 * j + 2)) = BitVec.ofNat w 0)
    (hTail : ∀ i, E0 + 3 + 3 * inWords.length ≤ i → i < 2 ^ (w - 1) →
      t.read (BitVec.ofNat w i) = 0)
    (hMidE0 : t.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0) :
    let Esol := 3 + 3 * inWords.length + 3 + 3 * r
    let zCnt := E0 + if r = 0 then 0 else w
    let bits := List.ofFn fun i : Fin r => (extractBits r ω i).val
    let allIn := inWords ++ (r :: bits)
    ∃ t' k, k ≤ 100 * inWords.length + 60 * r + 25 * E0 + 5 * M_pre * zCnt + 320 ∧
      (gluePrepSolver (w₀ := w₀) M_pre).Runs h ω ⟨t, 0⟩ ⟨t', r⟩ k ∧
      t'.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      t'.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      t'.read (BitVec.ofNat w 2) = BitVec.ofNat w 0 ∧
      (∀ j (hj : j < allIn.length),
        t'.read (BitVec.ofNat w (3 + 3 * j)) = BitVec.ofNat w 1 ∧
        t'.read (BitVec.ofNat w (3 + 3 * j + 1)) = BitVec.ofNat w allIn[j] ∧
        t'.read (BitVec.ofNat w (3 + 3 * j + 2)) = BitVec.ofNat w 0) ∧
      (∀ i, Esol ≤ i → i < 2 ^ (w - 1) → t'.read (BitVec.ofNat w i) = 0) ∧
      t'.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Esol ∧
      (∀ c, 2 ^ (w - 1) ≤ c → c < 2 ^ (w - 1) + 2 ^ (w - 2) → c ≠ 2 ^ (w - 1) + 1 →
        c ≠ 2 ^ (w - 1) + 2 → t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) ∧
      (∀ a ≤ M_pre * zCnt, t'.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) ∧
      (∀ a, M_pre * zCnt < a → a + 20 < 2 ^ (w - 2) →
        t'.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) =
          t.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a)))) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := by rw [← Nat.pow_succ]; congr 1; omega
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hq : 250 ≤ 2 ^ (w - 2) := le_trans (by decide : 250 ≤ 2 ^ 18)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  let Esol := 3 + 3 * inWords.length + 3 + 3 * r
  let zCnt := E0 + if r = 0 then 0 else w
  have hMemB' : M_pre * zCnt + 30 < 2 ^ (w - 2) := hMemB
  let bits := List.ofFn fun i : Fin r => (extractBits r ω i).val
  let allIn := inWords ++ (r :: bits)
  obtain ⟨t1, k1, hk1, h1, h1r8, h1sv, h1st0, h1st1, h1stz, h1mid⟩ :=
    saveLow10_runs hw₀ h ω t 0 hHdr.1 hHdr.2.1 hHdr.2.2
  obtain ⟨t2, k2, hk2, h2, h2r8, h2r9, h2hi⟩ := computeMid_runs hw₀ h ω t1 0 h1r8
  have ht2_sv : ∀ a < 2 ^ w - 20, saved w t2 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; rw [h2hi _ (by omega) (by omega), h1sv a ha10]
    · simp only [saved, ha10, ↓reduceIte]; rw [h2hi a (by omega) (by omega), h1mid a (by omega) ha]
  have ht2_E0 : t2.read (BitVec.ofNat w mid) = BitVec.ofNat w E0 := by
    rw [h2hi mid (by omega) (by omega), h1mid mid (by omega) (by omega), hMidE0]
  let p1 := t2.write (BitVec.ofNat w 0) (BitVec.ofNat w E0)
  let p2 := p1.write (BitVec.ofNat w 1) (BitVec.ofNat w 1)
  let p3 := p2.write (BitVec.ofNat w 1) (BitVec.ofNat w (E0 + 1))
  have hp1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 0 9)) ⟨t2, 0⟩ = (some true, ⟨p1, 0⟩) := by
    rw [exec_load h (hsm 0 (by omega)) (hsm 9 (by omega)), h2r9, ht2_E0]
  have hp2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 1)) ⟨p1, 0⟩ = (some true, ⟨p2, 0⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 1 (by omega)) _ _ _
  have hp3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 0 1)) ⟨p2, 0⟩ = (some true, ⟨p3, 0⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 0 (by omega)) (hsm 1 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [bv_add]
  obtain ⟨p4, kp4, hkp4, hp4, hp4r2, hp4r, hp4hi⟩ :=
    readSaved_runs (a := E0 + 1) hw₀ h ω (by omega : 2 < 6) (by omega : 1 < 6) (by omega) p3 0
      (by dsimp only [p3]; tape_peel)
      (by dsimp only [p3, p2, p1]; tape_peel; exact h2r8)
  have hp4_r : p4.read (BitVec.ofNat w 2) = BitVec.ofNat w r := by
    rw [hp4r2]
    have hsv : saved w p3 (E0 + 1) = saved w t2 (E0 + 1) := by
      by_cases ha10 : E0 + 1 < 10
      · simp only [saved, ha10, ↓reduceIte]; dsimp only [p3, p2, p1]; tape_peel
      · simp only [saved, ha10, ↓reduceIte]; dsimp only [p3, p2, p1]; tape_peel
    rw [hsv, ht2_sv (E0 + 1) (by omega), hrPkt.2.1]
  have hp4_r9 : p4.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [hp4hi 9 (by omega) (by omega)]; dsimp only [p3, p2, p1]; tape_peel; exact h2r9
  let p4a := p4.write (BitVec.ofNat w 3) (BitVec.ofNat w 1)
  let p4b := p4a.write (BitVec.ofNat w 3) (BitVec.ofNat w (mid + 1))
  let p4c := p4b.write (BitVec.ofNat w (mid + 1)) (BitVec.ofNat w r)
  let p5 := p4c.write (BitVec.ofNat w 3) (BitVec.ofNat w 3)
  let p6 := p5.write (BitVec.ofNat w 1) (BitVec.ofNat w (E0 + 3))
  have hp4a : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 3 1)) ⟨p4, 0⟩ = (some true, ⟨p4a, 0⟩) :=
    exec_const h (hsm 3 (by omega)) (hsm 1 (by omega)) _ _ _
  have hp4b : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 3 9 3)) ⟨p4a, 0⟩ = (some true, ⟨p4b, 0⟩) := by
    rw [exec_op hAdd h (hsm 3 (by omega)) (hsm 9 (by omega)) (hsm 3 (by omega))]
    dsimp only [p4b, p4a]; tape_peel; rw [hp4_r9, bv_add]
  have hp4c : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 3 2)) ⟨p4b, 0⟩ = (some true, ⟨p4c, 0⟩) := by
    rw [exec_store h (hsm 3 (by omega)) (hsm 2 (by omega))]
    dsimp only [p4c, p4b, p4a]; tape_peel; rw [hp4_r]
  have hp5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 3 3)) ⟨p4c, 0⟩ = (some true, ⟨p5, 0⟩) :=
    exec_const h (hsm 3 (by omega)) (hsm 3 (by omega)) _ _ _
  have hp6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 0 3)) ⟨p5, 0⟩ = (some true, ⟨p6, 0⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 0 (by omega)) (hsm 3 (by omega))]
    dsimp only [p6, p5, p4c, p4b, p4a]; tape_peel; rw [hp4r 0 (by omega) (by omega)]
    dsimp only [p3, p2, p1]; tape_peel; rw [bv_add]
  have hprep := ((runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 (runs_seqNil _)).thenDo hp4).thenDo
    (runs_seqCons hp4a <| runs_seqCons hp4b <| runs_seqCons hp4c <| runs_seqCons hp5 <|
      runs_seqCons hp6 (runs_seqNil _))
  have hp6_hi : ∀ c, 8 ≤ c → c < 2 ^ w → c ≠ mid + 1 → p6.read (BitVec.ofNat w c) = t2.read (BitVec.ofNat w c) := by
    intro c hc1 hc2 hne; dsimp only [p6, p5, p4c, p4b, p4a]; tape_peel
    rw [hp4hi c hc1 hc2]; dsimp only [p3, p2, p1]; tape_peel
  have hp6_mid1 : p6.read (BitVec.ofNat w (mid + 1)) = BitVec.ofNat w r := by
    dsimp only [p6, p5, p4c]; tape_peel
  have hp6_sv : ∀ a < mid, saved w p6 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]
      rw [hp6_hi _ (by omega) (by omega) (by omega), h2hi _ (by omega) (by omega), h1sv a ha10]
    · simp only [saved, ha10, ↓reduceIte]
      rw [hp6_hi a (by omega) (by omega) (by omega), h2hi a (by omega) (by omega), h1mid a (by omega) (by omega)]
  obtain ⟨t3, k3, hk3, h3, _, h3r1, h3r2, h3r3, h3r8, h3r9, h3pk, h3so, h3hi, _⟩ :=
    copyPacketsToStaged_runs (src := E0 + 3) (dst := 3) inWords hw₀ h ω (by omega) (by omega) p6 0
      (by dsimp only [p6]; tape_peel)
      (by dsimp only [p6, p5]; tape_peel)
      (by rw [hp6_hi 8 (by omega) (by omega) (by omega), h2r8])
      (fun j hj => by rw [hp6_sv _ (by omega), hp6_sv _ (by omega)]; exact ⟨(hIn j hj).1, (hIn j hj).2.1⟩)
      (by rw [hp6_sv _ (by omega), hTail _ (le_refl _) (by omega)]; rfl)
  obtain ⟨t4, k4, hk4, h4, h4r3, h4s0, h4s1, h4s2, h4so, h4r, h4r8, h4r9, _, h4hi⟩ :=
    writeStagedPacket_runs (dst := 3 + 3 * inWords.length) hw₀ h ω
      (by omega : 3 < 6) (by omega : 2 < 6) (by omega : 0 < 6) (by omega) (by omega) (by omega) (by omega)
      t3 0 h3r3 h3r8
  have ht4_r2 : t4.read (BitVec.ofNat w 2) = BitVec.ofNat w r := by
    rw [h4r 2 (by omega) (by omega) (by omega), h3r2]; dsimp only [p6, p5, p4c, p4b, p4a]; tape_peel; exact hp4_r
  obtain ⟨t5, k5, hk5, h5, h5r1, _, h5r3, h5r8, h5r9, h5bits, h5so, h5hi⟩ :=
    recvBitsLoop_runs (r := r) (dst := 3 + 3 * inWords.length + 3) hw₀ h ω (by omega) t4 0
      ht4_r2 h4r3 h4r8
  rw [Nat.zero_add] at h5
  have ht5_r9 : t5.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h5r9, h4r9, h3r9, hp6_hi 9 (by omega) (by omega) (by omega), h2r9]
  let e1 := t5.write (BitVec.ofNat w 0) (BitVec.ofNat w 2)
  let e2 := e1.write (BitVec.ofNat w 0) (BitVec.ofNat w (mid + 2))
  let e3 := e2.write (BitVec.ofNat w (mid + 2)) (BitVec.ofNat w Esol)
  have he1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 2)) ⟨t5, r⟩ = (some true, ⟨e1, r⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 2 (by omega)) _ _ _
  have he2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 0 9 0)) ⟨e1, r⟩ = (some true, ⟨e2, r⟩) := by
    rw [exec_op hAdd h (hsm 0 (by omega)) (hsm 9 (by omega)) (hsm 0 (by omega))]
    dsimp only [e2, e1]; tape_peel; rw [ht5_r9, bv_add]
  have he3 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 3)) ⟨e2, r⟩ = (some true, ⟨e3, r⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 3 (by omega))]
    dsimp only [e3, e2, e1]; tape_peel; rw [h5r3]
  have hstoreE : (seqList (w₀ := w₀) [ciConst 0 2, ciOp .add hAdd 0 9 0, ciStore 0 3]).Runs
      h ω ⟨t5, r⟩ ⟨e3, r⟩ 3 := runs_seqCons he1 <| runs_seqCons he2 <| runs_seqCons he3 (runs_seqNil _)
  have he3_r1 : e3.read (BitVec.ofNat w 1) = BitVec.ofNat w (E0 + 3 + 3 * inWords.length) := by
    dsimp only [e3, e2, e1]; tape_peel; rw [h5r1, h4r 1 (by omega) (by omega) (by omega), h3r1]
  obtain ⟨t6, k6, hk6, h6, _, h6r8, h6r9, h6z, h6o, h6hi⟩ :=
    zeroStagedRange_runs (dst := Esol) (limit := E0 + 3 + 3 * inWords.length) hw₀ h ω (by omega) (by omega)
      e3 r he3_r1 (by dsimp only [e3, e2, e1]; tape_peel; exact h5r3)
      (by dsimp only [e3, e2, e1]; tape_peel; exact h5r8)
  have ht6_r9 : t6.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h6r9]; dsimp only [e3, e2, e1]; tape_peel; exact ht5_r9
  have ht6_hi_mid : ∀ c, mid ≤ c → c < 2 ^ w - 20 → c ≠ mid + 1 → c ≠ mid + 2 →
      t6.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c) := by
    intro c hc1 hc2 hne1 hne2
    rw [h6hi c (by omega) (by omega) hc2]
    dsimp only [e3, e2, e1]; tape_peel
    rw [h5hi c (by omega) (by omega) hc2,
      h4hi c (by omega) hc2 (by omega) (by omega) (by omega),
      h3hi c (by omega) (by omega) hc2,
      hp6_hi c (by omega) (by omega) hne1, h2hi c (by omega) (by omega), h1mid c (by omega) hc2]
  have ht6_mid1 : t6.read (BitVec.ofNat w (mid + 1)) = BitVec.ofNat w r := by
    rw [h6hi (mid + 1) (by omega) (by omega) (by omega)]
    dsimp only [e3, e2, e1]; tape_peel
    rw [h5hi (mid + 1) (by omega) (by omega) (by omega),
      h4hi (mid + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
      h3hi (mid + 1) (by omega) (by omega) (by omega), hp6_mid1]
  have ht6_st_hdr : staged w t6 0 = BitVec.ofNat w 1 ∧ staged w t6 1 = BitVec.ofNat w w ∧
      staged w t6 2 = BitVec.ofNat w 0 := by
    have hst_p6 : ∀ b < 3, staged w p6 b = staged w t1 b := fun b hb => by
      simp only [staged, show b < 10 by omega, ↓reduceIte]
      rw [hp6_hi _ (by omega) (by omega) (by omega), h2hi _ (by omega) (by omega)]
    have hst_e3 : ∀ b < 3, staged w e3 b = staged w t5 b := fun b hb => by
      simp only [staged, show b < 10 by omega, ↓reduceIte]; dsimp only [e3, e2, e1]; tape_peel
    have hst_all : ∀ b < 3, staged w t6 b = staged w t1 b := fun b hb => by
      rw [h6o b (by omega) (Or.inl (by omega)), hst_e3 b hb,
        h5so b (by omega) (Or.inl (by omega)),
        h4so b (by omega) (by omega) (by omega) (by omega),
        h3so b (by omega) (Or.inl (by omega)), hst_p6 b hb]
    refine ⟨?_, ?_, ?_⟩
    · rw [hst_all 0 (by omega)]; simp [staged, h1st0]
    · rw [hst_all 1 (by omega)]; simp [staged, show 2 ^ w - 11 - 1 = 2 ^ w - 12 by omega, h1st1]
    · rw [hst_all 2 (by omega)]; simp [staged, h1stz 2 (le_refl _) (by omega)]
  have ht6_w : t6.read (BitVec.ofNat w (2 ^ w - 12)) = BitVec.ofNat w w := by
    have h1' := ht6_st_hdr.2.1
    simp only [staged, show (1 : ℕ) < 10 by omega, ↓reduceIte] at h1'
    rwa [show 2 ^ w - 11 - 1 = 2 ^ w - 12 by omega] at h1'
  let r1 := t6.write (BitVec.ofNat w 0) (BitVec.ofNat w E0)
  let r2 := r1.write (BitVec.ofNat w 1) (BitVec.ofNat w 1)
  let r3 := r2.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 1))
  let r4 := r3.write (BitVec.ofNat w 1) (BitVec.ofNat w r)
  let r5 := r4.write (BitVec.ofNat w 2) (BitVec.ofNat w 0)
  have hr1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 0 9)) ⟨t6, r⟩ = (some true, ⟨r1, r⟩) := by
    rw [exec_load h (hsm 0 (by omega)) (hsm 9 (by omega)), ht6_r9,
      ht6_hi_mid mid (le_refl _) (by omega) (by omega) (by omega), hMidE0]
  have hr2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 1)) ⟨r1, r⟩ = (some true, ⟨r2, r⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 1 (by omega)) _ _ _
  have hr3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨r2, r⟩ = (some true, ⟨r3, r⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [r3, r2, r1]; tape_peel; rw [ht6_r9, bv_add]
  have hr4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨r3, r⟩ = (some true, ⟨r4, r⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
    dsimp only [r4, r3, r2, r1]; tape_peel; rw [ht6_mid1]
  have hr5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 0)) ⟨r4, r⟩ = (some true, ⟨r5, r⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 0 (by omega)) _ _ _
  have hrPre : (seqList (w₀ := w₀) [ciLoad 0 9, ciConst 1 1, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 0]).Runs h ω ⟨t6, r⟩ ⟨r5, r⟩ 5 :=
    runs_seqCons hr1 <| runs_seqCons hr2 <| runs_seqCons hr3 <| runs_seqCons hr4 <|
      runs_seqCons hr5 (runs_seqNil _)
  let addW : CFrag w₀ := seqList
    [ciConst 1 11, ciOp .sub hSub 1 8 1, ciLoad 1 1, ciOp .add hAdd 0 0 1]
  have hchoose : ∃ t7 k7, k7 ≤ 5 ∧
      (CFrag.choose (ciEq 1 2) (seqList []) addW).Runs h ω ⟨r5, r⟩ ⟨t7, r⟩ k7 ∧
      t7.read (BitVec.ofNat w 0) = BitVec.ofNat w zCnt ∧
      t7.read (BitVec.ofNat w 8) = BitVec.ofNat w (2 ^ w - 1) ∧
      (∀ c, 10 ≤ c → c < 2 ^ w → t7.read (BitVec.ofNat w c) = t6.read (BitVec.ofNat w c)) := by
    by_cases hr0 : r = 0
    · have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 1 2)) ⟨r5, r⟩ = (some true, ⟨r5, r⟩) := by
        rw [exec_eq h (hsm 1 (by omega)) (hsm 2 (by omega))]
        dsimp only [r5, r4]; tape_peel; simp [hr0]
      refine ⟨r5, 1, by omega, CFrag.Runs.choose_true htest (runs_seqNil _), ?_, ?_, ?_⟩
      · dsimp only [r5, r4, r3, r2, r1, zCnt]; tape_peel; simp [hr0]
      · dsimp only [r5, r4, r3, r2, r1]; tape_peel; exact h6r8
      · intro c hc1 hc2; dsimp only [r5, r4, r3, r2, r1]; tape_peel
    · have htest : (cSem w ω).exec (liftCInstr h (ciEq (w₀ := w₀) 1 2)) ⟨r5, r⟩ = (some false, ⟨r5, r⟩) := by
        rw [exec_eq h (hsm 1 (by omega)) (hsm 2 (by omega))]
        dsimp only [r5, r4]; tape_peel
        simp [bv_ne (by omega : r < 2 ^ w) (by omega : 0 < 2 ^ w) hr0]
      let a1 := r5.write (BitVec.ofNat w 1) (BitVec.ofNat w 11)
      let a2 := a1.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 12))
      let a3 := a2.write (BitVec.ofNat w 1) (BitVec.ofNat w w)
      let a4 := a3.write (BitVec.ofNat w 0) (BitVec.ofNat w (E0 + w))
      have ha1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 11)) ⟨r5, r⟩ = (some true, ⟨a1, r⟩) :=
        exec_const h (hsm 1 (by omega)) (hsm 11 (by omega)) _ _ _
      have ha2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .sub hSub 1 8 1)) ⟨a1, r⟩ = (some true, ⟨a2, r⟩) := by
        rw [exec_op hSub h (hsm 1 (by omega)) (hsm 8 (by omega)) (hsm 1 (by omega))]
        dsimp only [a2, a1, r5, r4, r3, r2, r1]; tape_peel
        rw [h6r8, bv_sub (by omega : 11 ≤ 2 ^ w - 1) (by omega)]; rfl
      have ha3 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨a2, r⟩ = (some true, ⟨a3, r⟩) := by
        rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
        dsimp only [a3, a2, a1, r5, r4, r3, r2, r1]; tape_peel; rw [ht6_w]
      have ha4 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 0 0 1)) ⟨a3, r⟩ = (some true, ⟨a4, r⟩) := by
        rw [exec_op hAdd h (hsm 0 (by omega)) (hsm 0 (by omega)) (hsm 1 (by omega))]
        dsimp only [a4, a3, a2, a1, r5, r4, r3, r2, r1]; tape_peel; rw [bv_add]
      have haddW : addW.Runs h ω ⟨r5, r⟩ ⟨a4, r⟩ 4 :=
        runs_seqCons ha1 <| runs_seqCons ha2 <| runs_seqCons ha3 <| runs_seqCons ha4 (runs_seqNil _)
      refine ⟨a4, 5, le_rfl, CFrag.Runs.choose_false htest haddW, ?_, ?_, ?_⟩
      · dsimp only [a4, zCnt]; tape_peel; simp [hr0]
      · dsimp only [a4, a3, a2, a1, r5, r4, r3, r2, r1]; tape_peel; exact h6r8
      · intro c hc1 hc2; dsimp only [a4, a3, a2, a1, r5, r4, r3, r2, r1]; tape_peel
  obtain ⟨t7, k7, hk7, h7c, ht7_r0, ht7_r8, ht7_hi⟩ := hchoose
  have h7 := hrPre.thenDo h7c
  obtain ⟨t8, k8, hk8, h8, h8r8, h8zd, h8lo, h8top⟩ :=
    zeroDown_runs (mult := M_pre) (n := zCnt) hw₀ h ω hM (by dsimp only [zCnt]; omega) t7 r
      ht7_r0 ht7_r8
  have ht8_st : ∀ b < 2 ^ w - 21 - M_pre * zCnt, staged w t8 b = staged w t6 b := by
    intro b hb; by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]
      have := h8top (10 + b) (by omega)
      rw [show 2 ^ w - 1 - (10 + b) = 2 ^ w - 11 - b by omega] at this
      rw [this, ht7_hi _ (by omega) (by omega)]
    · simp only [staged, hb10, ↓reduceIte]; rw [h8lo b (by omega) hb, ht7_hi b (by omega) (by omega)]
  have ht8_s0 : t8.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 := by
    have := ht8_st 0 (by omega); simp only [staged, show (0 : ℕ) < 10 by omega, ↓reduceIte, Nat.sub_zero] at this
    rw [this]; simpa [staged] using ht6_st_hdr.1
  have ht8_s2 : t8.read (BitVec.ofNat w (2 ^ w - 13)) = BitVec.ofNat w 0 := by
    have := ht8_st 2 (by omega); simp only [staged, show (2 : ℕ) < 10 by omega, ↓reduceIte] at this
    rw [show 2 ^ w - 13 = 2 ^ w - 11 - 2 by omega, this]; simpa [staged] using ht6_st_hdr.2.2
  obtain ⟨t9, k9, hk9, h9, h9lo, _⟩ := restoreLow10_runs hw₀ h ω t8 r h8r8 ht8_s0 ht8_s2
  have hfull := (((((((((h1.thenDo h2).thenDo hprep).thenDo h3).thenDo h4).thenDo h5).thenDo
    hstoreE).thenDo h6).thenDo h7).thenDo h8).thenDo h9
  have ht9_eq_t6 : ∀ b < 2 ^ w - 21 - M_pre * zCnt, t9.read (BitVec.ofNat w b) = staged w t6 b :=
    fun b hb => (h9lo b (by omega)).trans (ht8_st b hb)
  refine ⟨t9, (((((((((k1 + k2) + ((3 + kp4) + 5)) + k3) + k4) + k5) + 3) + k6) + (5 + k7)) + k8) + k9,
    by have h45 : 4 * (M_pre * zCnt) ≤ 5 * M_pre * zCnt := by nlinarith
       dsimp only [Esol] at hk6
       change _ ≤ 100 * inWords.length + 60 * r + 25 * E0 + 5 * M_pre * zCnt + 320
       omega, hfull,
    (ht9_eq_t6 0 (by omega)).trans ht6_st_hdr.1,
    (ht9_eq_t6 1 (by omega)).trans ht6_st_hdr.2.1,
    (ht9_eq_t6 2 (by omega)).trans ht6_st_hdr.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hlenAll : allIn.length = inWords.length + 1 + r := by dsimp only [allIn, bits]; simp; omega
    have hst_e3 : ∀ b < mid, staged w e3 b = staged w t5 b := fun b hb => by
      by_cases hb10 : b < 10
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [e3, e2, e1]; tape_peel
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [e3, e2, e1]; tape_peel
    by_cases hj1 : j < inWords.length
    · have hal : allIn[j] = inWords[j] := by dsimp only [allIn]; rw [List.getElem_append_left hj1]
      rw [hal, ht9_eq_t6 _ (by omega), ht9_eq_t6 _ (by omega), ht9_eq_t6 _ (by omega),
        h6o _ (by omega) (Or.inl (by omega)), h6o _ (by omega) (Or.inl (by omega)),
        h6o _ (by omega) (Or.inl (by omega)),
        hst_e3 _ (by omega), hst_e3 _ (by omega), hst_e3 _ (by omega),
        h5so _ (by omega) (Or.inl (by omega)), h5so _ (by omega) (Or.inl (by omega)),
        h5so _ (by omega) (Or.inl (by omega)),
        h4so _ (by omega) (by omega) (by omega) (by omega),
        h4so _ (by omega) (by omega) (by omega) (by omega),
        h4so _ (by omega) (by omega) (by omega) (by omega)]
      exact h3pk j hj1
    · by_cases hj2 : j = inWords.length
      · subst hj2
        have hal : allIn[inWords.length] = r := by dsimp only [allIn]; simp
        rw [hal, ht9_eq_t6 _ (by omega), ht9_eq_t6 _ (by omega), ht9_eq_t6 _ (by omega),
          h6o _ (by omega) (Or.inl (by omega)), h6o _ (by omega) (Or.inl (by omega)),
          h6o _ (by omega) (Or.inl (by omega)),
          hst_e3 _ (by omega), hst_e3 _ (by omega), hst_e3 _ (by omega),
          h5so _ (by omega) (Or.inl (by omega)), h5so _ (by omega) (Or.inl (by omega)),
          h5so _ (by omega) (Or.inl (by omega)), h4s0, h4s1, h4s2, h3r2]
        have hr2' : p6.read (BitVec.ofNat w 2) = BitVec.ofNat w r := by dsimp only [p6, p5, p4c, p4b, p4a]; tape_peel; exact hp4_r
        rw [hr2']; exact ⟨rfl, rfl, rfl⟩
      · let idx := j - (inWords.length + 1)
        have hidx : idx < r := by dsimp only [idx, allIn, bits] at hlenAll ⊢; omega
        have hal : allIn[j] = if ω idx 0 then 1 else 0 := by
          dsimp only [allIn, bits]
          rw [List.getElem_append_right (by omega)]
          have hsub : j - inWords.length = idx + 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_ofFn, extractBits]
          split_ifs <;> rfl
        have hposEq : 3 + 3 * j = 3 + 3 * inWords.length + 3 + 3 * idx := by omega
        have hposB : 3 + 3 * inWords.length + 3 + 3 * idx + 2 < 2 ^ w - 21 - M_pre * zCnt := by
          dsimp only [idx, zCnt] at *; omega
        have hposLtE : 3 + 3 * inWords.length + 3 + 3 * idx + 2 < Esol := by
          dsimp only [Esol, idx] at *; omega
        rw [hal, hposEq, ht9_eq_t6 _ (by omega), ht9_eq_t6 _ (by omega), ht9_eq_t6 _ (by omega),
          h6o _ (by omega) (Or.inl (by omega)),
          h6o _ (by omega) (Or.inl (by omega)),
          h6o _ (by omega) (Or.inl (by omega)),
          hst_e3 _ (by omega), hst_e3 _ (by omega), hst_e3 _ (by omega)]
        simpa [Nat.zero_add] using h5bits idx hidx
  · intro i hi1 hi2
    rw [ht9_eq_t6 i (by omega)]
    by_cases hlt : i < E0 + 3 + 3 * inWords.length
    · exact h6z i hi1 hlt
    · rw [h6o i (by omega) (Or.inr (by omega))]
      by_cases h10' : i < 10
      · simp only [staged, h10', ↓reduceIte]
        dsimp only [e3, e2, e1]; tape_peel
        have h5' := h5so i (by omega) (Or.inr (by omega))
        have h4' := h4so i (by omega) (by omega) (by omega) (by omega)
        have h3' := h3so i (by omega) (Or.inr (by omega))
        simp only [staged, h10', ↓reduceIte] at h5' h4' h3'
        rw [h5', h4', h3', hp6_hi _ (by omega) (by omega) (by omega), h2hi _ (by omega) (by omega),
          h1stz i (by omega) h10']; rfl
      · simp only [staged, h10', ↓reduceIte]
        dsimp only [e3, e2, e1]; tape_peel
        rw [h5hi i (by omega) hi1 (by omega),
          h4hi i (by omega) (by omega) (by omega) (by omega) (by omega),
          h3hi i (by omega) (by omega) (by omega),
          hp6_hi i (by omega) (by omega) (by omega), h2hi i (by omega) (by omega),
          h1mid i (by omega) (by omega), hTail i (by omega) hi2]
  · rw [ht9_eq_t6 (mid + 2) (by omega), h6o (mid + 2) (by omega) (Or.inr (by omega))]
    simp only [staged, show ¬ mid + 2 < 10 by omega, ↓reduceIte]; dsimp only [e3]; tape_peel
  · intro c hc1 hc2 hne1 hne2
    rw [ht9_eq_t6 c (by omega)]
    simp only [staged, show ¬ c < 10 by omega, ↓reduceIte]
    exact ht6_hi_mid c hc1 (by omega) hne1 hne2
  · intro a ha
    rw [h9lo _ (by omega)]
    simp only [staged, show ¬ 2 ^ w - 1 - (20 + a) < 10 by omega, ↓reduceIte]
    exact h8zd a ha
  · intro a ha1 ha2
    change M_pre * zCnt < a at ha1
    rw [ht9_eq_t6 _ (by omega)]
    simp only [staged, show ¬ 2 ^ w - 1 - (20 + a) < 10 by omega, ↓reduceIte]
    exact ht6_hi_mid _ (by omega) (by omega) (by omega) (by omega)

/-- Stage 5: Prepare tape for `post` after `solver` outputs `innerOut`, zero leftover tape
`[E_in2 .. E_sol + 3 * |enc(innerOut)| - 1]`, and zero `M_post * E_in2 + 1` downward cells. -/
def gluePrepPost {w₀ : ℕ} (M_post : ℕ) : CFrag w₀ :=
  let prep : CFrag w₀ := seqList [ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1, ciConst 3 3]
  let storeEin2 : CFrag w₀ := seqList
    [ciConst 0 2, ciOp .add hAdd 0 9 0, ciStore 0 3, ciCopy 0 3]
  ((((((saveLow10.thenDo computeMid).thenDo prep).thenDo copyPacketsToStaged).thenDo
    storeEin2).thenDo zeroStagedRange).thenDo (zeroDown M_post)).thenDo restoreLow10

theorem gluePrepPost_runs {w₀ w M_post Esol : ℕ} (outWords : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (pos : ℕ)
    (hM : M_post < 2 ^ w₀) (hEsol : 6 ≤ Esol)
    (hBound : Esol + 3 * outWords.length + 30 < 2 ^ (w - 2))
    (hMemB : M_post * (3 + 3 * outWords.length) + 30 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w))
    (hHdr : t.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      t.read (BitVec.ofNat w 2) = BitVec.ofNat w 0)
    (hOut : ∀ j (hj : j < outWords.length),
      t.read (BitVec.ofNat w (Esol + 3 * j)) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w (Esol + 3 * j + 1)) = BitVec.ofNat w outWords[j] ∧
      t.read (BitVec.ofNat w (Esol + 3 * j + 2)) = BitVec.ofNat w 0)
    (hTail : ∀ i, Esol + 3 * outWords.length ≤ i → i < 2 ^ (w - 1) →
      t.read (BitVec.ofNat w i) = 0)
    (hMidEsol : t.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Esol) :
    let Ein2 := 3 + 3 * outWords.length
    ∃ t' k, k ≤ 100 * outWords.length + 25 * Esol + 5 * M_post * Ein2 + 250 ∧
      (gluePrepPost (w₀ := w₀) M_post).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      t'.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      t'.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      t'.read (BitVec.ofNat w 2) = BitVec.ofNat w 0 ∧
      (∀ j (hj : j < outWords.length),
        t'.read (BitVec.ofNat w (3 + 3 * j)) = BitVec.ofNat w 1 ∧
        t'.read (BitVec.ofNat w (3 + 3 * j + 1)) = BitVec.ofNat w outWords[j] ∧
        t'.read (BitVec.ofNat w (3 + 3 * j + 2)) = BitVec.ofNat w 0) ∧
      (∀ i, Ein2 ≤ i → i < 2 ^ (w - 1) → t'.read (BitVec.ofNat w i) = 0) ∧
      t'.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Ein2 ∧
      (∀ c, 2 ^ (w - 1) ≤ c → c < 2 ^ (w - 1) + 2 ^ (w - 2) → c ≠ 2 ^ (w - 1) + 2 →
        t'.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c)) ∧
      (∀ a ≤ M_post * Ein2, t'.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := by rw [← Nat.pow_succ]; congr 1; omega
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hq : 250 ≤ 2 ^ (w - 2) := le_trans (by decide : 250 ≤ 2 ^ 18)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  let Ein2 := 3 + 3 * outWords.length
  have hMemB' : M_post * Ein2 + 30 < 2 ^ (w - 2) := hMemB
  obtain ⟨t1, k1, hk1, h1, h1r8, h1sv, h1st0, h1st1, h1stz, h1mid⟩ :=
    saveLow10_runs hw₀ h ω t pos hHdr.1 hHdr.2.1 hHdr.2.2
  obtain ⟨t2, k2, hk2, h2, h2r8, h2r9, h2hi⟩ := computeMid_runs hw₀ h ω t1 pos h1r8
  have ht2_Esol : t2.read (BitVec.ofNat w (mid + 2)) = BitVec.ofNat w Esol := by
    rw [h2hi _ (by omega) (by omega), h1mid _ (by omega) (by omega), hMidEsol]
  let p1 := t2.write (BitVec.ofNat w 1) (BitVec.ofNat w 2)
  let p2 := p1.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 2))
  let p3 := p2.write (BitVec.ofNat w 1) (BitVec.ofNat w Esol)
  let p4 := p3.write (BitVec.ofNat w 3) (BitVec.ofNat w 3)
  have hp1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 2)) ⟨t2, pos⟩ = (some true, ⟨p1, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 2 (by omega)) _ _ _
  have hp2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨p1, pos⟩ = (some true, ⟨p2, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [p2, p1]; tape_peel; rw [h2r9, bv_add]
  have hp3 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨p2, pos⟩ = (some true, ⟨p3, pos⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [ht2_Esol]
  have hp4 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 3 3)) ⟨p3, pos⟩ = (some true, ⟨p4, pos⟩) :=
    exec_const h (hsm 3 (by omega)) (hsm 3 (by omega)) _ _ _
  have hprep : (seqList (w₀ := w₀) [ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1, ciConst 3 3]).Runs
      h ω ⟨t2, pos⟩ ⟨p4, pos⟩ 4 :=
    runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 <| runs_seqCons hp4 (runs_seqNil _)
  have hp4_sv : ∀ a < 2 ^ w - 20, saved w p4 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p4, p3, p2, p1]; tape_peel
      rw [h2hi _ (by omega) (by omega), h1sv a ha10]
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p4, p3, p2, p1]; tape_peel
      rw [h2hi a (by omega) (by omega), h1mid a (by omega) ha]
  obtain ⟨t3, k3, hk3, h3, _, h3r1, _, h3r3, h3r8, h3r9, h3pk, h3so, h3hi, _⟩ :=
    copyPacketsToStaged_runs (src := Esol) (dst := 3) outWords hw₀ h ω (by omega) (by omega) p4 pos
      (by dsimp only [p4, p3]; tape_peel)
      (by dsimp only [p4]; tape_peel)
      (by dsimp only [p4, p3, p2, p1]; tape_peel; exact h2r8)
      (fun j hj => by rw [hp4_sv _ (by omega), hp4_sv _ (by omega)]; exact ⟨(hOut j hj).1, (hOut j hj).2.1⟩)
      (by rw [hp4_sv _ (by omega), hTail _ (le_refl _) (by omega)]; rfl)
  have ht3_r9 : t3.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h3r9]; dsimp only [p4, p3, p2, p1]; tape_peel; exact h2r9
  let e1 := t3.write (BitVec.ofNat w 0) (BitVec.ofNat w 2)
  let e2 := e1.write (BitVec.ofNat w 0) (BitVec.ofNat w (mid + 2))
  let e3 := e2.write (BitVec.ofNat w (mid + 2)) (BitVec.ofNat w Ein2)
  let e4 := e3.write (BitVec.ofNat w 0) (BitVec.ofNat w Ein2)
  have he1 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 0 2)) ⟨t3, pos⟩ = (some true, ⟨e1, pos⟩) :=
    exec_const h (hsm 0 (by omega)) (hsm 2 (by omega)) _ _ _
  have he2 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 0 9 0)) ⟨e1, pos⟩ = (some true, ⟨e2, pos⟩) := by
    rw [exec_op hAdd h (hsm 0 (by omega)) (hsm 9 (by omega)) (hsm 0 (by omega))]
    dsimp only [e2, e1]; tape_peel; rw [ht3_r9, bv_add]
  have he3 : (cSem w ω).exec (liftCInstr h (ciStore (w₀ := w₀) 0 3)) ⟨e2, pos⟩ = (some true, ⟨e3, pos⟩) := by
    rw [exec_store h (hsm 0 (by omega)) (hsm 3 (by omega))]
    dsimp only [e3, e2, e1]; tape_peel; rw [h3r3]
  have he4 : (cSem w ω).exec (liftCInstr h (ciCopy (w₀ := w₀) 0 3)) ⟨e3, pos⟩ = (some true, ⟨e4, pos⟩) := by
    rw [exec_copy h (hsm 0 (by omega)) (hsm 3 (by omega))]
    dsimp only [e4, e3, e2, e1]; tape_peel; rw [h3r3]
  have hstore : (seqList (w₀ := w₀) [ciConst 0 2, ciOp .add hAdd 0 9 0, ciStore 0 3, ciCopy 0 3]).Runs
      h ω ⟨t3, pos⟩ ⟨e4, pos⟩ 4 :=
    runs_seqCons he1 <| runs_seqCons he2 <| runs_seqCons he3 <| runs_seqCons he4 (runs_seqNil _)
  obtain ⟨t4, k4, hk4, h4, h4r0, h4r8, _, h4z, h4o, h4hi⟩ :=
    zeroStagedRange_runs (dst := Ein2) (limit := Esol + 3 * outWords.length) hw₀ h ω (by omega) (by omega)
      e4 pos
      (by dsimp only [e4, e3, e2, e1]; tape_peel; exact h3r1)
      (by dsimp only [e4, e3, e2, e1]; tape_peel; exact h3r3)
      (by dsimp only [e4, e3, e2, e1]; tape_peel; exact h3r8)
  obtain ⟨t5, k5, hk5, h5, h5r8, h5zd, h5lo, h5top⟩ :=
    zeroDown_runs (mult := M_post) (n := Ein2) hw₀ h ω hM (by omega) t4 pos
      (by rw [h4r0]; dsimp only [e4]; tape_peel) h4r8
  have ht5_st : ∀ b < 2 ^ w - 21 - M_post * Ein2, staged w t5 b = staged w t4 b := by
    intro b hb; by_cases hb10 : b < 10
    · simp only [staged, hb10, ↓reduceIte]
      have := h5top (10 + b) (by omega)
      rw [show 2 ^ w - 1 - (10 + b) = 2 ^ w - 11 - b by omega] at this; exact this
    · simp only [staged, hb10, ↓reduceIte]; exact h5lo b (by omega) hb
  have ht4_hdr : staged w t4 0 = BitVec.ofNat w 1 ∧ staged w t4 1 = BitVec.ofNat w w ∧
      staged w t4 2 = BitVec.ofNat w 0 := by
    have hst_all : ∀ b < 3, staged w t4 b = staged w t1 b := fun b hb => by
      rw [h4o b (by omega) (Or.inl (by omega))]
      have he4' : staged w e4 b = staged w t3 b := by
        simp only [staged, show b < 10 by omega, ↓reduceIte]; dsimp only [e4, e3, e2, e1]; tape_peel
      rw [he4', h3so b (by omega) (Or.inl (by omega))]
      simp only [staged, show b < 10 by omega, ↓reduceIte]
      dsimp only [p4, p3, p2, p1]; tape_peel; exact h2hi _ (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hst_all 0 (by omega)]; simp [staged, h1st0]
    · rw [hst_all 1 (by omega)]; simp [staged, show 2 ^ w - 11 - 1 = 2 ^ w - 12 by omega, h1st1]
    · rw [hst_all 2 (by omega)]; simp [staged, h1stz 2 (le_refl _) (by omega)]
  have ht5_s0 : t5.read (BitVec.ofNat w (2 ^ w - 11)) = BitVec.ofNat w 1 := by
    have := ht5_st 0 (by omega); simp only [staged, show (0 : ℕ) < 10 by omega, ↓reduceIte, Nat.sub_zero] at this
    rw [this]; simpa [staged] using ht4_hdr.1
  have ht5_s2 : t5.read (BitVec.ofNat w (2 ^ w - 13)) = BitVec.ofNat w 0 := by
    have := ht5_st 2 (by omega); simp only [staged, show (2 : ℕ) < 10 by omega, ↓reduceIte] at this
    rw [show 2 ^ w - 13 = 2 ^ w - 11 - 2 by omega, this]; simpa [staged] using ht4_hdr.2.2
  obtain ⟨t6, k6, hk6, h6, h6lo, _⟩ := restoreLow10_runs hw₀ h ω t5 pos h5r8 ht5_s0 ht5_s2
  have hfull := ((((((h1.thenDo h2).thenDo hprep).thenDo h3).thenDo hstore).thenDo h4).thenDo h5).thenDo h6
  have ht6_eq : ∀ b < 2 ^ w - 21 - M_post * Ein2, t6.read (BitVec.ofNat w b) = staged w t4 b :=
    fun b hb => (h6lo b (by omega)).trans (ht5_st b hb)
  refine ⟨t6, ((((((k1 + k2) + 4) + k3) + 4) + k4) + k5) + k6,
    by have : 4 * (M_post * Ein2) ≤ 5 * M_post * (3 + 3 * outWords.length) := by dsimp only [Ein2]; nlinarith
       dsimp only [Ein2] at hk4; omega, hfull,
    (ht6_eq 0 (by omega)).trans ht4_hdr.1,
    (ht6_eq 1 (by omega)).trans ht4_hdr.2.1,
    (ht6_eq 2 (by omega)).trans ht4_hdr.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have he4' : ∀ b < mid, staged w e4 b = staged w t3 b := fun b hb => by
      by_cases hb10 : b < 10
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [e4, e3, e2, e1]; tape_peel
      · simp only [staged, hb10, ↓reduceIte]; dsimp only [e4, e3, e2, e1]; tape_peel
    rw [ht6_eq _ (by omega), ht6_eq _ (by omega), ht6_eq _ (by omega),
      h4o _ (by omega) (Or.inl (by omega)), h4o _ (by omega) (Or.inl (by omega)),
      h4o _ (by omega) (Or.inl (by omega)),
      he4' _ (by omega), he4' _ (by omega), he4' _ (by omega)]
    exact h3pk j hj
  · intro i hi1 hi2
    rw [ht6_eq i (by omega)]
    by_cases hlt : i < Esol + 3 * outWords.length
    · exact h4z i hi1 hlt
    · rw [h4o i (by omega) (Or.inr (by omega))]
      by_cases h10 : i < 10
      · simp only [staged, h10, ↓reduceIte]; dsimp only [e4, e3, e2, e1]; tape_peel
        have h3' := h3so i (by omega) (Or.inr (by omega))
        simp only [staged, h10, ↓reduceIte] at h3'
        rw [h3']; dsimp only [p4, p3, p2, p1]; tape_peel
        rw [h2hi _ (by omega) (by omega), h1stz i (by omega) h10]; rfl
      · simp only [staged, h10, ↓reduceIte]; dsimp only [e4, e3, e2, e1]; tape_peel
        rw [h3hi i (by omega) (by omega) (by omega)]
        dsimp only [p4, p3, p2, p1]; tape_peel
        rw [h2hi i (by omega) (by omega), h1mid i (by omega) (by omega), hTail i (by omega) hi2]
  · rw [ht6_eq (mid + 2) (by omega), h4o (mid + 2) (by omega) (Or.inr (by omega))]
    simp only [staged, show ¬ mid + 2 < 10 by omega, ↓reduceIte]; dsimp only [e4, e3]; tape_peel
  · intro c hc1 hc2 hne
    rw [ht6_eq c (by omega)]
    simp only [staged, show ¬ c < 10 by omega, ↓reduceIte]
    rw [h4hi c (by omega) (by omega) (by omega)]
    dsimp only [e4, e3, e2, e1]; tape_peel
    rw [h3hi c (by omega) (by omega) (by omega)]
    dsimp only [p4, p3, p2, p1]; tape_peel
    rw [h2hi c (by omega) (by omega), h1mid c (by omega) (by omega)]
  · intro a ha
    rw [h6lo _ (by omega)]
    simp only [staged, show ¬ 2 ^ w - 1 - (20 + a) < 10 by omega, ↓reduceIte]
    exact h5zd a ha

/-- Stage 7: Restore original `(w, x)` backup to `[0 .. E₀ - 1]` and copy `post`'s output
packets `enc3(out)` immediately after it at `[E₀ .. E₀ + 3 * |enc(out)| - 1]`. -/
private def glueFinish {w₀ : ℕ} : CFrag w₀ :=
  let prep1 : CFrag w₀ := seqList
    [ ciLoad 0 9, ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 3, ciOp .add hAdd 2 9 2, ciOp .add hAdd 2 2 0 ]
  let prep2 : CFrag w₀ := seqList
    [ ciConst 1 2, ciOp .add hAdd 1 9 1, ciStore 1 3,
      ciCopy 3 0, ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2 ]
  let prep3 : CFrag w₀ := seqList
    [ ciLoad 0 9, ciConst 2 3, ciOp .add hAdd 2 9 2, ciOp .add hAdd 2 2 0,
      ciConst 3 2, ciOp .add hAdd 3 9 3, ciLoad 3 3 ]
  ((((((((saveLow10.thenDo computeMid).thenDo prep1).thenDo copyPacketsToDirect).thenDo
    prep2).thenDo copyDirectToStaged).thenDo prep3).thenDo copyDirectToStaged).thenDo
      restoreLow10)

private theorem glueFinish_runs {w₀ w E0 Ein2 : ℕ} (pubWords : List ℕ)
    (hw₀ : 20 ≤ w₀) (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool) (pos : ℕ)
    (hE0 : 3 ≤ E0) (hEin2 : 3 ≤ Ein2)
    (hBound : E0 + Ein2 + 3 * pubWords.length + 30 < 2 ^ (w - 2))
    (t : Tape (BitVec w) (BitVec w)) (orig : ℕ → BitVec w)
    (hOrigHdr : orig 0 = BitVec.ofNat w 1 ∧ orig 1 = BitVec.ofNat w w ∧ orig 2 = BitVec.ofNat w 0)
    (hHdr : t.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w 1) = BitVec.ofNat w w ∧
      t.read (BitVec.ofNat w 2) = BitVec.ofNat w 0)
    (hOut : ∀ j (hj : j < pubWords.length),
      t.read (BitVec.ofNat w (Ein2 + 3 * j)) = BitVec.ofNat w 1 ∧
      t.read (BitVec.ofNat w (Ein2 + 3 * j + 1)) = BitVec.ofNat w pubWords[j] ∧
      t.read (BitVec.ofNat w (Ein2 + 3 * j + 2)) = BitVec.ofNat w 0)
    (hTail : t.read (BitVec.ofNat w (Ein2 + 3 * pubWords.length)) = 0)
    (hMidE0 : t.read (BitVec.ofNat w (2 ^ (w - 1))) = BitVec.ofNat w E0)
    (hMidEin2 : t.read (BitVec.ofNat w (2 ^ (w - 1) + 2)) = BitVec.ofNat w Ein2)
    (hBackup : ∀ i < E0, t.read (BitVec.ofNat w (2 ^ (w - 1) + 3 + i)) = orig i) :
    ∃ t' k, k ≤ 120 * pubWords.length + 25 * E0 + 250 ∧
      (glueFinish (w₀ := w₀)).Runs h ω ⟨t, pos⟩ ⟨t', pos⟩ k ∧
      (∀ i < E0, t'.read (BitVec.ofNat w i) = orig i) ∧
      (∀ j (hj : j < pubWords.length),
        t'.read (BitVec.ofNat w (E0 + 3 * j)) = BitVec.ofNat w 1 ∧
        t'.read (BitVec.ofNat w (E0 + 3 * j + 1)) = BitVec.ofNat w pubWords[j] ∧
        t'.read (BitVec.ofNat w (E0 + 3 * j + 2)) = BitVec.ofNat w 0) := by
  have hw20 : 20 ≤ w := le_trans hw₀ h
  have hpow2 : 2 ^ (w - 2) * 2 = 2 ^ (w - 1) := by rw [← Nat.pow_succ]; congr 1; omega
  have hpow1 : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hq : 250 ≤ 2 ^ (w - 2) := le_trans (by decide : 250 ≤ 2 ^ 18)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hsm : ∀ n < 100, n < 2 ^ w₀ := fun _ hn => small_lt_w0 hw₀ hn
  let mid := 2 ^ (w - 1)
  let Lout := 3 * pubWords.length
  obtain ⟨t1, k1, hk1, h1, h1r8, h1sv, _, _, _, h1mid⟩ :=
    saveLow10_runs hw₀ h ω t pos hHdr.1 hHdr.2.1 hHdr.2.2
  obtain ⟨t2, k2, hk2, h2, h2r8, h2r9, h2hi⟩ := computeMid_runs hw₀ h ω t1 pos h1r8
  have ht2_m : ∀ c, 10 ≤ c → c < 2 ^ w - 20 → t2.read (BitVec.ofNat w c) = t.read (BitVec.ofNat w c) :=
    fun c hc1 hc2 => (h2hi c hc1 (by omega)).trans (h1mid c hc1 hc2)
  let p1 := t2.write (BitVec.ofNat w 0) (BitVec.ofNat w E0)
  let p2 := p1.write (BitVec.ofNat w 1) (BitVec.ofNat w 2)
  let p3 := p2.write (BitVec.ofNat w 1) (BitVec.ofNat w (mid + 2))
  let p4 := p3.write (BitVec.ofNat w 1) (BitVec.ofNat w Ein2)
  let p5 := p4.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let p6 := p5.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3))
  let p7 := p6.write (BitVec.ofNat w 2) (BitVec.ofNat w (mid + 3 + E0))
  have hp1 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 0 9)) ⟨t2, pos⟩ = (some true, ⟨p1, pos⟩) := by
    rw [exec_load h (hsm 0 (by omega)) (hsm 9 (by omega)), h2r9, ht2_m mid (by omega) (by omega), hMidE0]
  have hp2 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 1 2)) ⟨p1, pos⟩ = (some true, ⟨p2, pos⟩) :=
    exec_const h (hsm 1 (by omega)) (hsm 2 (by omega)) _ _ _
  have hp3 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 1 9 1)) ⟨p2, pos⟩ = (some true, ⟨p3, pos⟩) := by
    rw [exec_op hAdd h (hsm 1 (by omega)) (hsm 9 (by omega)) (hsm 1 (by omega))]
    dsimp only [p3, p2, p1]; tape_peel; rw [h2r9, bv_add]
  have hp4 : (cSem w ω).exec (liftCInstr h (ciLoad (w₀ := w₀) 1 1)) ⟨p3, pos⟩ = (some true, ⟨p4, pos⟩) := by
    rw [exec_load h (hsm 1 (by omega)) (hsm 1 (by omega))]
    dsimp only [p4, p3, p2, p1]; tape_peel; rw [ht2_m (mid + 2) (by omega) (by omega), hMidEin2]
  have hp5 : (cSem w ω).exec (liftCInstr h (ciConst (w₀ := w₀) 2 3)) ⟨p4, pos⟩ = (some true, ⟨p5, pos⟩) :=
    exec_const h (hsm 2 (by omega)) (hsm 3 (by omega)) _ _ _
  have hp6 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 9 2)) ⟨p5, pos⟩ = (some true, ⟨p6, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 9 (by omega)) (hsm 2 (by omega))]
    dsimp only [p6, p5, p4, p3, p2, p1]; tape_peel; rw [h2r9, bv_add]
  have hp7 : (cSem w ω).exec (liftCInstr h (ciOp (w₀ := w₀) .add hAdd 2 2 0)) ⟨p6, pos⟩ = (some true, ⟨p7, pos⟩) := by
    rw [exec_op hAdd h (hsm 2 (by omega)) (hsm 2 (by omega)) (hsm 0 (by omega))]
    dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel; rw [bv_add]
  have hprep1 : (seqList (w₀ := w₀) [ciLoad 0 9, ciConst 1 2, ciOp .add hAdd 1 9 1, ciLoad 1 1,
      ciConst 2 3, ciOp .add hAdd 2 9 2, ciOp .add hAdd 2 2 0]).Runs h ω ⟨t2, pos⟩ ⟨p7, pos⟩ 7 :=
    runs_seqCons hp1 <| runs_seqCons hp2 <| runs_seqCons hp3 <| runs_seqCons hp4 <|
      runs_seqCons hp5 <| runs_seqCons hp6 <| runs_seqCons hp7 (runs_seqNil _)
  have hp7_sv : ∀ a < 2 ^ w - 20, saved w p7 a = t.read (BitVec.ofNat w a) := by
    intro a ha; by_cases ha10 : a < 10
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel
      rw [h2hi _ (by omega) (by omega), h1sv a ha10]
    · simp only [saved, ha10, ↓reduceIte]; dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel
      exact ht2_m a (by omega) ha
  obtain ⟨t3, k3, hk3, h3, h3r0, _, _, h3r3, h3r8, h3r9, h3pk, _, h3hi⟩ :=
    copyPacketsToDirect_runs (src := Ein2) (dstD := mid + 3 + E0) pubWords hw₀ h ω
      (by omega) (by omega) (by omega) p7 pos
      (by dsimp only [p7, p6, p5, p4]; tape_peel)
      (by dsimp only [p7]; tape_peel)
      (by dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel; exact h2r8)
      (fun j hj => by rw [hp7_sv _ (by omega), hp7_sv _ (by omega)]; exact ⟨(hOut j hj).1, (hOut j hj).2.1⟩)
      (by rw [hp7_sv _ (by omega), hTail]; rfl)
  have ht3_r0 : t3.read (BitVec.ofNat w 0) = BitVec.ofNat w E0 := by
    rw [h3r0]; dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel
  have ht3_r9 : t3.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h3r9]; dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel; exact h2r9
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
      ciCopy 3 0, ciConst 0 0, ciConst 2 3, ciOp .add hAdd 2 9 2]).Runs h ω ⟨t3, pos⟩ ⟨q7, pos⟩ 7 :=
    runs_seqCons hq1 <| runs_seqCons hq2 <| runs_seqCons hq3 <| runs_seqCons hq4 <|
      runs_seqCons hq5 <| runs_seqCons hq6 <| runs_seqCons hq7 (runs_seqNil _)
  obtain ⟨t4, k4, hk4, h4, _, _, _, h4r8, h4r9, h4cp, h4co, h4hi⟩ :=
    copyDirectToStaged_runs (srcBase := mid + 3) (dstBase := 0) (count := E0) hw₀ h ω
      (by omega) (by omega) (by omega) q7 pos
      (by dsimp only [q7, q6, q5]; tape_peel)
      (by dsimp only [q7]; tape_peel)
      (by dsimp only [q7, q6, q5, q4]; tape_peel)
      (by dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel; exact h3r8)
  have ht4_r9 : t4.read (BitVec.ofNat w 9) = BitVec.ofNat w mid := by
    rw [h4r9]; dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel; exact ht3_r9
  have hq7_bk : ∀ i < E0, q7.read (BitVec.ofNat w (mid + 3 + i)) = orig i := by
    intro i hi; dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel
    rw [h3hi _ (by omega) (by omega) (Or.inl (by omega))]
    dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel
    rw [ht2_m _ (by omega) (by omega), hBackup i hi]
  have ht4_E0 : t4.read (BitVec.ofNat w mid) = BitVec.ofNat w E0 := by
    have hst := h4co mid (by omega) (Or.inr (by omega))
    simp only [staged, show ¬ mid < 10 by omega, ↓reduceIte] at hst
    rw [hst]; dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel
    rw [h3hi mid (by omega) (by omega) (Or.inl (by omega))]
    dsimp only [p7, p6, p5, p4, p3, p2, p1]; tape_peel; rw [ht2_m mid (by omega) (by omega), hMidE0]
  have ht4_Lout : t4.read (BitVec.ofNat w (mid + 2)) = BitVec.ofNat w Lout := by
    have hst := h4co (mid + 2) (by omega) (Or.inr (by omega))
    simp only [staged, show ¬ mid + 2 < 10 by omega, ↓reduceIte] at hst
    rw [hst]; dsimp only [q7, q6, q5, q4, q3]; tape_peel
  -- prep3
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
  have hfull := (((((((h1.thenDo h2).thenDo hprep1).thenDo h3).thenDo hprep2).thenDo h4).thenDo
    hprep3).thenDo h5).thenDo h6
  refine ⟨t6, (((((((k1 + k2) + 7) + k3) + 7) + k4) + 7) + k5) + k6,
    by dsimp only [Lout] at hk5; omega, hfull, fun i hi => (h6lo i (by omega)).trans (ht5_orig i hi), ?_⟩
  intro j hj
  have hread_r7 : ∀ d < 3, r7.read (BitVec.ofNat w (mid + 3 + E0 + (3 * j + d))) =
      t3.read (BitVec.ofNat w (mid + 3 + E0 + (3 * j + d))) := by
    intro d hd
    dsimp only [r7, r6, r5, r4, r3, r2, r1]; tape_peel
    rw [h4hi _ (by omega) (by omega)]
    dsimp only [q7, q6, q5, q4, q3, q2, q1]; tape_peel
  obtain ⟨o0, o1, o2⟩ := h3pk j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [h6lo _ (by omega), h5cp (3 * j) (by omega)]
    simpa [Nat.add_zero] using (hread_r7 0 (by omega)).trans (by simpa [Nat.add_zero] using o0)
  · rw [h6lo _ (by omega), show E0 + 3 * j + 1 = E0 + (3 * j + 1) by omega, h5cp (3 * j + 1) (by omega)]
    exact (hread_r7 1 (by omega)).trans (by rw [← Nat.add_assoc]; exact o1)
  · rw [h6lo _ (by omega), show E0 + 3 * j + 2 = E0 + (3 * j + 2) by omega, h5cp (3 * j + 2) (by omega)]
    exact (hread_r7 2 (by omega)).trans (by rw [← Nat.add_assoc]; exact o2)

/-! ## 5. End-to-End Compilation to `tdWordRAM.withChannel` & Randomized Solvability -/

/-- Uniform scale lemma: a single multiple of `Nat.log 2 m + 1` makes `C * (m + 2)^d < 2^(w - 3)`. -/
theorem oneScaleShift (C d : ℕ) :
    ∃ scale : ℕ, ∀ m w : ℕ, 20 ≤ w → scale * (Nat.log 2 m + 1) ≤ w →
      C * (m + 2) ^ d < 2 ^ (w - 3) := by
  let L := Nat.log 2 C + 1
  refine ⟨L + 2 * d + 4, fun m w hw20 hw => ?_⟩
  let b := Nat.log 2 m + 1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hm : m < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) m
  have hbase : m + 2 ≤ 2 ^ (2 * b) := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ 2 * b by omega)
    rw [Nat.pow_succ] at hp; omega
  have hexp : L + 2 * b * d ≤ w - 3 := by
    change (L + 2 * d + 4) * b ≤ w at hw
    have hmul : (L + 2 * d + 4) * b = L * b + 2 * d * b + 4 * b := by ring
    have hL : L ≤ L * b := Nat.le_mul_of_pos_right L hb
    have hdb : 2 * d * b = 2 * b * d := by ring
    omega
  calc
    C * (m + 2) ^ d < 2 ^ L * (m + 2) ^ d :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) C) (Nat.pow_pos (by omega))
    _ ≤ 2 ^ L * (2 ^ (2 * b)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ ≤ 2 ^ (w - 3) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp

theorem run_nat_stage {w₀ w W maxMem maxTape : ℕ} (h : w₀ ≤ w) (ω : ℕ → ℕ → Bool)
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
    (hMem0 : ∀ a < maxMem, pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0) :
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
  have hPtTape : ∀ i < maxTape, pt0.read (BitVec.ofNat w i) = BitVec.ofNat w (initTape i) :=
    fun i _ => by simp [initTape]
  obtain ⟨_, hF, hframe⟩ := compileBlock_wfFrame prog hwf
  have hMem0' : compileNatMaxMem bp kb0 ≤ maxMem :=
    (by unfold compileNatMaxMem; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hkb_le) _ :
      compileNatMaxMem bp kb0 ≤ compileNatMaxMem bp kb).trans hMem
  obtain ⟨nf, kn, nr, hkn, _, hpre, hpost, htail⟩ :=
    compileNat_sound bp hF hframe (compileBlock_targets_lt prog hwf)
      (compileBlock_retTable_lt prog) hW1 br initTape hInitPkt hW
      (by omega : maxMem ≤ 2 ^ w) (by omega : maxTape ≤ 2 ^ w) hConst hMem0' (by omega)
  obtain ⟨steps, ptF, hsteps, hrun, hfinal, hframeMid⟩ :=
    compileProgram_sound_frame chanOps np hsup (le_trans hw₀ h) (by omega) (hW1.trans hW) le_rfl
      hBound initTape hInitHdr pt0 hPtTape (fun _ h1 h2 => by omega) hMem0 nr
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

/-- Static word width of the 7-stage channel pipeline. -/
def pipelineWidth (pre solver post : Prog) (M_pre M_post : ℕ) : ℕ :=
  max 20 (max (natProgWidth (compileNat (compileBlock pre)))
    (max (natProgWidth (compileNat (compileBlock solver)))
      (max (natProgWidth (compileNat (compileBlock post)))
        (Nat.log 2 (max M_pre M_post + 64) + 2))))

theorem pipelineWidth_ge_20 (pre solver post : Prog) (M_pre M_post : ℕ) :
    20 ≤ pipelineWidth pre solver post M_pre M_post := le_max_left _ _

theorem pipelineWidth_pre_le (pre solver post : Prog) (M_pre M_post : ℕ) :
    natProgWidth (compileNat (compileBlock pre)) ≤ pipelineWidth pre solver post M_pre M_post :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem pipelineWidth_sol_le (pre solver post : Prog) (M_pre M_post : ℕ) :
    natProgWidth (compileNat (compileBlock solver)) ≤ pipelineWidth pre solver post M_pre M_post :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)

theorem pipelineWidth_post_le (pre solver post : Prog) (M_pre M_post : ℕ) :
    natProgWidth (compileNat (compileBlock post)) ≤ pipelineWidth pre solver post M_pre M_post :=
  le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    (le_max_right _ _)

theorem pipelineWidth_MPre_lt (pre solver post : Prog) (M_pre M_post : ℕ) :
    M_pre < 2 ^ pipelineWidth pre solver post M_pre M_post := by
  have h1 : max M_pre M_post + 64 < 2 ^ (Nat.log 2 (max M_pre M_post + 64) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have h2 : Nat.log 2 (max M_pre M_post + 64) + 1 ≤ pipelineWidth pre solver post M_pre M_post := by
    have : Nat.log 2 (max M_pre M_post + 64) + 2 ≤ pipelineWidth pre solver post M_pre M_post :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    omega
  exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) h2)

theorem pipelineWidth_MPost_lt (pre solver post : Prog) (M_pre M_post : ℕ) :
    M_post < 2 ^ pipelineWidth pre solver post M_pre M_post := by
  have h1 : max M_pre M_post + 64 < 2 ^ (Nat.log 2 (max M_pre M_post + 64) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have h2 : Nat.log 2 (max M_pre M_post + 64) + 1 ≤ pipelineWidth pre solver post M_pre M_post := by
    have : Nat.log 2 (max M_pre M_post + 64) + 2 ≤ pipelineWidth pre solver post M_pre M_post :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    omega
  exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) h2)

attribute [irreducible] pipelineWidth

theorem nat_pow_succ_sub {w k : ℕ} (h : k + 1 ≤ w) :
    2 ^ (w - (k + 1)) * 2 = 2 ^ (w - k) := by
  rw [← Nat.pow_succ]; congr 1; omega

/-- The assembled 7-stage `CFrag` for `pre` → receive `r` bits → `solver` → `post`. -/
def pipelineFrag (pre solver post : Prog)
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
  ((((((glueBackup (w₀ := w₀)).thenDo (CFrag.ofNatProg _ hPre hwPre)).thenDo
    (gluePrepSolver (w₀ := w₀) M_pre)).thenDo (CFrag.ofNatProg _ hSol hwSol)).thenDo
      (gluePrepPost (w₀ := w₀) M_post)).thenDo (CFrag.ofNatProg _ hPost hwPost)).thenDo
        (glueFinish (w₀ := w₀))

theorem encode_list_nat (l : List ℕ) :
    Code.encode (Value := ℕ) l = l.length :: l := by
  change [l.length] ++ l.flatMap (fun x => [x]) = l.length :: l
  simp

theorem channel_status_of_halts {PC Input Output : Type*} [Fintype PC]
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [Code Output ℕ] [∀ w, Code Output (BitVec w)]
    {w₀ : ℕ} (P : Program PC (CInstr w₀) Bool) (scale : ℕ) (x : Input) (ω : ℕ → ℕ → Bool)
    {w steps : ℕ} {sF : Program.State PC (CMem w)}
    (hw : (TDAlgorithm.mk w₀ P (fun i => scale * TDMachine.logInputSize i) :
      TDAlgorithm CInstr PC Input Output).wordSize x = w)
    (hge : w₀ ≤ w)
    (hH : (P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).run
      (cSem w ω) steps ⟨P.init, ⟨TapeBridge.initial w x, 0⟩⟩ = .halted sF) :
    let alg : TDAlgorithm CInstr PC Input Output :=
      ⟨w₀, P, fun i => scale * TDMachine.logInputSize i⟩
    (Runnable.run alg TDWordRAM.withDivision.withWordChannel).status (x, ω) steps =
      .halted (ω, ⟨w, sF⟩) := by
  subst hw
  exact congrArg (fun s => Status.map (fun st => (ω, st))
    (Status.map (fun st => Sigma.mk (β := fun w' => Program.State PC (CMem w')) _ st) s)) hH

theorem channel_det_of_halts {PC Input Output : Type*} [Fintype PC]
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [Code Output ℕ] [∀ w, Code Output (BitVec w)]
    {w₀ : ℕ} (P : Program PC (CInstr w₀) Bool) (scale : ℕ) (x : Input) (ω : ℕ → ℕ → Bool)
    {w steps steps' : ℕ} {sF : Program.State PC (CMem w)}
    (hw : (TDAlgorithm.mk w₀ P (fun i => scale * TDMachine.logInputSize i) :
      TDAlgorithm CInstr PC Input Output).wordSize x = w)
    (hge : w₀ ≤ w)
    (hH : (P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).run
      (cSem w ω) steps ⟨P.init, ⟨TapeBridge.initial w x, 0⟩⟩ = .halted sF)
    {st' : (ℕ → ℕ → Bool) × Σ w', Program.State PC (CMem w')}
    (hst' : let alg : TDAlgorithm CInstr PC Input Output :=
        ⟨w₀, P, fun i => scale * TDMachine.logInputSize i⟩
      (Runnable.run alg TDWordRAM.withDivision.withWordChannel).status (x, ω) steps' = .halted st') :
    st' = (ω, ⟨w, sF⟩) := by
  subst hw
  change Status.map (fun st => (ω, st)) (Status.map (fun st => Sigma.mk (β := fun w' =>
      Program.State PC (CMem w')) _ st)
    ((P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).run
      (cSem _ ω) steps' ⟨P.init, ⟨TapeBridge.initial _ x, 0⟩⟩)) = .halted st' at hst'
  cases hr' : (P.map ((TDWordRAM.withDivision.withWordChannel.on ω).lift hge)).run
      (cSem _ ω) steps' ⟨P.init, ⟨TapeBridge.initial _ x, 0⟩⟩ with
  | running _ => rw [hr'] at hst'; cases hst'
  | halted s' =>
    rw [hr'] at hst'; simp only [Status.map, Status.halted.injEq] at hst'
    have hm1 := CFrag.run_halted_mono hr' (le_max_left steps' steps)
    have hm2 := CFrag.run_halted_mono hH (le_max_right steps' steps)
    rw [hm1] at hm2; injection hm2 with hs; rw [← hst', hs]

theorem tdAlg_wordSize_eq {PC Input Output : Type*} [Fintype PC] [Code Input ℕ]
    (w₀ : ℕ) (P : Program PC (CInstr w₀) Bool) (scale : ℕ) (x : Input) :
    (TDAlgorithm.mk w₀ P (fun i => scale * TDMachine.logInputSize i) :
      TDAlgorithm CInstr PC Input Output).wordSize x =
    max w₀ (scale * TDMachine.logInputSize x) := rfl

theorem le_two_pow_half {w : ℕ} (hw : 20 ≤ w) : w ≤ 2 ^ (w / 2) := by
  have hk : ∀ k, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h3 : 3 ≤ k
      · have := ih h3; rw [Nat.pow_succ]; omega
      · have : k = 2 := by omega
        subst this; decide
  have := hk (w / 2) (by omega)
  omega

set_option maxHeartbeats 1200000 in
-- Large 7-stage end-to-end pipeline assembly proof
/-- **Master Randomized Channel Compilation Theorem.**
Compiles a 3-stage `AlgoIR` pipeline (`pre`, `solver`, `post`) into a single program on
`tdWordRAM.withChannel chanOps` that halts within `C * budget x` steps on every `(x, ω)`
and outputs `pubOut x (extractBits (r x) ω)`. -/
theorem compileChannel_sound
    {Input InnerIn InnerOut Output : Type*}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [WordCodeCompat Input]
    [Code InnerIn ℕ] [∀ w, Code InnerIn (BitVec w)] [WordCodeCompat InnerIn]
    [Code InnerOut ℕ] [∀ w, Code InnerOut (BitVec w)] [WordCodeCompat InnerOut]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)] [WordCodeCompat Output]
    (pre solver post : Prog)
    (hwfPre : pre.wf) (hwfSol : solver.wf) (hwfPost : post.wf)
    (r : Input → ℕ) (innerIn : Input → InnerIn)
    (innerOut : ∀ x, (Fin (r x) → Fin 2) → InnerOut)
    (pubOut : ∀ x, (Fin (r x) → Fin 2) → Output)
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
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x) :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (width : ℕ)
      (program : Program PC (CInstr width) Bool) (scale : ℕ),
      let alg : TDAlgorithm CInstr PC Input Output :=
        ⟨width, program, fun x => scale * TDMachine.logInputSize x⟩
      let trace := Runnable.run alg TDWordRAM.withDivision.withWordChannel
      ∀ x ω,
        trace.HaltsWithin (x, ω) (C * budget x) ∧
        (∀ y, trace.Outputs (x, ω) y ↔ y = pubOut x (extractBits (r x) ω)) := by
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
  let MPre := compileNatMemSlope bpPre * (APre * cPre + 1) + compileNatMemConst bpPre + 2
  let MPost := compileNatMemSlope bpPost * (APost * cPost + 1) + compileNatMemConst bpPost + 2
  let w₀ := pipelineWidth pre solver post MPre MPost
  let frag := pipelineFrag pre solver post hSupPre hSupSol hSupPost MPre MPost
  have hw₀20 : 20 ≤ w₀ := pipelineWidth_ge_20 pre solver post MPre MPost
  have hMPre_lt : MPre < 2 ^ w₀ := pipelineWidth_MPre_lt pre solver post MPre MPost
  have hMPost_lt : MPost < 2 ^ w₀ := pipelineWidth_MPost_lt pre solver post MPre MPost
  obtain ⟨Cp, dp, hPoly⟩ := hPoly
  -- Choose uniform `scale` dominating every space/value bound in all 7 stages by `< 2 ^ (w - 3)`.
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
  let Ctot := 2100 + 20 * w₀ + 20 * scale + 5 * MPre * (w₀ + scale) +
    (C_pre + 500 + 20 * MPre) * (cPre + 2) +
    2 * C_sol + (C_post + 500 + 20 * MPost) * (2 * cPost + 2)
  refine ⟨Ctot, Option frag.PC, inferInstance, w₀, frag.toProgram, scale, ?_⟩
  change ∀ x ω,
    (Runnable.run alg TDWordRAM.withDivision.withWordChannel).HaltsWithin (x, ω) (Ctot * budget x) ∧
    (∀ y, (Runnable.run alg TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) y ↔
      y = pubOut x (extractBits (r x) ω))
  intro x ω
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
  -- Extract the 3 source executions
  let bits := extractBits (r x) ω
  obtain ⟨stPre, kPre, hexPre, hkPre, hPreIn, hPreOut⟩ := hPreExec x
  obtain ⟨stSol, kSol, hexSol, hkSol, hSolIn, hSolOut⟩ := hSolExec x bits
  obtain ⟨stPost, kPost, hexPost, hkPost, hPostIn, hPostOut⟩ := hPostExec x bits
  let inWords := Code.encode (Value := ℕ) (innerIn x)
  let bitsList := List.ofFn fun i : Fin (r x) => (bits i).val
  let solInWords := Code.encode (Value := ℕ) (innerIn x, bitsList)
  let outWords := Code.encode (Value := ℕ) (innerOut x bits)
  let pubWords := Code.encode (Value := ℕ) (pubOut x bits)
  have hPreOut_eq : Code.encode (Value := ℕ) (r x, innerIn x) = r x :: inWords := rfl
  have hSolIn_eq : solInWords = inWords ++ (r x :: bitsList) := by
    change inWords ++ Code.encode (Value := ℕ) bitsList = _
    rw [encode_list_nat]
    simp [bitsList]
  have hInWordsLen : inWords.length ≤ TPre x := by
    have h1 := hexPre.outStream_le; rw [hPreOut, hPreOut_eq] at h1
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1; omega
  have hOutWordsLen : outWords.length ≤ TSol x := by
    have h1 := hexSol.outStream_le; rw [hSolOut] at h1
    simp only [List.length_nil, Nat.zero_add] at h1; exact h1.trans hkSol
  have hPubWordsLen : pubWords.length ≤ cPost * (outWords.length + 1) := by
    have h1 := hexPost.outStream_le; rw [hPostOut] at h1
    simp only [List.length_nil, Nat.zero_add] at h1; exact h1.trans hkPost
  -- Value bounds < 2^w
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
  have hInLt : ∀ v ∈ inWords, v < 2 ^ w := fun v hv => by
    have : v ∈ stPre.outStream := by rw [hPreOut, hPreOut_eq]; exact List.mem_cons_of_mem _ hv
    exact (hexPre.outputBound (by simp) v this).trans_le hWPreW
  have hSolInLt : ∀ v ∈ solInWords, v < 2 ^ w := fun v hv => by
    rw [hSolIn_eq, List.mem_append, List.mem_cons] at hv
    rcases hv with hv | rfl | hv
    · exact hInLt v hv
    · nlinarith only [hPolyN, hCpN_lt, h2w3_lt]
    · simp only [bitsList, List.mem_ofFn] at hv
      obtain ⟨i, rfl⟩ := hv
      have := (bits i).isLt
      have : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
      omega
  have hOutLt : ∀ v ∈ outWords, v < 2 ^ w := fun v hv => by
    have : v ∈ stSol.outStream := by rw [hSolOut]; exact hv
    exact (hexSol.outputBound (by simp) v this).trans_le hWSolW
  have hPubLt : ∀ v ∈ pubWords, v < 2 ^ w := fun v hv => by
    have : v ∈ stPost.outStream := by rw [hPostOut]; exact hv
    exact (hexPost.outputBound (by simp) v this).trans_le hWPostW
  -- Initial physical tape
  let pt0 := TapeBridge.initial w x
  let E0 := 3 + 3 * (Code.encode (Value := ℕ) x).length
  have hE0_lt2 : E0 + 20 < 2 ^ (w - 2) := by
    have h1 : E0 ≤ 6 * N := hE0_le
    nlinarith only [h1, hB_K, hN1, hBigW2]
  obtain ⟨tInit, hInitHdr, hInitPkts, hPt0Lo, hPt0Hi⟩ :=
    TapeBridge.prepare x (by omega) hxLt (le_refl E0) (by nlinarith only [hE0_lt2, hpow2, hpow1])
  -- Stage 1: glueBackup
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
  obtain ⟨t1, k1, hk1, hR1, ht1_lo, ht1_z, ht1_midE0, ht1_midW, ht1_bk, ht1_hi0⟩ :=
    glueBackup_runs xs0 hw₀20 hw_ge_w0 ω (by simp [xs0]) rfl (by rw [hxs0_len]; exact hE0_lt2) pt0 0
      hPt0_pkts (fun i hi1 hi2 => hPt0Hi i (by omega) hi2)
  rw [hxs0_len] at ht1_lo ht1_z ht1_midE0 ht1_bk ht1_hi0
  -- Stage 2: ofNatProg pre
  let kbPre := APre * kPre + 1
  let maxTapePre := max 20 (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * kbPre + 3 * kPre + 4)
  let maxMemPre := compileNatMaxMem bpPre kbPre
  let zCnt := E0 + if r x = 0 then 0 else w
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
    dsimp only [maxMemPre, compileNatMaxMem, MPre]
    nlinarith only [hm1, hE0_pos]
  have hBigW2_mul : 200 * Bspace * N * w < 2 ^ (w - 2) := by omega
  have hzCnt_le : zCnt ≤ 7 * (N * w) := by
    have h1 : E0 ≤ 6 * N := hE0_le
    have h2 : 6 * N ≤ 6 * (N * w) := by nlinarith only [hw20, hN1]
    have h3 : w ≤ N * w := Nat.le_mul_of_pos_left w hN1
    dsimp only [zCnt]; split_ifs <;> omega
  have hPre_space : maxTapePre + maxMemPre + 64 < 2 ^ (w - 2) := by
    have hkp : kPre ≤ cPre * (3 * N) := hkPre.trans hTPre_le
    have h1 : kbPre ≤ APre * (cPre * (3 * N)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left APre hkp) 1
    have h2_max : maxTapePre ≤ 20 + (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * kbPre + 3 * kPre + 4) :=
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    have h3 : maxMemPre ≤ MPre * (7 * (N * w)) :=
      (Nat.le_of_lt hmaxMemPre_le).trans (Nat.mul_le_mul_left MPre hzCnt_le)
    have hprod : 3 * (APre * (cPre * (3 * N))) + 3 * (cPre * (3 * N)) + MPre * (7 * (N * w)) ≤
        ((cPre + 1) * (APre + 1) * 20 + MPre * 20) * (N * w) := by
      have ha : 3 * (APre * (cPre * (3 * N))) + 3 * (cPre * (3 * N)) + MPre * (7 * (N * w)) =
          9 * (cPre * APre * N) + 9 * (cPre * N) + 7 * (MPre * (N * w)) := by ring
      have hb : ((cPre + 1) * (APre + 1) * 20 + MPre * 20) * (N * w) =
          20 * (cPre * APre * (N * w)) + 20 * (cPre * (N * w)) + 20 * (APre * (N * w)) +
          20 * (N * w) + 20 * (MPre * (N * w)) := by ring
      have hw1 : 1 ≤ w := by omega
      have hNle : N ≤ N * w := Nat.le_mul_of_pos_right N hw1
      have hc1 : cPre * APre * N ≤ cPre * APre * (N * w) := Nat.mul_le_mul_left _ hNle
      have hc2 : cPre * N ≤ cPre * (N * w) := Nat.mul_le_mul_left _ hNle
      rw [ha, hb]; omega
    have hNw_pos : 1 ≤ N * w := Nat.mul_pos hN1 (by omega)
    have hB_pre_nw : 100 * (N * w) + ((cPre + 1) * (APre + 1) * 20 + MPre * 20) * (N * w) ≤
        Bspace * (N * w) := by
      have hB_pre' : 100 + ((cPre + 1) * (APre + 1) * 20 + MPre * 20) ≤ Bspace := by
        rw [← Nat.add_assoc]; exact hB_pre
      have h1' := Nat.mul_le_mul_right (N * w) hB_pre'
      rw [Nat.add_mul] at h1'
      exact h1'
    have hB_eq : 200 * Bspace * N * w = 200 * (Bspace * (N * w)) := by ring
    have hE0_nw : 3 + 3 * (Code.encode (Value := ℕ) x).length ≤ 6 * (N * w) := by
      have hNle : N ≤ N * w := Nat.le_mul_of_pos_right N (by omega)
      linarith only [hE0_le, hNle]
    linarith only [hkp, h1, h2_max, h3, hprod, hNw_pos, hB_pre_nw, hB_eq, hE0_nw, hBigW2_mul]
  have hwPre_le : natProgWidth (compileNat bpPre) ≤ w₀ :=
    pipelineWidth_pre_le pre solver post MPre MPost
  obtain ⟨t2, k2, hk2, hR2, ht2_pre, ht2_out, ht2_z, ht2_mid⟩ :=
    run_nat_stage (w₀ := w₀) (maxMem := maxMemPre) (maxTape := maxTapePre) hw_ge_w0 ω pre hwfPre
      hSupPre hwPre_le (hWPre1 x) hWPreW
      hexPre hPreIn (hPreOut.trans hPreOut_eq) (kb := kbPre) rfl (le_max_right _ _) (le_max_left _ _) le_rfl
      (by nlinarith only [hK_pre, hB_K, hN1, hBigW]) (by omega) t1 0
      ⟨(ht1_lo 0 (by omega)).trans hPt0_0.1,
       (ht1_lo 1 (by omega)).trans hPt0_0.2.1,
       (ht1_lo 2 (by omega)).trans hPt0_0.2.2⟩
      (fun i hi => by
        have hp := hPt0_pkts (i + 1) (by dsimp only [xs0]; simp; omega)
        have hidx : 3 * (i + 1) = 3 + 3 * i := by omega
        simp only [xs0, List.getElem_cons_succ, hidx] at hp
        rw [ht1_lo _ (by omega), ht1_lo _ (by omega), ht1_lo _ (by omega)]
        exact hp)
      hxLt (fun i hi1 hi2 => ht1_z i hi1 (by omega))
      (fun a ha => ht1_hi0 _ (by omega) (by omega))
  -- Stage 3: gluePrepSolver
  have hMPreB : MPre * zCnt + 30 < 2 ^ (w - 2) := by
    have h1 : MPre * zCnt ≤ MPre * (7 * (N * w)) := Nat.mul_le_mul_left MPre hzCnt_le
    have hNw_pos : 1 ≤ N * w := Nat.mul_pos hN1 (by omega)
    have h2 : 100 * (N * w) + MPre * (7 * (N * w)) ≤ Bspace * (N * w) := by
      have h' := Nat.mul_le_mul_right (N * w) hB_mpre
      rw [Nat.add_mul] at h'
      have hcomm : MPre * (7 * (N * w)) = 7 * (MPre * (N * w)) := by ring
      have hcomm2 : MPre * 20 * (N * w) = 20 * (MPre * (N * w)) := by ring
      omega
    have hB_eq : 200 * Bspace * N * w = 200 * (Bspace * (N * w)) := by ring
    omega
  have hSol_bnd : E0 + 3 + 3 * inWords.length + 3 + 3 * r x + 30 < 2 ^ (w - 2) := by
    have hE0_le' : E0 ≤ 6 * N := hE0_le
    nlinarith only [hE0_le', hInWordsLen, hTPre_le, hPolyN, hB_solBnd, hN1, hBigW2]
  obtain ⟨t3, k3, hk3, hR3, ht3_0, ht3_1, ht3_2, ht3_in, ht3_z, ht3_midEsol, ht3_midP, ht3_zd, ht3_zkeep⟩ :=
    gluePrepSolver_runs (M_pre := MPre) (E0 := E0) (r := r x) inWords hw₀20 hw_ge_w0 ω
      hMPre_lt (by omega) hSol_bnd hMPreB t2
      ⟨(ht2_pre 0 (by omega)).trans ((ht1_lo 0 (by omega)).trans hPt0_0.1),
       (ht2_pre 1 (by omega)).trans ((ht1_lo 1 (by omega)).trans hPt0_0.2.1),
       (ht2_pre 2 (by omega)).trans ((ht1_lo 2 (by omega)).trans hPt0_0.2.2)⟩
      (by have h0 := ht2_out 0 (by simp); simpa only [E0, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using h0)
      (fun j hj => by
        have h1 := ht2_out (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h1
        have hidx : E0 + 3 + 3 * j = 3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * (j + 1) := by dsimp only [E0]; omega
        rw [hidx]; exact h1)
      (fun i hi1 hi2 => by
        by_cases hlt : i < maxTapePre
        · exact ht2_z i (by simp only [List.length_cons]; dsimp only [E0] at hi1; omega) hlt
        · rw [ht2_mid i (by omega) (by omega) (by omega)]
          exact ht1_z i (by omega) hi2)
      (by rw [ht2_mid (2 ^ (w - 1)) (by omega) (by omega) (by omega)]; exact ht1_midE0)
  -- Stage 4: ofNatProg solver
  let Esol := 3 + 3 * inWords.length + 3 + 3 * r x
  have hEsol_eq : 3 + 3 * solInWords.length = Esol := by
    rw [hSolIn_eq]; simp [Esol, bitsList]; omega
  let kbSol := ASol * kSol + 1
  let maxTapeSol := max 20 (3 + 3 * solInWords.length + 3 * kbSol + 3 * kSol + 4)
  let maxMemSol := compileNatMaxMem bpSol kbSol
  have hSol_space : maxTapeSol + maxMemSol + 64 < 2 ^ (w - 2) := by
    have hkSol_N : kSol ≤ Cp * N := hkSol.trans (by omega)
    have h1 : kbSol ≤ ASol * (Cp * N) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left ASol hkSol_N) 1
    have h2 : maxMemSol ≤ (compileNatMemSlope bpSol * (ASol * Cp + 1) + compileNatMemConst bpSol + 1) * N := by
      dsimp only [maxMemSol, compileNatMaxMem]
      have hm : compileNatMemSlope bpSol * kbSol ≤ compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) :=
        Nat.mul_le_mul_left _ h1
      have hmul : compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) ≤
          compileNatMemSlope bpSol * (ASol * Cp + 1) * N := by
        have hmul1 : compileNatMemSlope bpSol * (ASol * (Cp * N) + 1) =
            compileNatMemSlope bpSol * ASol * Cp * N + compileNatMemSlope bpSol := by ring
        have hmul2 : compileNatMemSlope bpSol * (ASol * Cp + 1) * N =
            compileNatMemSlope bpSol * ASol * Cp * N + compileNatMemSlope bpSol * N := by ring
        rw [hmul1, hmul2]; nlinarith only [hN1]
      nlinarith only [hm, hmul, hN1]
    have hlenS : solInWords.length ≤ cPre * (3 * N) + 1 + Cp * N := by
      rw [hSolIn_eq]; simp [bitsList]; omega
    have h3 : maxTapeSol ≤ 20 + (3 + 3 * solInWords.length + 3 * kbSol + 3 * kSol + 4) :=
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    have hcoeff : compileNatMemSlope bpSol * (ASol * Cp + 1) + compileNatMemConst bpSol + 1 +
        3 * (ASol * Cp) + 9 * cPre + 6 * Cp + 100 ≤
        200 * (100 + (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
          compileNatMemConst bpSol + 20) * (cPre + ASol + 20)) := by
      have hsub1 : compileNatMemSlope bpSol * (ASol * Cp + 1) ≤
          (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) := by
        have hL : compileNatMemSlope bpSol * (ASol * Cp + 1) =
            Cp * compileNatMemSlope bpSol * ASol + compileNatMemSlope bpSol := by ring
        have hR : (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) =
            Cp * compileNatMemSlope bpSol * ASol + Cp * compileNatMemSlope bpSol +
            Cp * ASol + Cp + compileNatMemSlope bpSol * ASol + compileNatMemSlope bpSol + ASol + 1 := by ring
        rw [hL, hR]; omega
      have hsub2 : (Cp + 1) * (compileNatMemSlope bpSol + 1) * (ASol + 1) ≤
          (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
            compileNatMemConst bpSol + 20) * (cPre + ASol + 20) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      have hsub3 : (Cp + 1) * (1 + cPre + ASol + compileNatMemSlope bpSol +
            compileNatMemConst bpSol + 20) * (cPre + ASol + 20) ≥
          (Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) le_rfl
      have hsub4 : 3 * (ASol * Cp) + 9 * cPre + 6 * Cp + compileNatMemConst bpSol + 101 ≤
          20 * ((Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20)) := by
        have hR : (Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20) ≥
            Cp * 20 * ASol + 1 * 20 * cPre + Cp * 20 * 20 + 1 * compileNatMemConst bpSol * 20 + 400 := by
          have h1' : (Cp + 1) * (compileNatMemConst bpSol + 20) * (cPre + ASol + 20) =
              Cp * compileNatMemConst bpSol * cPre + Cp * compileNatMemConst bpSol * ASol +
              Cp * compileNatMemConst bpSol * 20 + Cp * 20 * cPre + Cp * 20 * ASol + Cp * 400 +
              compileNatMemConst bpSol * cPre + compileNatMemConst bpSol * ASol +
              compileNatMemConst bpSol * 20 + 20 * cPre + 20 * ASol + 400 := by ring
          rw [h1']; omega
        have hcomm : ASol * Cp = Cp * ASol := Nat.mul_comm _ _
        have hcomm2 : Cp * 20 * ASol = 20 * (Cp * ASol) := by ring
        omega
      omega
    have hsum : maxTapeSol + maxMemSol + 64 ≤
        (compileNatMemSlope bpSol * (ASol * Cp + 1) + compileNatMemConst bpSol + 1 +
          3 * (ASol * Cp) + 9 * cPre + 6 * Cp + 100) * N := by
      have hkb_eq : ASol * (Cp * N) = (ASol * Cp) * N := by ring
      rw [hkb_eq] at h1
      nlinarith only [h1, h2, h3, hlenS, hkSol_N, hN1]
    have hB200 : (compileNatMemSlope bpSol * (ASol * Cp + 1) + compileNatMemConst bpSol + 1 +
        3 * (ASol * Cp) + 9 * cPre + 6 * Cp + 100) * N ≤ 200 * Bspace * N := by
      exact Nat.mul_le_mul_right N (hcoeff.trans (Nat.mul_le_mul_left 200 hB_solSp))
    exact lt_of_le_of_lt (hsum.trans hB200) hBigW2
  have hwSol_le : natProgWidth (compileNat bpSol) ≤ w₀ :=
    pipelineWidth_sol_le pre solver post MPre MPost
  have hEsol_eq' : 3 + 3 * (Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)).length = Esol :=
    hEsol_eq
  obtain ⟨t4, k4, hk4, hR4, ht4_pre, ht4_out, ht4_z, ht4_mid⟩ :=
    run_nat_stage (w₀ := w₀) (maxMem := maxMemSol) (maxTape := maxTapeSol) hw_ge_w0 ω solver hwfSol
      hSupSol hwSol_le (hWSol1 x) hWSolW
      hexSol hSolIn hSolOut (kb := kbSol) rfl (le_max_right _ _) (le_max_left _ _) le_rfl
      (by nlinarith only [hK_sol, hB_K, hN1, hBigW]) (by omega) t3 (r x)
      ⟨ht3_0, ht3_1, ht3_2⟩
      (fun i hi => by
        have hi' : i < (inWords ++ r x :: bitsList).length := by rw [← hSolIn_eq]; exact hi
        have h1 := ht3_in i hi'
        have h2 : (inWords ++ r x :: bitsList)[i]'hi' =
            (Code.encode (Value := ℕ) (innerIn x, List.ofFn fun j : Fin (r x) => (bits j).val))[i]'hi := by
          congr 1; exact hSolIn_eq.symm
        exact ⟨h1.1, h1.2.1.trans (congrArg (BitVec.ofNat w) h2), h1.2.2⟩)
      hSolInLt
      (fun i hi1 hi2 => ht3_z i (by rw [hEsol_eq'] at hi1; dsimp only [Esol] at hi1; omega) (by omega))
      (fun a ha => by
        by_cases haM : a ≤ MPre * (E0 + if r x = 0 then 0 else w)
        · exact ht3_zd a haM
        · rw [ht3_zkeep a (by omega) (by omega)]
          have haM' : MPre * zCnt < a := by dsimp only [zCnt]; omega
          have hmid := ht2_mid (2 ^ w - 1 - (20 + a)) (by omega) (by omega) (by omega)
          rw [hmid]; exact ht1_hi0 _ (by omega) (by omega))
  -- Stage 5: gluePrepPost
  let Ein2 := 3 + 3 * outWords.length
  have hPost_bnd : Esol + 3 * outWords.length + 30 < 2 ^ (w - 2) := by
    dsimp only [Esol]; nlinarith only [hInWordsLen, hTPre_le, hOutWordsLen, hPolyN, hB_solBnd, hN1, hBigW2]
  have hMPostB : MPost * Ein2 + 30 < 2 ^ (w - 2) := by
    have hEin2_le : Ein2 ≤ 3 + 3 * (Cp * N) := by dsimp only [Ein2]; omega
    nlinarith only [hEin2_le, hB_mpost, hN1, hBigW2]
  obtain ⟨t5, k5, hk5, hR5, ht5_0, ht5_1, ht5_2, ht5_in, ht5_z, ht5_midEin2, ht5_midP, ht5_zd⟩ :=
    gluePrepPost_runs (M_post := MPost) (Esol := Esol) outWords hw₀20 hw_ge_w0 ω (r x)
      hMPost_lt (by omega) hPost_bnd hMPostB t4
      ⟨(ht4_pre 0 (by omega)).trans ht3_0, (ht4_pre 1 (by omega)).trans ht3_1,
       (ht4_pre 2 (by omega)).trans ht3_2⟩
      (fun j hj => by rw [← hEsol_eq']; exact ht4_out j hj)
      (fun i hi1 hi2 => by
        by_cases hlt : i < maxTapeSol
        · exact ht4_z i (by rw [hEsol_eq']; exact hi1) hlt
        · rw [ht4_mid i (by omega) (by omega) (by omega)]
          exact ht3_z i (by dsimp only [Esol] at hi1; omega) hi2)
      (by rw [ht4_mid (2 ^ (w - 1) + 2) (by omega) (by omega) (by omega)]; exact ht3_midEsol)
  -- Stage 6: ofNatProg post
  let kbPost := APost * kPost + 1
  let maxTapePost := max 20 (3 + 3 * outWords.length + 3 * kbPost + 3 * kPost + 4)
  let maxMemPost := compileNatMaxMem bpPost kbPost
  have hmaxMemPost_le : maxMemPost ≤ MPost * Ein2 := by
    have hk_le : kPost ≤ cPost * Ein2 :=
      hkPost.trans (Nat.mul_le_mul_left cPost (by change outWords.length + 1 ≤ Ein2; dsimp only [Ein2]; omega))
    have hkb_le : kbPost ≤ (APost * cPost + 1) * Ein2 := by
      have h1 : APost * kPost ≤ APost * (cPost * Ein2) := Nat.mul_le_mul_left APost hk_le
      have h2 : 1 ≤ Ein2 := by dsimp only [Ein2]; omega
      dsimp only [kbPost]; nlinarith only [h1, h2]
    have hm1 : compileNatMemSlope bpPost * kbPost ≤ compileNatMemSlope bpPost * ((APost * cPost + 1) * Ein2) :=
      Nat.mul_le_mul_left _ hkb_le
    have hE_pos : 1 ≤ Ein2 := by dsimp only [Ein2]; omega
    dsimp only [maxMemPost, compileNatMaxMem, MPost]; nlinarith only [hm1, hE_pos]
  have hPost_space : maxTapePost + maxMemPost + 64 < 2 ^ (w - 2) := by
    have hOutN : outWords.length ≤ Cp * N := by omega
    have hkP_le : kPost ≤ cPost * (Cp * N + 1) :=
      hkPost.trans (Nat.mul_le_mul_left cPost (by change outWords.length + 1 ≤ Cp * N + 1; omega))
    have hkb_le : kbPost ≤ APost * (cPost * (Cp * N + 1)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left APost hkP_le) 1
    have hmt : maxTapePost ≤ 20 + (3 + 3 * outWords.length + 3 * kbPost + 3 * kPost + 4) :=
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    have hEin2_le : Ein2 ≤ 3 + 3 * (Cp * N) := by dsimp only [Ein2]; omega
    have hcoeff : 3 * APost * cPost * (Cp + 1) + 3 * cPost * (Cp + 1) + 3 * Cp + 3 * MPost * (Cp + 1) + 100 ≤
        200 * (100 + (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20)) := by
      have hR : (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20) ≥
          (Cp + 1) * APost * cPost + (Cp + 1) * cPost * 20 + (Cp + 1) * MPost * 20 + (Cp + 1) * 400 := by
        have h1' : (Cp + 1) * (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20) ≥
            (Cp + 1) * (APost * cPost + cPost * 20 + MPost * 20 + 400) := by
          rw [Nat.mul_assoc]
          apply Nat.mul_le_mul_left
          have : (1 + cPost + MPost + APost + 20) * (cPost + APost + MPost + 20) =
              APost * cPost + cPost * 20 + MPost * 20 + 400 +
              (cPost + APost + MPost + 20 + cPost * cPost + cPost * APost + cPost * MPost +
               MPost * cPost + MPost * APost + MPost * MPost + APost * APost + APost * MPost +
               APost * 20 + 20 * cPost + 20 * APost + 20 * MPost) := by ring
          omega
        have h2' : (Cp + 1) * (APost * cPost + cPost * 20 + MPost * 20 + 400) =
            (Cp + 1) * APost * cPost + (Cp + 1) * cPost * 20 + (Cp + 1) * MPost * 20 + (Cp + 1) * 400 := by ring
        omega
      have h3' : 3 * APost * cPost * (Cp + 1) = 3 * ((Cp + 1) * APost * cPost) := by ring
      have h4' : 3 * cPost * (Cp + 1) = 3 * ((Cp + 1) * cPost) := by ring
      have h5' : 3 * MPost * (Cp + 1) = 3 * ((Cp + 1) * MPost) := by ring
      omega
    have hsum : maxTapePost + maxMemPost + 64 ≤
        (3 * APost * cPost * (Cp + 1) + 3 * cPost * (Cp + 1) + 3 * Cp + 3 * MPost * (Cp + 1) + 100) * N := by
      have hk1 : APost * (cPost * (Cp * N + 1)) ≤ APost * cPost * (Cp + 1) * N := by
        have e1 : APost * (cPost * (Cp * N + 1)) = APost * cPost * Cp * N + APost * cPost := by ring
        have e2 : APost * cPost * (Cp + 1) * N = APost * cPost * Cp * N + APost * cPost * N := by ring
        rw [e1, e2]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN1) _
      have hk2 : cPost * (Cp * N + 1) ≤ cPost * (Cp + 1) * N := by
        have e1 : cPost * (Cp * N + 1) = cPost * Cp * N + cPost := by ring
        have e2 : cPost * (Cp + 1) * N = cPost * Cp * N + cPost * N := by ring
        rw [e1, e2]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN1) _
      have hm : MPost * Ein2 ≤ 3 * MPost * (Cp + 1) * N := by
        have h1 := Nat.mul_le_mul_left MPost hEin2_le
        have e0 : MPost * (3 + 3 * (Cp * N)) = 3 * MPost + 3 * MPost * (Cp * N) := by ring
        have e1 : 3 * MPost * (Cp + 1) * N = 3 * MPost * (Cp * N) + 3 * MPost * N := by ring
        rw [e0] at h1; rw [e1]
        have h3m : 3 * MPost ≤ 3 * MPost * N := Nat.le_mul_of_pos_right _ hN1
        omega
      have hkb3 : 3 * kbPost ≤ 3 * APost * cPost * (Cp + 1) * N + 3 := by
        have e1 : 3 * (APost * cPost * (Cp + 1) * N) = 3 * APost * cPost * (Cp + 1) * N := by ring
        nlinarith only [hkb_le, hk1, e1]
      have hkp3 : 3 * kPost ≤ 3 * cPost * (Cp + 1) * N := by
        have e1 : 3 * (cPost * (Cp + 1) * N) = 3 * cPost * (Cp + 1) * N := by ring
        nlinarith only [hkP_le, hk2, e1]
      have hR : (3 * APost * cPost * (Cp + 1) + 3 * cPost * (Cp + 1) + 3 * Cp + 3 * MPost * (Cp + 1) + 100) * N =
          3 * APost * cPost * (Cp + 1) * N + 3 * cPost * (Cp + 1) * N + 3 * Cp * N +
          3 * MPost * (Cp + 1) * N + 100 * N := by ring
      rw [hR]
      nlinarith only [hmt, hOutN, hkb3, hkp3, hmaxMemPost_le, hm, hN1]
    have hB200 : (3 * APost * cPost * (Cp + 1) + 3 * cPost * (Cp + 1) + 3 * Cp + 3 * MPost * (Cp + 1) + 100) * N ≤
        200 * Bspace * N :=
      Nat.mul_le_mul_right N (hcoeff.trans (Nat.mul_le_mul_left 200 hB_postSp))
    exact lt_of_le_of_lt (hsum.trans hB200) hBigW2
  have hwPost_le : natProgWidth (compileNat bpPost) ≤ w₀ :=
    pipelineWidth_post_le pre solver post MPre MPost
  obtain ⟨t6, k6, hk6, hR6, ht6_pre, ht6_out, ht6_z, ht6_mid⟩ :=
    run_nat_stage (w₀ := w₀) (maxMem := maxMemPost) (maxTape := maxTapePost) hw_ge_w0 ω post hwfPost
      hSupPost hwPost_le (hWPost1 x) hWPostW
      hexPost hPostIn hPostOut (kb := kbPost) rfl (le_max_right _ _) (le_max_left _ _) le_rfl
      (by nlinarith only [hK_post, hB_K, hN1, hBigW]) (by omega) t5 (r x)
      ⟨ht5_0, ht5_1, ht5_2⟩ ht5_in hOutLt
      (fun i hi1 hi2 => ht5_z i hi1 (by omega))
      (fun a ha => ht5_zd a (Nat.le_of_lt (lt_of_lt_of_le ha hmaxMemPost_le)))
  -- Stage 7: glueFinish
  have hFin_bnd : E0 + Ein2 + 3 * pubWords.length + 30 < 2 ^ (w - 2) := by
    have hE0_le' : E0 ≤ 6 * N := hE0_le
    have hOutN : outWords.length ≤ Cp * N := by omega
    have hEin2_le : Ein2 ≤ 3 + 3 * (Cp * N) := by dsimp only [Ein2]; omega
    have hPubN : pubWords.length ≤ cPost * (Cp * N + 1) := hPubWordsLen.trans (Nat.mul_le_mul_left cPost (by omega))
    nlinarith only [hE0_le', hEin2_le, hPubN, hB_fin, hN1, hBigW2]
  have hMidKeep : ∀ c, 2 ^ (w - 1) ≤ c → c < 2 ^ (w - 1) + 2 ^ (w - 2) → c ≠ 2 ^ (w - 1) + 1 →
      c ≠ 2 ^ (w - 1) + 2 → t6.read (BitVec.ofNat w c) = t1.read (BitVec.ofNat w c) := by
    intro c hc1 hc2 hne1 hne2
    rw [ht6_mid c (by omega) (by omega) (by omega), ht5_midP c hc1 hc2 hne2,
      ht4_mid c (by omega) (by omega) (by omega), ht3_midP c hc1 hc2 hne1 hne2,
      ht2_mid c (by omega) (by omega) (by omega)]
  obtain ⟨t7, k7, hk7, hR7, ht7_orig, ht7_out⟩ :=
    glueFinish_runs (E0 := E0) (Ein2 := Ein2) pubWords hw₀20 hw_ge_w0 ω (r x)
      (by omega) (by dsimp only [Ein2]; omega) hFin_bnd t6
      (fun i => pt0.read (BitVec.ofNat w i))
      hPt0_0
      ⟨(ht6_pre 0 (by omega)).trans ht5_0, (ht6_pre 1 (by omega)).trans ht5_1,
       (ht6_pre 2 (by omega)).trans ht5_2⟩
      ht6_out
      (by
        by_cases hlt : Ein2 + 3 * pubWords.length < maxTapePost
        · exact ht6_z _ (le_refl _) hlt
        · rw [ht6_mid _ (by omega) (by omega) (by omega)]
          exact ht5_z _ (by omega) (by omega))
      (by rw [hMidKeep _ (le_refl _) (by omega) (by omega) (by omega), ht1_midE0])
      (by rw [ht6_mid _ (by omega) (by omega) (by omega), ht5_midEin2])
      (fun i hi => by rw [hMidKeep _ (by omega) (by omega) (by omega) (by omega), ht1_bk i hi])
  -- Compose all 7 stages and bound total steps ≤ Ctot * budget x
  have hAll : frag.Runs hw_ge_w0 ω ⟨pt0, 0⟩ ⟨t7, r x⟩ ((((((k1 + k2) + k3) + k4) + k5) + k6) + k7) :=
    (((((hR1.thenDo hR2).thenDo hR3).thenDo hR4).thenDo hR5).thenDo hR6).thenDo hR7
  have hBgt := hb x
  have hw_le_B : w ≤ w₀ + scale * TDMachine.logInputSize x := by
    rw [hw_eq]
    by_cases hle : w₀ ≤ scale * TDMachine.logInputSize x
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left (by omega)]; omega
  have hSteps : (((((k1 + k2) + k3) + k4) + k5) + k6) + k7 + 1 ≤ Ctot * budget x := by
    have hbx1 : 1 ≤ budget x := by omega
    have hE0_b : E0 ≤ 3 * budget x := by dsimp only [E0]; omega
    have hkPre_b : kPre ≤ cPre * budget x := hkPre.trans ((hTPreLin x).trans (Nat.mul_le_mul_left cPre (by omega)))
    have hInW_b : inWords.length ≤ cPre * budget x := hInWordsLen.trans ((hTPreLin x).trans (Nat.mul_le_mul_left cPre (by omega)))
    have hEsol_b : Esol ≤ (3 * cPre + 9) * budget x := by
      have hr_b : r x ≤ budget x := by omega
      dsimp only [Esol]; nlinarith only [hInW_b, hr_b, hbx1]
    have hOutW_b : outWords.length ≤ budget x := hOutWordsLen.trans (by omega)
    have hEin2_b : Ein2 ≤ 6 * budget x := by dsimp only [Ein2]; omega
    have hkPost_b : kPost ≤ cPost * (2 * budget x) :=
      hkPost.trans (Nat.mul_le_mul_left cPost (by change outWords.length + 1 ≤ 2 * budget x; omega))
    have hPubW_b : pubWords.length ≤ cPost * (2 * budget x) := hPubWordsLen.trans (Nat.mul_le_mul_left cPost (by omega))
    have hxs_b : xs0.length ≤ budget x := by dsimp only [xs0]; simp; omega
    have hk1_b : k1 ≤ 400 * budget x := by nlinarith only [hk1, hxs_b, hbx1]
    have hk2_b : k2 ≤ C_pre * (cPre + 1) * budget x := by
      have hk2' : k2 ≤ C_pre * (kPre + 1) := hk2
      have : kPre + 1 ≤ (cPre + 1) * budget x := by nlinarith only [hkPre_b, hbx1]
      have := hk2'.trans (Nat.mul_le_mul_left C_pre this)
      rwa [← Nat.mul_assoc] at this
    have hzCnt_b : zCnt ≤ (3 + w₀ + scale) * budget x := by
      dsimp only [zCnt]
      by_cases hr0 : r x = 0
      · rw [if_pos hr0]; nlinarith only [hE0_b, hbx1]
      · rw [if_neg hr0]
        have hlog_b : TDMachine.logInputSize x ≤ budget x := by rw [if_neg hr0] at hBgt; omega
        have hw_b : w ≤ (w₀ + scale) * budget x := by nlinarith only [hw_le_B, hlog_b, hbx1]
        nlinarith only [hE0_b, hw_b]
    have hk3_b : k3 ≤ (5 * MPre * 3 + 5 * MPre * (w₀ + scale) + 120 * cPre + 520) * budget x := by
      have hME : 5 * MPre * (E0 + if r x = 0 then 0 else w) ≤
          (5 * MPre * 3 + 5 * MPre * (w₀ + scale)) * budget x := by
        change 5 * MPre * zCnt ≤ _; nlinarith only [hzCnt_b]
      have hr_b : r x ≤ budget x := by omega
      have hk3' : k3 ≤ 100 * inWords.length + 60 * r x + 25 * E0 +
          5 * MPre * (E0 + if r x = 0 then 0 else w) + 320 := hk3
      nlinarith only [hk3', hME, hE0_b, hInW_b, hr_b, hbx1]
    have hk4_b : k4 ≤ 2 * C_sol * budget x := by
      have hk4' : k4 ≤ C_sol * (kSol + 1) := hk4
      have : kSol + 1 ≤ 2 * budget x := by omega
      nlinarith only [hk4', this]
    have hk5_b : k5 ≤ (5 * MPost * 6 + 75 * cPre + 600) * budget x := by
      have hME : 5 * MPost * (3 + 3 * outWords.length) ≤ 5 * MPost * 6 * budget x := by
        change 5 * MPost * Ein2 ≤ _; nlinarith only [hEin2_b]
      nlinarith only [hk5, hME, hEsol_b, hOutW_b, hbx1]
    have hk6_b : k6 ≤ C_post * (2 * cPost + 1) * budget x := by
      have hk6' : k6 ≤ C_post * (kPost + 1) := hk6
      have : kPost + 1 ≤ (2 * cPost + 1) * budget x := by nlinarith only [hkPost_b, hbx1]
      have := hk6'.trans (Nat.mul_le_mul_left C_post this)
      rwa [← Nat.mul_assoc] at this
    have hk7_b : k7 ≤ (240 * cPost + 350) * budget x := by
      nlinarith only [hk7, hPubW_b, hE0_b, hbx1]
    have hcoeff_sum : 400 + C_pre * (cPre + 1) +
        (5 * MPre * 3 + 5 * MPre * (w₀ + scale) + 120 * cPre + 520) + 2 * C_sol +
        (5 * MPost * 6 + 75 * cPre + 600) + C_post * (2 * cPost + 1) +
        (240 * cPost + 350) + 1 ≤ Ctot := by
      dsimp only [Ctot]
      have e1 : (C_pre + 500 + 20 * MPre) * (cPre + 2) =
          C_pre * cPre + 2 * C_pre + 500 * cPre + 1000 + 20 * MPre * cPre + 40 * MPre := by ring
      have e2 : (C_post + 500 + 20 * MPost) * (2 * cPost + 2) =
          2 * (C_post * cPost) + 2 * C_post + 1000 * cPost + 1000 + 40 * MPost * cPost + 40 * MPost := by ring
      have e3 : C_pre * (cPre + 1) = C_pre * cPre + C_pre := by ring
      have e4 : C_post * (2 * cPost + 1) = 2 * (C_post * cPost) + C_post := by ring
      have e5 : 5 * MPre * 3 = 15 * MPre := by ring
      have e6 : 5 * MPost * 6 = 30 * MPost := by ring
      omega
    nlinarith only [hk1_b, hk2_b, hk3_b, hk4_b, hk5_b, hk6_b, hk7_b, hcoeff_sum, hbx1]
  have hHaltsFull := CFrag.run_halted_mono (CFrag.Trace.halts hAll) hSteps
  letI : Fintype frag.PC := frag.finite
  have hStatus : (Runnable.run alg TDWordRAM.withDivision.withWordChannel).status (x, ω) (Ctot * budget x) =
      .halted (ω, ⟨w, ⟨none, ⟨t7, r x⟩⟩⟩) :=
    channel_status_of_halts frag.toProgram scale x ω hw_def hw_ge_w0 hHaltsFull
  -- Decode output via `TapeBridge.finish`
  have hDecode : (TapeCoding.standard (Input := ℕ × Input) (Output := Output)).decode t7 =
      pubOut x bits := by
    let sizeF := E0 + 3 * pubWords.length
    let tF_nat : ℕ → ℕ := fun i => (t7.read (BitVec.ofNat w i)).toNat
    have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have hFinish := TapeBridge.finish x (pubOut x bits) (by omega) hxLt hPubLt t7 (size := sizeF)
      (by dsimp only [sizeF, E0, pubWords]; omega) (by dsimp only [sizeF]; nlinarith only [hFin_bnd, hpow2, hpow1])
      (t := fun i => (pt0.read (BitVec.ofNat w i)).toNat)
      (t' := tF_nat)
      (fun _ _ => by simp [pt0]) (fun _ _ => by simp [tF_nat])
      (fun i hi => by simp only [tF_nat, ht7_orig i hi])
      (fun j hj => by
        obtain ⟨o0, o1, o2⟩ := ht7_out j hj
        have hv := hPubLt _ (List.getElem_mem hj)
        simp only [tF_nat, E0, pubWords] at o0 o1 o2 ⊢
        rw [o0, o1, o2]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hv])
    exact hFinish
  constructor
  · exact ⟨_, hStatus⟩
  · intro y
    constructor
    · rintro ⟨steps', st', hst', rfl⟩
      have hDet : st' = (ω, ⟨w, ⟨none, ⟨t7, r x⟩⟩⟩) :=
        channel_det_of_halts frag.toProgram scale x ω hw_def hw_ge_w0 hHaltsFull hst'
      rw [hDet]
      exact hDecode
    · rintro rfl
      exact ⟨Ctot * budget x, (ω, ⟨w, ⟨none, ⟨t7, r x⟩⟩⟩), hStatus, hDecode⟩

/-- **Monte Carlo Solvability via `ChannelCompile`.** -/
theorem solvableMonteCarlo_of_algoIR
    {Input InnerIn InnerOut Output : Type*}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [WordCodeCompat Input]
    [Code InnerIn ℕ] [∀ w, Code InnerIn (BitVec w)] [WordCodeCompat InnerIn]
    [Code InnerOut ℕ] [∀ w, Code InnerOut (BitVec w)] [WordCodeCompat InnerOut]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)] [WordCodeCompat Output]
    (pre solver post : Prog)
    (hwfPre : pre.wf) (hwfSol : solver.wf) (hwfPost : post.wf)
    (r : Input → ℕ) (innerIn : Input → InnerIn)
    (innerOut : ∀ x, (Fin (r x) → Fin 2) → InnerOut)
    (pubOut : ∀ x, (Fin (r x) → Fin 2) → Output)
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
    (hGood : ∀ x b, ¬ bad x b → spec.valid x (pubOut x b))
    (hFail : ∀ x, ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => bad x b)).card : ℚ) /
      2 ^ r x ≤ p x) :
    ∃ C : ℕ, TDWordRAM.withDivision.randomized.SolvableMonteCarlo spec
      (fun x => { time := C * budget x, successProb := 1 - (p x : ℝ) }) := by
  obtain ⟨C, PC, inst, width, program, scale, hrun⟩ :=
    compileChannel_sound pre solver post hwfPre hwfSol hwfPost r innerIn innerOut pubOut
      WPre TPre cPre hWPre1 hTPreLin hPreExec WSol TSol hWSol1 hSolExec WPost cPost hWPost1
      hPostExec hPoly budget hb
  refine ⟨C, PC, inst, width, program, scale, ?_⟩
  dsimp only [TDMachine.randomized]
  intro x
  have hset : {ω | ∃ output, (Runnable.run
      (⟨width, program, fun i => scale * TDMachine.logInputSize i⟩ :
        TDAlgorithm CInstr PC Input Output)
      TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) output ∧ spec.valid x output} =
      {ω | spec.valid x (pubOut x (extractBits (r x) ω))} := by
    ext ω; simp only [Set.mem_setOf_eq, (hrun x ω).2, exists_eq_left]
  refine ⟨?_, ?_, fun ω => (hrun x ω).1⟩
  · change MeasurableSet {ω | ∃ output, (Runnable.run
      (⟨width, program, fun i => scale * TDMachine.logInputSize i⟩ :
        TDAlgorithm CInstr PC Input Output)
      TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) output ∧ spec.valid x output}
    rw [hset]; exact measurableSet_extractBits (r x) (fun b => spec.valid x (pubOut x b))
  · change ENNReal.ofReal (1 - (p x : ℝ)) ≤ uniformWordStream {ω | ∃ output, (Runnable.run
      (⟨width, program, fun i => scale * TDMachine.logInputSize i⟩ :
        TDAlgorithm CInstr PC Input Output)
      TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) output ∧ spec.valid x output}
    rw [hset]
    exact (uniformWordStream_good_ge (hFail x)).trans
      (measure_mono fun ω hω => hGood x (extractBits (r x) ω) hω)

/-- **Zero-Error Solvability via `ChannelCompile`.** -/
theorem solvableZeroError_of_algoIR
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
      2 ^ r x ≤ p x) :
    ∃ C : ℕ, TDWordRAM.withDivision.randomized.SolvableZeroError spec
      (fun x => { time := C * budget x, successProb := 1 - (p x : ℝ) }) := by
  obtain ⟨C, PC, inst, width, program, scale, hrun⟩ :=
    compileChannel_sound pre solver post hwfPre hwfSol hwfPost r innerIn innerOut pubOut
      WPre TPre cPre hWPre1 hTPreLin hPreExec WSol TSol hWSol1 hSolExec WPost cPost hWPost1
      hPostExec hPoly budget hb
  refine ⟨C, PC, inst, width, program, scale, ?_⟩
  dsimp only [TDMachine.randomized]
  refine ⟨?_, ?_⟩
  · intro x
    have hset : {ω | ∃ output, (Runnable.run
        (⟨width, program, fun i => scale * TDMachine.logInputSize i⟩ :
          TDAlgorithm CInstr PC Input (Option Output))
        TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) output ∧ output ≠ none} =
        {ω | pubOut x (extractBits (r x) ω) ≠ none} := by
      ext ω; simp only [Set.mem_setOf_eq, (hrun x ω).2, exists_eq_left]
    refine ⟨?_, ?_, fun ω => (hrun x ω).1⟩
    · change MeasurableSet {ω | ∃ output, (Runnable.run
        (⟨width, program, fun i => scale * TDMachine.logInputSize i⟩ :
          TDAlgorithm CInstr PC Input (Option Output))
        TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) output ∧ output ≠ none}
      rw [hset]; exact measurableSet_extractBits (r x) (fun b => pubOut x b ≠ none)
    · change ENNReal.ofReal (1 - (p x : ℝ)) ≤ uniformWordStream {ω | ∃ output, (Runnable.run
        (⟨width, program, fun i => scale * TDMachine.logInputSize i⟩ :
          TDAlgorithm CInstr PC Input (Option Output))
        TDWordRAM.withDivision.withWordChannel).Outputs (x, ω) output ∧ output ≠ none}
      rw [hset]
      exact (uniformWordStream_good_ge (hFail x)).trans
        (measure_mono fun ω hω => hSome x (extractBits (r x) ω) hω)
  · intro x ω y hy
    have heq := ((hrun x ω).2 (some y)).mp hy
    exact hSound x (extractBits (r x) ω) y heq.symm

end Formalgo.Lib.IR.ChannelCompile
