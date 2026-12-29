import CompilerLab.Source
import Formalgo.Core.Algorithm
import Formalgo.Core.IntegerRAM
import Formalgo.Core.RealRAM

/-!
# Scalar expression compilation to direct-cell RAMs

LLM-generated; not checked by a human.
-/

namespace CompilerLab

open Formalgo

variable {Op MachineOp V : Type}

abbrev ScalarInstruction (V MachineOp : Type) :=
  RAM.Instruction ℕ V (RAM.Arithmetic ℕ MachineOp)

/-- Each node takes one instruction. The compiled program adds one halt instruction. -/
def Term.scalarCodeLength : Term Op → ℕ
  | .left | .right => 1
  | .app _ a b => a.scalarCodeLength + b.scalarCodeLength + 1

/-- Emit code that writes the result to `dst`. A binary node computes its children
at `scratch` and `scratch + 1`, using the same higher range for each child's scratch cells. -/
def compileScalarCode (opMap : Op → MachineOp) :
    Term Op → ℕ → ℕ → List (ScalarInstruction V MachineOp)
  | .left, dst, _ => [.copy dst 0]
  | .right, dst, _ => [.copy dst 1]
  | .app op a b, dst, scratch =>
      compileScalarCode opMap a scratch (scratch + 2) ++
      compileScalarCode opMap b (scratch + 1) (scratch + 2) ++
      [.extension (.apply (opMap op) dst scratch (scratch + 1))]

theorem compileScalarCode_length (opMap : Op → MachineOp) (e : Term Op) (dst scratch : ℕ) :
    (compileScalarCode (V := V) opMap e dst scratch).length = e.scalarCodeLength := by
  induction e generalizing dst scratch with
  | left | right => rfl
  | app op a b ihA ihB =>
    simp only [compileScalarCode, List.length_append, ihA, ihB, Term.scalarCodeLength,
      List.length_cons, List.length_nil, Nat.zero_add]

/-- The only target-specific requirement is that each selected operation implements
the corresponding source operation. -/
def ImplementsScalar (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp))
    (opMap : Op → MachineOp) (eval : Op → V → V → V) : Prop :=
  ∀ op dst left right tape,
    ram.extension.exec (.apply (opMap op) dst left right) tape =
      (some true, tape.write dst (eval op (tape.read left) (tape.read right)))

private def executeCode (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp)) :
    List (ScalarInstruction V MachineOp) → Tape ℕ V → Option (Tape ℕ V)
  | [], tape => some tape
  | i :: rest, tape =>
      match ram.semantics.exec i tape with
      | (some true, tape') => executeCode ram rest tape'
      | _ => none

private theorem executeCode_append (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp))
    (a b : List (ScalarInstruction V MachineOp)) (tape : Tape ℕ V) :
    executeCode ram (a ++ b) tape =
      (executeCode ram a tape).bind (executeCode ram b) := by
  induction a generalizing tape with
  | nil => rfl
  | cons i rest ih =>
    cases h : ram.semantics.exec i tape with
    | mk outcome tape' =>
      cases outcome with
      | none => simp [executeCode, h]
      | some outcome => cases outcome <;> simp [executeCode, h, ih]

private theorem compileScalarCode_correct
    (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp)) (opMap : Op → MachineOp)
    (eval : Op → V → V → V) (hImpl : ImplementsScalar ram opMap eval)
    (e : Term Op) (tape : Tape ℕ V) (dst scratch : ℕ)
    (hDst : 2 ≤ dst) (hScratch : dst < scratch) :
    ∃ tape', executeCode ram (compileScalarCode opMap e dst scratch) tape = some tape' ∧
      tape'.read dst = e.eval eval (tape.read 0) (tape.read 1) ∧
      ∀ i < scratch, i ≠ dst → tape'.read i = tape.read i := by
  induction e generalizing tape dst scratch with
  | left =>
    exact ⟨tape.write dst (tape.read 0), rfl, by simp [Tape.write, Term.eval],
      fun i _ hi => by simp [Tape.write, hi]⟩
  | right =>
    exact ⟨tape.write dst (tape.read 1), rfl, by simp [Tape.write, Term.eval],
      fun i _ hi => by simp [Tape.write, hi]⟩
  | app op a b ihA ihB =>
    obtain ⟨tapeA, ha, haOut, haKeep⟩ := ihA tape scratch (scratch + 2) (by omega) (by omega)
    obtain ⟨tapeB, hb, hbOut, hbKeep⟩ :=
      ihB tapeA (scratch + 1) (scratch + 2) (by omega) (by omega)
    have hleft : tapeB.read scratch = a.eval eval (tape.read 0) (tape.read 1) :=
      (hbKeep scratch (by omega) (by omega)).trans haOut
    have hright : tapeB.read (scratch + 1) = b.eval eval (tape.read 0) (tape.read 1) := by
      rw [hbOut, haKeep 0 (by omega) (by omega), haKeep 1 (by omega) (by omega)]
    let tape' := tapeB.write dst (eval op (tapeB.read scratch) (tapeB.read (scratch + 1)))
    refine ⟨tape', ?_, ?_, ?_⟩
    · simp only [compileScalarCode, executeCode_append, ha, hb, Option.bind,
        executeCode, RAM.semantics, hImpl op dst scratch (scratch + 1) tapeB, tape']
    · simp [tape', Tape.write, hleft, hright, Term.eval]
    · intro i hi hne
      simp only [tape', Tape.write, if_neg hne]
      exact (hbKeep i (by omega) (by omega)).trans (haKeep i (by omega) (by omega))

/-- Turn a list of straight-line instructions into a RAM program with a final halt. -/
def scalarProgramOfCode (code : List (ScalarInstruction V MachineOp)) :
    Program (Fin (code.length + 1)) (ScalarInstruction V MachineOp) Bool where
  init := 0
  instruction pc := code[(pc : ℕ)]?.getD .halt
  next pc _ := ⟨min ((pc : ℕ) + 1) code.length,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem runScalarSuffix (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp))
    (code body : List (ScalarInstruction V MachineOp)) (pc : Fin (code.length + 1))
    (tape finalTape : Tape ℕ V)
    (hlook : ∀ j : ℕ, code[(pc : ℕ) + j]? = body[j]?)
    (hlen : (pc : ℕ) + body.length = code.length)
    (hrun : executeCode ram body tape = some finalTape) :
    (scalarProgramOfCode code).run ram.semantics (body.length + 1) ⟨pc, tape⟩ =
      .halted ⟨⟨code.length, Nat.lt_succ_self _⟩, finalTape⟩ := by
  induction body generalizing pc tape with
  | nil =>
    have hi : code[(pc : ℕ)]? = none := by simpa using hlook 0
    have hpc : pc = ⟨code.length, Nat.lt_succ_self _⟩ := Fin.ext (by simpa using hlen)
    have htape : tape = finalTape := Option.some.inj hrun
    have hstep : (scalarProgramOfCode code).step ram.semantics ⟨pc, tape⟩ =
        .halted ⟨pc, tape⟩ := by
      have hinstr : (scalarProgramOfCode code).instruction pc = .halt := by
        simp only [scalarProgramOfCode, hi, Option.getD_none]
      simp only [Program.step, hinstr, RAM.semantics]
    simp only [Program.run, hstep]
    rw [hpc, htape]
  | cons instr body ih =>
    have hi : code[(pc : ℕ)]? = some instr := by simpa using hlook 0
    have hlt : (pc : ℕ) < code.length := by simp only [List.length_cons] at hlen; omega
    let next : Fin (code.length + 1) := ⟨(pc : ℕ) + 1, by omega⟩
    have hnext : (scalarProgramOfCode code).next pc true = next := by
      apply Fin.ext
      exact Nat.min_eq_left (by omega)
    cases hex : ram.semantics.exec instr tape with
    | mk outcome tape' =>
      cases outcome with
      | none => simp [executeCode, hex] at hrun
      | some outcome =>
        cases outcome with
        | false => simp [executeCode, hex] at hrun
        | true =>
          simp only [executeCode, hex] at hrun
          have hlook' (i : ℕ) : code[(next : ℕ) + i]? = body[i]? := by
            have h := hlook (i + 1)
            rw [List.getElem?_cons_succ] at h
            have hindex : (next : ℕ) + i = (pc : ℕ) + (i + 1) := by
              change (pc : ℕ) + 1 + i = (pc : ℕ) + (i + 1)
              omega
            rwa [hindex]
          have hlen' : (next : ℕ) + body.length = code.length := by
            simp only [List.length_cons] at hlen
            change (pc : ℕ) + 1 + body.length = code.length
            omega
          have hstep : (scalarProgramOfCode code).step ram.semantics ⟨pc, tape⟩ =
              .running ⟨next, tape'⟩ := by
            simp only [Program.step, show (scalarProgramOfCode code).instruction pc = instr by
              simp only [scalarProgramOfCode, hi, Option.getD_some], hex, hnext]
          simp only [List.length_cons, Program.run, hstep]
          exact ih next tape' hlook' hlen' hrun

/-- Compile an arbitrary expression with input cells 0 and 1 and output cell 2. -/
def compileScalar (opMap : Op → MachineOp) (e : Term Op) :
    Program (Fin ((compileScalarCode (V := V) opMap e 2 3).length + 1))
      (ScalarInstruction V MachineOp) Bool :=
  scalarProgramOfCode (compileScalarCode opMap e 2 3)

theorem compileScalar_run (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp))
    (opMap : Op → MachineOp)
    (eval : Op → V → V → V) (hImpl : ImplementsScalar ram opMap eval)
    (e : Term Op) (tape : Tape ℕ V) :
    let prog := compileScalar (V := V) opMap e
    ∃ final,
      prog.run ram.semantics (e.scalarCodeLength + 1) ⟨prog.init, tape⟩ = .halted final ∧
      final.memory.read 0 = tape.read 0 ∧ final.memory.read 1 = tape.read 1 ∧
      final.memory.read 2 = e.eval eval (tape.read 0) (tape.read 1) := by
  let code := compileScalarCode (V := V) opMap e 2 3
  let prog := scalarProgramOfCode code
  obtain ⟨tape', hcode, hout, hkeep⟩ :=
    compileScalarCode_correct ram opMap eval hImpl e tape 2 3 (by decide) (by decide)
  refine ⟨⟨⟨code.length, Nat.lt_succ_self _⟩, tape'⟩, ?_,
    hkeep 0 (by decide) (by decide), hkeep 1 (by decide) (by decide), hout⟩
  have hlen : code.length = e.scalarCodeLength := compileScalarCode_length opMap e 2 3
  change prog.run ram.semantics (e.scalarCodeLength + 1) ⟨prog.init, tape⟩ = _
  rw [← hlen]
  exact runScalarSuffix ram code code prog.init tape tape'
    (fun i => by change code[0 + i]? = code[i]?; rw [Nat.zero_add]) (Nat.zero_add _) hcode

/-- The scalar pair-to-scalar specification used by the standard tape coding. -/
def scalarSpec (e : Term Op) (eval : Op → V → V → V) : IOSpec (V × V) V :=
  ⟨fun input output => output = e.eval eval input.1 input.2⟩

theorem compileScalar_solvableWithin [Inhabited V]
    (ram : RAM ℕ V (RAM.Arithmetic ℕ MachineOp)) (opMap : Op → MachineOp)
    (eval : Op → V → V → V) (hImpl : ImplementsScalar ram opMap eval) (e : Term Op) :
    ram.semantics.SolvableWithin (scalarSpec e eval) (fun _ => e.scalarCodeLength + 1) := by
  let prog := compileScalar (V := V) opMap e
  let alg : Algorithm _ _ _ ℕ V (V × V) V := ⟨prog, .standard⟩
  have result (input : V × V) :
      ∃ final, (Runnable.run alg ram.semantics).status input (e.scalarCodeLength + 1) =
          .halted final ∧
        (Runnable.run alg ram.semantics).output final = e.eval eval input.1 input.2 := by
    obtain ⟨final, hrun, _, _, hout⟩ :=
      compileScalar_run ram opMap eval hImpl e (alg.tapeCoding.encode input)
    refine ⟨final, hrun, ?_⟩
    change final.memory.read 2 = _
    rw [hout]
    rfl
  refine ⟨_, inferInstance, prog, ?_, ?_⟩
  · intro input
    obtain ⟨final, hrun, hout⟩ := result input
    exact ⟨_, ⟨_, final, hrun, hout⟩, rfl⟩
  · intro input
    obtain ⟨final, hrun, _⟩ := result input
    exact ⟨final, hrun⟩

def scalarIntegerOp : Arith → {op : IntegerRAM.Operation // op ∈ [.add, .mul]}
  | .add => ⟨.add, by simp⟩
  | .mul => ⟨.mul, by simp⟩

def scalarRealOp : Arith → {op : RealRAM.Operation // op ∈ [.add, .mul]}
  | .add => ⟨.add, by simp⟩
  | .mul => ⟨.mul, by simp⟩

theorem scalarInteger_correct (e : Term Arith) :
    (integerRAM [.add, .mul]).semantics.SolvableWithin
      (scalarSpec e (Arith.eval (V := ℤ))) (fun _ => e.scalarCodeLength + 1) :=
  compileScalar_solvableWithin (integerRAM [.add, .mul]) scalarIntegerOp Arith.eval
    (fun op _ _ _ _ => by cases op <;> rfl) e

theorem scalarReal_correct (e : Term Arith) :
    (realRAM [.add, .mul]).semantics.SolvableWithin
      (scalarSpec e (Arith.eval (V := ℝ))) (fun _ => e.scalarCodeLength + 1) :=
  compileScalar_solvableWithin (realRAM [.add, .mul]) scalarRealOp Arith.eval
    (fun op _ _ _ _ => by cases op <;> rfl) e

end CompilerLab
