import Formalgo.Lib.IR.Bounds
import Formalgo.Lib.IR.Pass2Arena
import Formalgo.Lib.IR.TapeBridge

/-!
# From AlgoIR execution to time-bounded algorithms

LLM-generated; not checked by a human.

Prove `Realizes` using the source semantics. Apply `solvableWithin_of_exec_noMulDiv`
for the small instruction set, or `solvableWithin_of_exec` when the source uses
multiplication or division. `compileTD_sound` also gives the actual compiled witness.
-/

namespace Formalgo.Lib.IR.AlgoIR

variable {Input Output : Type*}

/-- Compile once. Only the runtime word size varies with the input. -/
def compileTD (ops : List WordRAM.Operation) (prog : Prog)
    (hsup : (compileNat (compileBlock prog)).supported ops) [Code Input ℕ] (scale : ℕ) :
    TDAlgorithm (WInstr ops) (Fin (totalPCs (compileNat (compileBlock prog)).length))
      Input Output :=
  compileTDAlgorithm ops _ hsup scale

private theorem halted_of_le {PC Instr Out Memory : Type*} [Fintype PC] [Fintype Out]
    {P : Program PC Instr Out} {sem : Semantics Instr Out Memory}
    {s f : Program.State PC Memory} {n m : ℕ}
    (h : P.run sem n s = .halted f) (hle : n ≤ m) : P.run sem m s = .halted f := by
  induction n generalizing s m with
  | zero => simp [Program.run] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Program.run] at h ⊢
      cases hs : P.step sem s with
      | halted _ => rw [hs] at h; exact h
      | running _ => rw [hs] at h; exact ih h (by omega)

private theorem compilerCharge (A S t kb kn steps : ℕ) (ht : 1 ≤ t)
    (h₁ : kb ≤ A * t + 1) (h₂ : kn ≤ S * kb + 100) (h₃ : steps ≤ 6 * kn + 300) :
    steps ≤ (6 * (S * (A + 1)) + 900) * t := by
  have hb : kb ≤ (A + 1) * t := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h := Nat.mul_le_mul_left S hb
  rw [← Nat.mul_assoc] at h
  rw [Nat.add_mul, Nat.mul_assoc 6]
  omega

variable [Code Input ℕ] [Code Output ℕ] [∀ w, Code Input (BitVec w)]
    [∀ w, Code Output (BitVec w)] [WordCodeCompat Input] [WordCodeCompat Output]

/-- One scale and one constant work on all inputs. The budget may absorb input length,
or just equal the source time bound. -/
theorem compileTD_sound (ops : List WordRAM.Operation) (prog : Prog)
    (hsup : (compileNat (compileBlock prog)).supported ops)
    (hwf : prog.wf) (spec : IOSpec Input Output) (W T : Input → ℕ)
    (hW1 : ∀ x, 1 ≤ W x)
    (hPoly : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d)
    (hExec : Realizes prog spec W T) (budget : Input → ℕ) (hb : ∀ x, T x ≤ budget x) :
    ∃ scale C : ℕ,
      let alg := compileTD (Input := Input) (Output := Output) ops prog hsup scale
      Solves alg (tdWordRAM ops) spec ∧
        ∀ x, HaltsWithin alg (tdWordRAM ops) x (C * budget x) := by
  obtain ⟨scale, hs⟩ := compilerScale prog W T hPoly
  let bp := compileBlock prog
  let np := compileNat bp
  let alg := compileTD (Input := Input) (Output := Output) ops prog hsup scale
  let A := compileBlockStepFactor prog
  let S := compileNatStepFactor bp
  let C := 6 * (S * (A + 1)) + 900
  let result := Runnable.run alg (tdWordRAM ops)
  have run (x : Input) : ∃ st, result.status x (C * budget x) = .halted st ∧
      spec.valid x (result.output st) := by
    obtain ⟨y, st, k, hex, hk, hi, ho, hy⟩ := hExec x
    obtain ⟨bf, kb, br, hkb, _, hbi, hbo⟩ := compileBlock_sound hwf hex
    have hkb' : kb ≤ A * T x + 1 :=
      hkb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hk) _)
    let w := alg.wordSize x
    obtain ⟨hw, hm, hW, hc, hspace⟩ := hs x w kb le_sup_right hkb'
    let size := 3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * kb + 3 * T x + 4
    let mem := compileNatMaxMem bp kb
    change size + mem + 64 < 2 ^ w at hspace
    have hu : size ≤ 2 ^ w := by omega
    have hx : ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w :=
      fun _ hn => lt_of_le_of_lt (le_inputMetric x hn) hm
    obtain ⟨t, hdr, packets, low, high⟩ :=
      TapeBridge.prepare x hw hx (by unfold size; omega) hu
    obtain ⟨_, hF, hframe⟩ := compileBlock_wfFrame prog hwf
    obtain ⟨nf, kn, nr, hkn, _, hpre, hpost, _⟩ :=
      compileNat_sound bp hF hframe (compileBlock_targets_lt prog hwf)
        (compileBlock_retTable_lt prog) (hW1 x) br t packets hW
        (show mem ≤ 2 ^ w by omega) hu hc le_rfl (by unfold size; omega)
    have hwidth : natProgWidth np ≤ w := le_sup_left
    obtain ⟨steps, pt, hsteps, hrun, hfinal⟩ :=
      compileProgram_sound ops np hsup hwidth (by unfold size; omega)
        ((hW1 x).trans hW) le_rfl hspace t hdr (TapeBridge.initial w x) low high nr
    have htime : steps ≤ C * budget x := by
      have ht := (hex.steps_pos.trans_le hk).trans_le (hb x)
      exact compilerCharge A S _ kb kn steps ht
        (hkb'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A (hb x)) _)) hkn hsteps
    have halted := halted_of_le hrun htime
    have hout : ∀ n ∈ Code.encode (Value := ℕ) y, n < 2 ^ w := by
      rw [← ho]
      exact fun n hn => (hex.outputBound (by simp) n hn).trans_le hW
    have hlen := hex.outStream_le
    rw [ho] at hlen
    simp only [List.length_nil, Nat.zero_add] at hlen
    rw [hbi, hi, List.length_nil, Nat.sub_zero] at hpre hpost
    rw [hbo, ho] at hpost
    have hdecode := TapeBridge.finish x y hw hx hout pt (by unfold size; omega)
      hu low hfinal hpre hpost
    refine ⟨⟨w, ⟨⟨epiloguePC np.length + 24,
      Nat.add_lt_add_left (by decide : 24 < epilogueLen) _⟩, pt⟩⟩,
      ?_, ?_⟩
    · dsimp only [result, Runnable.run, TDAlgorithm.atWordSize, tdWordRAM, TapeMemory.init, id_eq]
      exact congrArg (Status.map (fun st => Sigma.mk (β := fun w' =>
        Program.State (Fin (totalPCs np.length)) (Tape (BitVec w') (BitVec w'))) w st)) halted
    · exact (congrArg (spec.valid x) hdecode.symm).mp hy
  refine ⟨scale, C, ?_, ?_⟩
  · intro x
    obtain ⟨st, hr, hv⟩ := run x
    exact ⟨_, ⟨_, st, hr, rfl⟩, hv⟩
  · intro x
    obtain ⟨st, hr, _⟩ := run x
    exact ⟨st, hr⟩

/-- Choose any target supporting the operations used by the compiled program.
Choose `budget := T` to charge only source steps, or supply any larger budget. -/
theorem solvableWithin_of_supported (ops : List WordRAM.Operation) (prog : Prog)
    (hsup : (compileNat (compileBlock prog)).supported ops)
    (hwf : prog.wf) (spec : IOSpec Input Output) (W T : Input → ℕ)
    (hW1 : ∀ x, 1 ≤ W x)
    (hPoly : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d)
    (hExec : Realizes prog spec W T) (budget : Input → ℕ) (hb : ∀ x, T x ≤ budget x) :
    ∃ C : ℕ, (tdWordRAM ops).SolvableWithin spec (fun x => C * budget x) := by
  obtain ⟨scale, C, hs, ht⟩ :=
    compileTD_sound ops prog hsup hwf spec W T hW1 hPoly hExec budget hb
  exact ⟨C, _, inferInstance, _, _, scale, hs, ht⟩

/-- Compile an execution proof to the arithmetic word RAM. -/
theorem solvableWithin_of_exec (prog : Prog) (hwf : prog.wf)
    (spec : IOSpec Input Output) (W T : Input → ℕ)
    (hW1 : ∀ x, 1 ≤ W x)
    (hPoly : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d)
    (hExec : Realizes prog spec W T) :
    ∃ C : ℕ, (tdWordRAM [.less, .add, .sub, .mul, .div]).SolvableWithin spec
      (fun x => C * (T x + (Code.encode (Value := ℕ) x).length + 1)) := by
  let ops : List WordRAM.Operation := [.less, .add, .sub, .mul, .div]
  have hsup := compileNat_supported (compileBlock prog) ops
    (by simp [ops]) (by simp [ops]) (by simp [ops]) (.inr (by simp [ops]))
  exact solvableWithin_of_supported ops prog hsup hwf spec W T hW1 hPoly hExec
    (fun x => T x + (Code.encode (Value := ℕ) x).length + 1) (fun _ => by omega)

/-- Compile without multiplication or division, even in the memory and I/O routines. -/
theorem solvableWithin_of_exec_noMulDiv (prog : Prog) (hwf : prog.wf)
    (hNoMD : prog.usesMulDiv = false)
    (spec : IOSpec Input Output) (W T : Input → ℕ)
    (hW1 : ∀ x, 1 ≤ W x)
    (hPoly : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d)
    (hExec : Realizes prog spec W T) :
    ∃ C : ℕ, (tdWordRAM [.less, .add, .sub]).SolvableWithin spec
      (fun x => C * (T x + (Code.encode (Value := ℕ) x).length + 1)) := by
  let ops : List WordRAM.Operation := [.less, .add, .sub]
  have hsup := compileNat_supported (compileBlock prog) ops
    (by simp [ops]) (by simp [ops]) (by simp [ops]) (.inl (compileBlock_usesMulDiv prog hNoMD))
  exact solvableWithin_of_supported ops prog hsup hwf spec W T hW1 hPoly hExec
    (fun x => T x + (Code.encode (Value := ℕ) x).length + 1) (fun _ => by omega)

end Formalgo.Lib.IR.AlgoIR
