import MachineKit.Simulation
import MachineKit.Framed
import Formalgo.Lib.IR.Compile

/-! Compose the shared AlgoIR passes with any exact target. This theorem
requires no bit-width estimate. The word backend separately uses a
polynomial envelope to choose a uniform scale. -/
namespace MachineKit.Portable.Target
open Formalgo Formalgo.Lib.IR

variable {V Op : Type} [Inhabited V] (m : Target V Op)
    {I O : Type} [Code I Nat] [Code O Nat]

/-- Formalgo's time judgment with an explicitly declared, interleaved
encoding. Each input cell uses six physical cells plus a fixed prefix.
There are no changes to global Code instances. -/
abbrev Within (spec : IOSpec I O) (time : I → Nat) : Prop :=
  @Semantics.SolvableWithin _ _ (Tape Nat V) _ _ I O _ inferInstance _ _ _
    (Framed.inputCode m.cells I) (Framed.outputCode m.cells O) m.machine.semantics spec time

private theorem extend {PC : Type} [Fintype PC] {prog : Program PC (Instr V Op) Bool}
    {s f : Program.State PC (Tape Nat V)} {i j : Nat}
    (halt : prog.run m.machine.semantics i s = .halted f) (le : i ≤ j) :
    prog.run m.machine.semantics j s = .halted f := by
  induction i generalizing j s with
  | zero => simp [Program.run] at halt
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Program.run] at halt ⊢
      cases e : prog.step m.machine.semantics s with
      | halted _ => rw [e] at halt; exact halt
      | running _ => rw [e] at halt; exact ih halt (by omega)

private theorem charge (a b k i j t : Nat) (pos : 1 ≤ t) (hk : k ≤ t)
    (hi : i ≤ a * k + 1) (hj : j ≤ b * i + 100) :
    4 * j ≤ (4 * (b * (a + 1)) + 400) * t := by
  have hi' : i ≤ (a + 1) * t := by
    have := Nat.mul_le_mul_left a hk
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have := Nat.mul_le_mul_left b hi'
  rw [← Nat.mul_assoc] at this
  rw [Nat.add_mul, Nat.mul_assoc 4]
  omega

variable [Framed.Decodes I] [Framed.Decodes O]

/-- Reuse the same source correctness, cost and allocation proof for
integer and real targets. The compiled program is fixed before seeing x. -/
theorem compile (prog : Prog)
    (support : (compileNat (compileBlock prog)).supported m.supports)
    (wf : prog.wf) {spec : IOSpec I O} {W T : I → Nat}
    (pos : ∀ x, 1 ≤ W x) (exec : AlgoIR.Realizes prog spec W T)
    (budget : I → Nat) (le : ∀ x, T x ≤ budget x) :
    ∃ C : Nat, m.Within spec (fun x => C * budget x) := by
  let bp := compileBlock prog
  let np := compileNat bp
  let C := 4 * (compileNatStepFactor bp * (compileBlockStepFactor prog + 1)) + 400
  let alg : Algorithm (PC np) (Instr V Op) Bool Nat V I O :=
    ⟨m.program np, Framed.coding m.cells I O⟩
  let result := Runnable.run alg m.machine.semantics
  have solve (x : I) : ∃ final, result.status x (C * budget x) = .halted final ∧
      spec.valid x (result.output final) := by
    obtain ⟨y, st, k, hex, hk, hi, ho, hy⟩ := exec x
    obtain ⟨bf, kb, br, hkb, _, hbi, hbo⟩ := compileBlock_sound wf hex
    let size := 3 + 3 * (Code.encode (Value := Nat) x).length + 3 * kb + 4
    let memory := compileNatMaxMem bp kb
    let cap := W x + memory + size + natProgMaxConst np + 1
    obtain ⟨init, packets, ready⟩ := Framed.prepare (B := O) m.cells x size
      (by unfold size; omega)
    obtain ⟨_, hf, frame⟩ := compileBlock_wfFrame prog wf
    obtain ⟨nf, kn, nr, hkn, _, pre, post, _⟩ :=
      compileNat_sound bp hf frame (compileBlock_targets_lt prog wf)
        (compileBlock_retTable_lt prog) (pos x) br init packets
        (show W x ≤ cap by unfold cap; omega)
        (show memory ≤ cap by unfold cap; omega)
        (show size ≤ cap by unfold cap; omega)
        (show natProgMaxConst np < cap by unfold cap; omega) le_rfl le_rfl
    obtain ⟨u, rep, run⟩ := m.simulate support nr ready
    have bound : 4 * kn ≤ C * budget x :=
      charge _ _ _ _ _ _ ((hex.steps_pos.trans_le hk).trans_le (le x)) (hk.trans (le x)) hkb hkn
    rw [hbi, hi, List.length_nil, Nat.sub_zero] at pre post
    rw [hbo, ho] at post
    have decode := Framed.finish m.cells x y rep packets pre (fun j hj => (post j hj).2.1)
    refine ⟨⟨(index np nf.pc, 3), u⟩, m.extend run bound, ?_⟩
    exact (congrArg (spec.valid x) decode.symm).mp hy
  refine ⟨C, PC np, inferInstance, m.program np, ?_, ?_⟩
  · intro x
    obtain ⟨st, hr, hv⟩ := solve x
    exact ⟨_, ⟨_, st, hr, rfl⟩, hv⟩
  · intro x
    obtain ⟨st, hr, _⟩ := solve x
    exact ⟨st, hr⟩

end MachineKit.Portable.Target
