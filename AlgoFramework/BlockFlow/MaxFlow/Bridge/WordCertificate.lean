import BlockFlow.MaxFlow.Bridge.WordFunding

/-! # The end-to-end public machine interface

One finite control program handles every input size and
error exponent. The public caller supplies the magnitude
cap and the independently sampled finite bit list. The
program computes the normalized graph internally.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine Engine.Independent Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.Outer.StageWords.Controller
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Level

/-- Full word bounds and the law of the decoded output for a
fixed executable, with the label dependence made explicit. -/
def Certified (call : Call) : Prop :=
  ∃ (K : Nat) (PC : Type) (_ : Fintype PC) (m : TDAlgorithm Check.Instruction PC Raw Return.Output) (scale : Nat),
    (∀ x, m.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
    Solves m (tdWordRAM MachineKit.Portable.wordArithmetic) ⟨fun x y => y = output call x⟩ ∧
    ∀ a : Nat, ∃ A b C d E f : Nat, ∀ P : Input,
      tapeLength P a ≤ A*(P.m+1)*P.inputBits^b ∧
      (∀ xs : List (Fin 2), xs.length = tapeLength P a →
        let x := funded P a xs
        m.wordSize x ≤ m.width + scale * (P.n.log2+1+E*P.inputBits^f) ∧
        ∃ t ≤ K*(labels P + C*(P.m+1)*P.inputBits^d),
          HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic) x t) ∧
      (∀ xs o, answer P call a (2^reserve P a) xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability (tapeLength P a)
        (fun xs => answer P call a (2^reserve P a) xs = none) ≤
          1 / ((P.m : ℚ) + 1) ^ a

-- Sketch: Compile once before specializing to any public
-- data. The three monomials separately price tape, execution
-- and word width. Verification is unconditional.
theorem certify {raw : GraphMachine.Node}
    (hn : WordVisit.NodeLive raw) (ha : GraphMachine.CompactReplay raw)
    (D d : Nat) (hm : StepMetric (Refine.output (GraphMachine.output raw)) D d)
    (r : VerifiedRegion (NumericalController.output (GraphMachine.output raw) D d))
    (hp : ∀ a, SearchPrice r a) :
    Certified (NumericalController.output (GraphMachine.output raw) D d) := by
  obtain ⟨K,PC,inst,m,scale,hbits,hs,ht⟩ := machine r
  refine ⟨K,PC,inst,m,scale,hbits,hs,fun a => ?_⟩
  obtain ⟨A,b,hA⟩ := (tape_linear a).bound
  obtain ⟨C,e,hC⟩ := charged r a (hp a)
  obtain ⟨E,f,hE⟩ := selector a
  refine ⟨A,b,C,e,E,f,fun P => ⟨hA P,?_,sound P _ _ _,
    numerical_failure P hn ha D d hm a _ _ le_rfl le_rfl⟩⟩
  intro xs hlen
  obtain ⟨hw,t,hb,hh⟩ := ht P a (reserve P a) xs
  rw [hlen] at hw
  exact ⟨hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hE P)) _),
    t,hb.trans (Nat.mul_le_mul_left K (hC P xs hlen)),hh⟩

end BlockFlow.MaxFlow.WordFlow
