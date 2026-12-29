import BlockFlow.MaxFlow.Bridge.WordLaw
import BlockFlow.MaxFlow.Bridge.WordCost
import BlockFlow.Impl.Hierarchy.GraphRealizes

/-! # One physical word program for all public inputs

The program is fixed before choosing the graph, error exponent,
width reserve or digital tape. A well-formed input enjoys a
separate sparse packing charge and an explicit word-size bound.
Every returned pair is correct. The failure bound requires
the search replay proof on tapes of the indicated length.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine Engine.Independent Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Gen BlockFlow.Gen.BinaryRounding BlockFlow.Impl.Hierarchy BlockFlow.Impl.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 1000000

variable {call : Call}

theorem machine (r : VerifiedRegion call) :
    ∃ (K : ℕ) (PC : Type) (_ : Fintype PC)
        (m : TDAlgorithm Check.Instruction PC Raw Return.Output) (scale : ℕ),
      (∀ z, m.wordBits z ≤ scale * TDMachine.logInputSize z) ∧
      Solves m (tdWordRAM MachineKit.Portable.wordArithmetic)
        ⟨fun x y => y = output call x⟩ ∧
      ∀ (P : BlockFlow.MaxFlow.Input) (a W : ℕ) (xs : List (Fin 2)),
        let z := input P a (2^W) xs
        m.wordSize z ≤ m.width + scale * (bits P a W xs.length + 1) ∧
        ∃ t ≤ K*(boundaryCost P xs.length + r.plan.cost (request z)),
          HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic) z t := by
  obtain ⟨K,PC,inst,width,prog,scale,hs,ht⟩ := compiled r
  letI := inst
  let m : TDAlgorithm Check.Instruction PC Raw Return.Output :=
    ⟨width, prog, fun z => scale * TDMachine.logInputSize z⟩
  refine ⟨K,PC,inst,m,scale,fun _ => le_rfl,hs,fun P a W xs => ?_⟩
  exact ⟨WordMetric.wordSize_le m (fun _ => le_rfl) _ (metric_bound P a xs W),_,
    Nat.mul_le_mul_left _ (total_bound P a (2^W) xs r.plan),ht _⟩

variable {raw : GraphMachine.Node}

/-- Specialization to the guarded hierarchy inside the exact
numerical controller. Both stages consume the very same tape. -/
theorem numerical_failure (P : BlockFlow.MaxFlow.Input)
    (hn : WordVisit.NodeLive raw) (ha : GraphMachine.CompactReplay raw)
    (D d : Nat) (hmetric : StepMetric (Refine.output (GraphMachine.output raw)) D d)
    (a W n : Nat)
    (hW : globalCapBits (a+2) (scaleBits P.normalized.decisionScale) 240 ≤ W)
    (ht : tapeLength P a ≤ n) :
    (Law.uniform (Fin 2)).probability n (fun xs =>
      answer P (NumericalController.output (GraphMachine.output raw) D d)
        a (2^W) xs = none) ≤ 1 / ((P.m : ℚ) + 1) ^ a := by
  refine failure P _ a _ n ht ?_
  intro xs hlen
  exact numerical_realizes P a _ xs _ (GraphMachine.realizes _ _ hn ha)
    (Nat.pow_le_pow_right (by decide) hW) D d hmetric (by rw [hlen]; exact ht)

end BlockFlow.MaxFlow.WordFlow
