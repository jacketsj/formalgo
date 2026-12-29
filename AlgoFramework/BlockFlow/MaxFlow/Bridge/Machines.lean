import BlockFlow.MaxFlow.Bridge.Stages

/-!
# Word-RAM realizations of the three entry points

The three existential witnesses are chosen once, before receiving
a graph or numerical proposal. Each can be run independently.
These statements leave memory transfer and control between calls open.
-/

namespace BlockFlow.MaxFlow

open Engine Engine.Library Check
open Formalgo Formalgo.Lib.IR MachineKit.Control

/-- Exact outputs of three separately compiled programs, including
the size bounds at public inputs and legal search midpoints. -/
structure Stages.Realized (s : Stages) : Prop where
  front : ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
      (p : TDAlgorithm Instruction PC Graph Front.Output) (scale : ℕ),
    (∀ g, p.wordBits g ≤ scale * TDMachine.logInputSize g) ∧
    (∀ g, Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) g (s.front g)) ∧
    ∀ P : Input, p.wordSize (graph P) ≤ p.width + scale * (Pack.labelBits P + 1) ∧
      ∃ t ≤ C * ((Pack.labelBits P + 1) * (32 * P.m + 129)),
        HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) (graph P) t
  make : ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
      (p : TDAlgorithm Instruction PC Seed.Raw Seed.Result) (scale : ℕ),
    (∀ x, p.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
    (∀ x, Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) x (s.make x)) ∧
    ∀ (P : Input) (F : ℕ), F ≤ P.normalized.capSum →
      p.wordSize (graph P.normalized, F) ≤ p.width + scale * (P.inputBits + 1) ∧
      ∃ t ≤ C * (38 * P.m + 66),
        HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) (graph P.normalized, F) t
  finish : ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
      (p : TDAlgorithm Instruction PC Claim Return.Output) (scale : ℕ),
    (∀ x, p.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
    (∀ x, Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) x (s.finish x)) ∧
    (∀ x : Claim, HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) x
      (C * ((x.1.1.log2 + 1) * (10 * Pack.count x.1 + 28) +
        55 * Pack.count x.1 + x.2.2.length + 99))) ∧
    ∀ (P : Input) (y : Nat × List Nat), FlowBounded P.normalized y →
      p.wordSize (graph P, y) ≤ p.width + scale * (Pack.labelBits P + 1)

-- Sketch: The equality components of the three public postconditions
-- pin down every word of the result, including malformed-input cases.
theorem stages_realized : stages.Realized := by
  constructor
  · obtain ⟨C, PC, i, p, scale, hbits, hs, _, ht⟩ := Front.word_front
    refine ⟨C, PC, i, p, scale, hbits, ?_, ht⟩
    intro g
    obtain ⟨r, h, he⟩ := hs g
    have hr : r = stages.front g := Prod.ext he.1.1 (he.2.1.trans (by rw [he.1.1]; rfl))
    exact hr ▸ h
  · obtain ⟨C, PC, i, p, scale, hbits, hs, _, ht⟩ := Seed.word_seed
    refine ⟨C, PC, i, p, scale, hbits, ?_, ht⟩
    intro x
    obtain ⟨r, h, he⟩ := hs x
    rw [← he.1] at h
    exact h
  · obtain ⟨C, PC, i, p, scale, hbits, hs, ht, hw⟩ := Return.word_return
    refine ⟨C, PC, i, p, scale, hbits, ?_, ht, hw⟩
    intro x
    obtain ⟨r, h, he⟩ := hs x
    rw [he.1] at h
    exact h

end BlockFlow.MaxFlow
