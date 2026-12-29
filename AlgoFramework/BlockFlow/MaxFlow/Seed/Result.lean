import BlockFlow.MaxFlow.Seed.Word
import BlockFlow.MaxFlow.Seed.Cost
import BlockFlow.MaxFlow.Seed.Objective

/-!
# Word-RAM initialization of the reduced threshold problem

The input is a compact graph and one proposed value. The output
encodes every reduced edge and the starting point with its objective,
at a common denominator of two. The word-size estimate applies to
all legal queries, with no assumed feasibility of the proposed value.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

open Formalgo Formalgo.Lib.IR MachineKit.Control

abbrev Result := List Row × Nat

/-- Row-by-row interpretation and starting objective at denominator two. -/
structure Ready (P : Input) (F : Nat) (hcap : ∀ e, 0 < P.cap e) (r : Result) : Prop where
  length : r.1.length = P.redEdges
  rows : ∀ i, Represents P F hcap i (read r.1 i.val)
  objective : (r.2 : ℝ) = 2 * (P.reduced F hcap).totalCost (P.start F)

/-- Include the exact output code even for malformed inputs. -/
def Valid (x : Raw) (r : Result) := output x = r ∧
  ∀ (P : Input) (hcap : ∀ e, 0 < P.cap e), x.1 = Check.graph P → Ready P x.2 hcap r

-- Sketch: Substitute the public table and apply the three scan results.
theorem valid (x : Raw) : Valid x (output x) := by
  refine ⟨rfl, ?_⟩
  rcases x with ⟨g,F⟩
  intro P hcap he
  change g = Check.graph P at he
  subst g
  exact ⟨length_eq P F, read_rep P F hcap, objective_eq P F hcap⟩

-- Sketch: Apply the generated witness to all raw requests, then
-- specialize its time and physical word width on compact inputs.
theorem word_seed :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Check.Instruction PC Raw Result) (scale : ℕ),
      (∀ x, a.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      Solves a (tdWordRAM MachineKit.Portable.wordArithmetic) ⟨Valid⟩ ∧
      (∀ x : Raw, HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x
        (C * (14 * x.1.1 + 10 * Pack.count x.1 + 38))) ∧
      ∀ (P : Input) (F : ℕ), F ≤ P.normalized.capSum →
        a.wordSize (Check.graph P.normalized, F) ≤ a.width + scale * (P.inputBits + 1) ∧
        ∃ t ≤ C * (38 * P.m + 66), HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic)
          (Check.graph P.normalized, F) t := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := compiled
  let a : TDAlgorithm Check.Instruction PC Raw Result :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C, PC, inst, a, scale, fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨r, hr, he⟩ := hs x
    change output x = r at he
    exact ⟨r, hr, he ▸ valid x⟩
  · intro x
    rw [← total_eq]
    exact ht x
  · intro P F hF
    exact ⟨WordMetric.wordSize_le a (fun _ => le_rfl) _ ((raw_metric P.normalized hF).trans
      (Check.normalized_limit P)), _, Nat.mul_le_mul_left C (packed_total P F), ht _⟩

end BlockFlow.MaxFlow.Seed
