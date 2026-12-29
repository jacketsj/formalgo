import BlockFlow.MaxFlow.Bridge.FiniteGate

/-!
# Fixed boundary programs for every finite provider

The same pair of word programs is used for every graph, error
exponent and outcome. Charge the return allowance on every path,
even when the metric gate prevents dispatch.
-/

namespace BlockFlow.MaxFlow

open Formalgo Formalgo.Lib.IR MachineKit.Control Check

/-- The two disjoint word programs and their uniform timing constants. -/
structure Boundary where
  FC : Type
  RC : Type
  finiteFront : Fintype FC
  finiteReturn : Fintype RC
  front : TDAlgorithm Instruction FC Graph Front.Output
  finish : TDAlgorithm Instruction RC Claim Return.Output
  fscale : ℕ
  rscale : ℕ
  cf : ℕ
  cr : ℕ

namespace Boundary

attribute [local instance] finiteFront finiteReturn

variable (w : Boundary) (P : Input)

def frontTime :=
  w.cf * ((Pack.labelBits P + 1) * (32 * P.m + 129))

def returnTime :=
  w.cr * ((P.n.log2 + 1) * (10 * P.m + 28) + 56 * P.m + 99)

/-- The gate can run on the proposal before invoking the return program. -/
def Runs (s : Stages) (y : Nat × List Nat) : Prop :=
  let ram := tdWordRAM MachineKit.Portable.wordArithmetic
  Outputs w.front ram (graph P) (s.front (graph P)) ∧
  w.front.wordSize (graph P) ≤ w.front.width + w.fscale * (Pack.labelBits P + 1) ∧
  (∃ t ≤ w.frontTime P, HaltsWithin w.front ram (graph P) t) ∧
  (Return.fits P.m P.normalized.capMax y = true →
    Outputs w.finish ram (graph P, y) (Return.gated s.finish P.normalized.capMax (graph P) y) ∧
    w.finish.wordSize (graph P, y) ≤ w.finish.width + w.rscale * (Pack.labelBits P + 1) ∧
    HaltsWithin w.finish ram (graph P, y) (w.returnTime P))

-- Sketch: Choose the two compiled programs before the graph and proposal.
theorem exists_runs {s : Stages} (hs : s.Realized) :
    ∃ w : Boundary, ∀ P y, w.Runs P s y := by
  obtain ⟨cf,F,fi,f,fs,_,hf,hb⟩ := hs.front
  obtain ⟨cr,R,ri,r,rs,_,hr⟩ := Return.gated_word hs
  exact ⟨⟨F,R,fi,ri,f,r,fs,rs,cf,cr⟩,
    fun Q y => ⟨hf _, (hb Q).1, (hb Q).2, hr Q y⟩⟩

/-- Charge graph length, three terminal checks, copying three edge fields,
two endpoint checks, building four columns and materializing the candidate.
The gate's two passes are separate. -/
def transfer (g : Graph) (y : Nat × List Nat) := 10 * Pack.count g + y.2.length + 4

-- Sketch: The failed proposal materializes no edge entries.
theorem transfer_le (z : Option (Input.Proposal P.normalized.m)) :
    transfer (graph P) (P.normalized.sendFlow z) ≤ 11 * P.m + 4 := by
  rw [transfer, Pack.count_graph]
  have hl : (P.normalized.sendFlow z).2.length ≤ P.normalized.m := by
    rcases z with _ | ⟨v,f⟩ <;> simp [Input.sendFlow]
  change _ ≤ P.m at hl
  omega

/-- Combined program multipliers and remaining scans. -/
def factor := 129 * w.cf + 155 * w.cr + 13

-- Sketch: Use the public label width once, including the empty graph.
theorem bill_le (t g : ℕ) (ht : t ≤ 11 * P.m + 4) (hg : g ≤ 2 * P.m + 5) :
    w.frontTime P + w.returnTime P + t + g ≤ w.factor * ((Pack.labelBits P + 1) * (P.m + 1)) := by
  have hl : P.n.log2 + 1 ≤ Pack.labelBits P := le_max_left _ _
  unfold frontTime returnTime factor
  rw [Nat.add_mul (129 * w.cf + 155 * w.cr) 13, Nat.add_mul (129 * w.cf) (155 * w.cr)]
  rw [Nat.add_assoc _ t g]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · rw [Nat.mul_comm 129, Nat.mul_assoc, Nat.mul_left_comm 129]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    · rw [Nat.mul_comm 155, Nat.mul_assoc, Nat.mul_left_comm 155]
      calc
        _ ≤ w.cr * ((Pack.labelBits P + 1) * (10 * P.m + 28) + 56 * P.m + 99) := by
          gcongr
          omega
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          nlinarith
  · nlinarith

end Boundary

end BlockFlow.MaxFlow
