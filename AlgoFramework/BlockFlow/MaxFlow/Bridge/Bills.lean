import Engine.MethodReprice
import BlockFlow.MaxFlow.Bridge.Machines
import BlockFlow.MaxFlow.Bridge.Materialize
import BlockFlow.MaxFlow.Bridge.Queries

/-!
# Aggregate bills for the adaptive threshold stage

The builder runs on a serialized compact graph and a legal midpoint.
Each such call has a TD halting time and a separate structural charge
for indexing its result and preparing the solver. Both sums apply to
the same adaptive search without assuming correct numerical replies.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable (P : Input)

abbrev Midpoint := Fin (P.normalized.capSum + 1)

/-- Per-midpoint structural charge for the exact table returned by the program. -/
noncomputable def setupFee (s : Stages) (i : P.Midpoint) : ℕ :=
  let b := scaleBits P.normalized.decisionScale
  (P.normalized.unpackSeedPlan i.val b (100 * b) (s.make (Check.graph P.normalized, i.val))).cost

-- Sketch: The checked seed table has precisely the reduced edge count.
theorem setupFee_le {s : Stages} (hs : s.Valid) (i : P.Midpoint) :
    P.setupFee s i ≤ 370 * (P.m + 1) + 200 * P.inputBits := by
  have hr := (hs.make (Check.graph P.normalized, i.val)).2
    P.normalized P.normalized_positive rfl
  have he := P.unpackSeedPlan_normalized_cost i.val (scaleBits P.normalized.decisionScale)
    (100 * scaleBits P.normalized.decisionScale) hr
  have hb := P.normalized_bits
  apply he.trans
  omega

/-- The sum of a chosen charge over the actual adaptive calls. -/
def SeedBill (charge : P.Midpoint → ℕ) (budget : ℕ) : Prop :=
  ∀ {V : Type} [Inhabited V] (hCost k : ℕ),
    (P.normalized.callSearch (V := V) hCost k (Front.expected P.normalized)).Within
      (Method.Extra.price charge) budget

-- Sketch: Lower the per-request envelope to the actual charge,
-- retaining zero for calls to the numerical method.
theorem seedBill_bound {charge : P.Midpoint → ℕ} {b : ℕ} (h : ∀ i, charge i ≤ b) :
    P.SeedBill charge ((P.inputBits + 1) * b) := by
  intro V inst hCost k
  apply (P.callSearch_within hCost k b).reprice
  rintro (i | q)
  · exact h i
  · exact le_rfl

-- Sketch: Choose one compiled program before the graph is given.
-- For each graph take the witnessed halting time at every legal
-- midpoint. Bound the two sums separately on the same request tree.
theorem seed_bills {s : Stages} (hr : s.Realized) (hs : s.Valid) :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (p : TDAlgorithm Check.Instruction PC Seed.Raw Seed.Result) (scale : ℕ),
      (∀ x, p.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      ∀ P : Input, ∃ t : P.Midpoint → ℕ,
        (∀ i : P.Midpoint, let x := (Check.graph P.normalized, i.val)
          Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) x (s.make x) ∧
          HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) x (t i) ∧
          p.wordSize x ≤ p.width + scale * (P.inputBits + 1)) ∧
        P.SeedBill t ((P.inputBits + 1) * (C * (38 * P.m + 66))) ∧
        P.SeedBill (P.setupFee s) ((P.inputBits + 1) * (370 * (P.m + 1) + 200 * P.inputBits)) := by
  obtain ⟨C, PC, inst, p, scale, hbits, ho, hc⟩ := hr.make
  refine ⟨C, PC, inst, p, scale, hbits, ?_⟩
  intro P
  have hb (i : P.Midpoint) := hc P i.val (Nat.le_of_lt_succ i.isLt)
  choose ticks ht hh using fun i => (hb i).2
  exact ⟨ticks, fun i => ⟨ho _, hh i, (hb i).1⟩, P.seedBill_bound ht,
    P.seedBill_bound (P.setupFee_le hs)⟩

end BlockFlow.MaxFlow.Input
