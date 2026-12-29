import BlockFlow.MaxFlow.Bridge.Machines

/-!
# Word-size precondition of the final machine call

Reject wrong lengths and oversized fields before dispatching the
return machine. The cap maximum is available in the front header.
No maximum flow can be rejected by this check. The scan is expressed
on natural numbers and has a separate structural charge.
-/

namespace BlockFlow.MaxFlow

open Engine Engine.Library Check

namespace Return

/-- Inspect the length, claimed value and each edge word. -/
def fits (m M : ℕ) (y : Nat × List Nat) : Bool :=
  decide (y.2.length = m) && decide (y.1 ≤ m * M) && y.2.all (fun v => decide (v ≤ M))

-- Sketch: The three tests give exactly the metric hypotheses.
theorem fits_iff (P : Input) (y : Nat × List Nat) :
    fits P.m P.capMax y = true ↔ FlowBounded P y := by
  simp [fits, FlowBounded, and_assoc]

-- Sketch: A correctly sized list is reproduced by reading each
-- index once. Hence the bound for canonical encodings also applies
-- to every successful untrusted proposal.
theorem accepted_bounded (P : Input) (y : Nat × List Nat)
    (h : (run (graph P, y)).1 = 1) : FlowBounded P.normalized y := by
  obtain ⟨hl, hs⟩ := (accepts P y).mp h
  have hb := P.submit_bounded hs
  have he : P.normalized.submit (readFlow P.normalized y) = y := by
    refine Prod.ext rfl ?_
    change List.ofFn (flow P.normalized y) = y.2
    apply List.ext_getElem
    · rw [List.length_ofFn, hl]; rfl
    intro i hi hj
    simp [flow, List.getD, hj]
  rw [he] at hb
  exact hb

/-- A rejection has no payload. The public decoder ignores its other fields. -/
def gated (finish : Claim → Output) (M : ℕ) (g : Graph) (y : Nat × List Nat) : Output :=
  if fits (Pack.count g) M y then finish (g, y) else (0, 0, [], [], [])

-- Sketch: If the gate rejects, the unguarded verifier must also
-- reject, so both decoded answers are absent.
theorem gated_eq {s : Stages} (hs : s.Valid) (P : Input) (y : Nat × List Nat) :
    result P (gated s.finish P.normalized.capMax (graph P) y) =
      result P (s.finish (graph P, y)) := by
  rw [gated, Pack.count_graph]
  split
  · rfl
  · rename_i hf
    have hx : (s.finish (graph P, y)).1 ≠ 1 := by
      rw [(hs.finish _).1]
      exact fun h => hf ((fits_iff P.normalized y).mpr (accepted_bounded P y h))
    simp [result, hx]

/-- Charge one pass to count the entries and one to compare them.
The five scalar operations cover the length test, product, value
test and two conjunctions. -/
def gatePlan (m M : ℕ) (y : Nat × List Nat) : Charged Bool :=
  Charged.pay (2 * y.2.length + 5) (fits m M y)

-- Sketch: A proposal is either empty or a full vector.
theorem gatePlan_cost (P : Input) (M : ℕ) (z : Option (Input.Proposal P.m)) :
    (gatePlan P.m M (P.sendFlow z)).cost ≤ 2 * P.m + 5 := by
  rcases z with _ | ⟨v, f⟩ <;> simp [gatePlan, Input.sendFlow, Charged.pay]

open Formalgo Formalgo.Lib.IR MachineKit.Control

-- Sketch: The length test fixes the exact output-machine allowance.
-- The other two tests discharge its width hypothesis even if the
-- numerical proposal is infeasible.
theorem gated_word {s : Stages} (hr : s.Realized) :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (p : TDAlgorithm Instruction PC Claim Output) (scale : ℕ),
      (∀ x, p.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      ∀ (P : Input) (y : Nat × List Nat), fits P.m P.normalized.capMax y = true →
        Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) (graph P, y)
          (gated s.finish P.normalized.capMax (graph P) y) ∧
        p.wordSize (graph P, y) ≤ p.width + scale * (Pack.labelBits P + 1) ∧
        HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) (graph P, y)
          (C * ((P.n.log2 + 1) * (10 * P.m + 28) + 56 * P.m + 99)) := by
  obtain ⟨C, PC, inst, p, scale, hbits, ho, ht, hw⟩ := hr.finish
  refine ⟨C, PC, inst, p, scale, hbits, ?_⟩
  intro P y hf
  have hb := (fits_iff P.normalized y).mp hf
  rw [gated, Pack.count_graph, if_pos hf]
  refine ⟨ho _, hw _ _ hb, ?_⟩
  have hl : y.2.length = P.m := hb.1
  have hh := ht (graph P, y)
  simp only [Pack.count_graph, hl] at hh
  change HaltsWithin _ _ _ (C * ((P.n.log2 + 1) * (10 * P.m + 28) +
    55 * P.m + P.m + 99)) at hh
  rw [show 56 * P.m = 55 * P.m + P.m by omega, ← Nat.add_assoc]
  exact hh

end Return

end BlockFlow.MaxFlow
