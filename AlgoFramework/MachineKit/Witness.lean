import Formalgo.Lib.IR.Specification

/-! Shared output of natural-valued frontends. The certificate records
the growth estimate needed by the TD compiler. The exact target lemmas live in
MachineKit.Certificate and may use a weaker hypothesis. -/
namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

variable {I O : Type} [Code I Nat] [Code O Nat]

/-- A frontend supplies one program, one proof of the output relation,
and one estimate on its work. Constant factors are private to the frontend. -/
structure Certificate (p : Prog) (spec : IOSpec I O) (budget : I → Nat) : Prop where
  formed : p.wf
  proof : ∃ (W T : I → Nat) (factor : Nat),
    (∀ x, 1 ≤ W x) ∧
    (∃ C d : Nat, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d) ∧
    AlgoIR.Realizes p spec W T ∧ ∀ x, T x ≤ factor * budget x

variable {p : Prog} {spec goal : IOSpec I O} {budget total : I → Nat}

/-- Change the public statement without opening a compiler proof. -/
theorem Certificate.refine (c : Certificate p spec budget)
    (valid : ∀ i o, spec.valid i o → goal.valid i o) : Certificate p goal budget := by
  obtain ⟨W, T, factor, pos, growth, run, le⟩ := c.proof
  refine ⟨c.formed, W, T, factor, pos, growth, ?_, le⟩
  intro x
  obtain ⟨y, s, k, h, hk, hi, ho, ok⟩ := run x
  exact ⟨y, s, k, h, hk, hi, ho, valid _ _ ok⟩

theorem Certificate.bound (c : Certificate p spec budget)
    (estimate : ∃ k : Nat, ∀ i, budget i ≤ k * total i) : Certificate p spec total := by
  obtain ⟨W, T, factor, pos, growth, run, le⟩ := c.proof
  obtain ⟨k, hk⟩ := estimate
  refine ⟨c.formed, W, T, factor * k, pos, growth, run, fun i => ?_⟩
  rw [Nat.mul_assoc]
  exact (le i).trans (Nat.mul_le_mul_left factor (hk i))

end MachineKit.Portable
