import BlockFlow.MaxFlow.Bridge.WordEnvelope

/-! # Portable certificate before word lowering

Keep the installed source program together with its loader, writer,
and actual charged search. This is the same region used for the TD
word compilation, before selecting a representation of its values.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control Input.Resource

variable {call : Call}

-- Sketch: The same composed Mobile code and growth instance used by
-- the word theorem expose their original certificate.
theorem portable_certificate (r : VerifiedRegion call) :
    ∃ p : Prog, MachineKit.Portable.Certificate p
      ⟨fun (x : Raw) (y : Return.Output) => y = output call x⟩ (total (charge r.plan)) := by
  let R := region r
  letI := R.growth
  have h := R.code.certificate R.plan.correct
  exact ⟨_, h⟩

-- Sketch: The actual boundary and search charge is bounded by the
-- existing envelope. One extra unit is covered by increasing its
-- coefficient by one, since the public bit parameter is positive.
theorem portable_budget (r : VerifiedRegion call) (a : ℕ) (hp : SearchPrice r a) :
    ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
      total (charge r.plan) (funded P a xs) + 1 ≤ C * (P.m + 1) * (Pack.labelBits P + 1) ^ d := by
  obtain ⟨A, b, ha⟩ := charged r a hp
  obtain ⟨C, d, h⟩ := common_factor 1 0 0 (A + 1) b 0 0 0 0
  refine ⟨C, d, fun P xs hlen => ?_⟩
  have hb := total_bound P a (2 ^ reserve P a) xs r.plan
  have hc := ha P xs hlen
  have hpos : 1 ≤ (P.m + 1) * P.inputBits ^ b := by
    apply Nat.mul_pos (by omega)
    exact Nat.pow_pos (by unfold Input.inputBits; omega)
  have hsum : total (charge r.plan) (funded P a xs) + 1 ≤ labels P + (A + 1) * (P.m + 1) * P.inputBits ^ b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    change total (charge r.plan) (input P a (2 ^ reserve P a) xs) + 1 ≤ _
    unfold funded at hc
    omega
  have he := (h P).2.2
  simp only [Nat.one_mul] at he
  rw [Nat.mul_comm C (P.m + 1), Nat.mul_assoc]
  exact hsum.trans he

-- Sketch: Preserve one source program before a, P or the tape is
-- chosen. Only its public resource envelopes depend on the exponent.
theorem portable_funded (r : VerifiedRegion call) (hp : ∀ a, SearchPrice r a) :
    ∃ (p : Prog) (budget : Raw → ℕ), MachineKit.Portable.Certificate p
      ⟨fun (x : Raw) (y : Return.Output) => y = output call x⟩ budget ∧
      ∀ a : ℕ, ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
        budget (funded P a xs) + 1 ≤ C * (P.m + 1) * (Pack.labelBits P + 1) ^ d := by
  obtain ⟨p, hc⟩ := portable_certificate r
  exact ⟨p, _, hc, fun a => portable_budget r a (hp a)⟩

end BlockFlow.MaxFlow.WordFlow
