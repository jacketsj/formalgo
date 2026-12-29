import BlockFlow.MaxFlow.Bridge.WordReplay

/-! # Error law for the public word computation

Verification works on every possible output of the search.
Reliability requires agreement only on tapes of the reserved
length. Extra bits may be supplied without affecting the law.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open BlockFlow.MaxFlow.Input Resource

variable (P : BlockFlow.MaxFlow.Input)

noncomputable def tapeLength (a : Nat) := NumericalController.bits P.normalized (a+2)

theorem tape_eq (a : Nat) :
    tapeLength P a = P.normalized.digitLimit
      (fun Q => Q.checkedProviderBitBill (scaleBits Q.decisionScale) (a+2)) := by
  rw [tapeLength,NumericalController.bits,queryLimit_eq]
  rfl

theorem tape_linear (a : Nat) : Linear (fun P => tapeLength P a) := by
  simp_rw [tape_eq]
  exact searchDigits (checkedDigits (a+2))

theorem tape_within (a : Nat) :
    (finiteFlowM boundedProvider a (Check.graph P)).Within (fun _ => 1) (tapeLength P a) := by
  rw [tape_eq]
  exact P.finiteDigits boundedProvider (bounded_priced (a+2))

noncomputable def answer (call : Call) (a C : Nat) (xs : List (Fin 2)) :=
  Return.result P (output call (input P a C xs))

theorem sound (call : Call) (a C : Nat) (xs : List (Fin 2)) (o : P.MaxFlowResult)
    (h : answer P call a C xs = some o) : P.MaxFlowSolved o := by
  let y := flow (call (request (input P a C xs)))
  change Return.result P (Return.run (Check.graph P,y)) = some o at h
  unfold Return.result at h
  split at h
  · rename_i ht
    exact (Option.some.inj h) ▸ Return.sound P y ht
  · contradiction

theorem failure (call : Call) (a C n : Nat) (ht : tapeLength P a ≤ n)
    (hr : ∀ xs, xs.length = n → Realizes P a C xs call) :
    (Law.uniform (Fin 2)).probability n (fun xs => answer P call a C xs = none) ≤
      1 / ((P.m : ℚ) + 1) ^ a := by
  refine le_trans ?_ (P.finiteTape_failure boundedProvider bounded_reliable
    ((tape_within P a).mono ht))
  apply Law.probability_mono
  intro xs hl h
  have he : P.publicAnswer boundedProvider stages a xs =
      P.finiteTapeAnswer boundedProvider a xs :=
    (P.publicTape_refines boundedProvider a xs stages_valid).1
  rw [← he,← result_eq P a C xs (hr xs hl)]
  exact h

end BlockFlow.MaxFlow.WordFlow
