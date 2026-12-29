import Engine.MethodPostprocess
import BlockFlow.MaxFlow.Bridge.Boundary
import BlockFlow.Algo.FinitePrice

/-!
# Combining a priced finite core with the public graph interfaces

One pair of programs serves all exponents. The accounting keeps
word steps, transfers, replay digits and numerical operations
explicit. Realizing the numerical operations on a word machine
is a separate obligation.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen Resource

variable (P : Input) (provider : ProviderFamily) (s : Stages) (a : ℕ)

/-- Decode the public result in the original label space. -/
noncomputable def publicAnswer (xs : List (Fin 2)) :=
  Return.result P (publicTape provider a xs s (Check.graph P)).1.value

/-- Reserve one unit per supplied digit, including unused bits.
Time for each boundary call is reserved at its full allowance. -/
noncomputable def publicCharge (w : Boundary) (n : ℕ) (xs : List (Fin 2)) :=
  let r := publicTape provider a xs s (Check.graph P)
  w.frontTime P + w.returnTime P +
    Boundary.transfer (Check.graph P) (P.candidate provider a xs) + r.2 +
    total r.1.work + n

variable {provider s a} {n : ℕ}

-- Sketch: Erase the final projection without changing any bit requests.
theorem core_budget
    (h : (finiteFlowM provider a (Check.graph P)).Within (fun _ => 1) n) :
    (P.normalized.finiteCore provider a).Within (fun _ => 1) n := by
  rwa [finiteFlowM_graph, Method.within_map_iff] at h

-- Sketch: The metered search is unchanged. Add the two scan bills,
-- both machine allowances and the reserved tape.
theorem publicCharge_le (hs : s.Valid) (w : Boundary) (xs : List (Fin 2))
    (h : total (finiteTape provider a (Check.graph P) xs).work ≤ n) :
    P.publicCharge provider s a w n xs ≤
      w.factor * ((Pack.labelBits P + 1) * (P.m + 1)) + 2 * n := by
  obtain ⟨_, he, hg⟩ := P.publicTape_refines provider a xs hs
  have ht := Boundary.transfer_le P (P.normalized.replayProposal provider a xs).value
  unfold publicCharge
  dsimp only
  rw [he, two_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add (w.bill_le P _ _ ht hg) h) _

/-- A public driver with quantified word witnesses and an explicit error law. -/
def PublicContract (w : Boundary) (provider : ProviderFamily) (s : Stages) (a n : ℕ) :=
  (P.normalized.finiteCore provider a).Within (fun _ => 1) n ∧
  (∀ xs, w.Runs P s (P.candidate provider a xs) ∧
    P.publicCharge provider s a w n xs ≤
      w.factor * ((Pack.labelBits P + 1) * (P.m + 1)) + 2 * n) ∧
  (∀ xs o, P.publicAnswer provider s a xs = some o → P.MaxFlowSolved o) ∧
  (Law.uniform (Fin 2)).probability n
    (fun xs => P.publicAnswer provider s a xs = none) ≤ 1 / ((P.m : ℚ) + 1) ^ a

-- Sketch: Install the two machines and transport both success events
-- by the pointwise identity for the decoded answer.
theorem ProviderFamily.public_contract (hs : s.Valid) (hr : s.Realized)
    (h : ∀ a, provider.Efficient a) :
    ∃ w : Boundary, ∀ a, ∃ C d : ℕ, ∀ P : Input,
      P.PublicContract w provider s a (C * (P.m + 1) * P.inputBits ^ d) := by
  obtain ⟨w,hw⟩ := Boundary.exists_runs hr
  refine ⟨w,fun a => ?_⟩
  obtain ⟨C,d,hC⟩ := h a
  refine ⟨C,d,fun Q => ?_⟩
  obtain ⟨hb,ht,hsol,hfail⟩ := hC Q
  have he : Q.publicAnswer provider s a = Q.finiteTapeAnswer provider a :=
    funext fun xs => (Q.publicTape_refines provider a xs hs).1
  unfold PublicContract
  rw [he]
  exact ⟨Q.core_budget hb, fun xs => ⟨hw Q _, Q.publicCharge_le hs w xs (ht xs)⟩, hsol, hfail⟩

end BlockFlow.MaxFlow.Input
