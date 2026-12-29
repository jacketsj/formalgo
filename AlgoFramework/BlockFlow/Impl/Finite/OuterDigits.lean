import BlockFlow.Impl.Finite.OuterInstalledProvider
import BlockFlow.Gen.SignTape

/-!
# Generating the finite search's randomness with individual fair bits

Use the same bit interface for both channels. The reduction
preserves the joint law of the adaptive program and charges each
sign to the single bit used in its generation.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open scoped ENNReal

abbrev DigitRet (_ : Unit) := Fin 2

noncomputable def digitProvide : ∀ q, PMF (DigitRet q) :=
  fun _ => PMF.uniformOfFintype (Fin 2)

def drawDigit : Method DigitRet (Fin 2) := Method.ask (R := DigitRet) ()

def randomPrice : Level.SignQuery ⊕ Unit → ℕ
  | .inl q => q.vertices * q.rounds
  | .inr _ => 1

def drawRandom : Method.Reduction FiniteRandomRet DigitRet
  | .inl q => signTape drawDigit q.vertices q.rounds
  | .inr _ => drawDigit

-- Sketch: Each entry of a sign tape requires one bit.
theorem drawRandom_within (q : Level.SignQuery ⊕ Unit) :
    (drawRandom q).Within (fun _ => 1) (randomPrice q) := by
  have hd : drawDigit.Within (fun _ => 1) 1 := Method.within_ask (R := DigitRet) () _
  cases q with
  | inl s => exact signTape_within drawDigit hd s.vertices s.rounds
  | inr => exact hd

-- Sketch: Sign rows are uniform Boolean tables, with independent
-- rows and independent requests. The numerical digit passes through.
theorem drawRandom_law {A : Type} (p : Method FiniteRandomRet A) :
    (p.link drawRandom).interpret digitProvide = p.interpret finiteRandomProvide := by
  have hd : drawDigit.interpret digitProvide = PMF.uniformOfFintype (Fin 2) :=
    Method.interpret_ask (R := DigitRet) () _
  rw [Method.interpret_link]
  apply congrArg (fun serve => p.interpret serve)
  funext q
  cases q with
  | inl s => exact signTape_law drawDigit digitProvide hd s.vertices s.rounds
  | inr => exact hd

end BlockFlow.MaxFlow.Input
