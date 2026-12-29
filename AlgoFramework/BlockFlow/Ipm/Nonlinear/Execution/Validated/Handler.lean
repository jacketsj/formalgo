import BlockFlow.Ipm.Nonlinear.Execution.Refine

/-! # Numerical dispatch with retained sparse row data

The dispatcher receives the original indexed representation and
the Boolean result of structural validation, with its exact
logical interpretation available in the proof. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Validated

open Engine Spec Driver Loop Raw Adaptive Impl

variable {I : BlockInstance}

/-- Joint structural guard used before the numerical parameter search. -/
def Structural (d : Problem I) (cs : Cuts I) : Prop :=
  Gen.CutCoords.Overlap cs (cutOverlap d.R) ∧ ∀ C ∈ cs, C.Nonempty

/-- The actual rows represent precisely the sampled cut family.
The guard Boolean is equivalent to the structural conditions. -/
abbrev Handler (d : Problem I) :=
  (s : IpmState I) → Ready d s → (cs : Cuts I) →
    (rows : Vector (List (Fin (I.n+I.m))) cs.length) → Layout.Rows cs rows →
    (good : Bool) → (good = true ↔ Structural d cs) →
    List Nat → Nat → Code (Reply (IpmState I))

variable {d : Problem I}

def HandlerCorrect (k : Handler d) (a : Nat) : Prop :=
  ∀ (p : Phase) (r : Nat) (s : IpmState I),
    Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ h cs rows hr good hg xs i,
      observe (k s h cs rows hr good hg xs i) =
        Gen.BinaryReplay.run xs (Tape.fundedTrialM d a h cs) i

def HandlerBound (k : Handler d) (hCost b : Nat) : Prop :=
  ∀ (p : Phase) (r : Nat) (s : IpmState I),
    Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ h cs rows hr good hg xs i, (k s h cs rows hr good hg xs i).Within (opFee hCost) b

end BlockFlow.Ipm.Nonlinear.Execution.Validated
