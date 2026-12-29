import BlockFlow.Impl.CMGGame.Round

/-!
# Linking the fair subroutine to the mathematical game

The provider is queried with the actual auxiliary capacities. A
correct exact-linked provider produces a valid fair pair on every
admissible round request. Its computed cut/flow arrays determine a
mathematical oracle with the same answers; this choice is used only
in the proof of the sparse game process.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The capacities of the mathematical round request. -/
noncomputable def referenceCaps (C : CMGContext G c) (R Ar : Finset (Fin n)) :=
  auxCap G c C.Ptop C.A (C.ε * C.φ / 2)
    (fun v => (if v ∈ C.active R \ Ar then C.φ * C.weight v else 0) + C.ε * C.φ * C.weight v)
    (fun v => if v ∈ Ar then 12 * C.φ * C.weight v else 0)

/-- Interpret a returned auxiliary cut mask. -/
def FairData.cutSet (d : FairData V n m) : Finset (Fin (n + 3)) :=
  univ.filter fun v => d.cut[v.val]

/-- Exact-linked fair provider contract, on the actual input capacities. -/
def FairCall.Correct (C : CMGContext G c) (call : FairCall ℝ n m) : Prop :=
  ∀ R Ar, Ar ⊆ C.active R →
    ∃ d, evalExact (call (referenceCaps C R Ar)) = some d ∧
      RoundSetting G c C.Ptop C.A (C.active R) Ar C.ε C.φ d.cutSet d.f

/-- Equality of a provider's computed reply and a mathematical oracle. -/
def FairCall.Refines (C : CMGContext G c) (call : FairCall ℝ n m)
    (oracle : CMGFairOracle C) : Prop :=
  ∀ R Ar (hr : Ar ⊆ C.active R),
    evalExact (call (referenceCaps C R Ar)) = some (FairData.ofReply (oracle R Ar hr))

-- Sketch: Build the reference oracle by reading each computed exact
-- reply. Its two array components agree with the provider pointwise.
theorem FairCall.refines_of_correct {C : CMGContext G c} {call : FairCall ℝ n m}
    (h : call.Correct C) : ∃ oracle : CMGFairOracle C, call.Refines C oracle := by
  classical
  let oracle : CMGFairOracle C := fun R Ar hr =>
    let d := (h R Ar hr).choose
    ⟨d.cutSet, d.f, (h R Ar hr).choose_spec.2⟩
  refine ⟨oracle, ?_⟩
  intro R Ar hr
  rw [(h R Ar hr).choose_spec.1]
  congr 1
  let d := (h R Ar hr).choose
  change d = ⟨Vector.ofFn (fun v => decide (v ∈ d.cutSet)), Vector.ofFn d.f⟩
  have he (d : FairData ℝ n m) :
      d = ⟨Vector.ofFn (fun v => decide (v ∈ d.cutSet)), Vector.ofFn d.f⟩ := by
    cases d with
    | mk flags flow =>
      congr 1
      · ext i hi
        simp [FairData.cutSet]
      · ext i hi
        simp [FairData.f, Method.readVector]
  exact he d

end BlockFlow.Impl.CMGGame
