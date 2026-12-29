import BlockFlow.MaxFlow.Bridge.Machines

/-!
# A maximum flow method with three machine entry points

The same three TD programs work for all graphs and exponents.
Every successful return is exact even if the numerical loop receives
arbitrary replies. The probability guarantee assumes the mathematical
services. The price here measures requests made by the middle method.
The three word-RAM bounds are given separately by `Stages.Realized`.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open scoped ENNReal

-- Sketch: The return checker is reached on each terminating path,
-- independently of all decisions made by the numerical services.
theorem withStages_sound {V : Type} [Inhabited V] {s : Stages} (hs : s.Valid)
    (a hCost k : ℕ) :
    (withStages (V := V) s a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  rw [P.withStages_eq hs]
  exact P.binaryM_sound a hCost k

/-- Distribution of decoded answers when the numerical services
implement the mathematical model of adaptive sampling. -/
noncomputable def stagedLaw (s : Stages) (a hCost k : ℕ) :=
  ((withStages s a hCost k (Check.graph P)).interpret (model (a + 2)).serve).map
    (Return.result P)

-- Sketch: Choose the compiled programs first. Then transport the
-- price and success of the binary driver through equality of methods.
theorem staged_flow :
    ∃ s : Stages, s.Realized ∧ s.Valid ∧ ∀ a hCost : ℕ,
      ∃ k C : ℕ, ∀ P : Input,
        (∀ {V : Type} [Inhabited V] (c u : ℕ),
          (withStages (V := V) s a hCost k (Check.graph P)).Within (fee hCost c u)
            (C * (P.m + 1) * P.inputBits ^ 31 + 7480 * P.inputBits ^ 3 * (c + u))) ∧
        Almost (P.stagedLaw s a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
          (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  refine ⟨stages, stages_realized, stages_valid, ?_⟩
  intro a hCost
  obtain ⟨k, C, h⟩ := binary_flow a hCost
  refine ⟨k, C, ?_⟩
  intro P
  constructor
  · intro V inst c u
    rw [P.withStages_eq stages_valid]
    exact (h P).1 c u
  · rw [stagedLaw, P.withStages_eq stages_valid]
    exact (h P).2

end BlockFlow.MaxFlow.Input
