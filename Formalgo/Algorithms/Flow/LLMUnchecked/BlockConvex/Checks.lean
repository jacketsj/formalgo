import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Main
import BlockFlow.Ipm.Nonlinear.Raw.Response
import BlockFlow.Applications.Circuit.Reverse.Examples
import BlockFlow.Applications.Circuit.Reverse.Service

set_option linter.all false

/-! # Public theorem checks

Two parallel arcs with positive lower bounds share a nonlinear
cost block. Exercise the randomized solver with an interior start
and compare to a boundary solution.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.Checks

open BlockFlow BlockFlow.Applications

#print axioms blockConvexFlowInNearLinearWork
#print axioms blockConvexFlowProgram
#print axioms nativeScalarCalls
#print axioms nativeCircuitStartup
#print axioms circuitPrecision
#print axioms circuitEvaluatorOnWords
#print axioms circuitEvaluation
#print axioms circuitEvaluationBounds
#print axioms maxGateDegree_le_pow
#print axioms maxDegree_le_maxGateDegree
#print axioms CircuitWidth.wordSize_le_degree
#print axioms CircuitWidth.wordSize_le_polynomial_degree
#print axioms storedCircuitFlow
#print axioms storedBlockConvexFlow
#print axioms storedWeightedPowers
#print axioms storedLinearCost
#print axioms storedQuadraticCost
#print axioms storedHighPowers
#print axioms storedBlockConvexFlowWithBits
#print axioms storedCircuitFlowWithBits
#print axioms StoredTape.counted_of_replay
#print axioms Valid.countedAtScale
#print axioms StageLoop.Contract.atCursor
#print axioms StageLoop.Contract.onWindow
#print axioms StageLoop.Contract.allTapes
#print axioms StageLoop.Contract.counted
#print axioms storedWeightedPowersWithBits
#print axioms storedLinearCostWithBits
#print axioms storedQuadraticCostWithBits
#print axioms BlockFlow.Applications.Circuit.Local.Stored.ready
#print axioms rationalCircuitOnWords
#print axioms rationalCircuitEvaluation
#print axioms quantizedGuarantee
#print axioms program_law
#print axioms program_eq
#print axioms fieldProgram_eq
#print axioms fieldProgram_law
#print axioms Ipm.Nonlinear.Execution.Field.compile_eq
#print axioms Ipm.Nonlinear.Execution.Field.driver_within
#print axioms Ipm.Nonlinear.Execution.Regularizer.totalFee_le
#print axioms Ipm.Nonlinear.Execution.Hierarchy.chargedFamilyM_cuts
#print axioms powerProgram_guarantee
#print axioms linearProgram_guarantee
#print axioms quadraticProgram_guarantee
#print axioms Ipm.Nonlinear.Execution.solve_within
#print axioms Ipm.Nonlinear.Execution.totalFee_le
#print axioms circuitProgram_guarantee
#print axioms circuitProgram_law
#print axioms nativeCircuitObjective
#print axioms nativeCircuitPriceCheck
#print axioms checkCircuitAnswer
#print axioms Ipm.Nonlinear.Native.Loads.native_load
#print axioms blockConvexFlow
#print axioms blockConvexFlowWithBits
#print axioms runWithBits_law
#print axioms blockRandomBits
#print axioms blockResponseWork
#print axioms withCosts_eq
#print axioms blockRefinementWork
#print axioms circuitMethod_eq
#print axioms circuitRefinementWork
#print axioms Ipm.Nonlinear.Raw.priced_response
#print axioms Ipm.Nonlinear.Raw.steps_le
#print axioms Ipm.Nonlinear.Raw.failure_le
#print axioms weightedPowers
#print axioms linearCost
#print axioms quadraticCost
#print axioms circuitCosts
#print axioms circuitFlow
#print axioms highPowers
#print axioms PowerInput.highPowersProgram
#print axioms PowerInput.highProgram_law
#print axioms PowerInput.highProgram_almost
#print axioms PowerInput.highProgram_work
#print axioms PowerInput.highProgram_draw
#print axioms PowerInput.highProgram_randomness
#print axioms PowerInput.highProgram_bits
#print axioms PowerInput.trialProgram_guarantee
#print axioms Circuit.Reverse.valueGradientCounted_work
#print axioms Rbcd.BlockSolver.Arithmetic.serviceM_within

-- Sharing both operands doubles the formal degree. Selecting the
-- earlier output leaves a larger, unused gate in the same packet.
private def squares : Circuit.DAG 1 3 :=
  .snoc (.snoc (.snoc .empty (.input 0)) (.mul 0 0)) (.mul 1 1)

example : (Circuit.mk 3 squares 2).formalDegree = 4 ∧
    (Circuit.mk 3 squares 1).formalDegree = 2 ∧
    (Circuit.mk 3 squares 1).formalDegree < squares.degrees[2] := by decide

private def net : Network 2 2 where
  graph := ⟨fun _ => 0, fun _ => 1⟩
  lower := fun _ => 1
  upper := fun _ => 5
  demand := ![-6,6]
  nonneg := fun _ => zero_le_one
  room := fun _ => by norm_num

private def groups : Partition 2 2 1 :=
  ⟨id, Function.surjective_id, fun _ => 1, fun _ => one_pos, fun _ => 0⟩

private def mix : Weights groups 2 where
  row _ i j := if i = 0 ∨ j = 0 then 1 else 0
  nonneg := by intros; split <;> norm_num
  support := by intro B i j h; exact (h (Subsingleton.elim _ _)).elim

-- Sketch: Each group reads one shifted arc. The first row uses both,
-- the second only the first arc.
theorem coupled (f : Fin 2 → ℝ) :
    (mix.problem net 2).objective f = (f 0 + f 1 - 2)^2 + (f 0 - 1)^2 := by
  rw [Weights.objective]
  have load (j : Fin 2) : groups.load net f j = f j - 1 := singleton_load net f j
  simp only [Weights.energy, load]
  simp [mix, Fin.sum_univ_two]
  ring

private theorem interior : net.Interior (fun _ => 3) := by
  constructor
  · intro e
    norm_num [net]
  · intro v
    fin_cases v <;> norm_num [net, Digraph.inflow, Fin.sum_univ_two]

private def request : Request net (1/4) 1 :=
  ⟨_, interior, by norm_num, one_pos⟩

-- Count rejecting tapes for the coupled example through the same
-- public counting theorem used by the finite circuit specialization.
theorem coupledCount :
    let h := validPowers request mix (p := 2) (by decide)
    (tapeFraction (bitBudget h 2)
      (fun bits => (StoredTape.run h 2 (StoredTape.oracle h 2) bits).1 = none) : ℝ) ≤
        1 / max 2 ((mix.problem net 2).R request.start 2 (1/4) 1) ^ 2 := by
  intro h
  simpa only [Nat.cast_ofNat] using StoredTape.counted h 2 (StoredTape.oracle h 2)

example {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B) (a : ℕ) :
    let h := validCircuits x C
    (tapeFraction (bitBudget h a)
      (fun bits => (StoredTape.run h a (StoredCircuit.sources x C a) bits).1 = none) : ℝ) ≤
        1 / max 2 ((Circuit.problem P N C).R x.start (2 * (Circuit.maxDegree C : ℝ)) ε δ) ^ a :=
  StoredTape.counted (validCircuits x C) a (StoredCircuit.sources x C a)

#print axioms coupledCount

section
open BlockFlow.Impl.Finite.Outer
open scoped ENNReal

-- A represented action need only certify the decoded flow and price.
-- It may use different grid points from the exact-arithmetic solver.
theorem stageLoopClient {I : BlockInstance} {ε δ : ℝ} {S : Type}
    {step : StageLoop.Step S ((Fin I.m → ℝ) × (Fin I.n → ℝ))}
    {bounded live : S → Prop} {rank : S → ℕ} {bill : FiniteWork}
    {bits : ℕ} {risk : ℝ≥0∞}
    (h : StageLoop.Contract step bounded live rank (fun y => I.Certified ε δ y.1 y.2)
      bill bits risk)
    (s : S) (hs : bounded s) (hl : live s) (fuel : ℕ) (hr : rank s ≤ fuel) :
    let run := StoredTape.replay (meterLoop step none fuel s)
    ENNReal.ofReal (tapeFraction (fuel * bits) (fun xs => (run xs).1.value = none) : ℝ)
        ≤ fuel * risk ∧
    ∀ xs, (run xs).2 ≤ fuel * bits ∧ (run xs).1.work ≤ FiniteWork.scale fuel bill ∧
      ∀ y, (run xs).1.value = some y → I.Certified ε δ y.1 y.2 :=
  ⟨h.counted fuel _ s hs hl hr le_rfl, h.allTapes fuel s hs⟩

#print axioms stageLoopClient
end

noncomputable def experiment : PMF (Option (Fin 2 → ℝ)) :=
  let n := bitBudget (validPowers request mix (p := 2) (by decide)) 2
  flowLaw (I := mix.problem net 2) n (powerProgram request mix (p := 2) (by decide) 2)

theorem experiment_eq :
    experiment = flows (validPowers request mix (p := 2) (by decide)) 2 := by
  unfold experiment powerProgram
  exact flowLaw_eq _ _ _ (Power.Services.costs_priced mix net 2)

-- Sketch: The comparison point costs 16, so (1+1/4)·16+1 = 21.
theorem coupledTrial :
    experiment none ≤ ENNReal.ofReal (1/4) ∧
    ∀ f, some f ∈ experiment.support →
      net.Interior f ∧ (f 0 + f 1 - 2)^2 + (f 0 - 1)^2 ≤ 21 := by
  rw [experiment_eq]
  have ht := weightedPowers request mix (p := 2) (by decide) 2
  constructor
  · have he := ht.1
    norm_num at he
    exact he
  intro f hf
  obtain ⟨hi,hc⟩ := ht.2 f hf
  have hb : net.Feasible ![1,5] := by
    constructor
    · intro e
      fin_cases e <;> norm_num [net]
    · intro v
      fin_cases v <;> norm_num [net, Digraph.inflow, Fin.sum_univ_two]
  refine ⟨hi, ?_⟩
  have hs := hc _ hb
  rw [← mix.objective, ← mix.objective, coupled, coupled] at hs
  norm_num at hs
  exact hs

#print axioms coupledTrial

private def loops : Network 2 2 :=
  { net with graph := ⟨id, id⟩, demand := 0 }

private def separate : Request loops (1/4) 1 where
  start := fun _ => 3
  interior := by
    constructor
    · intro e
      norm_num [loops, net]
    · intro v
      simp [loops, Digraph.inflow]
  relative := by norm_num
  additive := one_pos

-- The same coupled square can charge one loop in each component.
theorem disconnected :
    Optimizes loops (mix.energy loops 2) (1/4) 1 2
      (flows (validPowers separate mix (p := 2) (by decide)) 2) :=
  weightedPowers separate mix (by decide) 2

theorem edgeless {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (hm : I.m = 0) (a : ℕ) :
    solve h a = PMF.pure (some ⟨f₀, 0⟩) := by
  simp [solve, hm]

#print axioms disconnected
#print axioms edgeless

end Formalgo.Algorithms.BlockConvexFlow.Checks
