import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Statement
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Powers
import BlockFlow.Applications.Power.Services

set_option linter.all false

/-! # A single program for overlapping weighted powers

The local routines use sparse blocks and repeated squaring. The
preparation cost is separate from the unit-price scalar bound. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications Ipm.Nonlinear Execution.Field
open Power.Services

noncomputable def flowLaw {I : BlockInstance} (b : ℕ)
    (p : List Bool → Basic (Option (Ipm.Driver.ExitResult I) × ℕ)) :=
  ((fairBits b).map (fun bits => (run (p bits)).1)).map (Option.map Ipm.Driver.ExitResult.flow)

theorem flowLaw_eq {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (a : ℕ) (c : Adaptive.Costs I) {T : ℕ}
    (hc : ∀ u, c.Priced u T) :
    flowLaw (I := I) (bitBudget h a) (fieldProgram h a c hc) = flows h a := by
  unfold flowLaw flows
  rw [fieldProgram_law]

noncomputable def powerProgram {n m J K r p : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (W : Weights P r) (hp : 1 ≤ p) (a : ℕ) :=
  fieldProgram (validPowers x W hp) a (costs W N p) (costs_priced W N p)

theorem powerProgram_guarantee (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ {n m J K r p : ℕ} {N : Network n m}
        {P : Partition m J K} {ε δ : ℝ} (x : Request N ε δ) (W : Weights P r) (hp : 1 ≤ p),
      let I := W.problem N p
      let b := bitBudget (validPowers x W hp) a
      let alg := powerProgram x W hp a
      (prepare W N p).cost ≤ 18*J + 9*K ∧
      Optimizes N (W.energy N p) ε δ a (flowLaw (I := I) b alg) ∧
      ∀ bits : List Bool, bits.length = b →
        (alg bits).Within (fun _ => 1) (allowance C q I x.start p ε δ (fee W N p)) := by
  obtain ⟨C,hC,q,hq⟩ := blockConvexFlowProgram a
  refine ⟨C,hC,q,?_⟩
  intro n m J K r p N P ε δ x W hp I b alg
  refine ⟨prepare_cost W N p,?_,?_⟩
  · unfold alg b powerProgram
    rw [flowLaw_eq]
    exact weightedPowers x W hp a
  · intro bits hb
    exact ((hq (validPowers x W hp) (costs W N p) _ (costs_priced W N p)).2 bits hb).1

end Formalgo.Algorithms.BlockConvexFlow
