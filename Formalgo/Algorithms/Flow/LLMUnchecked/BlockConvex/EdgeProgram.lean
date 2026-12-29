import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.EdgeCosts
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.PowerProgram
import BlockFlow.Applications.Power.ServicesEdge

set_option linter.all false

/-! # Separable costs with constant local work

Linear costs measure the original flow. Quadratic costs measure
the squared weighted displacement from the lower bounds. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications Ipm.Nonlinear Execution.Field
open Power.Services

noncomputable def linearProgram {n m : ℕ} {N : Network n m} {ε δ : ℝ}
    (x : Request N ε δ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (a : ℕ) :=
  fieldProgram (validPowers x (diagonal w hw) (p := 1) (by decide)) a
    (linearCosts N w hw) (linearCosts_priced N w hw)

theorem linearProgram_guarantee (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ {n m : ℕ} {N : Network n m} {ε δ : ℝ}
        (x : Request N ε δ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e),
      let I := (diagonal w hw).problem N 1
      let b := bitBudget (validPowers x (diagonal w hw) (p := 1) (by decide)) a
      let alg := linearProgram x w hw a
      Optimizes N (fun f => ∑ e, w e * f e) ε δ a
        (flowLaw (I := I) b alg) ∧
      ∀ bits : List Bool, bits.length = b →
        (alg bits).Within (fun _ => 1) (allowance C q I x.start 1 ε δ 72) := by
  obtain ⟨C,hC,q,hq⟩ := blockConvexFlowProgram a
  refine ⟨C,hC,q,?_⟩
  intro n m N ε δ x w hw I b alg
  constructor
  · unfold alg b linearProgram
    rw [flowLaw_eq]
    exact linearCost x w hw a
  · intro bits hb
    have h := hq (validPowers x (diagonal w hw) (p := 1) (by decide))
      (linearCosts N w hw) 72 (linearCosts_priced N w hw)
    simpa only [alg, I, linearProgram, Nat.cast_one] using (h.2 bits hb).1

noncomputable def quadraticProgram {n m : ℕ} {N : Network n m} {ε δ : ℝ}
    (x : Request N ε δ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (a : ℕ) :=
  fieldProgram (validPowers x (diagonal w hw) (p := 2) (by decide)) a
    (quadraticCosts N w hw) (quadraticCosts_priced N w hw)

theorem quadraticProgram_guarantee (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ {n m : ℕ} {N : Network n m} {ε δ : ℝ}
        (x : Request N ε δ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e),
      let I := (diagonal w hw).problem N 2
      let b := bitBudget (validPowers x (diagonal w hw) (p := 2) (by decide)) a
      let alg := quadraticProgram x w hw a
      Optimizes N (fun f => ∑ e, (w e * (f e - N.lower e)) ^ 2) ε δ a
        (flowLaw (I := I) b alg) ∧
      ∀ bits : List Bool, bits.length = b →
        (alg bits).Within (fun _ => 1) (allowance C q I x.start 2 ε δ 82) := by
  obtain ⟨C,hC,q,hq⟩ := blockConvexFlowProgram a
  refine ⟨C,hC,q,?_⟩
  intro n m N ε δ x w hw I b alg
  constructor
  · unfold alg b quadraticProgram
    rw [flowLaw_eq]
    exact quadraticCost x w hw a
  · intro bits hb
    have h := hq (validPowers x (diagonal w hw) (p := 2) (by decide))
      (quadraticCosts N w hw) 82 (quadraticCosts_priced N w hw)
    simpa only [alg, I, quadraticProgram, Nat.cast_ofNat] using (h.2 bits hb).1

end Formalgo.Algorithms.BlockConvexFlow
