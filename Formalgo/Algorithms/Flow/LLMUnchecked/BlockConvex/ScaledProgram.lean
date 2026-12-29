import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Statement
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledTrial
import BlockFlow.Applications.Scaling.Services

set_option linter.all false

/-! # Field implementation of a clipped trial

The base oracle and its sparse layout are shared across scales. Each
trial uses the public field-arithmetic solver, with its own fair tape
and the uniformly priced clipped local provider.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise
open Engine Ipm.Nonlinear Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

/-- A single trial, returning the same certificate and tape cursor as
its underlying field solver. -/
noncomputable def trialProgram (a : ℕ) {r : ℝ} (hr : 0 < r) :=
  fieldProgram (x.valid hr) a (Services.costs c N p hr)
    (fun u => Services.costs_priced c N p hr u T (hc u))

theorem trialProgram_law (a : ℕ) {r : ℝ} (hr : 0 < r) :
    (fairBits (bitBudget (x.valid hr) a)).map
      (fun bits => (run (x.trialProgram c hc a hr bits)).1) = solve (x.valid hr) a :=
  fieldProgram_law _ _ _ _

/-- The fair-tape implementation of one query, with exactly the fallback
specified by the probabilistic search controller. -/
noncomputable def fieldQuery (a : ℕ) (r : ℝ) : PMF (Fin m → ℝ) :=
  if hr : 0 < r then
    (fairBits (bitBudget (x.valid hr) a)).map fun bits =>
      ((run (x.trialProgram c hc a hr bits)).1.map Ipm.Driver.ExitResult.flow).getD x.start
  else PMF.pure x.start

-- Sketch: Push the fallback and the projection to flows through the
-- tape law, recovering exactly the original clipped query.
theorem fieldQuery_law (a : ℕ) (r : ℝ) : x.fieldQuery c hc a r = x.query a r := by
  unfold fieldQuery query
  split
  · rw [flows,PMF.map_comp,← x.trialProgram_law c hc a ‹0 < r›,PMF.map_comp]
    rfl
  · rfl

/-- Every supplied full tape is covered by the scalar price. The cost
parameter is the base allowance plus the clipping overhead, independent
of the positive scale. Returned flows are certified on every tape. -/
theorem trialProgram_guarantee (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
        (x : PowerInput N F p L ε) (c : Services.BaseCosts F) (T : ℕ)
        (hc : ∀ u, c.Priced u T) {r : ℝ} (hr : 0 < r),
        let I := F.problem N p r hr
        let h := x.valid hr
        let execute := x.trialProgram c hc a hr
        let budget := allowance C d I x.start L (ε/2) (ε/16) (Services.fee p I.arity T)
        (fairBits (bitBudget h a)).toOuterMeasure {bits | (run (execute bits)).1 = none} ≤
          ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a) ∧
        ∀ bits : List Bool, bits.length = bitBudget h a →
          (execute bits).Within (fun _ => 1) budget ∧
          (run (execute bits)).2 ≤ bitBudget h a ∧
          ∀ o, (run (execute bits)).1 = some o →
            N.Interior o.flow ∧ Search.Good N.Feasible (F.loads N) p ε r o.flow := by
  obtain ⟨C,hC,d,hall⟩ := blockConvexFlowProgram a
  refine ⟨C,hC,d,?_⟩
  intro n m J K N P F p L ε x c T hc r hr I h execute budget
  have hf := hall h (Services.costs c N p hr) (Services.fee p I.arity T)
    (fun u => Services.costs_priced c N p hr u T (hc u))
  have hw : (m : ℝ) ≤ I.R x.start L (ε/2) (ε/16) := by
    unfold BlockInstance.R
    exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg I.n))
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨hf.1.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hw) a))),?_⟩
  intro bits hn
  obtain ⟨hwork,htape,hcert⟩ := hf.2 bits hn
  refine ⟨hwork,htape,?_⟩
  intro o ho
  have hin := (hcert o ho).1
  have he := runWithBits_certified h a bits (o := o) (by
    rw [← program_eq h a (Services.costs c N p hr) bits hn,← fieldProgram_eq h a
      (Services.costs c N p hr) (fun u => Services.costs_priced c N p hr u T (hc u))]
    exact ho)
  exact ⟨hin,F.certified_good N hr x.exponent x.curvature x.powered x.relative.1.le he⟩

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
