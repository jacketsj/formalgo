import BlockFlow.Ipm.Nonlinear.Stage.Guard
import BlockFlow.Ipm.Nonlinear.CostTable.ExitTest
import BlockFlow.Ipm.Nonlinear.Raw.Solve

/-!
# Guarded certificate status and final check

The local cost provider is invoked only after the strict feasibility
check succeeds. Strict feasible flows have positive group loads,
so the cost table specification suffices on every numerical path.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature Driver Concrete

/-- `none` indicates an infeasible candidate. `some false` is a
strictly feasible candidate failing the objective gap check. -/
def statusM {V : Type} [Inhabited V] {n m J : ℕ} (G : Digraph n m)
    (group : Fin m → Fin J) (lower upper coeff f : Fin m → V) (demand price : Fin n → V)
    (cost : ValueGradient V J) (ε δ : V) : Method (OpRet V) (Option Bool) := do
  let ok ← strictM G lower upper f demand
  if ok then some <$> testM G group lower upper coeff f price cost ε δ else pure none

/-- The scalar allowance includes the whole feasibility guard and
one certificate test, if the guard succeeds. -/
def statusFee (n m T : ℕ) := strictFee n m+7+13*m+T

-- Sketch: Price the guard and, only in its successful branch,
-- the already verified certificate method.
theorem statusM_within {V : Type} [Inhabited V] {n m J : ℕ} (G : Digraph n m)
    (group : Fin m → Fin J) (lower upper coeff f : Fin m → V) (demand price : Fin n → V)
    (cost : ValueGradient V J) (ε δ : V) (hCost T : ℕ)
    (hc : ∀ x,(cost x).Within (opFee hCost) T) :
    (statusM G group lower upper coeff f demand price cost ε δ).Within (opFee hCost)
      (statusFee n m T) := by
  unfold statusM statusFee
  refine ((strictM_within G lower upper f demand hCost).bind (m := 7+13*m+T) ?_).mono (by omega)
  intro ok
  cases ok
  · exact Method.within_pure _ _
  · exact (testM_within G group lower upper coeff f price cost ε δ hCost T hc).map some

variable {I : BlockInstance} {L : CostTable.Layout I.J I.K}
    (hl : CostTable.Valid L I.block) (ranks : Vector Nat I.J) (hr : CostTable.RankRep L ranks)
    (calls : CostTable.Calls L ℝ)

-- Sketch: On strict feasible flows every load is positive.
-- Curvature gives differentiability there, and fullTest_passes
-- identifies the executed test with the reference certificate.
theorem statusM_eval (d : Problem I) (hc : CostTable.LocalSpec I hl ranks hr calls) (out : ExitResult I) :
    evalExact (statusM I.G I.group I.lower I.upper I.coeff out.flow I.demand out.price
      (CostTable.fullM L calls) d.ε d.δ) =
      (by classical exact if I.StrictlyFeasible out.flow then some (exitTest I out d.ε d.δ) else none) := by
  classical
  unfold statusM
  rw [evalExact_bind]
  by_cases hf : I.StrictlyFeasible out.flow
  · have hok := (strictM_spec I out.flow).mpr hf
    rw [hok,if_pos rfl,if_pos hf]
    have hp := CostTable.fullTest_passes hl ranks hr calls hc out d.ε d.δ hf.positive
      ((contDiffAt_of_mem_posOrthant d.curvature hf.positive).differentiableAt (by norm_num))
    have he : evalExact (testM I.G I.group I.lower I.upper I.coeff out.flow out.price
        (CostTable.fullM L calls) d.ε d.δ) = exitTest I out d.ε d.δ :=
      Bool.eq_iff_iff.mpr (hp.trans (exitTest_passes I out d.ε d.δ).symm)
    simp [he]
  · have hok : evalExact (strictM I.G I.lower I.upper out.flow I.demand) = false :=
      Bool.eq_false_iff.mpr (fun h => hf ((strictM_spec I out.flow).mp h))
    simp [hok,hf]

/-- An actual final check. The scalar data assembly is unchanged;
all comparisons and certificate arithmetic are in the method. -/
def checkM (d : Problem I) (o : Option (ExitResult I)) : Method (OpRet ℝ) (Option (ExitResult I)) :=
  match o with
  | none => pure none
  | some out => do
    let status ← statusM I.G I.group I.lower I.upper I.coeff out.flow I.demand out.price
      (CostTable.fullM L calls) d.ε d.δ
    pure (if status = some true then some out else none)

-- Sketch: Compare exactly the strict feasibility branch and the
-- certificate truth value used by Raw.check.
theorem checkM_eval (d : Problem I) (hc : CostTable.LocalSpec I hl ranks hr calls)
    (o : Option (ExitResult I)) : evalExact (checkM calls d o) = Raw.check d o := by
  classical
  cases o with
  | none => rfl
  | some out =>
    simp only [checkM,evalExact_bind,statusM_eval hl ranks hr calls d hc,evalExact_pure,Raw.check]
    by_cases hf : I.StrictlyFeasible out.flow <;> simp [hf]

-- Sketch: The optional input either terminates immediately or
-- pays for at most one guarded certificate check.
theorem checkM_within (hl : CostTable.Valid L I.block) (d : Problem I) (o : Option (ExitResult I)) (hCost T : ℕ)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun r t => r.cost+t ≤ T)) :
    (checkM calls d o).Within (opFee hCost) (statusFee I.n I.m (CostTable.fullFee I.J I.K T)) := by
  cases o with
  | none => exact Method.within_pure _ _
  | some out =>
    unfold checkM
    exact (statusM_within I.G I.group I.lower I.upper I.coeff out.flow I.demand out.price _ d.ε d.δ
      hCost _ (fun z => CostTable.fullM_within hl calls z hCost T hc)).bind (m := 0)
        (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Stage
