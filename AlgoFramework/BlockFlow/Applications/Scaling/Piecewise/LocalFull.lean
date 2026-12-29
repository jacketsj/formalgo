import BlockFlow.Applications.Scaling.Piecewise.LocalCorrect
import BlockFlow.Ipm.Nonlinear.CostTable.Service

/-! # Sparse full tangent-clipped value and gradient evaluation

Use the nonlinear solver's existing cost table for actual
local callback invocation, extraction and scatter. Each local
clipping fee scales with the row's width. The widths sum to J,
so there is no dense per-block gradient traversal in the bill.
-/
namespace BlockFlow.Applications.Scaling.Piecewise.Arithmetic

open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding Gen.Curvature
open BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Applications.Power.Arithmetic

variable {n m J K : ℕ} {P : Partition m J K} {L : Layout J K}
variable (F : BaseFamily P) (hl : Valid L P.block)
  (ranks : Vector Nat J) (hrank : RankRep L ranks)

theorem clippedCalls_spec (N : Network n m) (p : ℕ) {r : ℝ} (hr : 0 < r)
    {calls : Calls L ℝ} (hbase : BaseLocalSpec F hl ranks hrank calls) :
    LocalSpec (F.problem N p r hr) hl ranks hrank (clippedCalls L p r calls) := by
  intro B u hu
  obtain ⟨hv,hg⟩ := clippedCalls_correct F hl ranks hrank N p hr hbase B u hu
  exact ⟨hv, fun l => congrFun hg l⟩

theorem clippedFullM_correct (N : Network n m) (p : ℕ) {r D : ℝ} (hr : 0 < r)
    (hp : 1 ≤ p) (hD : 1 ≤ D) (hpow : ∀ B, CurvatureBound D (fun x => F.value B x ^ p))
    {calls : Calls L ℝ} (hbase : BaseLocalSpec F hl ranks hrank calls)
    (x : Fin J → ℝ) (hx : ∀ j, 0 < x j) :
    evalExact (fullM L (clippedCalls L p r calls) x) =
      ((F.problem N p r hr).totalCost x, costGrad (F.problem N p r hr).totalCost x) :=
  fullM_curvature _ hl ranks hrank _ (clippedCalls_spec F hl ranks hrank N p hr hbase)
    (F.smoothCosts N hr hp hD hpow).total x hx

variable {V : Type} [Inhabited V]

/-- Combined full provider price, counting each local base
allowance once, one aggregate linear traversal of the gradient,
and logarithmic power work for each block. -/
def clippedFullFee (J K p : ℕ) (T : Fin K → ℕ) : ℕ :=
  24 * J + K * (14 * bits p + 33) + (∑ B, T B) + 3

theorem clippedFullCountedM_accounts {key : Fin J → Fin K} (h : Valid L key)
    (p : ℕ) (r : V) (calls : Calls L V) (x : Fin J → V) (hCost : ℕ)
    (T : Fin K → ℕ)
    (hbase : ∀ B u, (calls B u).Accounts (opFee hCost) (fun out t => out.cost + t ≤ T B)) :
    (fullCountedM L (clippedCalls L p r calls) x).Accounts (opFee hCost)
      (fun out t => out.cost + t ≤ clippedFullFee J K p T) := by
  have hb := fullCountedM_accounts_sum h (clippedCalls L p r calls) x hCost
    (fun B => T B + clipFee p (width L B))
    (fun B u => clippedCalls_accounts L p r calls B u hCost (T B) (hbase B u))
  have he : (∑ B, (T B + clipFee p (width L B))) =
      (∑ B, T B) + 13 * J + K * (14 * bits p + 28) := by
    simp only [clipFee, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [← Finset.mul_sum, width_sum h]
    ring
  exact hb.weaken fun _ _ ht => by rw [he] at ht; unfold clippedFullFee; nlinarith

theorem clippedFullM_within {key : Fin J → Fin K} (h : Valid L key)
    (p : ℕ) (r : V) (calls : Calls L V) (x : Fin J → V) (hCost : ℕ)
    (T : Fin K → ℕ)
    (hbase : ∀ B u, (calls B u).Accounts (opFee hCost) (fun out t => out.cost + t ≤ T B)) :
    (fullM L (clippedCalls L p r calls) x).Within (opFee hCost) (clippedFullFee J K p T) := by
  have hwithin : (fullCountedM L (clippedCalls L p r calls) x).Within (opFee hCost)
      (clippedFullFee J K p T) :=
    (clippedFullCountedM_accounts h p r calls x hCost T hbase).weaken (fun _ _ ht => by omega)
  exact Method.Within.map hwithin Charged.value

end BlockFlow.Applications.Scaling.Piecewise.Arithmetic
