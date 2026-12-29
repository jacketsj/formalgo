import BlockFlow.Applications.Circuit.Local.Saddle
import BlockFlow.Applications.Circuit.Curvature
import BlockFlow.Applications.Circuit.Precision.Physical.Width.Service
import BlockFlow.Ipm.Nonlinear.Cache.Live.Response

/-! # Convexity and degrees of the localized circuits -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.FloatWords

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {J K : ℕ} {key : Fin J→Fin K} {L : Layout J K}
  (hl : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)

-- Sketch: the dummy extension preserves convex combinations
-- because the coefficients sum to one. Localizing changes only
-- the input indices of the original convex value function.
theorem localize_convex (B : Fin K) (c : BlockCost key B) :
    ConvexOn ℝ (Nonneg (width L B)) (localize hl ranks hr B c).value.cost := by
  refine ⟨Ipm.Center.convex_nonneg _,?_⟩
  intro x hx y hy a b ha hb hab
  have hnon (u : Fin (width L B)→ℝ) (hu : u ∈ Nonneg _) :
      replace hl ranks hr B (fun _=>1) u ∈ Nonneg J := by
    intro j
    unfold replace
    split
    · exact hu _
    · norm_num
  have he : replace hl ranks hr B (fun _=>1) (a • x+b • y) =
      a • replace hl ranks hr B (fun _=>1) x + b • replace hl ranks hr B (fun _=>1) y := by
    funext j
    simp only [replace,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split
    · rfl
    · simpa using hab.symm
  rw [localize_value,localize_value,localize_value,he]
  exact c.convex.2 (hnon x hx) (hnon y hy) ha hb hab

-- Sketch: the degree of each renamed gate on the same earlier
-- degree table is unchanged. Induct along the original shared DAG.
theorem dagPlan_degrees (B : Fin K) {n : ℕ} (d : DAG J n)
    (hs : d.Supported {j | key j=B}) :
    (dagPlan hl ranks hr B d hs).value.degrees=d.degrees := by
  induction d with
  | empty => rfl
  | snoc d g ih =>
    simp only [dagPlan,Charged.thenDo_value,Charged.pay_value,DAG.degrees]
    rw [ih hs.1]
    congr 1
    cases g <;> rfl

theorem localize_degrees (B : Fin K) (c : BlockCost key B) :
    (localize hl ranks hr B c).value.dag.degrees=c.circuit.dag.degrees :=
  dagPlan_degrees hl ranks hr B c.circuit.dag c.support

variable {n m : ℕ} (P : Partition m J K) (N : Network n m) (C : ∀ B,BlockCost P.block B)
  (p : Prepared P.block C)

-- Sketch: apply the original curvature theorem to the stored
-- localized circuit, with convexity and safety already established.
theorem prepared_curvature (B : Fin K) :
    CurvatureBound (2*((p.table.get B).formalDegree : ℝ)) (p.table.get B).cost := by
  rw [p.table_valid B]
  exact curvature _ (localize_safe p.valid p.ranks p.rank_valid B (C B))
    (localize_convex p.valid p.ranks p.rank_valid B (C B))

theorem prepared_degree (B : Fin K) :
    (p.table.get B).formalDegree = (C B).circuit.formalDegree := by
  rw [p.table_valid B]
  unfold formalDegree
  rw [localize_degrees]
  rfl

end BlockFlow.Applications.Circuit.Local
