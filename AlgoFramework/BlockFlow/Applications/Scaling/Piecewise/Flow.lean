import BlockFlow.Applications.Scaling.Piecewise.Curvature
import BlockFlow.Applications.Scaling.Search.Contract
import BlockFlow.Applications.Problem
import BlockFlow.Block.Certificate

/-! # Tangent clipped block-flow trial instances

Each block has an arbitrary nonnegative convex base cost,
C¹ and piecewise C² on the positive load orthant. Clipping
its scaled power creates an actual BlockInstance with the
same network, groups, demands and feasibility predicate.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open Gen.Curvature Search

variable {n m J K : ℕ}

structure BaseFamily (P : Partition m J K) where
  value : Fin K → (Fin J → ℝ) → ℝ
  local_cost : ∀ B x y, (∀ j, P.block j = B → x j = y j) → value B x = value B y
  nonneg : ∀ B x, x ∈ Nonneg J → 0 ≤ value B x
  convex : ∀ B, ConvexOn ℝ (Nonneg J) (value B)
  continuous : ∀ B, ContinuousOn (value B) (Nonneg J)
  c1 : ∀ B, ContDiffOn ℝ 1 (value B) posOrthant
  piecewise : ∀ B, Gen.Piecewise.LineRegular (value B)

namespace BaseFamily

variable {P : Partition m J K} (F : BaseFamily P) (N : Network n m) {p : ℕ}

noncomputable def loads (f : Fin m → ℝ) (B : Fin K) : ℝ := F.value B (P.load N f)

theorem loads_nonneg {f : Fin m → ℝ} (hf : N.Feasible f) (B : Fin K) :
    0 ≤ F.loads N f B := by
  apply F.nonneg B
  intro j
  exact Finset.sum_nonneg fun e _ => mul_nonneg (P.pos e).le (sub_nonneg.mpr (hf.1 e).1)

noncomputable def problem (p : ℕ) (r : ℝ) (hr : 0 < r) : BlockInstance :=
  P.problem N (fun B => cost (F.value B) p r)
    (fun B x y hx => by unfold cost normalized; rw [F.local_cost B x y hx])
    (fun B _ hx => cost_nonneg p hr (F.nonneg B) hx)
    (fun B => cost_convex p hr (F.nonneg B) (F.convex B))
    (fun B => cost_continuous p r (F.continuous B))

theorem objective {r : ℝ} (hr : 0 < r) (f : Fin m → ℝ) :
    (F.problem N p r hr).objective f = trial p r (F.loads N f) := rfl

theorem smoothCosts {r L : ℝ} (hr : 0 < r) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hpow : ∀ B, CurvatureBound L (fun x => F.value B x ^ p)) :
    (F.problem N p r hr).SmoothCosts L :=
  ⟨hL,fun B => cost_curvature hp hr (F.nonneg B) (F.convex B) (F.c1 B) (F.piecewise B) (hpow B)⟩

-- Sketch: A certificate of the clipped instance guarantees its
-- actual trial objective, uniformly compared to any feasible
-- flow of the unchanged network.
theorem certified_good {r L ε : ℝ} (hr : 0 < r) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hpow : ∀ B, CurvatureBound L (fun x => F.value B x ^ p))
    (he : 0 ≤ ε) {f : Fin m → ℝ} {price : Fin n → ℝ}
    (hcert : (F.problem N p r hr).Certified (ε / 2) (ε / 16) f price) :
    Good N.Feasible (F.loads N) p ε r f := by
  obtain ⟨hf,_,hc⟩ := hcert.sound (F.smoothCosts N hr hp hL hpow) (by linarith : 0 ≤ ε/2)
  refine ⟨hf,fun z hz => ?_⟩
  have hz' : (F.problem N p r hr).Feasible z := hz
  exact hc.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((F.problem N p r hr).OPT_le hz') (by linarith : 0 ≤ 1+ε/2)) _)

end BaseFamily
end BlockFlow.Applications.Scaling.Piecewise
