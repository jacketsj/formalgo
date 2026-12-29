import BlockFlow.Applications.Circuit.Bounds.DAG
import BlockFlow.Applications.Circuit.Locality

/-! # Curvature of algebraic circuit block costs (paper §8)

A safe circuit of formal degree d has relative second directional
derivative bounded in absolute value by 2 d² at strictly positive
inputs. With convexity of the output cost, this implies the
framework's standing curvature contract with L = 2d.
-/
namespace BlockFlow.Applications.Circuit

open Gen.Curvature
open Bounds

variable {J K : ℕ}

-- Sketch: Select the designated output from the per-vertex jet
-- bound. Its second component is the actual second derivative.
theorem second_derivative_bound (c : Circuit J) (hs : c.SafeAtZero)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j) :
    |iteratedDeriv 2 (fun s : ℝ => c.cost (x+s•h)) 0| ≤
      2*(c.formalDegree : ℝ)^2*c.cost x := by
  have hb := (c.dag.jet_bounds x h hs hx hh c.out).second_le
  change |iteratedDeriv 2 (fun s : ℝ => c.cost (x+s•h)) 0| ≤
    2*(c.formalDegree : ℝ)^2*c.cost (x+(0 : ℝ)•h) at hb
  simpa only [zero_smul,add_zero] using hb

-- Sketch: The whole orthant is a safe domain. Restrict smoothness
-- and convexity to its open interior, then enlarge the second
-- derivative coefficient from 2 d² to (2d)².
theorem curvature (c : Circuit J) (hs : c.SafeAtZero)
    (hc : ConvexOn ℝ (Nonneg J) c.cost) :
    CurvatureBound (2*(c.formalDegree : ℝ)) c.cost := by
  apply CurvatureBound.of_smooth
  have hd : (1 : ℝ) ≤ c.formalDegree := by exact_mod_cast c.formalDegree_pos
  refine ⟨by linarith,(c.contDiffOn_cost hs).mono posOrthant_subset_nonneg,
    fun x hx => c.nonneg hs (posOrthant_subset_nonneg hx),
    hc.subset posOrthant_subset_nonneg posOrthant_convex,?_⟩
  intro x hx h hh
  have hv := c.nonneg hs (posOrthant_subset_nonneg hx)
  calc
    _ ≤ 2*(c.formalDegree : ℝ)^2*c.cost x :=
      (abs_le.mp (c.second_derivative_bound hs x hx h hh)).2
    _ ≤ (2*(c.formalDegree : ℝ))^2*c.cost x := by
      apply mul_le_mul_of_nonneg_right _ hv
      nlinarith only [sq_nonneg (c.formalDegree : ℝ)]

theorem BlockCost.curvature {block : Fin J → Fin K} {B : Fin K} (c : BlockCost block B) :
    CurvatureBound (2*(c.circuit.formalDegree : ℝ)) c.circuit.cost :=
  c.circuit.curvature c.safe c.convex

end BlockFlow.Applications.Circuit
