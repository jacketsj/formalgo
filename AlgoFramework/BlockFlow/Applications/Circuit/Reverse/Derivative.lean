import BlockFlow.Applications.Circuit.Bounds.DAG
import BlockFlow.Applications.Circuit.Reverse.Gate

/-! # Tangents of the actual shared vertex functions

The reverse gate identity pairs with analytic derivatives, not
with an independently specified symbolic differentiation oracle.
Safety at zero ensures the division rule is used at a nonzero
denominator.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Gen.Curvature Bounds

variable {J n : ℕ}

-- Sketch: Smoothness of each preceding line function was proved
-- for the safe DAG. Apply the ordinary derivative rule at zero,
-- substitute its saved value, and identify the tangent formula.
theorem vertex_tangent (d : DAG J n) (g : Gate J n)
    (hs : (d.snoc g).Defined (fun _ => 0)) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) (h : Fin J → ℝ) :
    deriv ((d.snoc g).vertexLine x h (Fin.last n)) 0 =
      tangent g (d.values x) h (fun i => deriv (d.vertexLine x h i) 0) := by
  have hs' : d.Defined (fun _ => 0) := hs.1
  have hdf (i : Fin n) : DifferentiableAt ℝ (d.vertexLine x h i) 0 :=
    (d.line_smooth hs' hx h i).differentiableAt (by norm_num)
  have hv (i : Fin n) : d.vertexLine x h i 0 = (d.values x)[i.val] := by
    simp [DAG.vertexLine]
  have hdef : g.Defined (d.values x) :=
    (show d.Defined x ∧ g.Defined (d.values x) from
      (d.snoc g).defined_of_safe hs (posOrthant_subset_nonneg hx)).2
  rw [DAG.vertexLine_last]
  cases g with
  | input j =>
    change deriv (fun t => x j + t*h j) 0 = h j
    exact congrArg Jet.first (jet_affine (x j) (h j))
  | constant a ha =>
    change deriv (fun _ : ℝ => a) 0 = 0
    exact deriv_const _ _
  | add i j =>
    change deriv (fun t => d.vertexLine x h i t+d.vertexLine x h j t) 0 = _
    exact deriv_fun_add (hdf i) (hdf j)
  | mul i j =>
    change deriv (fun t => d.vertexLine x h i t*d.vertexLine x h j t) 0 =
      deriv (d.vertexLine x h i) 0 * (d.values x)[j.val] +
      (d.values x)[i.val] * deriv (d.vertexLine x h j) 0
    rw [deriv_fun_mul (hdf i) (hdf j),hv i,hv j]
  | div i j =>
    change (d.values x)[j.val] ≠ 0 at hdef
    have hd : d.vertexLine x h j 0 ≠ 0 := by rwa [hv j]
    change deriv (fun t => d.vertexLine x h i t/d.vertexLine x h j t) 0 =
      (deriv (d.vertexLine x h i) 0 -
        ((d.values x)[i.val] / (d.values x)[j.val]) *
          deriv (d.vertexLine x h j) 0) / (d.values x)[j.val]
    rw [deriv_fun_div (hdf i) (hdf j) hd,hv i,hv j]
    field_simp [hdef]

end BlockFlow.Applications.Circuit.Reverse
