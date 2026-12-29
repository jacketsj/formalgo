# Real quadratic forms

Import `Engine.BasicGeometry`. Work over any finite index type.
Use `open Matrix` for notation and the namespace `Engine.RankOne`
for the following facts. The vector `v` below abbreviates `D *ᵥ a`.

* `dotProduct_outer x u` rewrites the quadratic form of
  `vecMulVec u u` to `(x ⬝ᵥ u)^2`.
* `sq_dotProduct_mulVec_le hD x a` bounds `(x ⬝ᵥ v)^2` by
  `(x ⬝ᵥ (D *ᵥ x)) * (a ⬝ᵥ v)` for `hD : D.PosSemidef`.
* Given `hp : D.PosDef`, `hc : 0 ≤ c` and `hs : c * (a ⬝ᵥ v) < 1`,
  use `posDef_sub hp a hc hs` for `D - c • vecMulVec v v`.
  Use `posDef_add hp u hc` for addition with an arbitrary vector `u`.
* `det_sub D a c` rewrites the determinant of the downdated matrix
  to `D.det * (1 - c * (a ⬝ᵥ v))`. Use `det_sub_div hp a c` for
  the ratio with the old determinant. The additive versions are
  `det_add` and `det_add_div`. Only the ratio needs positivity.
