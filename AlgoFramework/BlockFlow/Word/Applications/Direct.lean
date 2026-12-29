import BlockFlow.Word.Applications.Transport
import BlockFlow.Word.Applications.Direct.Edge
import BlockFlow.Word.Applications.Direct.MinCost
import BlockFlow.Word.Applications.Direct.Pow
import BlockFlow.Word.Applications.Direct.SqOverLin

/-!
# WP7a: Direct Word-RAM Block-Convex Flow Applications (`Direct.lean`)

Exports all five direct word-RAM theorems against `Formalgo.Algorithms.BlockConvexFlow.Word`:
1. `tLin (a : ℕ) : TLin a` — separable linear edge costs above lower bounds, `(1 + ε)OPT + δ`.
2. `tQuad (a : ℕ) : TQuad a` — separable quadratic edge costs above lower bounds, `(1 + ε)OPT + δ`.
3. `tMinCost (a : ℕ) : TMinCost a` — signed-cost minimum-cost flow `shiftedCost`, `(1 + ε)OPT + δ`.
4. `tPow (a : ℕ) : TPow a` — powers of overlapping weighted load totals, `(1 + ε)OPT + δ`.
5. `tSquareOverLinear (a : ℕ) : TSquareOverLinear a` — convex perspective
   `z_num^2 / (z_den + offset / U)`, `(1 + ε)OPT + δ`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Applications

open Formalgo.Algorithms.BlockConvexFlow.Word

/-- **T-lin:** separable linear edge costs above lower bounds, `(1 + ε)OPT + δ`. -/
theorem tLin (a : ℕ) : TLin a := Direct.tLin a

/-- **T-quad:** separable quadratic edge costs above lower bounds, `(1 + ε)OPT + δ`. -/
theorem tQuad (a : ℕ) : TQuad a := Direct.tQuad a

/-- **T-mincost:** signed-cost minimum-cost flow (`shiftedCost`), `(1 + ε)OPT + δ`. -/
theorem tMinCost (a : ℕ) : TMinCost a := Direct.tMinCost a

/-- **T-pow:** powers of overlapping weighted load totals, `(1 + ε)OPT + δ`. -/
theorem tPow (a : ℕ) : TPow a := Direct.tPow a

/-- **T-sq-over-lin:** convex perspective `z_num^2 / (z_den + offset / U)`, `(1 + ε)OPT + δ`. -/
theorem tSquareOverLinear (a : ℕ) : TSquareOverLinear a := Direct.tSquareOverLinear a

end BlockFlow.Word.Applications
