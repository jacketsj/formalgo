import BlockFlow.Word.Applications.Multi.KCommRegion
import BlockFlow.Word.Applications.Multi.KMultiRegion

/-!
# WP7c: Multicommodity Word-RAM Block-Convex Flow Applications (`Multi.lean`)

Exports both multicommodity word-RAM theorems against `Formalgo.Algorithms.BlockConvexFlow.Word`:
1. `tKCommodity (a : ℕ) : TKCommodity a` — `(1 + ε)`-approximate minimum-congestion `k`-commodity
   flow in `Õ(k(n + m) / ε)` word-RAM time.
2. `tKMultiflow (a : ℕ) : TKMultiflow a` — `(1 - ε)`-approximate maximum `k`-multiflow in
   `Õ(k(n + m) / ε)` word-RAM time.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Applications

open Formalgo.Algorithms.BlockConvexFlow.Word

/-- **T-k-commodity:** `(1 + ε)`-approximate minimum-congestion `k`-commodity flow in
`Õ(k(n + m) / ε)` word-RAM time. -/
theorem tKCommodity (a : ℕ) : TKCommodity a := Multi.tKCommodity a

/-- **T-k-multiflow:** `(1 - ε)`-approximate maximum `k`-multiflow in
`Õ(k(n + m) / ε)` word-RAM time. -/
theorem tKMultiflow (a : ℕ) : TKMultiflow a := Multi.tKMultiflow a

end BlockFlow.Word.Applications
