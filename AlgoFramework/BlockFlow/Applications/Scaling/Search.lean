import BlockFlow.Applications.Scaling.Search.Root
import BlockFlow.Applications.Scaling.Search.Correct
import BlockFlow.Applications.Scaling.Search.Deterministic
import BlockFlow.Applications.Scaling.Search.Work
import BlockFlow.Applications.Scaling.Search.Risk

/-! # Relative scaling algorithm (§7)

Cached bisection with positive root bounds, deterministic and
adaptive solver correctness, logarithmic call count, and
conditional failure budget composition.
-/
