import BlockFlow.Algo.GuardedTapeFlow
import BlockFlow.MaxFlow.Bridge.PublicContract

/-!
# Exact finite maximum flow with charged public interfaces

The graph and fair bit list are the only runtime inputs for a fixed
error exponent. The first term in the bound covers original labels.
The second covers the search and the reserved tape.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent

-- Sketch: Combine guarded search with both word implementations.
theorem guarded_public_flow :
    ∃ w : Boundary, ∀ a, ∃ C d : ℕ, ∀ P : Input,
      let n := C * (P.m + 1) * P.inputBits ^ d
      (P.normalized.finiteCore guardedProvider a).Within (fun _ => 1) n ∧
      (∀ xs, w.Runs P stages (P.candidate guardedProvider a xs) ∧
        P.publicCharge guardedProvider stages a w n xs ≤
          w.factor * ((Pack.labelBits P + 1) * (P.m + 1)) + 2 * n) ∧
      (∀ xs o, P.publicAnswer guardedProvider stages a xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability n
        (fun xs => P.publicAnswer guardedProvider stages a xs = none) ≤
          1 / ((P.m : ℚ) + 1) ^ a :=
  ProviderFamily.public_contract stages_valid stages_realized guarded_tape_flow

end BlockFlow.MaxFlow.Input
