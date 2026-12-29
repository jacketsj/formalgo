import BlockFlow.MaxFlow.Bridge.WordInstalled
import BlockFlow.Impl.CMGGame.LocalPublicFair

/-! # Reliability of the installed graph and numerical machine

The search runs the concrete fair service in both game modes.
Every funded tape gives the same answer as the bounded source
program. Reliability thus transfers without a runtime premise.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed
open Engine Engine.Independent BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.MaxFlow.Input

variable (P : Input) (a : ℕ)

theorem realizes (xs : List (Fin 2)) (h : tapeLength P a ≤ xs.length) :
    Realizes P a (2^reserve P a) xs call :=
  numerical_realizes P a _ xs graph (GraphMachine.realizes _ _ LocalNodeWords.node_live
    LocalNodeWords.concrete_replay) le_rfl coeff degree metric h

theorem exact_replay (xs : List (Fin 2)) (h : tapeLength P a ≤ xs.length) :
    Return.result P (output call (funded P a xs)) =
      P.publicAnswer boundedProvider stages a xs :=
  result_eq P a _ xs (realizes P a xs h)

-- Sketch: The tape law tests a fixed length. Every tape in
-- that support supplies the exact search and verifier result.
theorem failure (n : ℕ) (hn : tapeLength P a ≤ n) :
    (Law.uniform (Fin 2)).probability n
      (fun xs => Return.result P (output call (funded P a xs)) = none) ≤
        1 / ((P.m : ℚ)+1)^a :=
  WordFlow.failure P call a (2^reserve P a) n hn fun xs hx =>
    realizes P a xs (hn.trans hx.ge)

end BlockFlow.MaxFlow.WordFlow.Installed
