import BlockFlow.Impl.Level.WordSourceReplay
import BlockFlow.Impl.Level.RationalPublicWidth

/-! # Rounded level replay

The public constants use four rational injections. They consume
no digits. Replay can therefore start the physical traversal at
the caller's cursor with the exact prescribed compact method.
-/
namespace BlockFlow.Impl.Level.WordController

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair BlockFlow.Approx.Level
open BlockFlow.Spec BlockFlow.Approx
variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}

def roundedNode (n m L B r : Nat) (round : Nat → ℚ → Method (OpRet ℚ) ℚ) :
    NodeCall (Ret ℚ) ℚ n m :=
  let z := (levelCountsPlan n m B r).value
  let k := rationalConstants z.rounds z.depth L
  roundedConcreteNode k.φ k.ε z.rounds (round (cmgGrid B r z.rounds))
    (hierarchyProviders B r k.ε k.roundQ k.repairQ)

theorem replay_constants (T d L : Nat) (xs : List Nat) (i : Nat) :
    Replay.run xs (liftScalar (constantsM T d L)) i =
      (some (rationalConstants T d L),i) := by
  rw [Replay.run,rationalSigns_lift,constantsM_ratValue]
  rfl

theorem rounded_replay (x : Level.Input ℚ G cuts L) (B r : Nat)
    (round : Nat → ℚ → Method (OpRet ℚ) ℚ) (xs : List Nat) (i : Nat) :
    Replay.run xs (roundedPublicLevelM round x B r) i =
      Replay.run xs (levelM x (roundedNode n m L B r round)
        (levelCountsPlan n m B r).value.depth) i := by
  unfold roundedPublicLevelM
  dsimp only
  rw [Replay.bind xs (replay_constants _ _ _ xs i)]
  rw [hierarchyProviderPlan_value]
  rfl

end BlockFlow.Impl.Level.WordController
