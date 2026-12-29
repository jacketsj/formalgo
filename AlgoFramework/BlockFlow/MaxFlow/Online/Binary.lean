import BlockFlow.MaxFlow.Online.BinaryLaw
import BlockFlow.MaxFlow.Online.Price
import BlockFlow.Impl.Sampling.Fees

/-!
# Public online program with fair-bit solver trials

The packed graph supplies a common upper bound on binary requests
per numerical action. The open method asks the hierarchy only for
cut rows. A separate deterministic shape service supplies settings.
The program generates every solver trial using single-bit questions.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

/-- Common per-query cap in terms of the stored bit length. -/
def binaryLimit (a k : ℕ) :=
  let ell := (P.bitsPlan P.capacities).value
  P.dispatchFee k ell * pairBits a ell

/-- Read the packed dimensions before running the bounded search. -/
def binaryM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    Method (Sampling.Answer V) Return.Output :=
  let r := Pack.pack g
  match readGraph r.1 with
  | none => pure (Return.run (g, (0, [])))
  | some Q =>
    (do
      let z ← Q.onlineSearch (V := V) hCost k Q.endpoints Q.capacities
      pure (Return.run (g, Q.sendFlow z))).link (lower (a + 2) (Q.binaryLimit (a + 2) k))

-- Sketch: The packed input is precisely the normalized problem.
-- Link the entire search with the separated question channels.
theorem binaryM_eq {V : Type} [Inhabited V] (a hCost k : ℕ) :
    binaryM (V := V) a hCost k (Check.graph P) =
      (onlineM hCost k (Check.graph P)).link (lower (a + 2)
        (P.normalized.binaryLimit (a + 2) k)) := by
  simp only [binaryM, onlineM, P.readGraph_pack _ (pack_valid _)]

-- Sketch: Soundness is preserved by every service implementation.
theorem binaryM_sound {V : Type} [Inhabited V] (a hCost k : ℕ) :
    (binaryM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  rw [P.binaryM_eq]
  exact (P.onlineM_sound hCost k).link _

-- Sketch: Replace each numerical call by at most one hierarchy
-- call, one settings query and the common number of fair bits.
theorem binaryM_priced {V : Type} [Inhabited V] (a hCost k c u : ℕ) :
    (binaryM (V := V) a hCost k (Check.graph P)).Within (fee hCost c u)
      (30000 * (k + 8000) * (P.m + 1) * P.inputBits ^ 30 +
        7480 * P.inputBits ^ 3 * (c + (u + P.normalized.binaryLimit (a + 2) k))) := by
  rw [P.binaryM_eq]
  exact (P.onlineM_within hCost k _).link _ (lower_within hCost c u _ _)

end BlockFlow.MaxFlow.Input
