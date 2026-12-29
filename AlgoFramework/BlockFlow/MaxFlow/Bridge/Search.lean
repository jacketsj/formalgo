import BlockFlow.MaxFlow.Bridge.Threshold
import BlockFlow.MaxFlow.Online.Binary

/-!
# Querying the compiled seed routine at each adaptive midpoint

The same header and compact graph survive from one decision to
the next. Every strict interval asks for a new seed, while a
closed interval reads the cached answer. The two loop limits
are read from the front end.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

variable {V : Type} [Inhabited V] (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result)

/-- A current interval computes one seed only if it needs a decision. -/
def seededMove (s : Cache P.m) : Method (Reply V) (Cache P.m ⊕ Option (Proposal P.m)) := do
  if s.lo < s.hi then
    let y ← P.seededThreshold hCost k s.mid h (make (Check.graph P, s.mid))
    pure (P.record s y)
  else pure (.inr (some (s.lo, s.flow)))

/-- Use the capacity sum and search fuel already in the header. -/
def seededSearch : Method (Reply V) (Option (Proposal P.m)) :=
  StopTape.online (P.seededMove hCost k h make) none h.2.2.1
    ⟨0, h.1, Vector.replicate P.m 0⟩

variable (hm : ∀ x, Seed.Valid x (make x)) (hcap : ∀ e, 0 < P.cap e)

-- Sketch: A correct seed supplier produces the identical
-- threshold method, even if previous scalar replies were arbitrary.
include hm hcap in
theorem seededMove_eq :
    P.seededMove (V := V) hCost k (Front.expected P) make =
      P.onlineMove hCost k P.endpoints P.capacities := by
  funext s
  unfold seededMove onlineMove
  rw [P.seededThreshold_eq hCost k s.mid hcap ((hm (Check.graph P, s.mid)).2 P hcap rfl)]

-- Sketch: Reuse the computed search count and the same zero vector
-- that the original search materializes from the input capacities.
include hm hcap in
theorem seededSearch_eq :
    P.seededSearch (V := V) hCost k (Front.expected P) make =
      P.onlineSearch hCost k P.endpoints P.capacities := by
  rw [seededSearch, P.seededMove_eq hCost k make hm hcap, onlineSearch,
    P.searchInit_value _ P.capacities_eq]
  have he : Vector.replicate P.m (0 : ℕ) = Vector.ofFn (fun _ => 0) := by
    apply Vector.ext
    intro i hi
    simp
  rw [he]
  rfl

end BlockFlow.MaxFlow.Input
