import Engine.MethodExtra
import BlockFlow.MaxFlow.Bridge.Search

/-!
# The exact sequence of calls to the threshold builder

Each seed request carries a threshold in the range of the initial
interval. The guard is redundant on all reachable paths, including
paths with incorrect answers from the middle solver. The query
count can therefore price the compiled seed using its public bound.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open Engine.Method.Extra

variable {V : Type} [Inhabited V] (hCost k : ℕ) (h : Front.Header)

/-- One additional request type, indexed by the capacity sum in
the serialized header. -/
abbrev SeedReplies (V : Type) (h : Front.Header) :=
  Response (Fin (h.1 + 1)) Seed.Result (Reply V)

/-- Use the cached witness on termination. Only strict intervals
ask the seed program for a new instance. -/
def callMove (s : Cache P.m) :
    Method (SeedReplies V h) (Cache P.m ⊕ Option (Proposal P.m)) := do
  if s.lo < s.hi then
    if hm : s.mid < h.1 + 1 then
      let r ← Method.ask (R := SeedReplies V h) (.inl ⟨s.mid, hm⟩)
      let y ← (P.seededThreshold (V := V) hCost k s.mid h r).link pass
      pure (P.record s y)
    else pure (.inr none)
  else pure (.inr (some (s.lo, s.flow)))

def callSearch : Method (SeedReplies V h) (Option (Proposal P.m)) :=
  StopTape.online (P.callMove hCost k h) none h.2.2.1
    ⟨0, h.1, Vector.replicate P.m 0⟩

/-- Run the builder on the same compact graph for every midpoint. -/
def buildAt (make : Seed.Raw → Seed.Result) (F : Fin (h.1 + 1)) :=
  make (Check.graph P, F.val)

-- Sketch: The midpoint is at most the upper endpoint. Rejection
-- lowers the endpoint, acceptance keeps it, and failure stops.
theorem calls_eq (make : Seed.Raw → Seed.Result) (n : ℕ) (s : Cache P.m) (hs : s.hi ≤ h.1) :
    (StopTape.online (P.callMove (V := V) hCost k h) none n s).link
        (Method.Extra.supply (P.buildAt h make)) =
      StopTape.online (P.seededMove hCost k h make) none n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [StopTape.online, StopTape.online, Method.link_bind]
    by_cases hl : s.lo < s.hi
    · have hm : s.mid < h.1 + 1 := by unfold Cache.mid; omega
      simp only [callMove, seededMove, if_pos hl, dif_pos hm, Method.link_bind,
        Method.link_ask, Method.Extra.supply, pure_bind, pass_supply, buildAt, bind_assoc]
      congr 1
      funext ans
      rcases ans with _ | (_ | f)
      · rfl
      · exact ih {s with hi := s.mid - 1} (by dsimp; omega)
      · exact ih ⟨s.mid, s.hi, f⟩ hs
    · simp only [callMove, seededMove, if_neg hl]
      rfl

-- Sketch: The initial cache has the raw capacity sum as its upper endpoint.
theorem callSearch_eq (make : Seed.Raw → Seed.Result) :
    (P.callSearch (V := V) hCost k h).link (Method.Extra.supply (P.buildAt h make)) =
      P.seededSearch hCost k h make :=
  P.calls_eq hCost k h make _ _ le_rfl

-- Sketch: The numerical submethod is forwarded without any
-- additional seed calls and the two exit branches are free.
theorem callMove_within (c : ℕ) (s : Cache P.m) :
    (P.callMove (V := V) hCost k h s).Within (Method.Extra.price (fun _ => c)) c := by
  unfold callMove
  split
  · split
    · rw [← Nat.add_zero c] -- charge the request, then zero further seed work
      apply (Method.within_ask _ _).bind
      intro r
      rw [← Nat.add_zero 0]
      exact (pass_free _ _).bind (fun _ => Method.within_pure _ _)
    · exact Method.within_pure _ _
  · exact Method.within_pure _ _

-- Sketch: Every step consumes at most one call even on malformed
-- seed data. The header reserves one extra step to return the cache.
theorem callSearch_within (c : ℕ) :
    (P.normalized.callSearch (V := V) hCost k (Front.expected P.normalized)).Within
      (Method.Extra.price (fun _ => c)) ((P.inputBits + 1) * c) := by
  apply (StopTape.online_within _ none
    (P.normalized.callMove_within hCost k _ c) _ _).mono
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (P.normalized.searchBudget_le_bits.trans P.normalized_bits))

end BlockFlow.MaxFlow.Input
