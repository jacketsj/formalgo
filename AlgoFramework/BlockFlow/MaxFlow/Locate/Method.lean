import BlockFlow.MaxFlow.Driver.Reliability
import BlockFlow.Algo.MaxFlow

/-!
# Bounded threshold search with a cached integral flow

The lower endpoint always retains its witness. A rejected threshold
decreases only the upper endpoint. A failed numerical call ends the
search without an answer. When the interval closes, return the cached
flow and value with no further query.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec

/-- Only these three fields survive between threshold calls. -/
structure Cache (m : ℕ) where
  lo : ℕ
  hi : ℕ
  flow : Vector ℕ m

def Cache.mid {m : ℕ} (s : Cache m) := (s.lo + s.hi + 1) / 2

abbrev Proposal (m : ℕ) := ℕ × Vector ℕ m

/-- Return immediately on an aborted call. -/
def record (s : Cache P.m) : Option P.Answer → Cache P.m ⊕ Option (Proposal P.m)
  | none => .inr none
  | some none => .inl {s with hi := s.mid - 1}
  | some (some f) => .inl ⟨s.mid, s.hi, f⟩

variable {V T : Type} [Inhabited V] (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (u : ℕ → P.Improver V T)

/-- One conditional threshold call on the supplied ticket list. -/
def locateStep (s : Cache P.m) (ts : List T) :
    Method (OpRet V) (Cache P.m ⊕ Option (Proposal P.m)) := do
  if s.lo < s.hi then
    let o ← P.thresholdM orig cap s.mid (u s.mid) ts
    pure (P.record s o)
  else pure (.inr (some (s.lo, s.flow)))

/-- One extra step reads out the answer with no further decision. -/
def queryLimit (c : ℕ) := if c = 0 then 1 else c.log2 + 2

/-- Shared initial cap sum determines the first interval and the tape bound. -/
def searchInit : Charged (ℕ × Cache P.m) :=
  (P.capSumPlan cap).thenDo fun c =>
    Charged.pay (P.m + Engine.Library.log2.cost c + 5)
      (queryLimit c, ⟨0, c, Vector.replicate P.m 0⟩)

/-- The deterministic exact-search method on the supplied nested tape. -/
def locateM (ts : List (List T)) : Method (OpRet V) (Option (Proposal P.m)) :=
  let d := (P.searchInit cap).value
  StopTape.run (P.locateStep orig cap u) none (ts.take d.1) d.2

end BlockFlow.MaxFlow.Input
