import BlockFlow.Impl.Hierarchy.Input
import BlockFlow.Approx.Level.Risk
import Engine.AllowancePost

/-!
# Opaque multi-level hierarchy driver

Start with the singleton partition and append the prescribed number
of levels. At each prefix, rebuild its exact sparse common-refinement
family and execute the actual represented public clustering level.
Keep the original endpoint incidence index shared across levels.
After the last level, enumerate the completed hierarchy rows.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.Sampling

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

/-- Number of added levels, evaluated by the verified natural
ceiling-logarithm plan on the public mass ratio. -/
def hierarchyStepsPlan (n m B : ℕ) : Charged ℕ :=
  ceilLogPlan (Level.depthRatio n m B)

/-- One actual level, with its complete prefix row and membership
layout prepared before making the new numerical method. -/
def advanceM (inc : Incidence G) (c : Fin m → V) (B r : ℕ) (s : PrefixData n) :
    Method (Level.Ret V) (PrefixData n) := do
  let data := (refinementDataPlan s).value
  let Q ← Level.publicLevelM (data.input inc c) B r
  pure (s.push Q)

/-- Bounded sequence of represented levels with a shared incidence
index and original capacity accessor. -/
def runM (inc : Incidence G) (c : Fin m → V) (B r : ℕ) :
    ℕ → PrefixData n → Method (Level.Ret V) (PrefixData n)
  | 0, s => pure s
  | k + 1, s => do
    let next ← advanceM inc c B r s
    runM inc c B r k next

/-- Actual final prefix, starting from singleton cells. -/
def prefixM (G : Digraph n m) (c : Fin m → V) (B r : ℕ) :
    Method (Level.Ret V) (PrefixData n) :=
  let inc := Incidence.make G
  let k := (hierarchyStepsPlan n m B).value
  runM inc c B r k (PrefixData.start n)

/-- The graph-builder entry point. The requested risk exponent a
selects the internal per-game exponent from the proved risk budget. -/
def builderM (G : Digraph n m) (c : Fin m → V) (B a : ℕ) :
    Method (Level.Ret V) (Option (Family n)) := do
  let s ← prefixM G c B (gameExponent a)
  let data := (refinementDataPlan s).value
  pure (some data.family)

-- Sketch: Every possible reply is an actual function on the
-- original vertices, and exactly one vector is appended.
theorem advanceM_length (inc : Incidence G) (c : Fin m → V) (B r : ℕ) (s : PrefixData n) :
    (advanceM inc c B r s).Ensures (fun t => t.length = s.length + 1) := by
  unfold advanceM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro Q
  exact s.push_length Q

-- Sketch: Each step appends one frame independently of scalar and
-- random replies. The remaining fuel is therefore the exact count.
theorem runM_length (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (k : ℕ) (s : PrefixData n) :
    (runM inc c B r k s).Ensures (fun t => t.length = s.length + k) := by
  induction k generalizing s with
  | zero => simp [runM]
  | succ k ih =>
    unfold runM
    rw [Method.ensures_bind]
    refine (advanceM_length inc c B r s).weaken fun t ht => ?_
    exact (ih t).weaken fun u hu => by omega

end BlockFlow.Impl.Hierarchy
