import Engine.Library.FlatRuns.Expand
import Engine.Library.FlatRuns.CSR
import Engine.Library.FlatRuns.Single

/-! Sparse physical crossing-event construction. The original
packed cut members (including repetitions) stay retained.
The event branch deduplicates labeled vertices, expands their
incident half-edges, and keeps exactly those labeled events
that occur at one endpoint. Sorted singleton keys are then
packed into the crossing-event offset/payload table. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library Engine.Library.FlatRuns

/-- Original vertex, edge and cut counts, original member rows,
and split-vertex incident-half-edge rows. Both row tables use
primitive end offsets and flattened cells. -/
abbrev Input := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)

def vertices (x : Input) := x.1.1
def edges (x : Input) := x.1.2.1
def cutCount (x : Input) := x.1.2.2
def memberBase (x : Input) := vertices x+edges x+1
def edgeBase (x : Input) := edges x+edges x+1

/-- The complete original cut-row enumeration. -/
def memberQueries (x : Input) : List (ℕ × ℕ) :=
  (List.range (cutCount x)).map fun i => (i,i)

/-- Enumerate all actual original cut members as labeled keys. -/
def memberInput (x : Input) : Expand.Input := (memberBase x,x.2.1,memberQueries x)
def memberKeys (x : Input) := Expand.output (memberInput x)

/-- Sort and deduplicate members only for event construction.
The authoritative original member rows remain in the input. -/
def memberRunInput (x : Input) : FlatRuns.Input := (cutCount x*memberBase x,memberKeys x)
def memberRuns (x : Input) := FlatRuns.output (memberRunInput x)

/-- Interpret the sorted distinct labeled members as queries
for the retained split-vertex incidence table. -/
def eventQueries (x : Input) : List (ℕ × ℕ) :=
  (memberRuns x).map fun r => (r.1/memberBase x,r.1%memberBase x)

/-- Each listed cut vertex emits exactly its own incident
half-edges, with the retained cut index as label. -/
def candidateInput (x : Input) : Expand.Input := (edgeBase x,x.2.2,eventQueries x)
def candidateKeys (x : Input) := Expand.output (candidateInput x)

/-- A half-edge with both endpoints in the cut emits twice,
whereas a crossing emits once. -/
def candidateRunInput (x : Input) : FlatRuns.Input := (cutCount x*edgeBase x,candidateKeys x)
def candidateRuns (x : Input) := FlatRuns.output (candidateRunInput x)

def crossingKeys (x : Input) := FlatRuns.singles (candidateRuns x)
def crossingInput (x : Input) : FlatRuns.CSR.Input := (edgeBase x,cutCount x,crossingKeys x)

/-- The actual sorted packed crossing-event rows. -/
def output (x : Input) : List ℕ × List ℕ := FlatRuns.CSR.output (crossingInput x)

end BlockFlow.Impl.Finite.Outer.CutEventsWords
