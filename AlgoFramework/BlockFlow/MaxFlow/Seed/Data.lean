import BlockFlow.MaxFlow.Pack.Plan
import Engine.RetainedFold

/-!
# Integer initialization at a proposed threshold

Compute outgoing and incoming capacity totals separately, so a
single subtraction gives the positive part of either imbalance.
The bypasses compare two unsigned totals. All starting flow values
are stored at denominator two, including both directions of each
auxiliary star and both terminal bypasses.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

abbrev Raw := Check.Graph × Nat
abbrev Counts := List Nat × List Nat × Nat
abbrev Scanned := Raw × Counts
abbrev Source := Scanned × Nat

def init (g : Check.Graph) : Counts := (List.replicate g.1 0, List.replicate g.1 0, 0)

def update (x : Raw) (t : Counts) (i : Nat) : Counts :=
  let e := Pack.edge x.1 i
  (Check.bump t.1 e.2.1 e.2.2, Check.bump t.2.1 e.1 e.2.2, t.2.2 + e.2.2)

def scan (x : Raw) := (List.range (Pack.count x.1)).foldl (update x) (init x.1)

def incoming (s : Scanned) (v : Nat) := s.2.1.getD v 0
def outgoing (s : Scanned) (v : Nat) := s.2.2.1.getD v 0

/-- Numerator for a star from the source. -/
def fromSource (s : Scanned) (v : Nat) :=
  if v = s.1.1.2.1 ∨ v = s.1.1.2.2.1 then 2
  else outgoing s v - incoming s v + 2

/-- Numerator for a star to the sink. -/
def toSink (s : Scanned) (v : Nat) :=
  if v = s.1.1.2.1 ∨ v = s.1.1.2.2.1 then 2
  else incoming s v - outgoing s v + 2

def addStar (s : Scanned) (a v : Nat) :=
  a + if v = s.1.1.2.2.1 then 0 else toSink s v

def stars (s : Scanned) := (List.range s.1.1.1).foldl (addStar s) 0

def prepare (x : Raw) : Source :=
  let s := (x, scan x)
  (s, stars s)

/-- Positive and negative terms of the pre-bypass imbalance minus 2F. -/
def over (z : Source) := incoming z.1 z.1.1.1.2.2.1 + z.2 + 2
def under (z : Source) := outgoing z.1 z.1.1.1.2.2.1 + 2 * z.1.1.2

def auxFlow (z : Source) (k : Nat) :=
  let n := z.1.1.1.1
  if k < n then fromSource z.1 k
  else if k < 2 * n then toSink z.1 (k - n)
  else if k = 2 * n then under z - over z + 2
  else over z - under z + 2

def auxTail (g : Check.Graph) (k : Nat) :=
  if k < g.1 then g.2.1
  else if k < 2 * g.1 then k - g.1
  else if k = 2 * g.1 then g.2.1 else g.2.2.1

def auxHead (g : Check.Graph) (k : Nat) :=
  if k < g.1 then k
  else if k < 2 * g.1 then g.2.2.1
  else if k = 2 * g.1 then g.2.2.1 else g.2.1

/-- Endpoints, upper capacity, linear cost and doubled initial flow. -/
abbrev Row := Nat × Nat × Nat × Nat × Nat

def big (z : Source) := 2 * (z.1.1.2 + (z.1.1.1.1 + 2) * (z.1.2.2.2 + 2))

def row (z : Source) (i : Nat) : Row :=
  let g := z.1.1.1
  let m := Pack.count g
  let k := i - m
  let e := Pack.edge g i
  (if i < m then e.1 else auxTail g k,
    if i < m then e.2.1 else auxHead g k,
    if i < m then e.2.2 else big z,
    if i < m then 0 else 1,
    if i < m then e.2.2 else auxFlow z k)

def len (z : Source) := Pack.count z.1.1.1 + (2 * z.1.1.1.1 + 2)

def table (z : Source) := (List.range (len z)).map (row z)

/-- Objective with the same denominator as the initial vector. -/
def addCost (rs : List Row) (a i : Nat) :=
  let r := rs.getD i (0, 0, 0, 0, 0)
  a + r.2.2.2.1 * r.2.2.2.2

def output (x : Raw) :=
  let rs := table (prepare x)
  (rs, (List.range rs.length).foldl (addCost rs) 0)

end BlockFlow.MaxFlow.Seed
