import Mathlib.Data.List.Basic

/-!
# Integral flow and cut certificate checker

D27. The public graph and the candidate occupy separate input
tables. Two nonnegative totals per vertex avoid signed arithmetic.
Scan edges once, then vertices once. The graph is supplied with
its vertex count and distinct terminals. All values on the
candidate side, including lengths and marks, are untrusted.
-/

namespace BlockFlow.MaxFlow.Check

/-- Tail, head and directed capacity. -/
abbrev Edge := Nat × Nat × Nat

/-- Vertex count, source, sink and indexed edge table. -/
abbrev Graph := Nat × Nat × Nat × List Edge

/-- Claimed value, edge flows and vertex marks. Nonzero means source side. -/
abbrev Candidate := Nat × List Nat × List Nat

abbrev Request := Graph × Candidate

/-- Incoming, outgoing, cut capacity and number of failed capacity tests. -/
abbrev Stats := List Nat × List Nat × Nat × Nat

/-- Add flow to a single endpoint. Out-of-range writes are ignored. -/
def bump (a : List Nat) (v f : Nat) : List Nat :=
  a.set v (a.getD v 0 + f)

/-- One indexed edge observation. Each table receives one write. -/
def step (x : Request) (s : Stats) (i : Nat) : Stats :=
  let e := x.1.2.2.2.getD i (0, 0, 0)
  let f := x.2.2.1.getD i 0
  let marks := x.2.2.2
  let crossing := if marks.getD e.1 0 ≠ 0 ∧ marks.getD e.2.1 0 = 0 then e.2.2 else 0
  (bump s.1 e.2.1 f, bump s.2.1 e.1 f, s.2.2.1 + crossing,
    s.2.2.2 + if f ≤ e.2.2 then 0 else 1)

/-- Start with two zero tables sized by the observed mark list. -/
def initial (n : Nat) : Stats := (List.replicate n 0, List.replicate n 0, 0, 0)

def scan (x : Request) : Stats :=
  (List.range x.1.2.2.2.length).foldl (step x) (initial x.2.2.2.length)

/-- Count a violation at a nonterminal vertex. -/
def vertex (st : Graph × Stats) (bad v : Nat) : Nat :=
  bad + (if v = st.1.2.1 ∨ v = st.1.2.2.1 ∨
    st.2.1.getD v 0 = st.2.2.1.getD v 0 then 0 else 1)

def violations (x : Request) (a : Stats) : Nat :=
  (List.range x.2.2.2.length).foldl (vertex (x.1, a)) 0

/-- A legal cut, feasible flow and matching values certify optimality
by weak duality. The result is one on acceptance and zero otherwise. -/
def finish (x : Request) (a : Stats) (bad : Nat) : Nat :=
  let marks := x.2.2.2
  let t := x.1.2.2.1
  if x.2.2.1.length = x.1.2.2.2.length ∧ marks.length = x.1.1 ∧
      marks.getD x.1.2.1 0 ≠ 0 ∧ marks.getD t 0 = 0 ∧
      a.2.2.2 = 0 ∧ bad = 0 ∧
      a.1.getD t 0 = a.2.1.getD t 0 + x.2.1 ∧ a.2.2.1 = x.2.1
  then 1 else 0

def check (x : Request) : Nat :=
  let a := scan x
  finish x a (violations x a)

end BlockFlow.MaxFlow.Check
