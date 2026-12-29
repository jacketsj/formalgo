import BlockFlow.Impl.Hierarchy.GraphInputWords

/-! Raw common-grid directed graph request for the hierarchy,
including its complete public controls and indexed sign tape. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library
abbrev SplitInput := GraphInputWords.Raw × List Nat
abbrev Input := (Nat × Nat × Nat × Nat × Nat) × SplitInput × List Nat × Nat

variable {N M : Nat} (G : Digraph N M)

/-- Source representation of a graph with common denominator S. -/
def sourceInput (B r ell S C : Nat) (u : Fin M → Nat) (xs : List Nat) (i : Nat) : Input :=
  ((B,r,ell,S,C),(NaturalIncidence.Endpoint.finiteInput G.tail G.head,List.ofFn u),xs,i)


end BlockFlow.Impl.Hierarchy.GraphPreambleWords
