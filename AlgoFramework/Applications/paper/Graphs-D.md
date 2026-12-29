# Undirected graph author round D

Use the [single-submission rules](Basic-A.md) with the general
[local proof guide](../../Engine/LOCAL.md) and [mathematical
link and order rules](../../Engine/LINKS.md). Each trial has an
independent GPT-6.2 Sol author at medium effort.

## Target

Implement DFS on a finite symmetric graph. The input `List (List Nat) × Nat`
consists of adjacency lists and a source. Vertices are numbered from zero
to the row count minus one. Assume valid indices and symmetry. Loops,
duplicates and disconnected components are allowed. Return a parent table
`List (Option Nat)` in vertex order, with the root its own parent and absence
exactly outside its component. Prove exact reachability by an independent
inductive specification, parent paths to the root following actual stored
links, and the Trémaux no-cross-edge condition. Adjacent present vertices
must be comparable by ancestry. Prove termination and linear time in
vertices plus adjacency entries including initialization.

The guides' mathematical statements `Evidence.Complete` with independent
rules and correct witness semantics, and `ComparableOn`, qualify. The
author must choose the program and the invariant, and prove the target.

## First submission

[BasicDFS01](../logs/BasicDFS01/first.lean.txt) used `d811547` and took
61 seconds to submit. The [two errors](../logs/BasicDFS01/output) were
in building a valid example for a decoder and in inferring a property
of derived keys. The local argument for the new link elaborated. This
submission failed before deployment.
