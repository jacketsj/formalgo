# Authoring standard

The goal is a short translation of a mathematical argument that produces a
complete correctness and running-time theorem. The framework is allowed to
do substantial work once. Repeating that work in individual clients is a
design bug. The reviewed Formalgo tree must stay independent.

## What a client should supply

* Define the mathematical inputs, answers, and permitted operations. A
  relation can leave choices open. When a choice affects later calls, keep
  the history or a sufficient summary in the specification.
* Supply the algorithm and its proof. A loop argument should mention the
  same invariant, progress estimate, and local accounting as the written
  argument. An implementation of a data structure should prove the meaning
  and charge of one operation, then reuse those proofs under arbitrary callers.
* Choose implementations only at interfaces where they matter. A replacement
  may change the private representation, precision, or cost. A client that
  uses just the old guarantees must still work. A switch of RAM should
  require no edits to the mathematical argument.
* The build must yield a checked Formalgo time theorem for the promised
  specification. Every operation must have an implementation, including
  data movement, initialization, random choices where applicable, and output.
  A conditional theorem about a missing oracle, a counter without a
  simulation, or a replay leaves an open obligation.

## Boundaries

1. The pure layer contains mathematical proof principles for relations,
   histories, simulation, probability and accounting. Type assumptions
   such as integrality or bounded precision belong at their point of use.
2. The implementation layer turns descriptions of legal choices into
   concrete methods and data representations. A reduction must preserve
   permitted results and transfer the resource bound.
3. The optional library supplies reusable data structures, algorithms and
   mathematical estimates. Dependencies must go toward the framework.
   No problem name or solver belongs in a compiler rule.
4. Target adapters handle layouts, instruction admissibility, numeric range
   and translation to Formalgo. A representation assumption must be visible
   at the boundary which introduces it. Real division and floor division
   cannot silently substitute for one another.
5. Clients contain the argument specific to each application. Keep solved
   problems, their specialized machinery, and any standard implementations
   outside the basic author environment.

## How to judge progress

Use independent, timed Sol authors. The unit of evaluation is one entire
algorithmic result. Keep the written brief, allowed imports, model, effort
and runner in this repository. Give each author a [disposable
workspace](Bench/workspace.py) with the paper, written argument and public
guides. Measure time to first submission separately from checking. Review
the mathematical claim and price while the response is available. Discard
the submission and diagnostics after review. Do not commit trial artifacts.
A repaired proof remains a failed first submission. Check old proofs for
compatibility separately. Compare authoring only on the same obligations
and access conditions.

Begin with isolated basic problems in different domains. Require increasing
amounts of composition, including mutable and persistent structures, online
and randomized interactions, and analysis of sparse numerical iterations.
Use fresh problems and repeat comparable tasks. At intermediate difficulty
the target is usually a correct one-shot formalization in one to two minutes
on several distinct problems. The sequential width-independent, near-linear
mixed packing and covering method of Young illustrates the level of
mathematical and implementation complexity. It is one example among others.
Parallel depth is outside the present machine models. A library of saved
solutions cannot demonstrate this standard.

Keep the [retained problem inventory](RESULTS.md#results-by-problem) and
[original first submissions](FIRST_ATTEMPTS.md) intact, including the
less successful rounds. Identify which boundary made the author leave the
mathematical argument, improve that boundary, and repeat with fresh authors.
