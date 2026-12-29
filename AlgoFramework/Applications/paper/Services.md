# Stateful requests

The [tasks and submission rules](Basic-A.md) remained fixed for the
queue and stack. Authors in rounds B through E worked from the general
[service guide](../../Engine/SERVICES.md), updated during development.
Each submission had an independent GPT-6.2 Sol context at medium effort.
No draft, optional implementation, standard algorithm, compiler source or
interactive Lean feedback was available.

## Original drafts

| Round | Queue | Writing + check | Stack | Writing + check |
| --- | --- | ---: | --- | ---: |
| A | [Source failed](../logs/BasicQueue01/output) | 97 + 1 s | [Deployment failed](../logs/BasicStack01/output) | 79 + 2 s |
| B | [Deployment failed](../logs/BasicQueue02/output) | 36 + 2 s | [Deployment failed](../logs/BasicStack02/output) | 57 + 2 s |
| C | [Source failed](../logs/BasicQueue03/output) | 33 + 1 s | [Deployment failed](../logs/BasicStack03/output) | 51 + 2 s |
| D | [Deployment failed](../logs/BasicQueue04/output) | 37 + 2 s | [Pass](../logs/BasicStack04/first.lean.txt) | 44 + 7 s |
| E | [Pass](../logs/BasicQueue05/first.lean.txt) | 37 + 8 s | [Pass](../logs/BasicStack05/first.lean.txt) | 53 + 16 s |
| E | [Pass](../logs/BasicQueue06/first.lean.txt) | 38 + 8 s | | |

The first queue proof tried to manage a sequence of transfers manually.
Its replacement supplies one operation with a charge and uses a local
credit inequality. The extra constructor was a source of friction when
an author wrote a plain pair in round C. The guide now makes the two
constructors explicit. The deployment failures identified missing
representation rules for pattern matching, a list constructed inside
a record, and a reversal projected out of a charged result. The general
rules now preserve these observations through the compiler.

Both successful queue authors gave a list interpretation, a reply
equation, and a credit argument for an unbounded number of transfers.
Both successful stack authors handled all capacities, empty pops,
rejected pushes, and a parameter-dependent invariant. The checker
verified all three targets on each of these four original drafts.
