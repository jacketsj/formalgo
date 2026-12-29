# Random metric partitions from fractional tables

Each independent author receives [bounded tests and choices](../../Engine/BOUNDED.md),
[table operations](../../Engine/TABLES.md), [finite probability](../../Engine/TAILS.md)
and the mathematical task. The only import is `Engine.BasicChance`.

For positive n and D take n points, a natural metric d, radii r and R
and coefficients x(c,v), y(c,v) between 0 and D. For each v assume
the x-column sums to at most D and the y-column sums to at least q D.
Positive x requires d(c,v) ≤ R. For every w at distance at most 2r
from v, require y(c,v) ≤ x(c,w) for all c.

Using n independent uniform pairs of a center and an index below D,
compute the whole list of center labels. Show that each vertex is
within R of its assigned center, and, for each v separately, its
entire r-ball receives its label with probability at least q/4.
Include an explicit polynomial bound in n and tape length for all
three models. The tape and fractional data are supplied inputs.

| Draft | Dispatch to author response | Transfer | Check | Original outcome |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicPadding01/first.lean.txt) | 120 | 116 | 1 | Failed at bounded quantifier inference and a rewrite through the decision procedure. |
| [02](../logs/interrupted/BasicPadding02-start) | — | — | — | Interrupted before a submission. |
| [03](../logs/BasicPadding03/first.lean.txt) | 115 | 66 | 1 | Failed rewriting a local alias and unfolding a name shared with a distance notation. |
| [04](../logs/BasicPadding04/first.lean.txt) | 138 | 67 | 21 | Passed. |

Times are in seconds. For 01 the author supplied a digest and timestamp.
For 03 the agent returned plain text at 12:11:16 UTC, so the archived
181 seconds to submission include transferring the response into the
checker. For 04 the response arrived at 12:22:11 UTC. Its archived
205 seconds include 67 seconds of transfer. All submissions are checked
by the same independent importer.

The first author tested a condition on **every** nearby upper bound.
The second submission instead searched for **some** nearby lower witness.
After the change to quantifier congruence and implication lowering, 01
passes unchanged in compatibility replay. The failed initial result
stands. The second proof exposed a separate interface problem around
encoding the default value. A general first-match operator now supports
a property of any selected value by two cases, default and eligible entry.
The fourth author used this rule and the first-event probability bound.
The output theorem uses work proportional to
`n * (draws.length * (n + 1) + 1)` plus the cost of the input.
