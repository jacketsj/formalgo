# Sparse cover from fractional data

There are n vertices, a common positive denominator D, radii r and R,
and a nonnegative distance function. The input coefficients x(c,v)
are between 0 and D. Positive entries require distance at most R,
and the total at a vertex is at most K D. For each v suppose there are
scores y(c,v) between 0 and D with sum at least D, dominated by x(c,w)
for **every** w in the r-ball at v.

Draw n l independent uniform pairs (c,t) from n centers and D threshold
values. Produce every row of the binary table testing t < x(c,w).
With probability at least `1 - n * (2⁻ˡ + 2⁻ˡ)`, require simultaneously

* Every selected member lies within R of that row's center.
* Every r-ball is contained in a row.
* No vertex belongs to as many as `2 K l + l` rows, counting duplicates.

These are rounding results with supplied fractional input and a supplied
tape. The theorem for each machine bounds the work of computing the
whole incidence table by the input cost plus
`O(samples.length * n + samples.length + 1)`. It fixes the table length
and every entry, on arbitrary inputs. The probability theorem uses the
same result function on converted mathematical draws.

| Original | Submit | Transfer | Check | First outcome |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicCover01/first.lean.txt) | 93 | 91 | 1 | Failed at an untyped summation domain and a rewrite under a record projection. |
| [02](../logs/BasicCover02/first.lean.txt) | 85 | 84 | 4 | Passed. |
| [03](../logs/BasicCover03/first.lean.txt) | 79 | 74 | 5 | Passed. |

Times are seconds. Each Sol author saw only [finite probability](../../Engine/TAILS.md),
[table operations](../../Engine/TABLES.md), and the problem. The first
attempt prompted a dimensioned mathematical view, `Rectangle.matrix`,
and a generic rule for reading a row through a change of representation,
`Rectangle.read_rows_map`. Both subsequent submissions used those rules.
Each proof combined two count estimates on the same draw list with
`Likely.allFin`, `both` and `mono`. The choice of events and the argument
relating them to all the balls are in each submission.
