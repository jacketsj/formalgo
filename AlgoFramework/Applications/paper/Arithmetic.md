# Euclidean algorithm by remainders

The target takes two arbitrary naturals, including either or both zero.
The result must have exactly the common divisors of the inputs. The
number of updates must be logarithmic in the second input. Export all
three machine theorems with total work logarithmic in the maximum of the
two inputs. All logarithmic bounds include a constant term. No use of
`Nat.gcd` or specialized gcd lemmas was allowed.

The sole reference was [natural-valued contraction](../../Engine/CONTRACTION.md).
The author proves a two-step decrease and a second inequality for
the cost of variable-price arithmetic. In 03 these are `gcdHalf`
and `gcdFits`. The machine proofs use the same common arithmetic
implementation, including its work for the first remainder even if
the first argument is much larger than the second.

| Draft | Dispatch + check (s) | Outcome |
| --- | --- | --- |
| [01](../logs/BasicGCD01/first.lean.txt) | 73 + 6 | Source passed. The work estimator could not see projections through the named initializer. |
| [02](../logs/BasicGCD02/first.lean.txt) | 52 + 7 | Source passed. Same reason for failure. |
| [03](../logs/BasicGCD03/first.lean.txt) | 71 + 6 | Passed all requirements. |
| [04](../logs/interrupted/BasicGCD04-start) | Interrupted | Approval review blocked recording the trial. The original text passed separate read-only checks, outside the timed counts. |
| [05](../logs/BasicGCD05/first.lean.txt) | 96 + 45 + 5 | Passed all requirements. The middle time measures transfer from the read-only author. |

The compiler now exposes projections hidden by transparent adapters.
Both earlier drafts passed unchanged compatibility checks. Their original
scores remain failures.
