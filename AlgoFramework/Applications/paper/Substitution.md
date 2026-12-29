# Substitution under adaptive requests

Both fresh Sol authors received [the adaptive client guide](../../Engine/ADAPTIVE.md)
and the same mathematical problem. They could use only `Engine.Basic`.
The proofs were checked against the theory at `85d527a`.

A service answers each natural request with the number of zero requests
seen so far, including the current one. Replace the full history by one
counter. Transfer the result and work theorem of an arbitrary client of
the history interface. For a concrete client on input (n, k), ask zero
whenever the previous reply is less than k and one otherwise. The client
starts with reply zero and asks n times. It must return min(n, k) in
linear work, including the cases n = 0 and k = 0.

| Original submission | Dispatch to receipt | Receipt to check | Lean | Outcome |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicSubstitution01/first.lean.txt) | 75 s | 64 s | 2 s | [Passed all three models](../logs/BasicSubstitution01/output) |
| [02](../logs/BasicSubstitution02/first.lean.txt) | 55 s | 61 s | 2 s | [Passed all three models](../logs/BasicSubstitution02/output) |

Both authors defined the history predicate, representation, update,
controller, invariant, and rank. They used `Interface.summary` for one
response and `Interface.drive.ranked` to treat any implementation of
the history specification. In both submissions the universal transfer
proof was `h.link impl`. The machine theorem uses the installed client.
The first proof establishes a separate identity for min. The second
splits on the test in the induction step. Both retain the unbounded
history solely in the specification.

The transfer interval includes returning the source from a read-only
author and matching its SHA-256 digest. It is included in the archive's
post-submission time. The provider has a constant price. The more general
variable-price refinement is a separate framework theorem.
