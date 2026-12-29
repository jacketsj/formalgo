# Directed graph author round B

[The target](Graphs-A.md) and single-submission rules stayed fixed.
GPT-6.2 Sol, medium effort, received only that target and the general
[local proof guide](../../Engine/LOCAL.md). An independent inductive
definition of the walk relation was permitted using `Routing.Derives`.
The conclusion could use `Optimum` if it expressed exact shortest
distances and absence. The author had to implement all updates and choose
the order, invariant and credit.

* BasicBFS02 used the guide at `7a27dd2`. A quantified list index lacked a
  type annotation. The requested deployment also mentioned an undefined
  estimate. Lean stopped before deployment.
* BasicBFS03 used the guide at `cf5f630`. The last comparison failed
  because the arithmetic tactic saw distinct atoms for a value and its
  image under the identity function.
* BasicBFS04 used the same guide and also received the comparison
  signature with a suggestion to use successor monotonicity. It left a
  domain implication and two elementary sums unresolved.

The compilation work proceeded concurrently. No submission reached the
target proof stage. An internal diagnosis of the third draft with the
final comparison replaced checked all three targets after `5bdcd46`.
It is excluded from first-submission successes.
