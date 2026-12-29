# X4d issue: `rst_partition` is false without a bounded-vertex-weight hypothesis

Declaration: `BlockFlow.Approx.rst_partition` in
`AlgoFramework/BlockFlow/Approx/CMGPartition.lean`.

## Counterexample

Take `V = Fin 2` (or any two-element type), `A₀ = Finset.univ`, and

- `d 0 = 4/5`, `d 1 = 1/5`;
- `p 0 = 0`, `p 1 = 1`.

All hypotheses hold: `d v > 0` for every `v ∈ A₀`, and `A₀` is nonempty. The
weighted total is `W = ∑ v ∈ A₀, d v = 1`, and the weighted mean is

```
μ = (0 * (4/5) + 1 * (1/5)) / 1 = 1/5.
```

The weighted variance is

```
V = ∑ v ∈ A₀, d v * (p v - μ)^2
  = (4/5) * (1/5)^2 + (1/5) * (4/5)^2
  = 4/125 + 16/125
  = 4/25 > 0.
```

Suppose a proposed partition `Al, Ar` satisfied the conclusion.

- Condition (d) requires `V / 80 ≤ ∑ v ∈ Al, d v * (p v - μ)^2`.
  Since `V / 80 = 1/500 > 0`, `Al` cannot be empty.
- Hence `Al` contains at least one vertex. Every vertex has weight at least
  `1/5`, while condition (b) requires

  ```
  ∑ v ∈ Al, d v ≤ W / 8 = 1/8.
  ```

  This is impossible because `1/5 > 1/8`.

Thus no such partition exists. The obstruction is exactly that a single
vertex can carry weight greater than `d(A₀) / 8`, so any nonempty `Al` already
violates (b), while (d) forces `Al` to be nonempty whenever the variance is
nonzero.

## Smallest fix

Add the vertex-weight upper bound as a hypothesis, e.g.

```lean
(hsmall : ∀ v ∈ A₀, d v ≤ (∑ v ∈ A₀, d v) / 8)
```

to `rst_partition` (keeping (a)–(d) unchanged). Under this hypothesis a
nonempty tail of weight at most `d(A₀)/8` can be chosen, and the standard
RST14 Lemma 3.3 weighted argument applies.
