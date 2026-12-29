# L2c issue: `optM_spec` is false as stated (column blocks are not ordered)

## Declaration

`AlgoFramework/BlockFlow/Impl/SolverOpt.lean`:

```lean
theorem optM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {B' : ℝ} (hB' : 0 < B') (D : ℕ) [NeZero D]
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s) (x : Fin D × Fin D) :
    ((optM d B' D st x).link (exactL S)).Ensures (fun k => k = S.sel2 B' D s.1 s.2 x) := by
```

## Reason

`SysData.Rep` only says that `d.colBlk j` is an injective enumeration of the
nonzero blocks of column `j` and that `d.colPre j` stores prefix sums **in the
`d.colBlk j` order**:

```lean
(∀ j i, S.mBlock i j ≠ 0 ↔ ∃ k, d.colBlk j k = i) ∧
(∀ j (k : Fin (d.colLen j + 1)),
  d.colPre j k = ∑ k' : Fin (d.colLen j) with k'.val < k.val,
    S.mBlock (d.colBlk j k') j)
```

There is no hypothesis that `d.colBlk j` is increasing.  Consequently the
prescribed binary search in `d.colPre j` at
`u₂ = (x₂ + 1) * d.colPre j (colLen j) / D` returns the prefix index `k` in the
`colBlk` order (i.e. block `d.colBlk j k`), whereas `S.sel2` performs its
second-level draw in the **natural block order**:

```lean
Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x.2
```

For a non-monotone `colBlk` permutation these select different blocks.  The
same obstruction prevents implementing natural-order selection within the
`optM_within` budget: the only column data are the prefix sums in the
permuted order, while the natural-order prefix sum for a block `i` is a sum
of a non-contiguous subset of the column entries, requiring `Θ(colLen j)`
scalar operations in general (not `O(log colLen j)`).

## Concrete counterexample

Take `S` with `N = 2`, `p = 1`, `q = 2`, `blk` the identity, `M c 0 = 1/2`
for both `c`, `g = 0`, `mu = 1`, `F = 0`, and `lo = -1`.  All
`SaddleSystem` fields hold (`col_sum = 1 ≤ 1`).

Let `d` have the identity `coord`, `rowLen c = 1`, `rowCol c 0 = 0`,
`rowVal c 0 = rowAbs c 0 = 1/2`, `colLen 0 = 2`, and let `colBlk 0` list
the blocks in decreasing order:

```text
d.colBlk 0 ⟨0,_⟩ = 1,   d.colBlk 0 ⟨1,_⟩ = 0,
d.colPre 0 = [0, 1/2, 1],
d.g 0 = 0, d.F0 = 0, d.lo = -1, d.mu = 1.
```

Then `d.Rep S` holds: both blocks have weight `mBlock i 0 = 1/2`, and
`d.colPre 0 k` equals the prefix sums in the order `(1, 0)`.

Take the zero iterate `r = v = 0`, `D = 2`, `B' = 1000`, and
`x = (1, 0) : Fin 2 × Fin 2`.  The leaf weights are

```text
S.leafWeight 0 0 = [400, 200, 200, 200]
```

(price `400`, two block leaves `200`, column leaf `200`).  With `D = 2`,
`B' = 1000`, `x₁ = 1`, the first threshold selection (thresholds
`[0,0,1,1,2]`) selects the column leaf `j = 0`.  For the second level
`colTotal 0 = 1` and `x₂ = 0`:

* `S.sel2` selects in natural block order `(0, 1)` with weights
  `(1/2, 1/2)` and thresholds `[0, 1, 2]`; `x₂ = 0` lies in `[0, 1)`, so
  `S.sel2` returns block `0`.
* The binary search prescribed by the file docstring uses
  `u₂ = (0 + 1) * 1 / 2 = 1/2` in `d.colPre 0 = [0, 1/2, 1]`.  The interval
  `(0, 1/2]` is the first `colBlk` entry, so it returns block
  `d.colBlk 0 0 = 1`.

Thus the intended implementation cannot satisfy `optM_spec`.  (For this
tiny `colLen = 2` instance one could instead scan all entries, but scanning
violates `optM_within` for large `colLen`.)

## Smallest fix

Add the missing ordering hypothesis on the stored column data, either:

1. to `SysData.Rep` (preferred; matches "fixed prefix sums for column j" in
   paper §5.2), the monotonicity condition
   ```lean
   (∀ j, StrictMono (d.colBlk j))
   ```
   (possibly together with requiring `d.colBlk j` to enumerate only nonzero
   blocks, though that is not needed since zero-weight entries have empty
   draw intervals); or
2. as an extra hypothesis in `optM_spec` (and in downstream uses):
   `(hord : ∀ j, StrictMono (d.colBlk j))`.

With `d.colBlk j` strictly increasing, the `colPre` prefix sums are exactly
the natural-order prefix sums restricted to the nonzero blocks, so the
binary search result equals `Gen.Selection.select D (S.colTotal j)
(fun i => S.mBlock i j) x.2` (using `select_eq_draw`, `select_zero` for
zero-weight entries, and `d.Rep` to rule out blocks absent from `colBlk`).
The intended `optM` algorithm and `optM_within` bound then go through as
described in the docstring.  A larger alternative is to change the abstract
second-level draw in `Rbcd/TwoLevel.lean` (`sel2`) to use the `d.colBlk`
order, but `sel2` is phrased only in terms of `S` and cannot see `d`, so
adding the order hypothesis is the cleanest and smallest fix.
