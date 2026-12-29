# Layer 1 architecture review

17 December 2026 · `algo-framework` at `a341956` · flow comparison at `59e9c44`

**Decision — keep the IR, its execution semantics, and the three compiler passes.**
The outstanding design changes belong in the contracts above the IR, in the I/O adapter at
the boundary, and in the organization of the second compiler proof. No new primitive,
change to `Core`, heap generation counter, or extra machine operation is required by the
examples examined here.

This review supersedes the affected sketches in `Formalgo/Lib/DESIGN_NOTES.md` for planning
purposes. Its claim that Layer 1 is already verified is premature. Pass 2 still fails to
build and the final composition theorem is missing. The companion file
[Layer1Audit.lean](Layer1Audit.lean) checks 27 named results independently of those files.
The resource logic and refinement rules below are specifications for future work.

## 1. Work backwards from the public theorem

Keep a single finite program, operation set, compiler constants and word-size multiplier
for the whole input family. Algorithm authors supply these facts.

- The program is well formed. The restricted target additionally requires
  `prog.usesMulDiv = false`.
- For every input, a terminating `Exec` consumes the entire natural-number encoding,
  emits the encoding of one valid output, and takes at most `T(x)` steps under a positive
  cap `W(x)`. The empty initial heap and output are part of this statement.
- For fixed natural constants `C,d`, every input satisfies
  `W(x) + T(x) ≤ C · (M(x) + 2)^d`. Here `M` is the maximum of the natural encoding
  length and all its entries. This is a word-size condition. The runtime theorem uses
  the separately supplied time function.

Keep the two requested public lemmas and the bound
`C' · (T(x) + inputLength(x) + 1)`. Use one common proof taking an operation-support
witness. The proof can establish the stronger bound `C' · T(x)` first. Each input word
costs a read, every execution takes at least one step, and every newly emitted word is
below the cap. Thus the user need not prove a separate output range or I/O time bound.
See `inputCost`, `outputBound`, and the existing `Exec.steps_pos` and `Exec.outStream_le`.

**Width calculation.** Write `A` and `S` for the two program-specific step factors and
`b ≤ A·T + 1` for block steps. Reserve `compileNatMaxMem bp b` words and
`3 + 3·inputLength + 3·b + 4` tape cells. Output length is at most `b` because only
`BlockRun.writeOut` extends it, by one. Prove this by induction on the block run,
or reserve an additional `3·T` cells and use `Exec.outStream_le` directly.
Bound the sum of memory, tape, 64, `M`, `W` and the largest program literal by one
polynomial `P = C₀ · (M+2)^d₀`. Such a polynomial exists because all new terms are
affine in `T,M,W` with fixed coefficients. Choose

    scale = (Nat.log 2 C₀ + 1) + 2·d₀
    w     = max staticWidth (scale · (Nat.log 2 M + 1))

Then `P < 2^w` by `oneScale`, including when `M = 0`. Use `2^w` for the simulator's
cap. The header fits since `w < 2^w`. The initial tape proof must handle
`zipIdx.foldr`, including distinct addresses below the modulus and blanks above the
input. At halt, use the unchanged input prefix and written output packets with
`decode_prepend` twice. The rest of the infinite read stream can be arbitrary.
Requiring full consumption matters because the current epilogue uses the read pointer
as its output address. A partial reader could overwrite unread input.

## 2. Allocation, frames and arenas

### A. Capacity belongs to the whole state

At fixed `W`, even a zero-length allocation fails on a heap with `W` blocks.
An unrestricted frame rule for allocation would therefore be false. Use a validity
condition on the concrete state and **all** resources, including the frame.

    valid(st, p ⊕ f) requires disjoint(p,f), exact coverage of heap and streams,
    and st.heap.length + credits(p) + credits(f) ≤ W.

Use partial maps for block ownership, exclusive input/output resources and additive
natural credits. Exact coverage means that the combined heap map equals
`fun i => st.heap[i]?` and both combined stream resources own the actual streams.
Only an explicit split of compatible resources may be combined. The sketch omits the
initial disjointness premise. The frame can simply be a resource, with no separate
predicate quantified over it.

A triple says that for every valid such split satisfying the local precondition, some
execution of cost `k` produces local resources `q` satisfying the postcondition,
leaves the **same** frame `f`, makes `q ⊕ f` valid, and satisfies
`credits(q) + k ≤ credits(p)`. Store any amortized potential in these credits exactly
once. At the top level require actual validity of the initial resources, including
`T ≤ W`, to rule out vacuous preconditions. Choose `W = max T (B+1)` for a polynomial
bound `B` on evaluated values. This extra requirement belongs only to the credit
logic. `largerCap` proves that raising the cap preserves the same run and cost.

**Why this composes.** A paid allocation has at least one local credit, hence the next
block ID is strictly below `W` and fresh for both maps. Every execution increases block
count by at most its step count. Substituting the credit inequality restores validity
with all framed credits intact. To frame another resource `r`, run the old triple with
frame `r ⊕ f`, reassociate the result to `(q ⊕ r) ⊕ f` and add `credits(r)` to
both sides. To sequence triples, pass the valid intermediate split to the second and
add the two inequalities. The proof works even when the caller owns unused potential.
See `fullFrameBlocksAlloc`, `paidAlloc`, `blockBounds` and `capacityAfter`.

### B. Arena exit revokes ownership

Record the entry length `m` and local heap domain `D`. Reserve the wrapper's one
credit, verify the body and restrict its resulting local heap to indices below `m`.
Keep the body's final environments, streams and remaining credits. Establish the
postcondition on **that restricted resource**. An equivalent sufficient rule splits
the body postcondition into retained blocks on exactly `D` and disposable blocks at
indices at least `m`. The disposable part owns only heap cells. An unconstrained
`anyHeap` cannot enforce this split.

The frame is below `m` and unchanged by the body. The body can update old owned
blocks, so truncation retains their **final** contents. It cannot shrink below its
entry length. This proves exact coverage after truncation and works for nested arenas.
See `exitFacts`. A surviving integer can match a later allocation. In `staleID`, an
arena allocates a cell containing 1, exits, a new allocation stores 2, and a load via
the old ID reads 2. `reusePass1` also establishes a block run for the example.

A number alone grants no access. Every dereference requires current ownership.
Representations of live structures must own or explicitly borrow all referenced live
blocks. A persistent structure temporarily pointing into scratch space must repair its
invariant before exit. Use stable identifiers where identity matters and never infer
historical identity from numeric equality. No runtime tags are needed for this rule.

### Control flow

Charge one credit for each loop test including the final false test, each conditional,
each call in addition to its body, and each arena wrapper. The draft loop rule forgets
the test credit. Recurse on the decreasing available credits or an explicit well-founded
measure. Determinism alone gives no termination proof. Procedure contracts must include
argument/return arities, successful evaluations and bounded returned values. A callee
starts with fresh locals. Repeated return destinations follow `Env.setMany` order.

## 3. Compositional time bounds

### C. Fix constants outside the input family and preserve joint costs

Specify each reusable procedure by a fixed body and a family of allowed outcomes
`R(x, a, c)` indexed by pre-state, result and abstract cost. Include any updated
abstract structure in the result. Require a nonempty set of outcomes on valid inputs
and prove abstract guarantees for every allowed pair. A deterministic implementation
chooses one pair and proves its concrete result represents that same `a`. Charge
according to its associated `c`.

    ∃ K B, ∀ x W env state frame ...,
      under the procedure's validity and sufficient budget premises,
      ∃ a c final k, R(x,a,c) ∧ Exec(...,final,k) ∧ representation(final,a)
        ∧ k + Φ(final) ≤ Φ(initial) + K·c + B.

All constants are chosen before the input, size, sequence of operations, cap, precision
and caller state. Time depending on those parameters remains explicit in `c`.
`pointwiseIsVacuous` and `uniformIsStronger` demonstrate why this order matters.
The formula above abbreviates a framed statement. At entry supply spendable time
plus the initial potential. At exit retain the new potential and return unused time
needed by the continuation. Do not discard reserved time between composed operations.

**Composition.** Define bind by joining the same intermediate result and adding the
two costs. Suppose one branch costs 3 then 1 and the other 1 then 3. Every path costs
4, while adding independent maxima gives 6. The draft's postcondition
`Φ a ∧ c ≤ T` with a single uniform bound can lose this information.
Use the relation above or its equivalent weakest precondition over arbitrary predicates
of **both** result and cost. For budget `T` covering every path, give the first call
enough for its worst case and keep its unused credits. After witnessing `(a,c₁)`,
every continuation cost for that result is at most `T−c₁`. With
`K = max K₁ K₂` and `B = B₁+B₂`, the residual covers `K·(T−c₁)+B₂`.
The intermediate potential cancels. See `correlatedCosts` and `composeCharges`.

Use a unit abstract charge per loop test. A body bound `K·c+B` with a test fits
`(K+B+1)·(1+c)` per iteration, including when `c=0`. Pay a final test separately.
Charge each invocation of a recursive procedure, including leaves. A potential must
be nonnegative and funded at initialization. For example a growing vector may use
a suitably scaled `max(0, 2·length−capacity)` with explicit charges for growth,
copying and initialization. Shrinking needs its own argument.

**Asymptotics.** Use `∃ C, ∀ x, f x ≤ C·g x` for pointwise domination in the
algebra. Normalize a target to `g+1` explicitly when needed. With an implicit
`+1`, the proposed product law would turn `1 = O(0)` and `n = O(n)` into
`n = O(0)`. See `productNeedsPositiveTargets`. For monotone time refinement,
use upper bounds or predicates downward closed in the actual cost. Plain implication
over arbitrary cost predicates distinguishes exact costs.

For the existing max-flow target keep `N=n+m+1` and
`L=Nat.log 2 U + 1`, where `U` is the largest capacity, with 0 for an empty range.
Prove a bound `C·N·f(N)·L` with `f≥1` and the target's eventual power condition.
Absorb fixed factors into `f`. For any positive `k`, eventually both
`C^(2k) ≤ N` and `f(N)^(2k) ≤ N`, giving `(C·f(N))^k ≤ N` by squaring.
Handle `k=0` directly. The eventual condition at `k=1` gives a global linear
majorant after covering finitely many small sizes. Together with the encoding bounds
below this supplies polynomial time for TD sizing. Keep the explicit capacity factor
even on fixed-size graphs. A vertex or edge count alone cannot capture it.

## 4. Graph and numerical algorithms

### D. Match the target encoding exactly

The two branches have different `Formalgo/Core/Code.lean` files. On `a341956`,
`Code FlowIn ℕ` fails to synthesize. The flow branch adds lexicographic ordered-pair
labels and a signed integer code. The audit defines local adapters with those exact
conventions, then derives compatibility for both flow signatures and the min-cost
input. See `flowInCompat`, `flowOutCompat` and `costInCompat`. These are restated
types, checked on the framework branch. They do not import the other branch's theorem.

**Integration decision.** Keep `Compile` generic over the existing `Code` and
`WordCodeCompat` classes. Supply the missing adapters locally in the client on this
branch. Where the flow branch already supplies the underlying code, reuse it and add
only the compatibility proofs. Avoid a second competing global instance. Check that
the resulting target is definitionally the original specification when integrating.
The adapter establishes encoding compatibility. Processing the data still costs time.

The existing `Code/IO.lean` in the max-flow work gives natural stream lengths
`n+2m+5` in and `n+2m+3` out. Read the vertex count, list count and sorted adjacency
lists, preserving the directed edge order. Read the length-prefixed capacities in that
order, then both terminal numbers. Preserve the graph prefix for output, followed by
the length-prefixed flow array in the original order. If an internal representation
reorders arcs or adds reverse arcs, retain a map back to the original indices.
The input metric dominates `N`, capacities and terminal numbers. Unbounded invalid
terminal values can affect width but must not introduce a time factor. Still halt on
invalid or equal terminals, for example by emitting the same graph with zero flows.
Include empty graphs, zero capacities, loops and antiparallel arcs in integration tests.

### Numerical contract

Use sign and magnitude for signed arithmetic internally, normalize zero, and guard
each subtraction by ordering the operands. The signed external code above writes the
positive and negative parts. Keep exact combinatorial quantities integral. For
approximation specify a positive scale `D`, represent `z/D` with signed numerator
`z`, and prove a range for every evaluated intermediate, a rounding direction, and
an error bound. Mathematical rationals or reals stay in the specification.

- For nonnegative magnitudes `u,v`, let `q = floor(u·v/D)`. Then
  `D·q ≤ u·v < D·q+D`, giving error less than `1/D` in decoded units.
  At cap 10, `6·6/6` fails even though 6 fits. Check the product before division.
  Signed truncation toward zero preserves the absolute error bound. Require positive
  divisors explicitly because machine division by zero returns zero.
- For approximate scores with error at most `e`, minimizing the estimates gives
  additive loss at most `2e`. For exact comparisons require separated certified
  intervals or a proven fallback. For repeated updates propagate an explicit
  recurrence such as `E(i+1) ≤ L(i)·E(i)+δ(i)`. With nonexpansive updates and
  one rounding per step, `E(r) ≤ E(0)+r/D`. No general stability follows from
  fixed-point representation. An exact flow result needs a separate recovery proof.
- The flow branch's `Code/FTRL.lean` provides a realistic test. For positive distances
  `l,r ≤ Δ`, scale `S>0` and magnitude `g<S`, the side containing the gradient
  term fits below `W` when `Δ·S + Δ²·S < W`. For `g≥S` the sign determines the
  answer. Branch before multiplying. The sign and magnitude must themselves fit
  when evaluated. See `armBound` and `largeGradient`. The surrounding bisection
  also needs a midpoint bound, e.g. `2·hi+2 < W`. This tests the central comparison,
  without claiming a port of the oracle or the solver.

Thus a fixed program can implement these bounded kernels on the full target. Require
the program to compute scales from its inputs or use fixed constants and charge that
work. The proof-only cap is unavailable to the program. If an algorithm needs
superpolynomial magnitudes, choose a stable rescaling or explicit multiword arrays
and account for their cost. A general approximate argmin still needs its own precision
and convergence analysis. On the restricted target, any variable multiplication or
division requires an explicit implementation and separate time bound.

## 5. Making the compiler proof maintainable

### E. Keep one invariant and split the proof by instruction

The 5,551-line working copy of `Pass2Arena.lean` contains one induction spanning
roughly 2,600 lines. Timeout near the start of allocation masks later problems.
The prior 30 errors and 22 warnings describe a failing run, not a count of independent
defects. Fixing the timeout alone cannot settle the ordinary errors preceding it.

Use the existing continuation style of `emitLoadLocal_sound` and related helpers.
Keep `SimRel` as the contract. Abbreviate a successful suffix from a block state
with `k` steps left by the following statement.

    For every related NatState there is a NatRun to a final state
    satisfying FinalTapeOK, costing at most S·k + 16·outputLength + 4.

Put static validity, memory limits and tape assumptions in a shared context. For
each nonhalting instruction take its source premises and the suffix statement at
the successor as arguments. Prove the suffix statement at the predecessor in a
separate theorem. For halt establish the result using the epilogue. The final
`BlockRun` induction should only select these lemmas. This avoids changing the
machine or introducing a second operational semantics.

| Case | Dynamic charge to justify from emitted code |
|---|---:|
| Ordinary nonlooping instruction excluding staged output | ≤ 40 |
| Allocate length n | 42 + 11n |
| Call with frame size F, at most A copied arguments | ≤ 24 + 11F + 17A |
| Return with at most A values and R dispatch sites | ≤ 27 + 16A + 2R |
| Receive at most A results | ≤ 14 + 18A |
| Stage a word and reserve its later flush | 16 + 16 |
| Halt with j buffered words | 4 + 16j |

The arithmetic fits `S=50+11F+18A+2R` because allocation charges `n+1` source
steps. `pass2Charges` checks the inequalities only. Instruction execution and state
preservation must still justify the entries. The three pass bounds together imply
`steps ≤ (6·S·(A₁+1)+900)·T` for `T≥1`, where `A₁` is the Pass 1 factor.
See `compilerCharge`.

**Order of work once implementation resumes**

1. Fix the primitive emitter proofs and dependent frame indexing first. State the
   register values expected by each step explicitly. Use indexed list lemmas with
   length witnesses for reversed frames. Prove one preservation lemma for writes
   to a different lane using residues modulo 6.
2. Split the induction as above. Test a jump and a local write first. Isolate the
   three expensive cases of allocating, pushing a frame and popping a frame into
   code layout, state update and resource bounds. Handle store preservation of
   offsets by a size-preserving update lemma. Test nested marks and reused IDs.
3. Compose the existing pass results in `Compile.lean`, prove the two public
   corollaries, and check a list-sum example through `Exec` alone. A second stress
   case should pass a block through a call, write it inside an arena, discard
   scratch space and emit the retained value. Include zero-length allocations.
4. Require clean builds with the default heartbeat limit, the repository hygiene
   checks, and standard axioms on the public theorems and examples. Keep the
   five legacy scratch files and protected paths untouched. Stop at Layer 1.

## Evidence and reproducibility

Run from the original checkout without importing the unfinished Pass 2 module.

```bash
lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false \
  AlgoFramework/Layer1Audit.lean
```

The audit passes without warnings. A separate `#print axioms` run over all 27 named
public results found only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The audit uses the actual IR semantics, Pass 1 and encoding compatibility modules.
It does not verify a full separation logic, a refinement library, a complete numerical
solver, the instruction simulations in Pass 2 or the end-to-end machine theorem.
Those are distinct implementation milestones.
