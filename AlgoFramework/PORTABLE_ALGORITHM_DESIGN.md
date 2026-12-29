# Portable algorithms for Formalgo

Architecture and feasibility review · 17 December 2026  
Compared `algo-framework` at `a341956` and `min-cost-flow` at `59e9c44`.
The accompanying [Lean probes](PortabilityAudit.lean) are independent of the unfinished IR compiler.

## Decision

**Treat the existing AlgoIR as a backend for bounded natural-number programs. Put a
portable program interface above it and give each algorithm explicit parameters for
the services it calls.** Keep the public problem statements and the semantics in
`Core` as the endpoints. Leave the existing backend usable directly.

This amends the [earlier review](LAYER1_ARCHITECTURE_REVIEW.md). Its allocation and width
arguments remain useful for that backend. They should be invisible to a queue, a
graph traversal and an abstract optimization theorem. Making every proof target
`Exec procs W` would require expressing an arbitrary real weight in natural-number
cells. Even the public real sorting theorem would be excluded.

There are three distinct changes a user may want.

| Change | Reuse | New obligation |
|---|---|---|
| Same source and mathematical operations, different RAM | Source, correctness, calls, abstract work | New lowering, encoding, representation bounds and machine time |
| Same algorithm, different heap, cut oracle or numerical routine | Client program and proof against the service contract | A replacement satisfying the contract, including its own cost and initialization |
| Different output guarantee or input domain | Parts whose hypotheses are still met | A new problem instance or theorem and a reduction connecting it to existing parts |

For example an integer quotient and a real quotient already disagree on 3 and 2.
A compiler can implement integer quotient on a real machine using a bounded search.
Silently changing its meaning changes the program. Likewise a change from integral
capacities to arbitrary real capacities changes the problem.

## 1. Which proofs depend on which definitions?

Use independently importable modules. The following is a dependency sketch, with
arrows pointing from a client to what it uses.

```text
Problem theorem ───────────────► IOSpec and the chosen Core machine
       │
       └── instantiation ──────► backend soundness + I/O adapter
                   │
                   └─ linked finite program ─► selected implementations
                                  │                     │
                       client correctness       implementation proofs
                                  │                     │
                                  └─────► local contracts ◄─────┘
                                             │
                                 mathematical definitions
```

Cost, approximation, probabilistic guarantees, and ownership are separate concerns
that can accompany an edge of this diagram. No algorithm should have to traverse
every box. In particular a direct proof against Core is always permitted.

| Module | What it exports | What it can omit |
|---|---|---|
| Problem | Mathematical input, permitted outputs, validity and size metrics | Codecs, storage, algorithms |
| Service contracts | Operations on abstract state with preconditions and allowed joint outcomes | Procedure IDs, addresses, program counters |
| Portable program | A fixed finite syntax with calls to named operations and abstract procedures | Machine instructions, registers, tape offsets, word size |
| Program proof | Termination, semantic result and work for that program | Particular target, default implementation of each import |
| Provider | Concrete code, representation invariant, proof of the contract, cost and side conditions | Clients and unrelated capabilities |
| Linker | Resolves imports, assigns names, checks types, combines simulations and costs | Target tape encoding |
| Backend and I/O adapter | Lowering, representation, initialization, output decoding, machine execution bound | Facts about the client's graph or objective beyond its declared needs |
| Final theorem | Chooses program, providers, target and input family once | Internal proof machinery in the statement |

Prefer explicit Lean structure arguments for services with multiple implementations.
Use instances for canonical mathematical structure or well-scoped codecs. A global
instance choosing a heap, cut oracle or error tolerance makes costs and assumptions
hard to audit. Expose small projections so proving a fact about one method does not
require a witness for every method in a library.

### A portable source with minimal arithmetic

Separate **storage roles** from **scalar mathematics**. A practical first source has
finite typed locals, conditionals, loops, procedures and typed calls. Include arrays
as a library of operations with a reference semantics. Mutability, arenas, recursion
and streams are optional features. Lower complex expressions to let-bound primitive
applications so the work of each evaluated operation is visible. Preserve branch
evaluation order, especially where one branch avoids overflow.

- Indices and lengths are mathematical naturals. They need only the operations
  actually used, e.g. zero, successor, order and guarded predecessor. Block handles
  are abstract names with a lifetime. They need no addition or ordering.
- Payloads are parameters such as `Key`, `Weight`, `Capacity` and `Cost`. A queue
  moves values. A comparison heap compares keys. Shortest paths may form sums of
  nonnegative weights. An ordered field is unnecessary for all three.
- Keep comparisons, addition, guarded subtraction, exact division, integer quotient,
  approximate minimization and sampling distinct. A service can implement one using
  others with a proved precondition, result relation and cost. There is no default
  conversion from a scalar to an index. Require an exact-natural witness or a charged
  conversion procedure.
- Distinguish operations in the proof from those in the program. A logarithm in a
  potential or work bound does not require a log instruction. A computational use
  needs an implementation. Ghost state, proof witnesses and classical choices cannot
  be read by the program.
- Model literals by a fixed finite syntax with per-target realizability. Keep a
  rational constant distinct from a primitive real constant. A theorem quantified
  over an input precision must supply that precision as data or compute it uniformly.

A small implementation can use a signature of sorts and operation symbols, each
with argument sorts and a result sort, plus a mathematical interpretation. Use
finite local identifiers with a checked typing context. Procedure imports have
stateful contracts and stable symbolic names. Reject arbitrary Lean functions as
executable primitives unless backed by a verified implementation. Permit a
first-order core with fixed call sites, including recursive calls. Direct loops
and small first-order functions suffice for the examples reviewed here.

**The portability test** is to keep the same finite source term and change only
its interpretation and compiler bundle. Variable providers can also be selected
at link time. Every possible executed primitive needs a valid compilation. A
statically selected branch may drop a dependency. An input-dependent branch still
needs both implementations unless a proved specialization removes one.

### Substitution and proof boundaries

For a stateful method record the following data, specialized to that method.

    pre(s, x)
    allowed(s, x, s', y, work)
    representation(s, handle, owned state)
    initial and final ownership, including borrowed resources

Here `work` describes that outcome, including any relevant size or precision.
A client proves its invariant for every allowed outcome. Its progress proof also
needs a valid outcome on each reachable call. The provider proves that its actual
execution terminates, represents one such outcome and preserves the agreed external
state. Its assumptions must follow from the client's precondition. A stronger
postcondition is fine. Restricting inputs requires a separate caller proof.

Keep three proof routes open.

1. Pure mathematical derivations may reason directly about a recurrence, relation
   or invariant. A proof of existence alone supplies no executable witness.
2. A program can be verified directly by induction, a simulation, or a local logic
   with frames. For mutable arrays, use stable identities, disjoint write ownership
   and explicit read sharing. Shared graph metadata can be passed read-only while
   providers own their mutable caches. Requiring separate exclusive ownership of
   one graph for each oracle would prevent composition.
3. A backend-specific fast implementation may bypass portable code internally.
   It must supply a callable simulation preserving the calling convention,
   continuation, client state and cost. A standalone `SolvableWithin` theorem
   alone does not support in-process calls. Alternatively pay for a proved
   serialize/run/deserialize wrapper on every call.

Link once for the whole input family. Assign disjoint local names and procedure IDs,
prove relocation preserves calls, and validate a finite table of signatures.
For mutual recursion verify the group together with one decreasing measure or
budget. An assumption that a recursive callee terminates cannot discharge itself.
A provider can expose multiple methods with one abstract state and potential.
Constructor, reset, teardown and conversion costs are part of its contract.

### Cost without a particular instruction set

A correctness theorem can omit cost. A complexity theorem needs work attached to
the **same outcome**, including auxiliary resource bounds when relevant. Charge
control, memory, I/O and named operations separately wherever their prices may vary.
For fixed prices counts suffice. For costs depending on sizes, record the sizes
at each call or prove a bound valid for the whole phase. One way to avoid recording
a full trace is to prove a client bound for every admissible price function.

    concrete steps + final potential
      ≤ initial potential + setup + sum of prices of performed operations

Nonnegative potential belongs to the component once. Intermediate potentials cancel
at composition. Pay for initialization, all loop tests, returns, input, output and
finalization. Prove a single set of constants outside all input and query quantifiers.
A provider substitution preserves correctness when its contract fits. To retain
the same time theorem, separately show that its total price fits. For example a
queue swap can preserve Dijkstra's distances while changing its running time from
a bound using amortized constant-time decrease-key to one paying a logarithm for
each successful relaxation.

Keep maximum magnitudes, live storage, index range, precision and error as optional
certificates of the same execution. For a bounded target instantiate the required
ones. An unbounded integer backend need not ask a client for a polynomial bound on
intermediate values. An approximate scalar provider must supply the error relation
that the client proves stable. It cannot implement an exact field contract by
silently rounding.

Randomized selection, deterministic choice among allowed outputs, and a proof by
existence have different semantics. A randomized theorem needs a distribution,
randomness source and probability/cost statement. Today's deterministic Core targets
need a deterministic provider or a separately proved derandomization. Giving the
algorithm a seed as extra input changes its public statement unless a wrapper
justifies the change.

## 2. Backend obligations that deserve early tests

| Feature | TD Word RAM | Integer RAM | Real RAM |
|---|---|---|---|
| Values | Fixed-width bit vectors at the input-selected width | Unbounded integers | Exact reals |
| Addresses | Representable words | Nonnegative integers | Reals exactly equal to a natural |
| Arithmetic hazard | Wraparound, truncation, chosen subset of instructions | Signed division truncates toward zero | Division gives a real quotient. No floor, square root, log or random instruction |
| Standard I/O in the examples | Width header and variable digit coding, three cells per natural when it fits | Natural in one cell, integer payload directly | Natural in one cell, real or nonnegative real payload directly |
| Public target | `TDMachine.SolvableWithin` | `Semantics.SolvableWithin` | `Semantics.SolvableWithin` |

A backend owes a theorem for each supported primitive and an invariant for memory
layout, branches, calls and returns. The final theorem must use the target's actual
`TapeCoding.standard` and cost model. A useful proof shape is

    For fixed source, providers, target, codecs and compiler,
    produce one finite executable. For every admissible input, show
    machine output relates to an allowed source result and
    machine steps ≤ I/O cost + control cost + priced work + fixed setup.

Export a theorem about the **specific executable** before hiding it under
`SolvableWithin`. This is important when several components must call one another.
The compiler itself can require structural operations for addressing and branching.
Report those separately from source requirements. Even if a sort only compares
keys, its array backend might require address arithmetic.

**I/O is an independent obligation.** Choose a logical stream shape, for example
natural lengths with scalar weights. Prove both its agreement with the target's
`Code` instances and suffix-preserving decoding. Specify how to find the end of
the input, where to store temporary cells safely, and when to restore the input
prefix. The word backend can use the width header and high addresses. Unbounded
machines have no last address. A shape-aware bootstrap can relocate the input and
separate index and data cells. For arbitrary opaque codes this requires additional
evidence. Reject that codec/target combination until a bootstrap is supplied.
The use of floor inside Real RAM decoding and address validation grants no
executable floor operation.

**Reuse plan**

- Keep `Lib/IR` as the first backend. Its existing source is monomorphic in naturals,
  bounds and streams. A portable natural fragment can translate into it. Preserve
  abstract control-flow and frame lemmas that transfer cheaply. Avoid rewriting
  thousands of lines before a second backend exercises the interface.
- Use the existing `ShortestPaths/LLMUnchecked/Model.lean` as a reference. It
  separates index fields from parametric weights. Its import of `Machine.Refine`
  is a dependency to avoid in new pure code. The corresponding
  `RealMachine/INTERFACE.md` demonstrates separate index/data memory, relocation,
  graph bootstrapping and real-valued operations. Its instruction set and calls
  need extending for a full FTRL backend. The existing sorting code is another
  source of integer and real I/O proofs.
- Share complete compiler passes only where the source and target invariants
  coincide. Factor out finite program layout, symbol resolution and semantic
  simulation combinators first. Keep high-address allocation, tape formats,
  arithmetic and word-size proofs local.
- Keep the earlier review's `heap.length + total credits ≤ W` as one way to
  discharge the bounded allocator's capacity obligation. A source allocator can
  return a fresh handle independent of `W`. Prove a block-count bound on the
  source run and introduce the cap when translating it. If an algorithm really
  tests word overflow, it needs a separate modular-arithmetic contract.

## 3. Max flow as a design test

The public Word RAM target on the flow branch asks for an **exact integral feasible**
maximum flow. A real-capacity client can instead ask for a feasible flow of value
at least `(1−ε) OPT` for `0 < ε < 1`. Parameterize the input domain, feasibility,
value guarantee, integrality, success probability and resource bound independently.
Give invalid terminal inputs an explicit total behavior. A value approximation, a
flow with balance errors and an exactly feasible approximate optimizer are three
different services.

| Component in the current proofs | Actual dependency | What can change |
|---|---|---|
| `Math/FTRL.lean` regret, stability and cut certificates | Mathematical inequalities, slack and tracking accuracy | Change numerical representation or leader routine if these bounds hold |
| `Code/FTRL.lean` leader bisection | Signed comparisons, bounded products and a discrete midpoint | Real implementation or different approximate leader with the required tracking error and work |
| Min-ratio cut and dynamic TreeCut | Quality, allowed update sequence, reported changes and aggregate cost | A slower static oracle may validate correctness. Recovering the fast bound needs a suitable dynamic provider |
| `ftrlBalance_exec` | A cut-residual guarantee or a certificate | Usable directly for a residual problem. The successful branch does not state exact conservation |
| Repair, padding removal, clamping, circulation recovery | Route residuals, restore original capacities and remove auxiliary arcs | Drop or replace each step only after proving its consumer's feasibility conditions |
| Dyadic rounding, integer search and bit scaling | Exact integer output, discrete gaps, bounded residual instances | A real approximation can use a different wrapper. The current capped solver relies on the rounding contract |
| SPDHG independent-run boosting | Reduce failure probability under a distribution | A single-run theorem can keep the original failure bound. A deterministic provider can avoid sampling entirely |

**Why skipping a step is delicate.** On the path `s → v → t` with unit capacities,
flows `1` and `1−η` have arbitrarily small imbalance, and fail conservation at
`v`. See `smallResidualIsNotConservation`. Current FTRL balance is on a padded
instance. Even exact conservation there can use auxiliary edges. The original graph
needs its own feasibility argument. The probability amplifier in
`NearLinearSPDHG/OuterRounding.lean` is separate from both feasibility recovery
and integral rounding. The deterministic FTRL driver does not call that amplifier.
The mathematical SPDHG results also do not by themselves provide machine code.

Exact flow is possible on Real RAM in principle. For a simple reference provider,
repeatedly augment a shortest residual path by its bottleneck and stop when no
path exists. Residual reachability then certifies a cut of the same value. The
usual termination argument counts saturated arcs and BFS levels, without any
minimum positive unit of capacity. A newly created reverse arc goes down a level,
so distances cannot decrease. Between two saturations of the same oriented arc,
its reverse must be used on a shortest path, raising the tail's distance by at
least two. This gives O(nm) augmentations, each with O(n+m) work when adjacency
lists and a queue have the expected costs. This reference algorithm provides a
correctness test, with no claim to the fast bound of the flow project.

### A checked route to an approximate real-capacity client

The following reduction makes the inner solver independently replaceable. It
allows a bounded additive gap. The scale is chosen to bound how much precision
the inner instance needs even if the input capacities have enormous ratios.

1. Let `m` count arcs. Return zero for no positive-capacity path. Otherwise take
   `B` to be the largest bottleneck of an s–t path. Then `B ≤ OPT ≤ mB`.
   Sending `B` on the path proves the first inequality. Reachability using only
   arcs strictly above `B` gives a cut with at most `m` outgoing arcs, each at
   most `B`. A widest-path search with a comparison heap computes `B`. Its
   proof and implementation are independent of the inner solver.
2. Set `H=mB`, `d=εB/(2m)`, and `q(e)=floor(min(H,u(e))/d)`. Choose `p`
   by doubling until `2^p ε/2 > m²`. Now `q(e) < 2^p`. The real program can
   compute these counts without floor. Double the unit recursively, then use
   one comparison and additions at each return to determine the low bit.
   `countUnitsImplementsFloor` proves equality. This is O(p) abstract work
   per arc. Compute `d` with field operations or provide an alternative scale.
3. Request a feasible integer flow `g` of value `z` and a proof that some directed
   cut has rounded capacity at most `z+gap`, with `gap ≤ m`. A provider giving
   equality is also admissible. The proof witness need never appear on tape.
4. Output `d·g`. Its balances scale exactly, each capacity is respected, and
   its value is at least `(1−ε) OPT`. On the witness cut, clipping preserves the
   upper bound on OPT. Rounding loses at most `m·d` and the provider loses at
   most another `m·d`. The total is at most `εB ≤ ε OPT`.

The Lean theorem `viaProvider` combines these claims for incidence rows, an
abstract cut predicate, weak duality, the bottleneck bounds and any solver meeting
the stated contract. Instantiate the demand vector with +1 at the source, −1 at
the sink, zero elsewhere. The theorem checks the reduction, **conditional** on
those premises. It does not prove the widest-path algorithm, give the current WIP
solver a cut certificate, or compile either program.

A realistic time expression is the sum of I/O, widest path, O(mp) conversion,
the cost of the selected integer solver **on the real backend**, and O(m) output
scaling. Here the least such `p` is O(1 + log m + log(1/ε)). Every discrete
quotient inside the provider needs a proved lowering and price too. A fixed
word instruction bound cannot simply be copied. A direct real-valued provider
could avoid the conversion entirely if it proves the same external contract.

## 4. Scope and acceptance tests

Build through examples in order of the risk they retire. Each row is independently
testable. The first portable example should exercise addresses, payloads and I/O,
even though the current compiler still needs its original list-sum test.

| Milestone | Positive check | Failure that should be caught |
|---|---|---|
| Existing natural backend | Complete the handoff's Layer 1 gates and public theorem | Passing a source with unsupported primitives to the restricted target |
| Portable source and two backends | Same scan-minimum loop over a nonempty list, lowered for Integer and Real RAM, with the same comparison count and standard I/O | Any polynomial magnitude premise on the real or unbounded integer version |
| Memory and linking | Reverse an array, then link a recursive stable merge using scratch arrays. Check zero lengths, calls and nesting | Escaped scratch ownership, clobbered frame, duplicate symbols, or using data as an unchecked address |
| Component substitution | Run one shortest-path client against two priority queues. Share correctness, compute each time bound separately | Using the faster provider's amortized bound for the slower one |
| TD integration | Same natural-valued client on Integer and TD Word RAM. Include a graph with isolated vertices and directed edge labels | Wraparound, noncanonical edge order, header corruption or a hidden input-dependent program |
| Real flow | First use a slow certifying provider on small graphs. Test zero optimum, fractional bottlenecks, antiparallel arcs and disconnected graphs | Publishing a residual as a feasible flow, using unit-cost floor or reading an inaccessible real on a word tape |
| Fast flow | Substitute the dynamic provider, track rebuilds, precision and success guarantees, then discharge the exact target or a separately stated approximation target | An extra log factor, an assumed oracle, or transferring a randomized guarantee to deterministic Core |

For every enabled backend, audit the operation set of the linked executable,
the actual `Code` instances and the axioms of the final theorem. Keep the import
boundary test mechanical. Portable source, client proofs and service contracts
should compile with all backend modules absent. Target-specific proofs import
the portable modules in one direction. A client accepting a scan as its queue
implementation must compile without importing the heap implementation.

**Scope decision for the current handoff.** Finishing the existing natural compiler
remains useful. Do not commit the rest of the library to its AST, `W`, stream type
or target theorem. Before building extensive proof automation, validate the common
scan on Integer and Real RAM and one provider swap. Defer a general separation-logic
automation suite, a general numerical library, and a probabilistic machine until
an example needs them. This is a design proposal, with no change to the scope of
the existing repository work.

## Evidence and reproducibility

[PortabilityAudit.lean](PortabilityAudit.lean) checks 17 named theorems with only
standard Lean axioms. Its shared program selects the smaller of two values.
`integerSelect` and `realSelect` prove genuine `Semantics.SolvableWithin` statements
using only the less-than arithmetic extension and Core's base instructions and
equality. Both take five steps including halt. `wordSelect` checks the same
fragment on an eight-bit raw tape. It does not include TD header handling or
constitute a TD theorem. The experiment tests a common program and a shared proof,
without implementing a new general compiler.

The flow portion checks capacity rounding, bounded quotient calculation, exact
balance preservation and objective transfer. Its hypotheses remain explicit. No
unconditional new max-flow time theorem is claimed.

From the repository root, run

```bash
lake build Formalgo.Core.Code.Real Formalgo.Core.IntegerRAM Formalgo.Core.RealRAM Formalgo.Core.TDWordRAM
lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false AlgoFramework/PortabilityAudit.lean
```

Read the machine definitions in `Formalgo/Core/{RAM,IntegerRAM,RealRAM,WordRAM,TDAlgorithm,Code}.lean`
and `Core/Code/Real.lean`. Concrete cross-checks for the flow claims are in the
flow branch under `Formalgo/Algorithms/MaxFlow/LLMUnchecked/`, particularly
`Code/FTRL.lean` (balance, repair, capped and scaling contracts), `Math/FTRL.lean`
(padding), `Math/Scaling.lean` (residual capacities), and
`NearLinearSPDHG/{OuterRounding,PhaseHalving,DetEndToEnd}.lean`.
