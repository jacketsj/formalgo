# Proving an algorithm with AlgoIR

LLM-generated; not checked by a human.

For a working template, start with [ListSumSource](Examples/ListSumSource.lean) and
[its word RAM theorem](Examples/ListSum.lean). They build together with
`lake build Formalgo.Lib.IR.Examples.ListSum`.

## What belongs in each proof

1. **Mathematics.** State the problem as an `IOSpec`. Prove the mathematical step
   for arbitrary data satisfying the invariants it uses. For example, let a caller
   use any selection procedure that supplies a stated quality bound. Keep cost
   and representation separate from that bound.
2. **Source.** Import `Formalgo.Lib.IR.Specification` and `Formalgo.Lib.IR.Sugar`.
   Use these modules when a bounded natural-number implementation is appropriate.
   Implement a `Prog`, prove `prog.wf`, and prove
   `AlgoIR.Realizes prog spec W T`. The initial state has zero locals, empty heap,
   the natural-number input code, and no output. Produce a final state and an
   execution using at most `T x` steps, consuming the whole input and writing
   the exact code of some valid answer. The answer can depend on the run.
3. **Target.** Import `Formalgo.Lib.IR.Compile`. For the word RAM, prove
   `∀ x, 1 ≤ W x` and a single polynomial bound
   `∃ C d, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d`.
   The input metric bounds the encoded length and each encoded word.
   Use `length_le_inputMetric` and `le_inputMetric`. The target also needs
   `WordCodeCompat` for both types. Check existing instances before writing one.

The source theorem has no target word size, tape, program counter or operation list.
It still uses natural arithmetic. Keep real-valued specifications and numerical
accuracy lemmas above this implementation choice.

## Picking the last theorem

| Goal | Apply in the `AlgoIR` namespace |
| --- | --- |
| Comparison, addition and subtraction | `solvableWithin_of_exec_noMulDiv` with `prog.usesMulDiv = false` |
| Also multiplication and division | `solvableWithin_of_exec` |
| Custom supported set of word operations or a bound of exactly `C * T x` | `solvableWithin_of_supported` with an operation support proof, budget `T` and `fun _ => le_rfl` |
| Identify the actual compiled program and a single working scale | `compileTD_sound` |

The first two theorems give a constant times the source time plus the input
length and one, all inside the multiplication. Use the following application
from the example once the source facts are available.

```lean
obtain ⟨C, hC⟩ := AlgoIR.solvableWithin_of_exec_noMulDiv prog prog_wf prog_noMulDiv spec
  valueBound stepBound (by intro xs; simp [valueBound]) polynomial_bounds realizes
```

## Local proof rules

- Prove a loop lemma over arbitrary remaining data and accumulator. Carry only
  state fields the next step reads. Count the terminating test as well.
- The cap is exclusive. Bound intermediate values as well as results. Guard
  subtraction against underflow. Division is natural division, including its
  behavior at zero. Comparisons need room for the value one.
- Allocation costs `length + 1` and requires a fresh block number below the cap.
  Arena exit truncates the heap. Earlier blocks retain updates, and numbers for
  discarded blocks can be reused. Prove that references still denote live blocks.
- `Exec.inputCost`, `Exec.outStream_le`, `Exec.outputBound`, `Exec.heapWords_le`
  and `Exec.steps_pos` extract consequences of an execution. Output word bounds
  are derived inside the compiler.

## If you are changing the compiler

Start with the narrowest relevant module. Check one instruction family with
`lake build Formalgo.Lib.IR.Pass2.Heap`, for example.

| Obligation | File |
| --- | --- |
| Source to control flow and frames | [Pass1Frame](Pass1Frame.lean) |
| Physical layout, emitted code, static bounds and operation support | [Base](Pass2/Base.lean) |
| Instruction sequence proofs | [Macros](Pass2/Macros.lean) |
| State relation, fixed hypotheses and induction result | [Invariant](Pass2/Invariant.lean), [Contract](Pass2/Contract.lean) |
| One case of the simulation | [Locals](Pass2/Locals.lean), [Heap](Pass2/Heap.lean), [Calls](Pass2/Calls.lean), [Streams](Pass2/Streams.lean) |
| Induction and initialization | [Pass2Arena](Pass2Arena.lean) |
| Flat machine to word RAM | [NatRAM](NatRAM.lean) |
| Uniform word size and physical I/O | [Bounds](Bounds.lean), [TapeBridge](TapeBridge.lean) |
| Composition and public target theorems | [Compile](Compile.lean) |

For a new pass 2 instruction, prove its case against `Arena.Limits` and
`Arena.Simulates`. The latter carries the allowance for flushing earlier output.
Keep details of physical addresses inside the compiler.
