# From a paper proof to three RAM theorems

The author supplies a function, its mathematical specification, a proof and
a work estimate. A second Lean file checks an implementation against the
estimate and proves a solvability theorem for each model. The result is a
set of theorems in Lean. You do not need to run an algorithm or select instructions.

## Try an existing proof first

Run commands from the directory containing [lakefile.toml](../lakefile.toml).
Use the [pinned Lean version](../lean-toolchain) through Elan. On a new
checkout, run `lake exe cache get` once to fetch the Mathlib cache.

```sh
lake build +Applications.ServiceCompositionBuild
```

This builds a [stateful pipeline](Applications/ServiceComposition.lean)
and its [machine theorems](Applications/ServiceCompositionBuild.lean).
To see the statements even if Lake has cached the build, run

```sh
lake env lean AlgoFramework/Applications/ServiceCompositionBuild.lean
```

Look for `compiled.word`, `compiled.integer` and `compiled.real` and the
specification and time attached to each. A bare `lake build` builds only
the reviewed Formalgo library. All examples here use the experimental
framework on the `algo-framework` branch.

## Write the mathematical file

Suppose a paper adds up all entries of a sequence of rows. The proof says
that carrying the subtotal from one row to the next visits the entries in
flattened order. The implementation uses two folds. The specification can
use flattening and summation freely. Visiting an empty row still costs one
step, so the bound counts both rows and entries.

Save this first block as `AlgoFramework/Applications/Totals.lean`.
The path in the comment is relative to the repository root.

```lean
-- AlgoFramework/Applications/Totals.lean
import Engine.Basic

namespace Totals

def total (rows : List (List Nat)) : Nat :=
  rows.foldl (fun acc row => row.foldl (· + ·) acc) 0

def work (rows : List (List Nat)) := rows.length + rows.flatten.length

theorem agrees (rows : List (List Nat)) : total rows = rows.flatten.sum := by
  rw [List.sum_eq_foldl_nat, List.foldl_flatten]
  rfl

end Totals
```

Check just this file with `lake build +Applications.Totals`. The plus
sign selects a module. Its name starts below `AlgoFramework/`.
Running `lake env lean` on a file checks it against existing imports.
Use `lake build +Applications.Totals` again after edits to update the
compiled import, or build the dependent module below.

## Request the machine theorems

Save this as `AlgoFramework/Applications/TotalsBuild.lean`. The namespace
matches the source file. The last three commands check and print the
conclusions, including the axiom check.

```lean
-- AlgoFramework/Applications/TotalsBuild.lean
import Applications.Totals
import MachineKit.FunctionPlans

namespace Totals

build_all verified within work for total from agrees

#machine_check verified.word
#machine_check verified.integer
#machine_check verified.real

end Totals
```

```sh
lake build +Applications.TotalsBuild
```

In `build_all verified within work for total from agrees`, `verified` is a
fresh name. The compiler finds the computation `total rows` in `agrees rows`
and replaces it by one output in the specification. It proves the chosen
implementation meets `work` up to the shared overhead. The extra functions
`flatten` and `sum` on the specification side need no plans.

## Read the result

Check three things in each printed statement.

1. **Answer.** The `valid` field should say
   `fun input result => result = input.flatten.sum`. Make sure every
   desired guarantee refers to this same output. A theorem about a
   different witness would leave the returned value unconstrained.
2. **Time.** Expect `∃ C, … SolvableWithin …` with time
   `C * MachineKit.Control.total work i`. Lean may expand `work` to
   `fun x => x.length + x.flatten.length`. The total adds the encoded
   input length and one. Relate both terms to the paper's input-size
   parameters before claiming its asymptotic bound.
3. **Scope.** Each target computes with the same natural-number data.
   A real RAM conclusion here still concerns natural inputs. The
   [compiler guide](MACHINE_TOOLING.md#shared-targets) explains other
   scalar types and the supported operations.

## Adapt the pattern

* Keep the input as one argument. Bundle parameters in a product or
  record. For promises write `ok (x : Input) : valid x → goal x (result x)`.
  A goal can combine feasibility, a bound against every competitor and a
  certificate. See the [example with indexed fields](Bench/HiddenFields.lean).
* If a loop or service proof already concludes `Solves` or `RunsIn`,
  use `build_all verified from ok`. The proof supplies the price.
  For a stronger public bound use `build_all verified within work from ok`.
  See [loop rules](Engine/KERNEL.md#a-loop-with-a-mathematical-time-estimate).
* If the mathematical file succeeds and the build fails, isolate the
  **first** failed request using the [phase trace](MACHINE_TOOLING.md#locating-a-failed-build).
  The later missing names usually follow from that failure.
* For a new application, choose fresh file and namespace names. For a
  disposable trial use the [workspace instructions](README.md#repeat-a-complete-translation-trial)
  instead. The runner creates the second module for the author.

Continue with [writing an algorithm proof](Engine/WRITING.md) or
[choosing a mathematical interface](README.md#choose-the-proof-boundary).
