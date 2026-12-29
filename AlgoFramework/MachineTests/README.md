# Machine theorem trials

This page describes the earlier machine trials. Use [disposable workspaces](../README.md#repeat-a-complete-translation-trial)
for new independent translations.

Work from `AlgoFramework/`. Import `MachineKit.Derive`, then `open MachineKit Formalgo`.
Use a namespace of your own. Each command below generates and checks an actual
Formalgo machine theorem, including the bound, and checks its axiom dependencies.

```lean
def bump (i x old : ℕ) := if old < x then old + i*x else old
derive_machine fast for spec bump
#machine_check fast
example : run bump (2, [(1,3),(1,2),(5,6)]) = [3,3,0] := by decide
derive_machine total for rows (fun i x => i*x + x)
derive_machine onReals for scalar (fun x y : ℝ => x * y + y)
```

* `run f (n, requests)` starts with n zeros. Each (index, payload) updates
  one cell with f index payload old and returns its new value. An invalid
  index emits 0 and leaves the store unchanged. Use `spec f` to compile.
  Supported updates are old, e, old + e, and nested if old < e then ... else ...
  where e uses only index, payload, +, * and local lets.
* `rows f` computes the sum of f over pairs of naturals.
  `CompilerLab.Sparse.spec f` additionally specifies sparse packing.
  `scalar f` compiles a two-input function over ℤ or ℝ. Use + and * over
  the two arguments. A polymorphic function specialized with e.g. (α := ℝ) works.
* For a mathematical proof h of `Refines source target` (every source-valid
  output is target-valid) or `∀ p, target.valid p (run f p)`, use
  `derive_machine fast from h`. The first argument to Refines should be a
  supported source spec or have a unique imported machine theorem.
  MachineKit.Model suffices for a standalone proof file.
* `derive_machine name for mySpec` also finds a unique closed machine theorem
  from an imported module. For a fixed machine and bound, use `by machine_lookup`
  for exact imported results, or `by machine_store` for store compilation.

For timed trials, write one file MachineTests/NAME.lean. Run MachineTests/submit NAME
once, without preflight or debugging. Keep the first submission unchanged.
No axioms, proof holes or native_decide. No changes to any other files.
