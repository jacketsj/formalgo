# Task {id}: {title}

Fill in Lean 4 proofs (Mathlib, Lean v4.31.0). Module(s): {modules}

Files:
{files}

You may edit **only** these paths (plus `AlgoFramework/BlockFlow/issues/{id}.md`):
{allowed}

## What to do

Every declaration already in the file is **frozen**: do not change any
definition, statement or signature. Replace each `sorry` with a proof. Most
lemmas carry a `-- Sketch:` comment written by the manager with the
mathematical argument and candidate Mathlib lemmas. Follow it. You may add
helper lemmas in your allowed files.

Be economical: write a proof attempt quickly, compile, fix errors. Do not
explore the wider repository; everything you need is in your file, its
imports and the material below. Paper section (only if needed):
{paper}, in `AlgoFramework/BlockFlow/briefs/paper.txt`.

## Rules

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`.
Do not edit other files. No `git commit/checkout/reset/push`.

## Check

```
lake env lean <your file>          # fast, while iterating
python3 AlgoFramework/BlockFlow/tools/bf.py check {id} --wt .   # final acceptance
```

The final check passes when the module builds, frozen declarations are
unchanged and only the axioms `propext`, `Classical.choice`, `Quot.sound` are
used. Stop as soon as it passes.

## If a statement is false

Write `AlgoFramework/BlockFlow/issues/{id}.md` (declaration, counterexample or
reason, smallest fix) and stop. If the framework lacks something, write
`AlgoFramework/BlockFlow/issues/{id}-framework.md` and stop.

{extra}

{feedback}
