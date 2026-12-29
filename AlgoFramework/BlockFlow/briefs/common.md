# Working tips (shared by all BlockFlow tasks)

* **Write the file early.** Create your module within the first few minutes, even
  with `sorry`s, and build it. Iterate on compiler feedback instead of researching
  for a long time first. After the task check, report the caller, the premise you discharged and the tests you ran.
* **Fast feedback.** `lake env lean AlgoFramework/BlockFlow/<Path>.lean` checks one
  file against already-built imports in seconds. Use `lake build <Module>` when you
  need the module's `.olean` for something else, and before the final check.
* **Finding lemmas.** The lean-lsp MCP local search may report "unavailable" while
  the server warms up. Then grep Mathlib directly:
  `rg -n "theorem foo" .lake/packages/mathlib/Mathlib`. Within a proof, `exact?`,
  `apply?`, `simp?` and `rw?` are reliable, and so are `positivity`, `nlinarith`,
  `field_simp` and `gcongr`. Remove the search tactics from the final proof.
* **Mathlib v4.31 spellings.** Ordered fields: `[Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜]` (not `LinearOrderedField`). Finite sums:
  `∑ i, f i`, `∑ e with p e, f e` (filter syntax). `Real.logb`, `Real.log`, `√x`.
* **Keep statements general and clean** in stage `statement`. Prefer functions
  `Fin n → ℝ` with sums written out over abstract normed-space machinery unless the
  contract says otherwise.
* **Do not stall.** If a proof step resists for a long time, isolate it as a helper
  lemma with a precise statement and move on. Come back to it later. If it is false,
  that is a statement issue, so report it.
* **Keep the manager's `-- Sketch:` comments** above lemmas you have not proved yet;
  delete a sketch only together with the `sorry` it describes.
* **Never hand-build a framework `Kernel` (or `Dynamics`) whose run relation states the
  cost** (e.g. `run x out k := out = f x ∧ k = myBound`). That is cost by fiat and is
  rejected. Work theorems must come from framework combinators and laws (traversals,
  `Kernel.call`, recurrence rules, `Dynamics.Budget`, etc.) applied to the real algorithm.
* **Heartbeat timeouts** (`(deterministic) timeout … maxHeartbeats`): first split the proof into
  helper lemmas or replace a heavy `simp`/`nlinarith` by explicit steps. If a single step stays
  heavy, `set_option maxHeartbeats 1000000 in` directly before that one declaration is allowed.

* **Helper names:** mark every helper lemma/def `private`, or prefix it with your task id (e.g. `l2f_foo`). Public helpers in two modules with the same name break every downstream import.
