# Natural-valued contraction

Use `import Engine.Basic`. A recurrence
with a natural-valued measure has logarithmic work if every continuing step
halves the measure, or if every two continuing steps together halve it.

Use `Kernel.runs_halving init more next answer inv measure` for a one-step
contraction. The local proof obligations are initialization, invariant
preservation, positivity while active, the contraction inequality and the
answer law. The inequality only needs to hold when the successor remains
active.

```lean
import Engine.Basic

open Engine

example {A S B : Type} (init : A → S) (more : S → Prop) (next : S → S)
    (answer : S → B) (inv : A → S → Prop) (measure : S → Nat)
    (goal : A → B → Prop)
    (initial : ∀ x, inv x (init x))
    (preserve : ∀ x s, inv x s → more s → inv x (next s))
    (positive : ∀ x s, inv x s → more s → 0 < measure s)
    (half : ∀ x s, inv x s → more s → more (next s) →
      2 * measure (next s) ≤ measure s)
    (finish : ∀ x s, inv x s → ¬ more s → goal x (answer s)) :
    (Kernel.recurrence init more (Kernel.act next) answer).RunsIn goal
      (fun x => (measure (init x)).log2) :=
  Kernel.runs_halving init more next answer inv measure initial preserve positive half finish
```

For progress over two steps, replace `half` by

```lean
-- half : ∀ x s, inv x s → more s → more (next s) → more (next (next s)) →
--   2 * measure (next (next s)) ≤ measure s
```

Apply `Kernel.runs_halving₂` with the same arguments. The invariant is checked
at every actual step. The contraction hypothesis applies only when both
updates execute and the process remains active after them. If the first or
second update stops the process, that pair has already made sufficient
progress. Intermediate states need no extra rank or counter.

Both rules conclude `RunsIn goal (fun x => (measure (init x)).log2)`.
This specification includes a constant term, so the zero-measure case and
initially stopped states are covered. The corresponding exact loop bounds
are `2 * ((measure s).log2 + 1) + 1` and `4 * ((measure s).log2 + 1) + 1`
(including the failed final guard test) via `Kernel.meets_halving` and
`Kernel.meets_halving₂`. With initialization and observation, the work is
bounded by `5 * ((measure (init x)).log2 + 1)` and
`7 * ((measure (init x)).log2 + 1)`, respectively.

## Paying variable work from a second measure

The proof above counts updates. Charge a more expensive operation by
the number of binary scales crossed. `levels a b = a.log2 - b.log2`.
The setup and the unit cost of every update are already included.
Both natural `a / b` and `a % b` can use this price. The implementation
of these operations is chosen separately.

Suppose `rounds` is your theorem with conclusion

```lean
(Kernel.recurrence init more (Kernel.act next) answer).RunsIn goal count
```

Choose `upper lower peak : S → Nat` and prove

```lean
theorem fits (s : S) (h : more s) :
    upper s ≤ peak s ∧ peak (next s) ≤ lower s ∧ peak (next s) ≤ peak s := ...
```

Each billed interval fits within the decrease in peak.
`rounds.scales upper lower peak fits` now has conclusion

```lean
(Kernel.recurrence init more (Kernel.call next (fun s => levels (upper s) (lower s))) answer).RunsIn
  goal (fun x => count x + (peak (init x)).log2)
```

To export correctness and time, append these two lines. The second line
requests all three deployments and uses the estimate in the theorem.

```lean
def full := rounds.scales upper lower peak fits
-- build_all verified from full
```

Use `open Engine` at file scope. For a constant-cost arithmetic update
use `-- build_all verified from rounds` directly.

## Natural arithmetic reference

* `Nat.mod_lt a h : a % b < b` for `h : 0 < b`.
* `Nat.mod_le a b : a % b ≤ a`.
* `Nat.mod_eq_of_lt h : a % b = a` for `h : a < b`.
* `Nat.mod_eq_sub_mod h : a % b = (a - b) % b` for `h : b ≤ a`.
* `Nat.mod_add_div a b : a % b + b * (a / b) = a`.
* `Nat.dvd_mod_iff h : k ∣ a % b ↔ k ∣ a` for `h : k ∣ b`.
* `Nat.dvd_add_iff_left h : k ∣ a ↔ k ∣ a + b` for `h : k ∣ b`.
* `Nat.dvd_zero k : k ∣ 0`. Use `Nat.dvd_antisymm` for mutual divisibility.

Use `omega` after exposing elementary inequalities. It treats
remainders with unknown divisors as opaque. Use `rw` to replace
a remainder by a different one before bounding it.
