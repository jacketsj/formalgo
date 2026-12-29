# Versions of an abstract object

Sol, medium, with only [the recursive service guide](../../Engine/DEVICE.md).
All attempts start from an empty function and a stack of saved functions.
The author implements a dictionary by newest-first histories of writes.
Saving must preserve the entire value. Restoring pops one saved value or
leaves the current one unchanged. One lookup may compare a key at most
once per current entry. Updates and saves use constant work.

| Draft | Author to receipt | Transfer | Check | First result |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicStore01/first.lean.txt) | 81 s | 75 s | 12 s | Mathematical proof passed. The compiler lost an intermediate option value. |
| [02](../logs/BasicStore02/first.lean.txt) | 132 s | 129 s | 29 s | Passed the mathematical proof and all three model statements. |
| [03](../logs/interrupted/BasicStore03-start) | — | — | — | Agent service rejected the prompt and returned no draft. |
| [04](../logs/BasicStore04/first.lean.txt) | 102 s | 34 s | 1 s | Failed the recursive equality and the update proof for a function-valued view. |
| [05](../logs/BasicStore05/first.lean.txt) | 97 s | 35 s | 30 s | Passed correctness, read cost, growth and all three model statements. |

The compiler can now represent private sum types after selecting a storage
plan. The original first draft verifies unchanged and is a compatibility
check. Its original score is unchanged. The second author returned a
natural-valued reply directly from the recursive procedure. Both authors
proved the step simulation on a pair of functional models without reasoning
about sharing or machine addresses.

The fourth submission unfolded the recursive description inside the
induction hypothesis's target. It also tried to simplify an equality of
functions before supplying an argument. A separate diagnostic proof
uses `Recursive.eval_eq` for the recursive equation and `funext_iff`
for the view. This does not alter the archived submission.
The next independent author used both rules to give a complete proof.
The table of saved versions uses a list of immutable maps. A read is
charged exactly the number of entries in the current version, even
when a matching key occurs earlier. The other commands require no
recursive call.
