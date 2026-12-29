import Engine.Library.Radix.Correct
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# Runtime radix sort, compiled and checked on repeated keys

The order theorem has an explicit public-bound premise. The index
permutation is guaranteed even when that premise fails.
-/

namespace RadixTest

open Engine.Library.Radix

abbrev Input := Nat × List Nat

def len (x : Input) := x.2.length
def key (x : Input) (i : Nat) := x.2.getD i 0

def Valid (x : Input) (r : Input × List Nat) : Prop :=
  r.1 = x ∧ r.2.Perm (List.range x.2.length) ∧
  ((∀ i, i < x.2.length → key x i ≤ x.1) → r.2.Pairwise (Prior (key x)))

-- Sketch: Apply the permutation and ordering results at the given key bound.
theorem solves : (plan len Prod.fst key).kernel.Solves Valid (work len Prod.fst) := by
  apply ((plan len Prod.fst key).solves ?_).bound
  · exact fun x => (plan_cost _ _ _ x).le
  · exact fun x => ⟨rfl, order_perm _ _ _ x, order_sorted len Prod.fst key x⟩

set_option maxHeartbeats 2400000 in
-- The compiler expands both stable scans inside the outer digit loop.
set_option maxRecDepth 8192 in
build_word compiled from solves

#machine_check compiled

example : order len Prod.fst key (0, []) = [] := by decide
example : order len Prod.fst key (0, [0, 0]) = [0, 1] := by decide
example : order len Prod.fst key (8, [8, 2, 1, 8, 2, 0]) = [5, 2, 1, 4, 0, 3] := by decide
example : order len Prod.fst key (32, [31, 32, 30, 0]) = [3, 2, 0, 1] := by decide

end RadixTest
