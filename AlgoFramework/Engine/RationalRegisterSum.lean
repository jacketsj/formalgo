import Engine.RationalRegisterBatchWord
import Engine.RationalPairSumExact

/-! # Retained register-batch contribution reduction

One rowwise rational circuit produces a pair of contributions
for each active header. A guarded pair sum reduces the temporary
array in order. The original input arrays remain resident while
the temporary tape, registers, and contributions are retired.
-/

namespace Engine.RationalWords.RegisterSum

open Engine MachineKit.Control

variable {P R : Type}

abbrev Input (P R : Type) := RegisterBatch.Env P R
abbrev Batch (P R : Type) := RegisterBatch.Input P R PairSum.Row
abbrev Output (P R : Type) := Input P R × PairSum.Sum

def prepare (x : Batch P R) : PairSum.Input × Input P R :=
  ((x.1.1.1,x.1.1.2.2.1,x.2.2),x.1.1)

def finish (x : PairSum.Output × Input P R) : Output P R := (x.2,x.1.2)

def summed (x : Batch P R) : Output P R := finish (PairSum.output (prepare x).1,(prepare x).2)

def plan : Algorithm (summed (P := P) (R := R)) :=
  ((PairSum.plan.first (Input P R)).prepare prepare).map finish

def work (x : Batch P R) : Nat := PairSum.work (prepare x).1+2

-- Sketch: The contribution reduction adds two framing
-- actions around the already priced retained pair sum.
theorem solves : (plan (P := P) (R := R)).kernel.Solves (fun x y => y = summed x) work := by
  apply plan.correct.bound
  intro x
  change 1+PairSum.plan.cost (prepare x).1+1 ≤ _
  have h := PairSum.plan_cost (prepare x).1
  unfold work
  omega

variable [Layout P] [Layout R] [Layout (List R)] [Layout.RowForm R]

noncomputable def tree : InvariantProgram (plan (P := P) (R := R)).kernel :=
  .thenDo (.thenDo (.infer _) (PairSum.tree.first (Input P R))) (.infer _)

end Engine.RationalWords.RegisterSum
