import Engine.Algorithm

/-! # Charge only the selected branch of a deterministic plan

This uses the same kernel as the maximum-cost branch. In
particular, a speculative size calculation on an unreachable
input is unnecessary when pricing a compiled program.
-/

namespace Engine.Algorithm

variable {A B : Type} {f g : A → B} (test : A → Prop) [DecidablePred test]
  (a : Algorithm f) (b : Algorithm g)

def branchMetered : Algorithm (fun x => if test x then f x else g x) where
  kernel := Kernel.branch test a.kernel b.kernel
  cost x := 1 + if test x then a.cost x else b.cost x
  correct := by
    intro x
    by_cases h : test x
    · simp only [if_pos h]
      exact (a.correct x).branch_true h
    · simp only [if_neg h]
      exact (b.correct x).branch_false h

theorem branchMetered_le (x : A) :
    (branchMetered test a b).cost x ≤ (branch test a b).cost x := by
  change 1 + (if test x then a.cost x else b.cost x) ≤ 1 + max (a.cost x) (b.cost x)
  split <;> omega

end Engine.Algorithm
