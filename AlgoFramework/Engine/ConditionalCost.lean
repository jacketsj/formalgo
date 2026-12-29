import Engine.WorkEstimate

/-! Conditional execution charges the branch actually taken. A uniform
comparison can be proved by comparing the two alternatives separately. -/
namespace Engine

namespace Algorithm
variable {A B : Type} {f g : A → B}

/-- Execute the selected branch, charging its own price and one test. -/
def choose (test : A → Prop) [DecidablePred test] (a : Algorithm f) (b : Algorithm g) :
    Algorithm (fun x => if test x then f x else g x) where
  kernel := Kernel.branch test a.kernel b.kernel
  cost x := 1 + (if test x then a.cost x else b.cost x)
  correct := by
    intro x
    by_cases ht : test x
    · simpa only [if_pos ht] using (a.correct x).branch_true (q := b.kernel) ht
    · simpa only [if_neg ht] using (b.correct x).branch_false (p := a.kernel) ht

end Algorithm

namespace Dominated
variable {A : Type} {f g h k : A → Nat}

/-- Corresponding branches can be compared independently even when the
same predicate has been equipped with two different decision procedures. -/
theorem iteWith (test : A → Prop) (leftDec rightDec : DecidablePred test)
    (yes : Dominated f h) (no : Dominated g k) :
    Dominated (fun x => @ite Nat (test x) (leftDec x) (f x) (g x))
      (fun x => @ite Nat (test x) (rightDec x) (h x) (k x)) := by
  obtain ⟨C, hc⟩ := yes
  obtain ⟨D, hd⟩ := no
  refine ⟨Nat.max C D, fun x => ?_⟩
  by_cases ht : test x
  · simp only [if_pos ht]
    exact Nat.le_trans (hc x) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  · simp only [if_neg ht]
    exact Nat.le_trans (hd x) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

theorem ite (test : A → Prop) [DecidablePred test]
    (yes : Dominated f h) (no : Dominated g k) :
    Dominated (fun x => if test x then f x else g x)
      (fun x => if test x then h x else k x) :=
  iteWith test inferInstance inferInstance yes no

/-- A bound independent of the condition may pay for either branch. -/
theorem iteLeft (test : A → Prop) [DecidablePred test]
    (yes : Dominated f h) (no : Dominated g h) :
    Dominated (fun x => if test x then f x else g x) h := by
  simpa only [ite_self] using ite test yes no

/-- If either conditional estimate pays for a charge, the selected
estimate pays for it. -/
theorem iteRight (test : A → Prop) [DecidablePred test]
    (yes : Dominated f h) (no : Dominated f k) :
    Dominated f (fun x => if test x then h x else k x) := by
  simpa only [ite_self] using ite test yes no

end Dominated
end Engine
