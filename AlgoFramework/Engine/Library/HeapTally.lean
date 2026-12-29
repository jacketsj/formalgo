import Engine.Library.Heap
import Engine.ScheduleTally

/-! Key comparison accounting for the optional heap supplier. Each
nonterminal descent computes the child and saved frame using one key
comparison each. Unwinding compares stored ranks. -/

namespace Engine.Heap

variable {A : Type} [Inhabited A]

/-- Count the two key comparisons of a merge's descent action. -/
def mergeComparisons (key : A → Nat) :
    Kernel.Tally (concreteMerge key).planWithFrames 2 :=
  (concreteMerge key).tally (fun _ => 2) (fun _ => 0) (fun _ _ => 0)
    (fun _ => le_rfl) (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

/-- Each operation contributes exactly its merge's comparison trace. -/
def keyComparisons (key : A → Nat) : Pool.Tally (pool key) 2 where
  push := (Kernel.Tally.ignore (Kernel.act pushInput) 2).thenDo (mergeComparisons key)
  pop := (Kernel.Tally.ignore (Kernel.act popInput) 2).thenDo ((mergeComparisons key).first A)

variable {I S B : Type} {key : A → Nat} {start : I → Charged (S × List A)}
  {step : I → S → A → Charged (S × List A)} {finish : S → B}
  {valid : I → Prop} {goal : I → B → Prop} {time : I → Nat}

/-- Any proved prioritized client can use the heap supplier and its
key comparison count, with the same output and work of the run. -/
theorem prioritizeComparisonsFor
    (h : (prioritize key start step finish).RunsFor valid goal time) :
    ∃ K : Nat, ∀ i, valid i → ∃ y k r,
      ((keyComparisons key).drain start step finish).trace i y k r ∧
      goal i y ∧ k ≤ K * (time i + 1) ∧ r ≤ 2 * k :=
  (keyComparisons key).runsFor (supports key) h

theorem prioritizeComparisonsIn
    (h : (prioritize key start step finish).RunsIn goal time) :
    ∃ K : Nat, ∀ i, ∃ y k r,
      ((keyComparisons key).drain start step finish).trace i y k r ∧
      goal i y ∧ k ≤ K * (time i + 1) ∧ r ≤ 2 * k :=
  (keyComparisons key).runsIn (supports key) h

end Engine.Heap
