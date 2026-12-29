import BlockFlow.Gen.BinaryRounding.EulerRound

/-! The complete binary-rounding source depends on the stored
directed endpoints and integer costs. At each bit the old
enabled mask is replaced by the actual parity mask. -/

namespace BlockFlow.Gen.BinaryRounding
open Engine Engine.Library

variable {n m : ℕ}

/-- Equal stored directed graphs give the same original
endpoint arrays. -/
-- Sketch: Read the two finite endpoint functions at each index.
theorem graph_endpoints {x y : Euler.Input n m} (h : storedGraph x=storedGraph y) :
    x.source=y.source ∧ x.target=y.target := by
  have hs := congrArg Digraph.tail h
  have ht := congrArg Digraph.head h
  constructor
  · ext i hi
    exact congrArg Fin.val (congrFun hs ⟨i,hi⟩)
  · ext i hi
    exact congrArg Fin.val (congrFun ht ⟨i,hi⟩)

-- Sketch: Odd-mask preparation overwrites both old enabled
-- arrays with the same computed numerator parity mask.
theorem oddInput_same_graph {x y : Euler.Input n m} (h : storedGraph x=storedGraph y) (N : Vector ℤ m) :
    oddInput x N=oddInput y N := by
  obtain ⟨hs,ht⟩ := graph_endpoints h
  unfold oddInput
  cases x
  cases y
  simp_all

-- Sketch: Both greedy orientation and global reversal use the
-- same actual odd input and identical signed cost vector.
theorem roundEvenPlan_graph {x y : Euler.Input n m} (h : storedGraph x=storedGraph y)
    (c N : Vector ℤ m) :
    (roundEvenPlan x c N).value=(roundEvenPlan y c N).value := by
  ext i hi
  have hx := roundEvenPlan_entry x c N ⟨i,hi⟩
  have hy := roundEvenPlan_entry y c N ⟨i,hi⟩
  dsimp only [] at hx hy
  rw [oddInput_same_graph h] at hx
  exact hx.trans hy.symm

-- Sketch: Exact halving consumes the same even integer array.
theorem roundPassPlan_graph {x y : Euler.Input n m} (h : storedGraph x=storedGraph y)
    (c N : Vector ℤ m) :
    (roundPassPlan x c N).value=(roundPassPlan y c N).value := by
  simp only [roundPassPlan,Charged.thenDo_value,roundEvenPlan_graph h]

-- Sketch: Induct on the requested bit count using the identical
-- resulting numerator at every complete bit.
theorem roundBitsPlan_graph {x y : Euler.Input n m} (h : storedGraph x=storedGraph y)
    (c N : Vector ℤ m) (b : ℕ) :
    (roundBitsPlan x c b N).value=(roundBitsPlan y c b N).value := by
  induction b generalizing N with
  | zero => rfl
  | succ b ih =>
    simp only [roundBitsPlan,Charged.thenDo_value,roundPassPlan_graph h,ih]

end BlockFlow.Gen.BinaryRounding
