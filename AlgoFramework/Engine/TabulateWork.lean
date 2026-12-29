import Engine.Tabulate

/-! Uniform local work bound for retained indexed tabulation.
Every output entry is computed once by its actual callback,
with no implicit table duplication. -/

namespace Engine.Algorithm
variable {X A : Type} [Inhabited A]

/-- One retained output fill with a uniform local callback
allowance. -/
-- Sketch: The actual range calls each pay the entry's fee
-- and two frames, then the three loop-control events.
theorem appendEntries_cost_le (len : X → ℕ) (entry : X → ℕ → A)
    (inner : Algorithm (fun z : X × ℕ => entry z.1 z.2))
    (x : X) (B : ℕ) (h : ∀ i < len x,inner.cost (x,i) ≤ B) :
    (appendEntries len entry inner).cost x ≤ len x*(B+6)+4 := by
  unfold appendEntries fillEntries
  let body : Algorithm (fun z : X × List A × ℕ => z.2.1.set z.2.2 (entry z.1 z.2.2)) :=
    ((inner.first (List A × ℕ)).prepare (fun z : X × List A × ℕ =>
      ((z.1,z.2.2),(z.2.1,z.2.2)))).map (fun y => y.2.1.set y.2.2 y.1)
  change len x+1+(rangeCalls len (fun x xs i => xs.set i (entry x i)) body).cost
    (x,List.replicate (len x) default)≤_
  have hf := rangeCalls_cost_le len (fun x (xs : List A) i => xs.set i (entry x i)) body
    (fun x i => inner.cost (x,i)+2) (fun z => by change 1+inner.cost (z.1,z.2.2)+1≤_; omega) (x,List.replicate (len x) default)
  have hsum (is : List ℕ) (hi : ∀ i∈is,i < len x) :
      (is.map (fun i => inner.cost (x,i)+2+3)).sum≤is.length*(B+5) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have h' := h i (hi i (by simp))
      have ht := ih (fun j hj => hi j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have hs := hsum (List.range (len x)) (fun i hi => List.mem_range.mp hi)
  rw [List.length_range] at hs
  change (rangeCalls len (fun x xs i => xs.set i (entry x i)) body).cost
    (x,List.replicate (len x) default)≤
      ((List.range (len x)).map (fun i => inner.cost (x,i)+2+3)).sum+3 at hf
  rw [Nat.mul_add] at ⊢ hs
  omega

end Engine.Algorithm
