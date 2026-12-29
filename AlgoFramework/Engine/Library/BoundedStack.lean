import Engine.Coordinates

/-! A fixed-allocation stack on a natural array. The live prefix
is stored bottom to top. Push overwrites the next allocated cell;
pop changes only the live length. The reverse list interpretation
is used solely for simulation of list-stack algorithms. -/

namespace Engine.Library.BoundedStack
open Engine

abbrev State := Nat × List Nat

def empty (n : Nat) : State := (0,List.replicate n 0)
def push (s : State) (u : Nat) : State := (s.1+1,s.2.set s.1 u)
def pop (s : State) : State := (s.1-1,s.2)
def top (s : State) : Nat := Coordinates.read s.2 (s.1-1)

/-- Proof-only list view of the initialized cells. -/
def view (s : State) : List Nat := (s.2.take s.1).reverse

-- Sketch: The allocated stack starts with no live entries.
theorem view_empty (n : Nat) : view (empty n)=[] := rfl

-- Sketch: Its logical length is exactly the live count when
-- that count is within the allocated array.
theorem length_view (s : State) (h : s.1≤s.2.length) : (view s).length=s.1 := by
  simp [view,Nat.min_eq_left h]

-- Sketch: The next live cell is the pushed word. Every earlier
-- prefix cell is unchanged by that indexed write.
theorem view_push (s : State) (u : Nat) (h : s.1 < s.2.length) :
    view (push s u)=u::view s := by
  change ((s.2.set s.1 u).take (s.1+1)).reverse=u::(s.2.take s.1).reverse
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.take_set_of_le (Nat.le_refl s.1)]
  simp [List.getElem_set,List.reverse_append]

-- Sketch: Expose the last live cell of the prefix. Reversal
-- turns it into the logical head while the shorter prefix
-- is exactly the popped stack.
theorem view_cons (s : State) (h : 0 < s.1) (hl : s.1≤s.2.length) :
    view s=top s::view (pop s) := by
  have hi : s.1-1 < s.2.length := by omega
  unfold view top pop
  have ht := List.take_succ_eq_append_getElem (l:=s.2) hi
  rw [show s.1-1+1=s.1 by omega] at ht
  rw [ht,List.reverse_append]
  simp [Coordinates.read,List.getElem?_eq_getElem hi]

-- Sketch: A nonempty semantic stack has the same stored top
-- and its tail is the logical view of the popped stack.
theorem view_pop_of_cons (s : State) (hl : s.1≤s.2.length) (u : Nat) (us : List Nat)
    (h : view s=u::us) : top s=u ∧ view (pop s)=us := by
  have hp : 0 < s.1 := by
    have hh := length_view s hl
    rw [h] at hh
    simp only [List.length_cons] at hh
    omega
  rw [view_cons s hp hl,List.cons.injEq] at h
  exact h

end Engine.Library.BoundedStack
