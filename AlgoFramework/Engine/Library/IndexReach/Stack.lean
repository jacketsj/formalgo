import Engine.Library.IndexReach.Basic

/-!
# Stack refinement for the flat traversal

Represent the list of saved suffix pointers by an array and depth.
The stack starts with one entry and grows by at most one per tick.
Capacity ticks+1 covers even arbitrary repetitions in the input.
-/

namespace Engine.Library.IndexReach.Network

/-- Mathematical contents of the active stack, top first. -/
def contents (a : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => a.getD k 0 :: contents a k

-- Sketch: Every active index is strictly below the write.
theorem contents_set_above (a : List Nat) (j v k : Nat) (h : k ≤ j) :
    contents (a.set j v) k = contents a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : j ≠ k := by omega
    simp [contents, ih (by omega), List.getD_eq_getElem?_getD, hn]

-- Sketch: A successful push writes the old depth, leaving the prefix intact.
theorem contents_set_top (a : List Nat) (j v : Nat) (h : j < a.length) :
    contents (a.set j v) (j+1) = v :: contents a j := by
  rw [contents, contents_set_above a j v j (Nat.le_refl _)]
  simp [List.getD_eq_getElem?_getD, h]

/-- Intermediate list semantics of the pointer stack. -/
abbrev View := List Nat × List Nat

def observe (z : State) : View := (z.1, contents z.2.1 z.2.2)

variable (g : Network)

/-- List counterpart of the three possible nonempty-stack operations. -/
def visit (a : Links) (marked : List Nat) (h : Nat) (rest : List Nat) : View :=
  if h = 0 then (marked, rest)
  else
    let i := h - 1
    let v := g.dest i
    let more := a.2.getD i 0 :: rest
    if g.use i && (marked.getD v 0 == 0) then
      (marked.set v 1, a.1.getD v 0 :: more)
    else (marked, more)

def advanceView (a : Links) (z : View) : View :=
  match z.2 with
  | [] => z
  | h :: rest => g.visit a z.1 h rest

-- Sketch: The stack buffer length is fixed. The three branches pop,
-- replace the top, or replace it and push one new frame.
theorem advance_space (a : Links) (z : State) :
    (g.advance a z).2.1.length = z.2.1.length ∧
    (g.advance a z).2.2 ≤ z.2.2 + 1 := by
  unfold advance
  dsimp only
  split
  · simp
  split
  · simp; omega
  split <;> simp

-- Sketch: The bound provides room for writing the top and one
-- additional slot. No write is needed on pop or on the empty stack.
theorem observe_advance (a : Links) (z : State) (h : z.2.2 < z.2.1.length) :
    observe (g.advance a z) = g.advanceView a (observe z) := by
  rcases z with ⟨ms, buf, _ | k⟩
  · rfl
  change k+1 < buf.length at h
  have hk : k < buf.length := by omega
  simp only [advance, observe, advanceView, contents, visit, Nat.succ_ne_zero,
    Nat.add_sub_cancel, ↓reduceIte]
  split
  · rfl
  split
  · dsimp only
    rw [contents_set_top _ _ _ (by simpa using h), contents_set_top buf _ _ hk]
  · dsimp only
    rw [contents_set_top buf _ _ hk]

-- Sketch: Initially the only saved pointer is the source row.
theorem observe_start (a : Links) :
    observe (g.start a) =
      ((List.replicate g.n 0).set g.source 1, [a.1.getD g.source 0]) := by
  simp [observe, start, contents, List.getD_eq_getElem?_getD]

end Engine.Library.IndexReach.Network
