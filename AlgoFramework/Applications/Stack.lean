import Engine.AccessModel
import Engine.AccessCompiler

namespace Applications.Stack
open Engine.Access

def impl : Request := fun n i x => do
  let h ← read 0
  if i = 0 then
    if h = 0 then
      return 0
    else
      let top ← read h
      write 0 (h - 1)
      return top
  else
    if h < n - 1 then
      let j := advance n h
      write j x
      write 0 j
      return 0
    else
      return 0

def start (_ : ℕ) : List ℕ := []

def step : Method (List ℕ) := fun n i x s =>
  if i = 0 then
    match s with
    | [] => (0, [])
    | y :: ys => (y, ys)
  else if s.length < n - 1 then (0, x :: s)
  else (0, s)

private def cell (a : Array ℕ) (j : ℕ) : ℕ := a[j]?.getD 0

private def contents (a : Array ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => cell a (xs.length + 1) = x ∧ contents a xs

private def rep (n : ℕ) (a : Array ℕ) (s : List ℕ) : Prop :=
  a.size = n ∧ s.length ≤ n - 1 ∧ cell a 0 = s.length ∧ contents a s

private theorem cell_set (a : Array ℕ) (i j x : ℕ) (hi : i < a.size) :
    cell (a.setIfInBounds i x) j = if j = i then x else cell a j := by
  by_cases hj : j < a.size
  · simp [cell, Array.setIfInBounds, hi, hj, Array.getElem_set, eq_comm]
  · have hne : j ≠ i := by omega
    simp [cell, Array.setIfInBounds, hi, hj, hne]

private theorem contents_set (a : Array ℕ) (s : List ℕ) (i x : ℕ)
    (hi : i < a.size) (outside : i = 0 ∨ s.length < i) (hs : contents a s) :
    contents (a.setIfInBounds i x) s := by
  induction s with
  | nil => trivial
  | cons y ys ih =>
    simp only [contents] at hs ⊢
    have hne : ys.length + 1 ≠ i := by simp only [List.length_cons] at outside; omega
    rw [cell_set _ _ _ _ hi, if_neg hne]
    exact ⟨hs.1, ih (by simp only [List.length_cons] at outside; omega) hs.2⟩

private theorem localStep (n i x : ℕ) (a : Array ℕ) (s : List ℕ) (hr : rep n a s) :
    ((impl n i x).run a).1 = (step n i x s).1 ∧
    rep n ((impl n i x).run a).2 (step n i x s).2 := by
  obtain ⟨size, cap, height, cells⟩ := hr
  have hr : rep n a s := ⟨size, cap, height, cells⟩
  have hh : a[0]?.getD 0 = s.length := height
  have run_impl : (impl n i x).run a =
      if i = 0 then
        if s.length = 0 then (0, a)
        else (cell a s.length, a.setIfInBounds 0 (s.length - 1))
      else if s.length < n - 1 then
        (0, (a.setIfInBounds (advance n s.length) x).setIfInBounds 0 (advance n s.length))
      else (0, a) := by
    by_cases hi : i = 0
    · by_cases hz : s.length = 0 <;>
        simp only [impl, StateT.run, bind, StateT.bind, Engine.Access.read, hh, hi, hz,
          if_true, if_false] <;> rfl
    · by_cases hp : s.length < n - 1 <;>
        simp only [impl, StateT.run, bind, StateT.bind, Engine.Access.read, hh, hi, hp,
          if_true, if_false] <;> rfl
  rw [run_impl]
  unfold step
  by_cases hi : i = 0
  · simp only [hi, if_true]
    cases s with
    | nil => exact ⟨rfl, hr⟩
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have h0 : 0 < a.size := by simp only [List.length_cons] at cap; omega
      exact ⟨cells.1, by
        refine ⟨by simpa using size, by simp only [List.length_cons] at cap; omega, ?_, ?_⟩
        · rw [cell_set _ _ _ _ h0, if_pos rfl]
        · exact contents_set a ys 0 ys.length h0 (Or.inl rfl) cells.2⟩
  · simp only [hi, if_false]
    by_cases hp : s.length < n - 1
    · simp only [hp, if_true, advance, if_pos (show s.length < n by omega)]
      let j := s.length + 1
      have hj : j < a.size := by dsimp [j]; omega
      let b := a.setIfInBounds j x
      have bs : b.size = n := by simpa [b] using size
      have h0 : 0 < b.size := by omega
      refine ⟨True.intro, ?_⟩
      · refine ⟨by simpa [b] using size, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · rw [cell_set b 0 0 j h0, if_pos rfl]
          rfl
        · apply contents_set b (x :: s) 0 j h0 (Or.inl rfl)
          refine ⟨?_, contents_set a s j x hj (Or.inr (by dsimp [j]; omega)) cells⟩
          exact (cell_set a j j x hj).trans (if_pos rfl)
    · simp only [hp, if_false]
      exact ⟨True.intro, hr⟩

theorem correct : MachineKit.Refines (spec impl) (model start step) := by
  apply simulate rep
  · intro n
    by_cases hn : 0 < n <;> simp [rep, start, cell, contents, hn]
  · exact localStep

derive_machine fast from correct

end Applications.Stack
