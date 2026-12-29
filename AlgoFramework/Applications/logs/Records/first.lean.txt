import Engine.KeyedCompiler

namespace Records
open Engine

def answer : List (ℕ × ℕ) → ℕ
  | _ :: (_, x) :: _ => x
  | _ => 0

def one : Transition ℕ := fun _ x old => (old, x)
def two : Transition (ℕ × ℕ) := fun _ x old => (old.1, (x, old.1))

def first : List (ℕ × ℕ) → ℕ
  | (_, x) :: _ => x
  | [] => 0

def second : List (ℕ × ℕ) → ℕ
  | _ :: (_, x) :: _ => x
  | _ => 0

theorem one_correct : Stage.Implements one (Stage.history answer) := by
  apply Stage.summarizes first
  · rfl
  · intro i x xs
    cases xs <;> rfl

theorem two_correct : Stage.Implements two (Stage.history answer) := by
  apply Stage.summarizes (fun xs => (first xs, second xs))
  · rfl
  · intro i x xs
    cases xs <;> rfl

def maximum : Transition ℕ := fun _ x old => (max x old, max x old)

theorem maximum_correct : Stage.Implements maximum (Stage.scan maximum) := Stage.direct maximum

compile_keyed oneMachine from (one_correct.pipe maximum_correct)
compile_keyed twoMachine from (two_correct.pipe maximum_correct)

end Records
