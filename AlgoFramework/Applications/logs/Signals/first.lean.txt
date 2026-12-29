import Engine.KeyedCompiler

namespace Signals
open Engine

def preceding : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, x) :: _ => x

def adjacentMaximum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, x) :: older => max x (preceding older)

def adjacentStep : Transition ℕ := fun _ x old => (max x old, x)

theorem adjacentProof : Stage.Implements adjacentStep (Stage.history adjacentMaximum) :=
  Stage.summarizes preceding rfl (by intros; rfl)

def delayStep : Transition ℕ := fun _ x old => (old, x)

theorem delayProof : Stage.Implements delayStep (Stage.scan delayStep) :=
  Stage.direct delayStep

def maximumStep : Transition ℕ := fun _ x old =>
  let next := max x old
  (next, next)

theorem maximumProof : Stage.Implements maximumStep (Stage.scan maximumStep) :=
  Stage.direct maximumStep

compile_stage globalSignals from
  (((adjacentProof.fork delayProof Nat.mod).pipe maximumProof).pipe delayProof)

compile_keyed independentSignals from
  (((adjacentProof.fork delayProof Nat.mod).pipe maximumProof).pipe delayProof)

end Signals
