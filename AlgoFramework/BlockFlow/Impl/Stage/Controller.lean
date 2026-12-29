import BlockFlow.Impl.Stage.Change
import BlockFlow.Ipm.Driver.Schedule
import Engine.StopTape

/-!
# Bounded driver on represented arrays

The controller receives three natural counts and a frame. Every step
consumes one ticket. Refinements can fail. A deterministic exit check
either supplies an answer or requests the next objective stage. The
cap prevents a further doubling on arbitrary service replies.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec BlockFlow.Ipm.Driver

variable {V T A : Type} {n m J : ℕ}

/-- Loop parameters with no mathematical problem data. -/
structure Limits where
  halves : ℕ
  doubles : ℕ
  rounds : ℕ

def Limits.fuel (l : Limits) := (l.halves + l.doubles + 2) * (l.rounds + 1)

/-- Running state at a requested refinement or boundary. -/
structure Cursor (V : Type) (n m J : ℕ) where
  phase : Phase
  left : ℕ
  frame : Frame V n m J

/-- The caller supplies the represented refinement and termination procedures. -/
structure Services (V T A : Type) (n m J : ℕ) where
  improve : Phase → ℕ → Frame V n m J → T → Method (OpRet V) (Option (IpmPoint V n m J))
  check : ℕ → Frame V n m J → Method (OpRet V) (Option A)

abbrev MoveOut (V A : Type) (n m J : ℕ) := Cursor V n m J ⊕ Option A

variable [Inhabited V] (l : Limits) (b : Services V T A n m J)

/-- The penalty boundary requires no oracle call. -/
def penalty (k : ℕ) (f : Frame V n m J) : Method (OpRet V) (MoveOut V A n m J) := do
  if k < l.halves then
    let g ← halve f
    pure (.inl ⟨.penalty (k + 1), l.rounds, g⟩)
  else
    let g ← dropPenalty f
    pure (.inl ⟨.objective 0, l.rounds, g⟩)

/-- A retry past the cap is treated as a failed run. -/
def objective (k : ℕ) (f : Frame V n m J) : Method (OpRet V) (MoveOut V A n m J) := do
  match ← b.check k f with
  | some answer => pure (.inr (some answer))
  | none =>
    if k < l.doubles then
      let g ← double f
      pure (.inl ⟨.objective (k + 1), l.rounds, g⟩)
    else pure (.inr none)

/-- Dispatch on the remaining refinements, then on the stage. -/
def step (s : Cursor V n m J) (t : T) : Method (OpRet V) (MoveOut V A n m J) := do
  match s.left with
  | r + 1 =>
    match ← b.improve s.phase r s.frame t with
    | none => pure (.inr none)
    | some pt => pure (.inl ⟨s.phase, r, {s.frame with point := pt}⟩)
  | 0 =>
    match s.phase with
    | .penalty k => penalty l k s.frame
    | .objective k => objective l b k s.frame

def first (f : Frame V n m J) : Cursor V n m J := ⟨.penalty 0, l.rounds, f⟩

/-- Run on a supplied ticket list, discarding any excess at the public cap. -/
def run (f : Frame V n m J) (ts : List T) : Method (OpRet V) (Option A) :=
  StopTape.run (step l b) none (ts.take l.fuel) (first l f)

end BlockFlow.Impl.Stage
