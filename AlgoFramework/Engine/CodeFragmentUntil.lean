import Engine.CodeFragment

/-!
# Equality-terminated native scans

Many physical traversals have an exact cursor and a one-past-end
address. An equality instruction can terminate this loop directly,
without materializing a comparison flag or generating one control
point for each visited element. The native test's true edge exits
and its false edge enters the reusable body.
-/
namespace Engine.CodeFragment
open Formalgo

variable {I A V : Type}

private def again (f : CodeFragment I) (pc : Option f.PC) : Option (Unit ⊕ f.PC) :=
  match pc with
  | none => some (.inl ())
  | some pc => some (.inr pc)

/-- Execute the body until the native test succeeds. -/
def repeatUntil (test : I) (body : CodeFragment I) : CodeFragment I where
  PC := Unit ⊕ body.PC
  finite := letI := body.finite; inferInstance
  entry := some (.inl ())
  instruction := Sum.elim (fun _ => test) body.instruction
  next pc b := match pc with
    | .inl _ => if b then none else again body body.entry
    | .inr pc => again body (body.next pc b)

-- Sketch: Translate each body instruction into the enclosing
-- control graph. A completed body returns to the test point.
private theorem until_body {test : I} {body : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {pc : Option body.PC} {t u v : Tape A V} {k l : Nat}
    (h : body.Trace sem pc t u k) (tail : (repeatUntil test body).Runs sem u v l) :
    (repeatUntil test body).Trace sem (again body pc) t v (k+l) := by
  induction h with
  | exit t => rw [Nat.zero_add]; exact tail
  | @step pc t mid out b k hs rest ih =>
    rw [Nat.add_right_comm k 1 l]
    exact Trace.step hs (ih tail)

/-- The terminal equality test consumes one machine instruction. -/
theorem until_stop {test : I} {body : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u : Tape A V} (h : sem.exec test t = (some true,u)) :
    (repeatUntil test body).Runs sem t u 1 := Trace.step h (Trace.exit _)

/-- One failed test followed by one body execution, then the suffix. -/
theorem until_step {test : I} {body : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u v w : Tape A V} {k l : Nat} (h : sem.exec test t = (some false,u))
    (hb : body.Runs sem u v k) (tail : (repeatUntil test body).Runs sem v w l) :
    (repeatUntil test body).Runs sem t w (k+l+1) := Trace.step h (until_body hb tail)

end Engine.CodeFragment
