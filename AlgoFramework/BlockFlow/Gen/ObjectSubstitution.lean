import BlockFlow.Gen.ObjectRun

/-!
# Substituting the solver object into a client

Expose the monadic equations for interpreting a client against
an object. They permit erasing the request and reply tags when
a client uses only the current request's response.
-/

namespace Engine.Object

variable {Q I O A X Y : Type} {R : Q → Type} (p : Object R I O A)

/-- Run a continuation from the actual state after the first client. -/
-- Sketch: Induct over the first client. One update leaves a smaller
-- client, to which the induction hypothesis applies at the new state.
theorem runWith_bind (m : Method (fun _ : I => O) X)
    (f : X → Method (fun _ : I => O) Y) (a : A) :
    p.runWith (m >>= f) a = (p.runWith m a >>= fun z => p.runWith (f z.1) z.2) := by
  induction m generalizing a with
  | done x => rfl
  | call i k ih =>
    change p.runWith (.call i (fun o => k o >>= f)) a = _
    simp only [runWith, bind_assoc, ih]

-- Sketch: A single question performs one object update.
theorem runWith_ask (i : I) (a : A) :
    p.runWith (Method.ask i) a = p.update i a := by
  simp [Method.ask, runWith]

-- Sketch: Pure replies leave the state unchanged.
theorem runWith_pure (x : X) (a : A) :
    p.runWith (pure x) a = pure (x, a) := rfl

end Engine.Object
