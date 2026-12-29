import Engine.MethodModel
import Engine.MethodStream
import Engine.MethodLower
import Engine.Adapters
import Engine.RuleCompiler
import Engine.KeyedCompiler
import Engine.Automatic
import Engine.Choices

namespace Engine

instance unitFields : Fields Unit where
  width := 0
  zero := ()
  load _ _ := ()
  store _ _ s := s
  empty _ _ := rfl
  size _ _ _ := rfl
  roundtrip _ _ _ _ := rfl
  outside _ _ _ _ _ := rfl
  load_congr _ _ _ _ := rfl

theorem Method.SolvesStream.rows {Q S : Type} [Fields S] {R : Q → Type}
    {p : Nat → Nat → Method R Nat} {P : Nat → Nat → Nat → Prop}
    (h : Method.SolvesStream p P) (d : Provider R S) :
    MachineKit.Refines (keyedSource (exposeCode (Method.handler p d)))
      (Method.keyedGoal P (Fields.width (S := Nat × S))) := h.keyedRefines d

attribute [method_adapter] Method.Solves.scalar Method.SolvesStream.refines Method.Implements.refines
attribute [method_source] OpenIteration Iteration
attribute [method_inline] OpenIteration.close Method.handler

namespace MethodQuote

/-- The register backend takes a product of scalar fields. This choice is
local to this adapter. -/
private def layoutIteration (a : Iteration (Nat × Nat) Nat) : Iteration (Nat × Nat) Nat :=
  ⟨fun x => a.test x, fun x => ((a.next x).1,(a.next x).2), fun x => a.result x⟩

theorem registers {a : Iteration (Nat × Nat) Nat} {goal : Formalgo.IOSpec (Nat × Nat) Nat}
    {budget : Nat × Nat → Nat} (h : a.Solves goal budget) :
    (exposeCode (layoutIteration a)).Solves goal (exposeCode budget) := h

@[method_adapter] theorem loop {Q S : Type} {R : Q → Type}
    {a : OpenIteration R (Nat × Nat) Nat} {goal : Nat × Nat → Nat → Prop}
    {budget : Nat × Nat → Nat} (h : a.Solves goal budget) (d : Provider R S) :
    (exposeCode (layoutIteration (a.close d))).Solves ⟨goal⟩ (exposeCode budget) :=
  registers (h.close d)

/-- Select an implementation by its progress proof. -/
@[method_adapter] theorem analyzed {Q S : Type} {R : Q → Type}
    {a : OpenIteration R (Nat × Nat) Nat} {goal : Nat × Nat → Nat → Prop}
    {budget : Nat × Nat → Nat} {d : Provider R S} (h : a.model.Correct goal)
    (time : (a.close d).model.Duration budget) :
    (exposeCode (layoutIteration (a.close d))).Solves ⟨goal⟩ (exposeCode budget) :=
  registers (OpenIteration.specialize h d time)

/-- A deterministic implementation can receive correctness and its independent
time analysis directly from the same mathematical interfaces. -/
@[method_adapter] theorem deterministic {a : Iteration (Nat × Nat) Nat}
    {goal : Nat × Nat → Nat → Prop} {budget : Nat × Nat → Nat}
    (h : a.model.Correct goal) (time : a.model.Duration budget) :
    (exposeCode (layoutIteration a)).Solves ⟨goal⟩ (exposeCode budget) :=
  registers (Iteration.solved h time)

end MethodQuote
end Engine

macro "compile_scalar " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from lower_method% (Engine.Method.Solves.scalar $h $d))
macro "compile_stream " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from lower_method% (Engine.Method.SolvesStream.refines $h $d))
macro "compile_rows " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from lower_method% (Engine.Method.SolvesStream.rows $h $d))
macro "compile_transaction " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from lower_method% (Engine.Method.Implements.refines $h $d))
macro "compile_loop " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from lower_method% (Engine.MethodQuote.loop $h $d))
macro "compile_batch " n:ident " from " h:term " using " d:term : command =>
  `(derive_machine $n from Engine.Iteration.Solves.batch
    (lower_method% (Engine.MethodQuote.loop $h $d)))
