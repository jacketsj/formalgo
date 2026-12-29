import Engine.Library.StoredProcedure

/-! Initialize a persistent service with any finite collection of roots.
A starting state has its own representation proof, independent of the
procedure that will use it. -/
namespace Engine.Stored

open BinaryStore

/-- A represented initial value requiring no allocated rows. -/
structure Seed {α A X : Type} (s : Stored α A X) (a : A) where
  value : X
  ok : s.rep [] value a

namespace Seed

variable {α A B X Y : Type} {s : Stored α A X} {t : Stored α B Y}
  {a : A} {b : B}

def plain (α : Type) (a : A) : Seed (Stored.plain α A) a :=
  ⟨a, rfl⟩

def empty (α : Type) : Seed (tree α) .nil :=
  ⟨0, Rep.empty []⟩

def prod (p : Seed s a) (q : Seed t b) : Seed (s.prod t) (a, b) :=
  ⟨(p.value, q.value), ⟨p.ok, q.ok⟩⟩

end Seed

namespace Program

variable {α S I O W : Type} {state : Stored α S W}
  {op : I × S → Charged (S × O)}

/-- Start a persistent service from any state represented by an empty store. -/
theorem fromSeed (p : Program ((plain α I).prod state) (state.prod (plain α O)) op)
    {initial : S} (seed : Seed state initial) :
    Device.Implements initial (fun i s => (op (i, s)).value)
      (fun i s => (op (i, s)).cost) (p.device ([], seed.value)) :=
  p.implements ⟨WellFormed.empty, seed.ok⟩

end Program
end Engine.Stored
