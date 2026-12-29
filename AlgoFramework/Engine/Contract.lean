import Engine.Method

/-! Local specifications of methods, with no choice of target machine. -/
namespace Engine.Method
variable {Q S I O : Type} {R : Q → Type} {p : I → Method R O} {P : I → O → Prop}

def Solves (p : I → Method R O) (P : I → O → Prop) : Prop :=
  ∀ i, (p i).Ensures (P i)

theorem Solves.link {T : S → Type} (h : Solves p P) (impl : Reduction R T) :
    Solves (fun i => (p i).link impl) P := fun i => (h i).link impl

section Stream
variable {J : Type} {T : J → Type} {p : Nat → Nat → Method R Nat} {P : Nat → Nat → Nat → Prop}

/-- Every admissible reply sequence yields a valid answer for the request. -/
def SolvesStream (p : Nat → Nat → Method R Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ i x, (p i x).Ensures (P i x)

theorem SolvesStream.link (h : SolvesStream p P) (impl : Reduction R T) :
    SolvesStream (fun i x => (p i x).link impl) P :=
  fun i x => (h i x).link impl

end Stream
end Engine.Method
