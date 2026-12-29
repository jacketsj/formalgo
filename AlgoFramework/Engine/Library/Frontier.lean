import Engine.BasicAnalysis

/-! Finite labelled relations and a certificate for their reachable part.
A predecessor chain is simple. Its last mark records the label that
attached it to the set of already discovered keys. -/

namespace Engine.Library.Frontier

open PartialMap
variable {A : Type}

abbrev Table (A : Type) := List (Option (Nat × A))

def marked (m : Table A) (v : Nat) : Prop := cells m v ≠ none

instance (m : Table A) (v : Nat) : Decidable (marked m v) :=
  decidable_of_iff (cells m v).isSome (by unfold marked; cases cells m v <;> simp)

/-- Vertex names are listed from the newest mark back to the source.
Labels are in the order of traversal from the source. -/
inductive Chain (edge : Nat → A → Nat → Prop) (s : Nat) (m : Table A) :
    Nat → List Nat → List A → Prop
  | root (hs : marked m s) : Chain edge s m s [s] []
  | attach {u v : Nat} {a : A} {vs : List Nat} {xs : List A}
      (before : Chain edge s m u vs xs) (live : edge u a v)
      (link : cells m v = some (u, a)) (fresh : v ∉ vs) :
      Chain edge s m v (v :: vs) (xs ++ [a])

structure Forest (edge : Nat → A → Nat → Prop) (s : Nat) (m : Table A) : Prop where
  root : marked m s
  sound : ∀ v, marked m v → ∃ vs xs, Chain edge s m v vs xs

structure Complete (edge : Nat → A → Nat → Prop) (s : Nat) (m : Table A) : Prop
    extends Forest edge s m where
  closed : ∀ u a v, marked m u → edge u a v → marked m v

abbrev Rows (A : Type) := List (List A)

def row (r : Rows A) (u : Nat) := (r[u]?).getD []

def edge (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (u : Nat) (a : A) (v : Nat) : Prop := a ∈ row r u ∧ use a = true ∧ dest a = v

def Bounded (r : Rows A) (dest : A → Nat) : Prop :=
  ∀ u, u < r.length → ∀ a ∈ row r u, dest a < r.length

abbrev Frame := Nat × Nat
abbrev State (A : Type) := Table A × List Frame

def start [Inhabited A] (r : Rows A) (s : Nat) : State A :=
  ((List.replicate r.length none).set s (some (s, default)), [(s, 0)])

def visit [Inhabited A] (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (m : Table A) (u j : Nat) (rest : List Frame) : State A :=
  if j < (row r u).length then
    let a := ((row r u)[j]?).getD default
    let v := dest a
    let more := (u, j + 1) :: rest
    if use a && (cells m v).isNone then
      (m.set v (some (u, a)), (v, 0) :: more)
    else (m, more)
  else (m, rest)

def advance [Inhabited A] (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (z : State A) : State A :=
  if z.2.length = 0 then z else
  let top := z.2.headD (0, 0)
  visit r dest use z.1 top.1 top.2 z.2.tail

def time (r : Rows A) := r.length + r.flatten.length

def explore [Inhabited A] (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (s : Nat) : Table A :=
  (History.atStep (advance r dest use) (start r s) (time r)).1

def previous [Inhabited A] (m : Table A) (s : Nat) (z : Nat × List A) : Nat × List A :=
  if z.1 = s then z else
  let w := (cells m z.1).getD (s, default)
  (w.1, w.2 :: z.2)

def trace [Inhabited A] (m : Table A) (s v : Nat) : List A :=
  (History.atStep (previous m s) (v, []) m.length).2

end Engine.Library.Frontier
