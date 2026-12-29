import Engine.DomainStages

/-! Transport finite fields and list folds across injective representations. -/

namespace Engine.Inclusion

variable {A B X Y : Type}

/-- Represent a type using a packing function with a left inverse. -/
def via (pack : A → B) (unpack : B → A) (left : ∀ a, unpack (pack a) = a)
    (d : Inclusion B X) : Inclusion A X where
  encode := d.encode ∘ pack
  injective := by
    intro a b h
    have eq := congrArg unpack (d.injective h)
    simpa only [left] using eq

@[simp] theorem via_encode (pack : A → B) (unpack : B → A)
    (left : ∀ a, unpack (pack a) = a) (d : Inclusion B X) (a : A) :
    (via pack unpack left d).encode a = d.encode (pack a) := rfl

/-- Materialize the representation of every member of a finite family. -/
def family [Inhabited X] (n : Nat) (d : Inclusion A X) :
    Inclusion (Fin n → A) (List X) where
  encode f := Coordinates.materialize (fun i => d.encode (f i))
  injective := by
    intro f g h
    have eq := congrArg (Coordinates.vector n) h
    rw [Coordinates.vector_materialize, Coordinates.vector_materialize] at eq
    funext i
    exact d.injective (congrFun eq i)

@[simp] theorem length_family [Inhabited X] {n : Nat} (d : Inclusion A X)
    (f : Fin n → A) : ((family n d).encode f).length = n :=
  Coordinates.length_materialize _

theorem read_family [Inhabited X] {n : Nat} (d : Inclusion A X)
    (f : Fin n → A) (i : Fin n) :
    d.encode (f i) = Coordinates.read ((family n d).encode f) i.val := by
  exact (congrFun (Coordinates.vector_materialize (fun j => d.encode (f j))) i).symm

theorem family_update [Inhabited X] {n : Nat} (d : Inclusion A X)
    (f : Fin n → A) (i : Fin n) (a : A) :
    (family n d).encode (Function.update f i a) =
      ((family n d).encode f).set i.val (d.encode a) := by
  change Coordinates.materialize (fun j => d.encode (Function.update f i a j)) = _
  have eq : (fun j => d.encode (Function.update f i a j)) =
      Function.update (fun j => d.encode (f j)) i (d.encode a) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  rw [eq]
  exact Coordinates.materialize_update _ _ _

theorem family_const [Inhabited X] (n : Nat) (d : Inclusion A X) (a : A) :
    (family n d).encode (fun _ => a) = List.replicate n (d.encode a) :=
  Coordinates.materialize_const n (d.encode a)

theorem family_tabulate [Inhabited X] {n : Nat} (d : Inclusion A X)
    (f : Fin n → A) (g : Nat → X) (agree : ∀ i, d.encode (f i) = g i.val) :
    (family n d).encode f = Coordinates.tabulate n g :=
  Coordinates.materialize_eq agree

/-- A right fold can be implemented by a left fold of the reversed
represented list. -/
theorem foldRight (state : Inclusion A X) (item : Inclusion B Y)
    (step : B → A → A) (run : Y → X → X)
    (move : ∀ b a, state.encode (step b a) = run (item.encode b) (state.encode a))
    (init : A) (xs : List B) : state.encode (xs.foldr step init) =
      (item.list.encode xs).reverse.foldl (fun s b => run b s) (state.encode init) := by
  change _ = (xs.map item.encode).reverse.foldl _ _
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.foldr_cons, move, ih, List.map_cons, List.reverse_cons,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

end Engine.Inclusion
