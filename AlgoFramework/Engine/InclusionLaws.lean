import Engine.Inclusion
import Engine.Algorithm

/-! Encode dependent inputs by their fields and compose folds across
embeddings. An element need not have a default or a total inverse. -/

namespace Engine.Inclusion

variable {A B X Y : Type}

def sigma {V : A → Type} (key : Inclusion A X)
    (fields : ∀ a, Inclusion (V a) Y) : Inclusion (Sigma V) (X × Y) where
  encode x := (key.encode x.1, (fields x.1).encode x.2)
  injective := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h
    obtain rfl := key.injective (congrArg Prod.fst h)
    exact congrArg (Sigma.mk a) ((fields a).injective (congrArg Prod.snd h))

def coords (n : Nat) (A : Type) [Inhabited A] :
    Inclusion (Fin n → A) (List A) :=
  ⟨Coordinates.materialize, (Domain.coords n A).encode_injective⟩

/-- The commuting square for a single step extends over a list of
arbitrary length. The state and item encodings are independent. -/
theorem fold (state : Inclusion A X) (item : Inclusion B Y) (step : A → B → A)
    (run : X → Y → X) (move : ∀ a b, state.encode (step a b) =
      run (state.encode a) (item.encode b)) (initial : A) (xs : List B) :
    state.encode (xs.foldl step initial) =
      (item.list.encode xs).foldl run (state.encode initial) := by
  change _ = (xs.map item.encode).foldl _ _
  rw [List.foldl_map]
  exact (List.foldl_hom state.encode (fun a b => (move a b).symm)).symm

/-- A representation of the input only needs to agree with the
mathematical program on valid encodings. -/
theorem attach [Inhabited A] (input : Inclusion A X)
    (f : A → B) (spec : A → B → Prop) (h : ∀ a, spec a (f a))
    (impl : X → B) (eq : ∀ a, f a = impl (input.encode a)) (plan : Algorithm impl) :
    plan.kernel.SolvesOn input.domain spec plan.cost := by
  intro a
  apply (plan.correct (input.encode a)).weaken _ (Nat.le_refl _)
  rintro _ rfl
  rw [← eq]
  exact h a

end Engine.Inclusion
