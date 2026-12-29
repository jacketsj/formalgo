import Engine.ClientComposition

/-! An adapter provides one dependency interface from another. Installing
it preserves the client's mathematical correctness and time theorem. -/

namespace Engine.Client

universe u v w z

/-- A supplied implementation satisfying `Q` yields one satisfying `P`. -/
structure Adapter {D : Type u} {E : Type v} (P : D → Prop) (Q : E → Prop) where
  supply : E → D
  sound : ∀ e, Q e → P (supply e)

namespace Adapter

variable {D : Type u} {E : Type v} {F : Type w} {G : Type z}
  {P : D → Prop} {Q : E → Prop} {R : F → Prop} {S : G → Prop}

/-- A dependency interface supplies itself. -/
def id (P : D → Prop) : Adapter P P where
  supply d := d
  sound _ h := h

/-- Compose successive dependency adaptations. -/
def trans (a : Adapter P Q) (b : Adapter Q R) : Adapter P R where
  supply e := a.supply (b.supply e)
  sound e h := a.sound _ (b.sound e h)

/-- Adapt two independent suppliers. -/
def prod (a : Adapter P Q) (b : Adapter R S) : Adapter (both P R) (both Q S) where
  supply e := (a.supply e.1, b.supply e.2)
  sound e h := ⟨a.sound e.1 h.1, b.sound e.2 h.2⟩

/-- A common supplier may satisfy two dependency interfaces at once. -/
def pair (a : Adapter P R) (b : Adapter Q R) : Adapter (both P Q) R where
  supply e := (a.supply e, b.supply e)
  sound e h := ⟨a.sound e h, b.sound e h⟩

end Adapter

variable {D : Type u} {E : Type v} {P : D → Prop} {Q : E → Prop}
  {A B : Type} {p : Client P A B} {goal : A → B → Prop} {time : A → Nat}

/-- Supply a client's dependencies through a certified adapter. -/
def install (p : Client P A B) (a : Adapter P Q) : Client Q A B :=
  p.via a.supply a.sound

/-- Installing an adapter preserves the full correctness and work theorem. -/
theorem RunsIn.install (h : p.RunsIn goal time) (a : Adapter P Q) :
    (p.install a).RunsIn goal time :=
  h.via a.supply a.sound

/-- The same adaptation preserves the client's input promise. -/
theorem RunsFor.install {valid : A → Prop} (h : p.RunsFor valid goal time) (a : Adapter P Q) :
    (p.install a).RunsFor valid goal time :=
  h.via a.supply a.sound

end Engine.Client
