/-! A system issues facts. Routing, scheduling and storage are independent.
The semantics makes sense even over infinite types with no decidable equality. -/
namespace Engine

structure Events (K A : Type) where
  slot : A → K
  seeds : List A
  issue : A → List A

namespace Events
variable {K A : Type} (p : Events K A)

/-- The least set containing every seed and closed under the issuing rules. -/
inductive Generated : A → Prop
  | seed {a} : a ∈ p.seeds → Generated a
  | next {a b} : Generated a → b ∈ p.issue a → Generated b

abbrev View (K A : Type) := K → Option A

def Covers (rank : A → Nat) (m : View K A) (x : A) : Prop :=
  ∃ y, m (p.slot x) = some y ∧ rank y ≤ rank x

/-- A materialized result contains only derived facts, at the right slots,
and covers the generators and every consequence of a stored fact. -/
structure Closed (rank : A → Nat) (m : View K A) : Prop where
  sound : ∀ {k x}, m k = some x → p.slot x = k ∧ p.Generated x
  start : ∀ {x}, x ∈ p.seeds → p.Covers rank m x
  step : ∀ {k x y}, m k = some x → y ∈ p.issue x → p.Covers rank m y

/-- A local simulation makes discarding a dominated value safe. -/
def Compatible (rank : A → Nat) : Prop :=
  ∀ {a b}, p.slot a = p.slot b → rank a ≤ rank b →
    ∀ {y}, y ∈ p.issue b → ∃ x ∈ p.issue a, p.slot x = p.slot y ∧ rank x ≤ rank y

def Ordered (rank : A → Nat) : Prop := ∀ {x y}, y ∈ p.issue x → rank x ≤ rank y

/-- The answer is a least-ranked generated representative of each nonempty slot. -/
structure Best (rank : A → Nat) (m : View K A) : Prop where
  sound : ∀ {k x}, m k = some x → p.slot x = k ∧ p.Generated x
  covers : ∀ {x}, p.Generated x → p.Covers rank m x

variable {p} {rank : A → Nat} {m : View K A}

theorem Closed.best (h : p.Closed rank m) (compatible : p.Compatible rank) :
    p.Best rank m := by
  refine ⟨h.sound, ?_⟩
  intro x hx
  induction hx with
  | seed hy => exact h.start hy
  | next _ hy ih =>
    obtain ⟨a,ha,le⟩ := ih
    obtain ⟨x,hx,e,l⟩ := compatible (h.sound ha).1 le hy
    obtain ⟨z,hz,hz'⟩ := h.step ha hx
    rw [e] at hz
    exact ⟨z,hz,Nat.le_trans hz' l⟩

theorem Best.absent (h : p.Best rank m) (k : K) :
    m k = none ↔ ¬ ∃ x, p.slot x = k ∧ p.Generated x := by
  constructor
  · rintro e ⟨x,hk,hx⟩
    obtain ⟨y,hy,_⟩ := h.covers hx
    rw [hk,e] at hy
    contradiction
  · intro no
    cases hx : m k with
    | none => rfl
    | some x => exact (no ⟨x,h.sound hx⟩).elim

theorem Best.minimum (h : p.Best rank m) {k x} (hx : m k = some x)
    {y} (hk : p.slot y = k) (hy : p.Generated y) : rank x ≤ rank y := by
  obtain ⟨z,hz,le⟩ := h.covers hy
  rw [hk,hx] at hz
  exact (Option.some.inj hz).symm ▸ le

end Events
end Engine
