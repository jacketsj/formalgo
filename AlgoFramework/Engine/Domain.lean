import Engine.KernelMap
import Mathlib.Logic.Function.Basic

/-! Domain encodings allow the mathematical input type to differ from
the type used for an executable kernel. Only encoded inputs are subject
to the kernel specification. -/

namespace Engine

structure Domain (A X : Type) where
  encode : A → X
  decode : X → A
  left : ∀ x, decode (encode x) = x

namespace Domain
variable {A B X Y : Type}

def id (A : Type) : Domain A A :=
  ⟨fun x => x, fun x => x, fun _ => rfl⟩

def prod (d : Domain A X) (e : Domain B Y) : Domain (A × B) (X × Y) where
  encode x := (d.encode x.1, e.encode x.2)
  decode x := (d.decode x.1, e.decode x.2)
  left x := Prod.ext (d.left x.1) (e.left x.2)

def comp (d : Domain A X) (e : Domain X Y) : Domain A Y where
  encode x := e.encode (d.encode x)
  decode y := d.decode (e.decode y)
  left x := by simp only [e.left, d.left]

def list (d : Domain A X) : Domain (List A) (List X) where
  encode := List.map d.encode
  decode := List.map d.decode
  left xs := by induction xs <;> simp [d.left, *]

/-- Injectivity suffices when there is a default mathematical value
for any point outside the encoding's image. -/
noncomputable def ofInjective [Inhabited A] (encode : A → X)
    (h : Function.Injective encode) : Domain A X :=
  ⟨encode, Function.invFun encode, Function.leftInverse_invFun h⟩

/-- Forget a predicate proof, using the given valid default to decode
inputs that fail the predicate. -/
noncomputable def subtype (p : X → Prop) (fallback : Subtype p) : Domain (Subtype p) X := by
  classical
  exact
    { encode := Subtype.val
      decode := fun x => if h : p x then ⟨x, h⟩ else fallback
      left := fun x => by simp [x.property] }

theorem encode_injective (d : Domain A X) : Function.Injective d.encode :=
  fun _ _ h => by simpa only [d.left] using congrArg d.decode h

theorem decode_surjective (d : Domain A X) : Function.Surjective d.decode :=
  fun x => ⟨d.encode x, d.left x⟩

/-- A point of the representation belongs to the image of the encoding. -/
def valid (d : Domain A X) (x : X) : Prop :=
  d.encode (d.decode x) = x

theorem valid_encode (d : Domain A X) (x : A) : d.valid (d.encode x) := by
  change d.encode (d.decode (d.encode x)) = d.encode x
  rw [d.left]

theorem valid_iff (d : Domain A X) (x : X) :
    d.valid x ↔ ∃ a, d.encode a = x := by
  constructor
  · intro h
    exact ⟨d.decode x, h⟩
  · rintro ⟨a, rfl⟩
    exact d.valid_encode a

end Domain

namespace Kernel
variable {A B C X : Type}

/-- The work bound is a function of the encoded input. The specification
is required only on images of the domain's encoding. -/
def SolvesOn (p : Kernel X B) (d : Domain A X) (spec : A → B → Prop)
    (budget : X → Nat) : Prop :=
  ∀ x : A, p.Meets (d.encode x) (spec x) (budget (d.encode x))

/-- View the encoded kernel as a kernel on its mathematical domain. -/
def onDomain (p : Kernel X B) (d : Domain A X) : Kernel A B where
  run x y k := p.run (d.encode x) y k

variable {p : Kernel X B} {d : Domain A X} {spec : A → B → Prop} {budget : X → Nat}

namespace SolvesOn

theorem solves (h : p.SolvesOn d spec budget) :
    (p.onDomain d).Solves spec (fun x => budget (d.encode x)) :=
  h

/-- A separately stated mathematical budget can be used when it agrees
with the budget on the encoded inputs. -/
theorem solvesWith (h : p.SolvesOn d spec budget) {cost : A → Nat}
    (eq : ∀ x, budget (d.encode x) = cost x) : (p.onDomain d).Solves spec cost :=
  h.solves.bound (fun x => by rw [eq x])

theorem ofSolves {cost : A → Nat} (h : (p.onDomain d).Solves spec cost)
    (eq : ∀ x, cost x = budget (d.encode x)) : p.SolvesOn d spec budget := by
  intro x
  have hx := h x
  rw [eq x] at hx
  exact hx

theorem map (h : p.SolvesOn d spec budget) (f : B → C) {goal : A → C → Prop}
    (post : ∀ x y, spec x y → goal x (f y)) :
    (p.map f).SolvesOn d goal (fun x => budget x + 1) :=
  fun x => (h x).map f (post x)

theorem refine (h : p.SolvesOn d spec budget) {goal : A → B → Prop}
    (imp : ∀ x y, spec x y → goal x y) : p.SolvesOn d goal budget :=
  fun x => (h x).weaken (imp x) (Nat.le_refl _)

theorem bound (h : p.SolvesOn d spec budget) {larger : X → Nat}
    (le : ∀ x, budget (d.encode x) ≤ larger (d.encode x)) : p.SolvesOn d spec larger :=
  fun x => (h x).weaken (fun _ hy => hy) (le x)

theorem restrict (h : p.SolvesOn d spec budget) (e : Domain C A) :
    p.SolvesOn (e.comp d) (fun x => spec (e.encode x)) budget :=
  fun x => h (e.encode x)

end SolvesOn

/-- Restrict a specification on the whole representation to valid
domain encodings. -/
theorem Solves.on {goal : X → B → Prop} (h : p.Solves goal budget) (d : Domain A X) :
    p.SolvesOn d (fun x => goal (d.encode x)) budget :=
  fun x => h (d.encode x)

/-- The decoder's left inverse recovers a specification stated on the
mathematical input. -/
theorem Solves.onDecode (d : Domain A X)
    (h : p.Solves (fun x => spec (d.decode x)) budget) : p.SolvesOn d spec budget := by
  intro x
  simpa only [d.left] using h (d.encode x)

end Kernel
end Engine
