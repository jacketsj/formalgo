import MachineKit.Changes

/-! Absolute bounds for scalar expressions that are capped by another
observation, and fixed bounds obtained from nonincreasing observations. -/

namespace MachineKit.Control
open Layout

variable {A : Type} [Layout A] {u : A → A} {f g : A → Nat}

namespace FixedBound

/-- A scalar pointwise below a fixed observation shares its bound. -/
def of_le (b : FixedBound u g) (h : ∀ x, f x ≤ g x) : FixedBound u f where
  bound := b.bound
  sound hm hs := SizeOK.nat_iff.mpr ((h _).trans_lt (SizeOK.nat_iff.mp (b.sound hm hs)))

def minRight (f : A → Nat) (b : FixedBound u g) :
    FixedBound u (fun x => Nat.min (f x) (g x)) :=
  b.of_le (fun _ => min_le_right _ _)

def minLeft (a : FixedBound u f) (g : A → Nat) :
    FixedBound u (fun x => Nat.min (f x) (g x)) :=
  a.of_le (fun _ => min_le_left _ _)

/-- Both the list's elements and the fallback admit fixed bounds. -/
def getD {f : A → List Nat} (a : FixedBound u f) (i : A → Nat)
    (b : FixedBound u g) : FixedBound u (fun x => ((f x)[i x]?).getD (g x)) where
  bound := a.bound.join b.bound
  sound := by
    intro m x hm h
    cases he : (f x)[i x]? with
    | none =>
      have hs := (b.sound hm h).widen
        (show b.bound.eval m 1 ≤ (a.bound.join b.bound).eval m 1 from le_max_right _ _)
      simpa [he] using hs
    | some v =>
      have hs := ((a.get i).sound hm h).widen
        (show a.bound.eval m 1 ≤ (a.bound.join b.bound).eval m 1 from le_max_left _ _)
      simpa [he] using hs

end FixedBound

namespace Source

theorem max (s : Source f) (t : Source g) : Source (fun x => Nat.max (f x) (g x)) :=
  ⟨fun h => SizeOK.nat_iff.mpr
    (max_lt (SizeOK.nat_iff.mp (s.sound h)) (SizeOK.nat_iff.mp (t.sound h)))⟩

/-- A source scalar that never increases in one update remains bounded
by the initial cap throughout iteration. -/
def fixedNonincreasing (u : A → A) (s : Source f)
    (h : ∀ x, f (u x) ≤ f x) : FixedBound u f :=
  s.stable (fun _ hs => SizeOK.nat_iff.mpr ((h _).trans_lt (SizeOK.nat_iff.mp hs)))

/-- An observation may increase up to an unchanged source scalar.
The maximum of the two is nonincreasing, giving a fixed bound for the
first observation. -/
def fixedBelow (u : A → A) (s : Source f) (t : Source g)
    (hg : ∀ x, g (u x) = g x)
    (h : ∀ x, f (u x) ≤ Nat.max (f x) (g x)) : FixedBound u f :=
  let b := fixedNonincreasing u (s.max t) (fun x =>
    max_le (h x) (by rw [hg x]; exact le_max_right _ _))
  b.of_le (fun _ => le_max_left _ _)

end Source
end MachineKit.Control
