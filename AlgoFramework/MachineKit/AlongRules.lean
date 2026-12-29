import MachineKit.Along
import MachineKit.QuoteChanges

/-! Size estimates for observations along repeated updates compose just as
fixed bounds do, with the elapsed iteration count available to every bound. -/
namespace MachineKit.Control
namespace Along

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {u : A → A}

def ofFixed {f : A → B} (h : FixedBound u f) : Along u f where
  bound := h.bound.once
  sound := by
    intro m x hm hs k
    have hi : Fixed u m (u^[k] x) := by
      induction k with
      | zero => exact Fixed.start hs
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.step
    exact h.sound hm hi

private theorem joint {f : A → B} {g : A → C} (a : Along u f) (b : Along u g)
    {m : Nat} {x : A} (hm : 1 < m) (hs : SizeOK m x) (k : Nat) :
    SizeOK ((a.bound.join b.bound).eval m k) (f (u^[k] x)) ∧
      SizeOK ((a.bound.join b.bound).eval m k) (g (u^[k] x)) :=
  ⟨(a.sound hm hs k).widen (le_max_left _ _), (b.sound hm hs k).widen (le_max_right _ _)⟩

def pair {f : A → B} {g : A → C} (a : Along u f) (b : Along u g) :
    Along u (fun x => (f x, g x)) where
  bound := a.bound.join b.bound
  sound hm hs k := SizeOK.pair_iff.mpr (joint a b hm hs k)

def fst {f : A → B × C} (a : Along u f) : Along u (fun x => (f x).1) where
  bound := a.bound
  sound hm hs k := (SizeOK.pair_iff.mp (a.sound hm hs k)).1

def snd {f : A → B × C} (a : Along u f) : Along u (fun x => (f x).2) where
  bound := a.bound
  sound hm hs k := (SizeOK.pair_iff.mp (a.sound hm hs k)).2

variable {f g : A → Nat}

def add (a : Along u f) (b : Along u g) : Along u (fun x => f x + g x) where
  bound := (a.bound.join b.bound).thenDo .plus
  sound hm hs k := by
    obtain ⟨hf, hg⟩ := joint a b hm hs k
    exact SizeOK.nat_iff.mpr (Nat.add_lt_add (SizeOK.nat_iff.mp hf) (SizeOK.nat_iff.mp hg))

def mul (a : Along u f) (b : Along u g) : Along u (fun x => f x * g x) where
  bound := (a.bound.join b.bound).thenDo .square
  sound := by
    intro m x hm hs k
    obtain ⟨hf, hg⟩ := joint a b hm hs k
    have ha := SizeOK.nat_iff.mp hf
    have hb := SizeOK.nat_iff.mp hg
    have hm' := (a.bound.join b.bound).covers m k
    have hmul := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)
    apply SizeOK.nat_iff.mpr
    change f (u^[k] x) * g (u^[k] x) < (a.bound.join b.bound).eval m k *
      (a.bound.join b.bound).eval m k + (a.bound.join b.bound).eval m k
    omega

def sub (a : Along u f) (g : A → Nat) : Along u (fun x => f x - g x) where
  bound := a.bound
  sound hm hs k :=
    SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp (a.sound hm hs k)))

def min (a : Along u f) (b : Along u g) : Along u (fun x => Nat.min (f x) (g x)) where
  bound := a.bound.join b.bound
  sound hm hs k :=
    SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp (joint a b hm hs k).1))

def max (a : Along u f) (b : Along u g) : Along u (fun x => Nat.max (f x) (g x)) where
  bound := a.bound.join b.bound
  sound hm hs k := by
    obtain ⟨hf, hg⟩ := joint a b hm hs k
    exact SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp hf) (SizeOK.nat_iff.mp hg))

def of_le (b : Along u g) (h : ∀ x, f x ≤ g x) : Along u f where
  bound := b.bound
  sound hm hs k := SizeOK.nat_iff.mpr ((h _).trans_lt (SizeOK.nat_iff.mp (b.sound hm hs k)))

def minLeft (a : Along u f) (g : A → Nat) : Along u (fun x => Nat.min (f x) (g x)) :=
  a.of_le (fun _ => min_le_left _ _)

def minRight (f : A → Nat) (b : Along u g) : Along u (fun x => Nat.min (f x) (g x)) :=
  b.of_le (fun _ => min_le_right _ _)

def choose {f g : A → B} (p : A → Prop) [DecidablePred p] (a : Along u f) (b : Along u g) :
    Along u (fun x => if p x then f x else g x) where
  bound := a.bound.join b.bound
  sound := by
    intro m x hm hs k
    obtain ⟨hf, hg⟩ := joint a b hm hs k
    by_cases hp : p (u^[k] x)
    · simpa [hp] using hf
    · simpa [hp] using hg

def size {f : A → List Nat} (a : Along u f) : Along u (fun x => (f x).length) where
  bound := a.bound
  sound hm hs k := SizeOK.nat_iff.mpr (SizeOK.list_iff.mp (a.sound hm hs k)).1

def get {f : A → List Nat} (a : Along u f) (i : A → Nat) :
    Along u (fun x => ((f x)[i x]?).getD 0) where
  bound := a.bound
  sound hm hs k :=
    SizeOK.get (a.sound hm hs k) ((Nat.zero_lt_of_lt hm).trans_le (a.bound.covers _ _))

def set {f : A → List Nat} (a : Along u f) (i : A → Nat) (b : Along u g) :
    Along u (fun x => (f x).set (i x) (g x)) where
  bound := a.bound.join b.bound
  sound hm hs k := by
    obtain ⟨hf, hg⟩ := joint a b hm hs k
    exact SizeOK.set hf hg

/-- An absolute polynomial bound also supplies an allowance above any
current field bound. -/
def asIncrement (field : A → B) {f : A → C} (h : Along u f) : Increment u field f where
  delta := h.bound
  sound hm hs k _ _ _ := (h.sound hm hs k).widen (Nat.le_add_left _ _)

end Along
end MachineKit.Control
