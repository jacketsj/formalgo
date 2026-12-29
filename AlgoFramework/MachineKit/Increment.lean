import MachineKit.Along

/-! Compositional, one-step allowance proofs for expressions depending
on a chosen field and on other observations already bounded along
iteration. -/

namespace MachineKit.Control.Increment
variable {A B C D : Type} [Layout A] [Layout B] [Layout C] [Layout D]
  {u : A → A} {field : A → B}

/-- The current field itself fits with the stable allowance. -/
def self (u : A → A) (field : A → B) : Increment u field field where
  delta := .stable
  sound _ _ _ _ _ h := h.widen (Nat.le_add_right _ _)

private theorem joint {f : A → C} {g : A → D} (a : Increment u field f) (b : Increment u field g)
    {m n k : Nat} {x : A} (hm : 1 < m) (hx : SizeOK m x) (hle : m ≤ n)
    (h : SizeOK n (field (u^[k] x))) :
    SizeOK (n + (a.delta.join b.delta).eval m k) (f (u^[k] x)) ∧
      SizeOK (n + (a.delta.join b.delta).eval m k) (g (u^[k] x)) :=
  ⟨(a.sound hm hx k n hle h).widen (Nat.add_le_add_left (le_max_left _ _) _),
   (b.sound hm hx k n hle h).widen (Nat.add_le_add_left (le_max_right _ _) _)⟩

def pair {f : A → C} {g : A → D} (a : Increment u field f) (b : Increment u field g) :
    Increment u field (fun x => (f x, g x)) where
  delta := a.delta.join b.delta
  sound hm hx _ _ hle h := SizeOK.pair_iff.mpr (joint a b hm hx hle h)

def fst {f : A → C × D} (a : Increment u field f) :
    Increment u field (fun x => (f x).1) where
  delta := a.delta
  sound hm hx k n hle h := (SizeOK.pair_iff.mp (a.sound hm hx k n hle h)).1

def snd {f : A → C × D} (a : Increment u field f) :
    Increment u field (fun x => (f x).2) where
  delta := a.delta
  sound hm hx k n hle h := (SizeOK.pair_iff.mp (a.sound hm hx k n hle h)).2

variable {f g : A → Nat}

/-- Add an already bounded observation on the right, without charging
the current field's cap a second time. -/
def addRight (a : Increment u field f) (b : Along u g) :
    Increment u field (fun x => f x + g x) where
  delta := (a.delta.join b.bound).thenDo .plus
  sound := by
    intro m x hm hx k n hle h
    have hf := SizeOK.nat_iff.mp (a.sound hm hx k n hle h)
    have hg := SizeOK.nat_iff.mp (b.sound hm hx k)
    have hl : a.delta.eval m k ≤ (a.delta.join b.bound).eval m k := le_max_left _ _
    have hr : b.bound.eval m k ≤ (a.delta.join b.bound).eval m k := le_max_right _ _
    apply SizeOK.nat_iff.mpr
    change f (u^[k] x) + g (u^[k] x) <
      n + ((a.delta.join b.bound).eval m k + (a.delta.join b.bound).eval m k)
    omega

def addLeft (a : Along u f) (b : Increment u field g) :
    Increment u field (fun x => f x + g x) where
  delta := (b.addRight a).delta
  sound hm hx k n hle h := by
    simpa only [Nat.add_comm (g _) (f _)] using (b.addRight a).sound hm hx k n hle h

def min (a : Increment u field f) (b : Increment u field g) :
    Increment u field (fun x => Nat.min (f x) (g x)) where
  delta := a.delta.join b.delta
  sound hm hx _ _ hle h :=
    SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp (joint a b hm hx hle h).1))

def max (a : Increment u field f) (b : Increment u field g) :
    Increment u field (fun x => Nat.max (f x) (g x)) where
  delta := a.delta.join b.delta
  sound hm hx _ _ hle h := by
    obtain ⟨hf, hg⟩ := joint a b hm hx hle h
    exact SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp hf) (SizeOK.nat_iff.mp hg))

def sub (a : Increment u field f) (g : A → Nat) :
    Increment u field (fun x => f x - g x) where
  delta := a.delta
  sound hm hx k n hle h :=
    SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp (a.sound hm hx k n hle h)))

def choose {f g : A → C} (test : A → Prop) [DecidablePred test]
    (a : Increment u field f) (b : Increment u field g) :
    Increment u field (fun x => if test x then f x else g x) where
  delta := a.delta.join b.delta
  sound := by
    intro m x hm hx k n hle h
    obtain ⟨hf, hg⟩ := joint a b hm hx hle h
    by_cases ht : test (u^[k] x)
    · simpa [ht] using hf
    · simpa [ht] using hg

def size {f : A → List Nat} (a : Increment u field f) :
    Increment u field (fun x => (f x).length) where
  delta := a.delta
  sound hm hx k n hle h := SizeOK.nat_iff.mpr (SizeOK.list_iff.mp (a.sound hm hx k n hle h)).1

def get {f : A → List Nat} (a : Increment u field f) (i : A → Nat) :
    Increment u field (fun x => ((f x)[i x]?).getD 0) where
  delta := a.delta
  sound hm hx k n hle h := SizeOK.get (a.sound hm hx k n hle h) (by omega)

def set {f : A → List Nat} (a : Increment u field f) (i : A → Nat) (b : Increment u field g) :
    Increment u field (fun x => (f x).set (i x) (g x)) where
  delta := a.delta.join b.delta
  sound hm hx _ _ hle h := by
    obtain ⟨hf, hg⟩ := joint a b hm hx hle h
    exact SizeOK.set hf hg

end MachineKit.Control.Increment
