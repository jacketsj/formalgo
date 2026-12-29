import MachineKit.SizeLaws

/-! A compositional bound on additive growth. Source projections may be
read at the current cap. Observations preserved by the update retain their
original cap, and can therefore bound an increment independently of the
current state size. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {u : A → A}

/-- A source observation does not exceed the size of its input. -/
structure Source {A B : Type} [Layout A] [Layout B] (f : A → B) : Prop where
  sound : ∀ {n x}, SizeOK n x → SizeOK n (f x)

namespace Source

theorem root (A : Type) [Layout A] : Source (id : A → A) := ⟨id⟩

theorem fst {f : A → B × C} (s : Source f) : Source (fun x => (f x).1) :=
  ⟨fun h => (SizeOK.pair_iff.mp (s.sound h)).1⟩

theorem snd {f : A → B × C} (s : Source f) : Source (fun x => (f x).2) :=
  ⟨fun h => (SizeOK.pair_iff.mp (s.sound h)).2⟩

theorem size {f : A → List Nat} (a : Source f) : Source (fun x => (f x).length) :=
  ⟨fun h => SizeOK.nat_iff.mpr (SizeOK.list_iff.mp (a.sound h)).1⟩

theorem drop {f : A → List Nat} (a : Source f) (i : A → Nat) :
    Source (fun x => (f x).drop (i x)) :=
  ⟨fun h => SizeOK.drop (a.sound h) _⟩

end Source

/-- Any source whose size remains within every admissible cap retains its
initial cap over the evolving state. -/
def Fixed (u : A → A) (m : Nat) (x : A) : Prop :=
  1 < m → ∀ {B : Type} [Layout B] (f : A → B),
    (∀ {n x}, 1 < n → SizeOK n (f x) → SizeOK n (f (u x))) →
    (∀ {n x}, SizeOK n x → SizeOK n (f x)) → SizeOK m (f x)

namespace Fixed

theorem start {m : Nat} {x : A} (h : SizeOK m x) : Fixed u m x := by
  intro hm B _ f preserve sound
  exact sound h

theorem step {m : Nat} {x : A} (h : Fixed u m x) : Fixed u m (u x) := by
  intro hm B _ f preserve sound
  exact preserve hm (h hm f preserve sound)

end Fixed

/-- An observation whose absolute size depends only on the initial cap. -/
structure FixedBound {A B : Type} [Layout A] [Layout B] (u : A → A) (f : A → B) where
  bound : Envelope
  sound : ∀ {m x}, 1 < m → Fixed u m x → SizeOK (bound.eval m 1) (f x)

/-- An observation whose size grows by at most a function of the initial cap. -/
structure Change {A B : Type} [Layout A] [Layout B] (u : A → A) (f : A → B) where
  delta : Envelope
  sound : ∀ {m n x}, 1 < m → m ≤ n → SizeOK n x → Fixed u m x →
    SizeOK (n + delta.eval m 1) (f x)

/-- Bound an observation whose size cannot grow under one application of `u`. -/
def Source.stable {f : A → B} (a : Source f)
    (preserve : ∀ {n x}, 1 < n → SizeOK n (f x) → SizeOK n (f (u x))) :
    FixedBound u f where
  bound := .stable
  sound hm h := h hm f preserve a.sound

def Source.fixed {f : A → B} (a : Source f) (preserve : ∀ x, f (u x) = f x) :
    FixedBound u f :=
  a.stable (fun {_ x} _ h => by rw [preserve x]; exact h)

/-- A list can change its contents while preserving its length observation. -/
def Source.fixedSize (u : A → A) {f : A → List Nat} (a : Source f)
    (preserve : ∀ x, (f (u x)).length = (f x).length) :
    FixedBound u (fun x => (f x).length) :=
  a.size.fixed preserve

/-- If the update advances past the overwritten position, the unconsumed
suffix retains its original bound. This includes out-of-range reads. -/
def Source.fixedGetNext (u : A → A) {f : A → List Nat} (a : Source f) (i v : A → Nat)
    (store : ∀ x, f (u x) = (f x).set (i x) (v x)) (advance : ∀ x, i (u x) = i x + 1) :
    FixedBound u (fun x => ((f x)[i x]?).getD 0) :=
  let suffix := (a.drop i).stable (u := u) (by
    intro n x _ h
    rw [store x, advance x, List.drop_set_of_lt (Nat.lt_succ_self _)]
    simpa only [List.drop_drop] using SizeOK.drop h 1)
  { bound := suffix.bound
    sound := by
      intro m x hm h
      have hs := suffix.sound hm h
      have hz : 0 < suffix.bound.eval m 1 :=
        (Nat.zero_lt_of_lt hm).trans_le (suffix.bound.covers m 1)
      have hg := SizeOK.get (i := 0) hs hz
      simpa only [List.getElem?_drop, Nat.add_zero] using hg }

def Source.change {f : A → B} (a : Source f) : Change u f where
  delta := .stable
  sound _ _ h _ := (a.sound h).widen (Nat.le_add_right _ _)

namespace FixedBound

def literal (u : A → A) (n : Nat) : FixedBound u (fun _ => n) where
  bound := .linear n
  sound := by
    intro m x hm _
    apply SizeOK.nat_iff.mpr
    change n < m + n * 1
    omega

def change {f : A → B} (a : FixedBound u f) : Change u f where
  delta := a.bound
  sound hm _ _ h := (a.sound hm h).widen (Nat.le_add_left _ _)

private theorem joint {f : A → B} {g : A → C} (a : FixedBound u f) (b : FixedBound u g)
    {m : Nat} {x : A} (hm : 1 < m) (h : Fixed u m x) :
    SizeOK ((a.bound.join b.bound).eval m 1) (f x) ∧
      SizeOK ((a.bound.join b.bound).eval m 1) (g x) :=
  ⟨(a.sound hm h).widen (le_max_left _ _), (b.sound hm h).widen (le_max_right _ _)⟩

def pair {f : A → B} {g : A → C} (a : FixedBound u f) (b : FixedBound u g) :
    FixedBound u (fun x => (f x, g x)) where
  bound := a.bound.join b.bound
  sound hm h := SizeOK.pair_iff.mpr (joint a b hm h)

def set {f : A → List Nat} {v : A → Nat} (a : FixedBound u f) (i : A → Nat)
    (b : FixedBound u v) : FixedBound u (fun x => (f x).set (i x) (v x)) where
  bound := a.bound.join b.bound
  sound hm h := by
    obtain ⟨hl, hv⟩ := joint a b hm h
    exact SizeOK.set hl hv

variable {f g : A → Nat}

def add (a : FixedBound u f) (b : FixedBound u g) : FixedBound u (fun x => f x + g x) where
  bound := (a.bound.join b.bound).thenDo .plus
  sound hm h := by
    obtain ⟨hf, hg⟩ := joint a b hm h
    exact SizeOK.nat_iff.mpr (Nat.add_lt_add (SizeOK.nat_iff.mp hf) (SizeOK.nat_iff.mp hg))

def mul (a : FixedBound u f) (b : FixedBound u g) : FixedBound u (fun x => f x * g x) where
  bound := (a.bound.join b.bound).thenDo .square
  sound := by
    intro m x hm h
    obtain ⟨hf, hg⟩ := joint a b hm h
    have ha := SizeOK.nat_iff.mp hf
    have hb := SizeOK.nat_iff.mp hg
    have hm' := (a.bound.join b.bound).covers m 1
    have hmul := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)
    apply SizeOK.nat_iff.mpr
    change f x * g x < (a.bound.join b.bound).eval m 1 *
      (a.bound.join b.bound).eval m 1 + (a.bound.join b.bound).eval m 1
    omega

def sub (a : FixedBound u f) (g : A → Nat) : FixedBound u (fun x => f x - g x) where
  bound := a.bound
  sound hm h := SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp (a.sound hm h)))

def min (a : FixedBound u f) (b : FixedBound u g) :
    FixedBound u (fun x => min (f x) (g x)) where
  bound := a.bound.join b.bound
  sound hm h :=
    SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp (joint a b hm h).1))

def max (a : FixedBound u f) (b : FixedBound u g) :
    FixedBound u (fun x => max (f x) (g x)) where
  bound := a.bound.join b.bound
  sound hm h := by
    obtain ⟨hf, hg⟩ := joint a b hm h
    exact SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp hf) (SizeOK.nat_iff.mp hg))

def choose {f g : A → B} (p : A → Prop) [DecidablePred p]
    (a : FixedBound u f) (b : FixedBound u g) :
    FixedBound u (fun x => if p x then f x else g x) where
  bound := a.bound.join b.bound
  sound := by
    intro m x hm h
    obtain ⟨hf, hg⟩ := joint a b hm h
    by_cases hp : p x
    · simpa [hp] using hf
    · simpa [hp] using hg

def size {f : A → List Nat} (a : FixedBound u f) : FixedBound u (fun x => (f x).length) where
  bound := a.bound
  sound hm h := SizeOK.nat_iff.mpr (SizeOK.list_iff.mp (a.sound hm h)).1

def get {f : A → List Nat} (a : FixedBound u f) (i : A → Nat) :
    FixedBound u (fun x => ((f x)[i x]?).getD 0) where
  bound := a.bound
  sound hm h := SizeOK.get (a.sound hm h) ((Nat.zero_lt_of_lt hm).trans_le (a.bound.covers _ _))

end FixedBound

namespace Change

private theorem joint {f : A → B} {g : A → C} (a : Change u f) (b : Change u g)
    {m n : Nat} {x : A} (hm : 1 < m) (hle : m ≤ n) (hs : SizeOK n x) (h : Fixed u m x) :
    SizeOK (n + (a.delta.join b.delta).eval m 1) (f x) ∧
      SizeOK (n + (a.delta.join b.delta).eval m 1) (g x) :=
  ⟨(a.sound hm hle hs h).widen (Nat.add_le_add_left (le_max_left _ _) _),
   (b.sound hm hle hs h).widen (Nat.add_le_add_left (le_max_right _ _) _)⟩

def pair {f : A → B} {g : A → C} (a : Change u f) (b : Change u g) :
    Change u (fun x => (f x, g x)) where
  delta := a.delta.join b.delta
  sound hm hle hs h := SizeOK.pair_iff.mpr (joint a b hm hle hs h)

variable {f g : A → Nat}

def addFixed (a : Change u f) (b : FixedBound u g) : Change u (fun x => f x + g x) where
  delta := (a.delta.join b.bound).thenDo .plus
  sound := by
    intro m n x hm hle hs h
    have hf := SizeOK.nat_iff.mp (a.sound hm hle hs h)
    have hg := SizeOK.nat_iff.mp (b.sound hm h)
    have hl : a.delta.eval m 1 ≤ (a.delta.join b.bound).eval m 1 := le_max_left _ _
    have hr : b.bound.eval m 1 ≤ (a.delta.join b.bound).eval m 1 := le_max_right _ _
    apply SizeOK.nat_iff.mpr
    change f x + g x < n + ((a.delta.join b.bound).eval m 1 + (a.delta.join b.bound).eval m 1)
    omega

def sub (a : Change u f) (g : A → Nat) : Change u (fun x => f x - g x) where
  delta := a.delta
  sound hm hle hs h :=
    SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp (a.sound hm hle hs h)))

def min (a : Change u f) (b : Change u g) : Change u (fun x => min (f x) (g x)) where
  delta := a.delta.join b.delta
  sound hm hle hs h :=
    SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp (joint a b hm hle hs h).1))

def max (a : Change u f) (b : Change u g) : Change u (fun x => max (f x) (g x)) where
  delta := a.delta.join b.delta
  sound hm hle hs h := by
    obtain ⟨hf, hg⟩ := joint a b hm hle hs h
    exact SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp hf) (SizeOK.nat_iff.mp hg))

def choose {f g : A → B} (p : A → Prop) [DecidablePred p]
    (a : Change u f) (b : Change u g) : Change u (fun x => if p x then f x else g x) where
  delta := a.delta.join b.delta
  sound := by
    intro m n x hm hle hs h
    obtain ⟨hf, hg⟩ := joint a b hm hle hs h
    by_cases hp : p x
    · simpa [hp] using hf
    · simpa [hp] using hg

def size {f : A → List Nat} (a : Change u f) : Change u (fun x => (f x).length) where
  delta := a.delta
  sound hm hle hs h := SizeOK.nat_iff.mpr (SizeOK.list_iff.mp (a.sound hm hle hs h)).1

def get {f : A → List Nat} (a : Change u f) (i : A → Nat) :
    Change u (fun x => ((f x)[i x]?).getD 0) where
  delta := a.delta
  sound hm hle hs h := SizeOK.get (a.sound hm hle hs h) (by omega)

def set {f : A → List Nat} (a : Change u f) (i : A → Nat) (b : Change u g) :
    Change u (fun x => (f x).set (i x) (g x)) where
  delta := a.delta.join b.delta
  sound hm hle hs h := by
    obtain ⟨hf, hg⟩ := joint a b hm hle hs h
    exact SizeOK.set hf hg

/-- A bound on the increment of the complete update is a loop drift proof. -/
def drift (a : Change u u) : Drift (Kernel.act u) where
  invariant := Fixed u
  delta := a.delta
  start := Fixed.start
  step := by
    intro m n x y i hm hle hs h hr
    change y = u x ∧ i = 1 at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨a.sound hm hle hs h, h.step⟩

end Change

def FixedBound.addChange {f g : A → Nat} (a : FixedBound u f) (b : Change u g) :
    Change u (fun x => f x + g x) where
  delta := (b.addFixed a).delta
  sound hm hle hs h := by
    simpa only [Nat.add_comm (g _) (f _)] using (b.addFixed a).sound hm hle hs h

end MachineKit.Control
