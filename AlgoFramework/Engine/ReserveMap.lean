import Engine.Reserve

/-! Compositional certificates for local expressions. Unlike execution
kernels, a pure observation may reuse its entire input reserve for each
component of a result. Only sequential changes add their reserve charges. -/
namespace Engine.Reserve

variable {A B C X Y Z : Type}

/-- A pair of mathematical and concrete expressions with a bounded reserve
charge and a related result. -/
structure Maps (u : Reserve A X) (v : Reserve B Y) (f : A → B) (g : X → Y)
    (rate : Nat) : Prop where
  run : ∀ n a x, u.fits (rate + n) a x → v.fits n (f a) (g x)

namespace Maps
variable {u : Reserve A X} {v : Reserve B Y} {w : Reserve C Z}
    {f : A → B} {g : X → Y} {h : A → C} {k : X → Z} {r s : Nat}

theorem root (u : Reserve A X) : Maps u u id id 0 :=
  ⟨fun _ _ _ hr => by simpa only [Nat.zero_add, id_eq] using hr⟩

theorem constant (u : Reserve A X) (b : B) : Maps u (Reserve.same B) (fun _ => b) (fun _ => b) 0 :=
  ⟨fun _ _ _ _ => rfl⟩

/-- Observe the first component of a product of reserve representations. -/
theorem fst {f : A → B × C} {g : X → Y × Z} (h : Maps u (v.prod w) f g r) :
    Maps u v (fun a => (f a).1) (fun x => (g x).1) r :=
  ⟨fun n a x hr => (h.run n a x hr).1⟩

theorem snd {f : A → B × C} {g : X → Y × Z} (h : Maps u (v.prod w) f g r) :
    Maps u w (fun a => (f a).2) (fun x => (g x).2) r :=
  ⟨fun n a x hr => (h.run n a x hr).2⟩

theorem fstSame {f : A → B × C} {g : X → B × C}
    (h : Maps u (Reserve.same (B × C)) f g r) :
    Maps u (Reserve.same B) (fun a => (f a).1) (fun x => (g x).1) r :=
  ⟨fun n a x hr => congrArg Prod.fst (h.run n a x hr)⟩

theorem sndSame {f : A → B × C} {g : X → B × C}
    (h : Maps u (Reserve.same (B × C)) f g r) :
    Maps u (Reserve.same C) (fun a => (f a).2) (fun x => (g x).2) r :=
  ⟨fun n a x hr => congrArg Prod.snd (h.run n a x hr)⟩

/-- Both observations may use the same input; the larger charge suffices. -/
theorem pair (left : Maps u v f g r) (right : Maps u w h k s) :
    Maps u (v.prod w) (fun a => (f a, h a)) (fun x => (g x, k x)) (max r s) := by
  constructor
  intro n a x hr
  exact ⟨left.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_left r s) n) hr),
    right.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_right r s) n) hr)⟩

/-- A pair of ordinary values can retain the ordinary representation. -/
theorem pairSame {g : X → B} {k : X → C}
    (left : Maps u (Reserve.same B) f g r) (right : Maps u (Reserve.same C) h k s) :
    Maps u (Reserve.same (B × C)) (fun a => (f a, h a)) (fun x => (g x, k x)) (max r s) := by
  constructor
  intro n a x hr
  exact Prod.ext (left.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_left r s) n) hr))
    (right.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_right r s) n) hr))

/-- An arbitrary pure operation on an ordinary observation adds no reserve. -/
theorem pure {g : X → B} (h : Maps u (Reserve.same B) f g r) (next : B → C) :
    Maps u (Reserve.same C) (fun a => next (f a)) (fun x => next (g x)) r :=
  ⟨fun n a x hr => congrArg next (h.run n a x hr)⟩

/-- Sequential transformations forward the reserve owed by their successor. -/
theorem thenDo {h : B → C} {k : Y → Z} (first : Maps u v f g r) (next : Maps v w h k s) :
    Maps u w (fun a => h (f a)) (fun x => k (g x)) (r + s) := by
  constructor
  intro n a x hr
  rw [Nat.add_assoc] at hr
  exact next.run n (f a) (g x) (first.run (s + n) a x hr)

theorem weaken (h : Maps u v f g r) (hr : r ≤ s) : Maps u v f g s :=
  ⟨fun n a x hx => h.run n a x (u.mono (Nat.add_le_add_right hr n) hx)⟩

/-- A certified expression is a buffered unit-work action. -/
theorem action (h : Maps u v f g r) :
    Kernel.Buffered u v (Kernel.act f) (Kernel.act g) r 1 :=
  Kernel.Buffered.action u v f g r h.run

/-- An ordinary zero-charge observation supplies an exact logical guard. -/
theorem guard {g : X → B} (h : Maps u (Reserve.same B) f g 0) (test : B → Prop) :
    ∀ a x, u.fits 0 a x → (test (g x) ↔ test (f a)) := by
  intro a x hr
  have he : g x = f a := h.run 0 a x hr
  rw [he]

/-- The selected expression uses its own reserve charge. A zero-charge
ordinary guard observes the same predicate on both representations. -/
theorem choose {testValue : A → B} {testView : X → B} {w : Reserve C Z}
    {left : A → C} {leftView : X → Z} {right : A → C} {rightView : X → Z}
    (h : Maps u (Reserve.same B) testValue testView 0) (test : B → Prop) [DecidablePred test]
    (yes : Maps u w left leftView r) (no : Maps u w right rightView s) :
    Maps u w (fun a => if test (testValue a) then left a else right a)
      (fun x => if test (testView x) then leftView x else rightView x) (max r s) := by
  constructor
  intro n a x hr
  have hagree := h.guard test a x (u.mono (Nat.zero_le _) hr)
  by_cases ha : test (testValue a)
  · have hx := hagree.mpr ha
    simpa only [if_pos ha, if_pos hx] using
      yes.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_left r s) n) hr)
  · have hx : ¬ test (testView x) := fun he => ha (hagree.mp he)
    simpa only [if_neg ha, if_neg hx] using
      no.run n a x (u.mono (Nat.add_le_add_right (Nat.le_max_right r s) n) hr)

end Maps
end Engine.Reserve
