import Engine.Expansion
import Engine.KernelMap

/-! A concrete representation may carry spare capacity. Each simulated run
consumes only its allotted reserve, preserving enough for subsequent calls. -/
namespace Engine

structure Reserve (A X : Type) where
  fits : Nat → A → X → Prop
  mono : ∀ {m n a x}, m ≤ n → fits n a x → fits m a x

namespace Reserve
variable {A B X Y : Type}

/-- Equality of public and concrete values, with no capacity constraint. -/
def same (A : Type) : Reserve A A where
  fits _ a x := x = a
  mono _ h := h

def prod (u : Reserve A X) (v : Reserve B Y) : Reserve (A × B) (X × Y) where
  fits n a x := u.fits n a.1 x.1 ∧ v.fits n a.2 x.2
  mono h hr := ⟨u.mono h hr.1, v.mono h hr.2⟩

/-- A concrete-to-public projection with no capacity constraint. -/
def ofRead (f : X → A) : Reserve A X where
  fits _ a x := f x = a
  mono _ h := h

end Reserve

namespace Kernel

/-- A concrete run consumes at most a fixed amount of reserve per public
unit of work and incurs a constant-factor increase in cost. -/
structure Buffered {A B X Y : Type} (src : Reserve A X) (dst : Reserve B Y)
    (p : Kernel A B) (q : Kernel X Y) (rate factor : Nat) : Prop where
  run : ∀ {a b x k n}, p.run a b k → src.fits (rate * k + n) a x →
    ∃ y j, q.run x y j ∧ dst.fits n b y ∧ j ≤ factor * k

namespace Buffered
variable {A B C X Y Z : Type} {src : Reserve A X} {dst : Reserve B Y}
  {p : Kernel A B} {q : Kernel X Y} {rate factor rate' factor' : Nat}

theorem action (src : Reserve A X) (dst : Reserve B Y) (f : A → B) (g : X → Y) (rate : Nat)
    (h : ∀ n a x, src.fits (rate + n) a x → dst.fits n (f a) (g x)) :
    Buffered src dst (act f) (act g) rate 1 where
  run := by
    intro a b x k n hr hs
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨g x, 1, ⟨rfl, rfl⟩, h n a x (by simpa using hs), by simp⟩

theorem ofExpansion {p q : Kernel A B} (h : Expansion p q factor) :
    Buffered (Reserve.same A) (Reserve.same B) p q 0 factor where
  run := by
    intro a b x k n hr hs
    change x = a at hs
    subst x
    obtain ⟨j, hq, hj⟩ := h.run a b k hr
    exact ⟨b, j, hq, rfl, hj⟩

theorem refl (p : Kernel A B) : Buffered (Reserve.same A) (Reserve.same B) p p 0 1 :=
  ofExpansion (Expansion.refl p)

theorem weaken (h : Buffered src dst p q rate factor) (hr : rate ≤ rate')
    (hf : factor ≤ factor') : Buffered src dst p q rate' factor' where
  run := by
    intro a b x k n hp hx
    obtain ⟨y, j, hq, hy, hj⟩ :=
      h.run hp (src.mono (Nat.add_le_add_right (Nat.mul_le_mul_right k hr) n) hx)
    exact ⟨y, j, hq, hy, Nat.le_trans hj (Nat.mul_le_mul_right k hf)⟩

/-- Split the initial reserve between the two runs, forwarding the second
run's reserve through the first. -/
theorem thenDo {mid : Reserve C Z} {r : Kernel B C} {s : Kernel Y Z}
    (h : Buffered src dst p q rate factor) (next : Buffered dst mid r s rate' factor') :
    Buffered src mid (p.thenDo r) (q.thenDo s) (max rate rate') (max factor factor') where
  run := by
    intro a c x k n hr hs
    obtain ⟨b, i, j, hp, hnext, rfl⟩ := hr
    let m := max rate rate'
    have hleft := h.weaken (Nat.le_max_left rate rate') (Nat.le_max_left factor factor')
    have hright := next.weaken (Nat.le_max_right rate rate') (Nat.le_max_right factor factor')
    rw [Nat.mul_add, Nat.add_assoc] at hs
    obtain ⟨v, i', hq, hv, hi⟩ := hleft.run (n := m * j + n) hp hs
    obtain ⟨y, j', hs, hy, hj⟩ := hright.run hnext hv
    exact ⟨y, i' + j', ⟨v, i', j', hq, hs, rfl⟩, hy,
      by rw [Nat.mul_add]; exact Nat.add_le_add hi hj⟩

theorem branch {r : Kernel A B} {s : Kernel X Y}
    (h : Buffered src dst p q rate factor) (next : Buffered src dst r s rate' factor')
    (g : A → Prop) (test : X → Prop) (agree : ∀ a x, src.fits 0 a x → (test x ↔ g a)) :
    Buffered src dst (Kernel.branch g p r) (Kernel.branch test q s)
      (max rate rate') (max 1 (max factor factor')) where
  run := by
    intro a b x k n hp hx
    have hg := agree a x (src.mono (Nat.zero_le _) hx)
    have hf : 1 ≤ max 1 (max factor factor') := Nat.le_max_left _ _
    have hleft := h.weaken (Nat.le_max_left rate rate')
      (Nat.le_trans (Nat.le_max_left factor factor') (Nat.le_max_right 1 (max factor factor')))
    have hright := next.weaken (Nat.le_max_right rate rate')
      (Nat.le_trans (Nat.le_max_right factor factor') (Nat.le_max_right 1 (max factor factor')))
    rcases hp with ⟨ht, i, hp, rfl⟩ | ⟨ht, i, hp, rfl⟩
    · have hs : src.fits (max rate rate' * i + n) a x := src.mono (by rw [Nat.mul_add]; omega) hx
      obtain ⟨y, j, hq, hy, hj⟩ := hleft.run hp hs
      exact ⟨y, 1 + j, Or.inl ⟨hg.mpr ht, j, hq, rfl⟩, hy,
        by rw [Nat.mul_add, Nat.mul_one]; omega⟩
    · have hs : src.fits (max rate rate' * i + n) a x := src.mono (by rw [Nat.mul_add]; omega) hx
      obtain ⟨y, j, hq, hy, hj⟩ := hright.run hp hs
      exact ⟨y, 1 + j, Or.inr ⟨fun hg' => ht (hg.mp hg'), j, hq, rfl⟩, hy,
        by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-- Every guard and body is simulated with the reserve remaining after the
preceding iterations. The public loop's finite run supplies the induction. -/
theorem loop {p : Kernel A A} {q : Kernel X X}
    (h : Buffered src src p q rate factor) (g : A → Prop) (test : X → Prop)
    (agree : ∀ a x, src.fits 0 a x → (test x ↔ g a)) :
    Buffered src src (Kernel.loop g p) (Kernel.loop test q) rate (max 1 factor) where
  run := by
    intro a b x k n hp hx
    change Repeat g p a b k at hp
    have hc : factor ≤ max 1 factor := Nat.le_max_right _ _
    have hg : 1 ≤ max 1 factor := Nat.le_max_left _ _
    induction hp generalizing x n with
    | @stop a ht =>
      have eq := agree a x (src.mono (Nat.zero_le _) hx)
      exact ⟨x, 1, Repeat.stop (fun ht' => ht (eq.mp ht')),
        src.mono (Nat.le_add_left _ _) hx, by simpa using hg⟩
    | @step a b z i j ht hb htail ih =>
      have eq := agree a x (src.mono (Nat.zero_le _) hx)
      have hs : src.fits (rate * i + (rate * j + n)) a x :=
        src.mono (by rw [Nat.mul_add, Nat.mul_add]; omega) hx
      obtain ⟨v, i', hq, hv, hi⟩ := h.run hb hs
      obtain ⟨y, j', hr, hy, hj⟩ := ih hv
      refine ⟨y, 1 + i' + j', Repeat.step (eq.mpr ht) hq hr, hy, ?_⟩
      have hi' := Nat.le_trans hi (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- A disjoint frame keeps its representation through the whole run. -/
theorem first {H T : Type} (h : Buffered src dst p q rate factor) (frame : Reserve H T) :
    Buffered (src.prod frame) (dst.prod frame) (p.first H) (q.first T) rate factor where
  run := by
    intro a b x k n hp hx
    obtain ⟨y, j, hq, hy, hj⟩ := h.run hp.1 hx.1
    exact ⟨(y, x.2), j, ⟨hq, rfl⟩,
      ⟨hy, hp.2 ▸ frame.mono (Nat.le_add_left _ _) hx.2⟩, hj⟩

theorem second {H T : Type} (h : Buffered src dst p q rate factor) (frame : Reserve H T) :
    Buffered (frame.prod src) (frame.prod dst) (p.second H) (q.second T) rate factor where
  run := by
    intro a b x k n hp hx
    obtain ⟨y, j, hq, hy, hj⟩ := h.run hp.1 hx.2
    exact ⟨(x.1, y), j, ⟨hq, rfl⟩,
      ⟨hp.2 ▸ frame.mono (Nat.le_add_left _ _) hx.1, hy⟩, hj⟩

end Buffered
end Kernel
end Engine
