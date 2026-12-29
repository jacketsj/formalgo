import Engine.ReserveMap

/-! Fixed storage requirements can be certified independently of work.
The represented execution has exactly the same work as the public run. -/

namespace Engine.Kernel

structure Capacity {A B X Y : Type} (src : Reserve A X) (dst : Reserve B Y)
    (p : Kernel A B) (q : Kernel X Y) (used : Nat) : Prop where
  run : ∀ {a b x k n}, p.run a b k → src.fits (used + n) a x →
    ∃ y, q.run x y k ∧ dst.fits n b y

namespace Capacity

variable {A B C X Y Z : Type} {src : Reserve A X} {dst : Reserve B Y}
  {p : Kernel A B} {q : Kernel X Y} {used used' : Nat}

theorem refl (p : Kernel A B) : Capacity (Reserve.same A) (Reserve.same B) p p 0 where
  run := by
    intro a b x k n hp hx
    change x = a at hx
    subst x
    exact ⟨b, hp, rfl⟩

theorem action {f : A → B} {g : X → Y} (h : Reserve.Maps src dst f g used) :
    Capacity src dst (act f) (act g) used where
  run := by
    intro a b x k n hp hx
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨g x, ⟨rfl, rfl⟩, h.run n a x hx⟩

/-- Forward the fixed reserve needed by the second operation through the first. -/
theorem thenDo {mid : Reserve C Z} {r : Kernel B C} {s : Kernel Y Z}
    (h : Capacity src dst p q used) (next : Capacity dst mid r s used') :
    Capacity src mid (p.thenDo r) (q.thenDo s) (used + used') where
  run := by
    intro a c x k n hp hx
    obtain ⟨b, i, j, hp, hr, rfl⟩ := hp
    rw [Nat.add_assoc] at hx
    obtain ⟨v, hq, hv⟩ := h.run (n := used' + n) hp hx
    obtain ⟨y, hs, hy⟩ := next.run hr hv
    exact ⟨y, ⟨v, i, j, hq, hs, rfl⟩, hy⟩

/-- A branch needs only the larger of its two fixed reserve allowances. -/
theorem branch {r : Kernel A B} {s : Kernel X Y}
    (h : Capacity src dst p q used) (next : Capacity src dst r s used')
    (g : A → Prop) (test : X → Prop) (agree : ∀ a x, src.fits 0 a x → (test x ↔ g a)) :
    Capacity src dst (Kernel.branch g p r) (Kernel.branch test q s) (max used used') where
  run := by
    intro a b x k n hp hx
    have hg := agree a x (src.mono (Nat.zero_le _) hx)
    rcases hp with ⟨ht, i, hp, rfl⟩ | ⟨ht, i, hp, rfl⟩
    · obtain ⟨y, hq, hy⟩ := h.run hp
        (src.mono (Nat.add_le_add_right (Nat.le_max_left used used') n) hx)
      exact ⟨y, Or.inl ⟨hg.mpr ht, i, hq, rfl⟩, hy⟩
    · obtain ⟨y, hs, hy⟩ := next.run hp
        (src.mono (Nat.add_le_add_right (Nat.le_max_right used used') n) hx)
      exact ⟨y, Or.inr ⟨fun ht' => ht (hg.mp ht'), i, hs, rfl⟩, hy⟩

/-- A body with zero net reserve consumption can repeat any number of times. -/
theorem loop {p : Kernel A A} {q : Kernel X X}
    (h : Capacity src src p q 0) (g : A → Prop) (test : X → Prop)
    (agree : ∀ a x, src.fits 0 a x → (test x ↔ g a)) :
    Capacity src src (Kernel.loop g p) (Kernel.loop test q) 0 where
  run := by
    intro a b x k n hp hx
    change Repeat g p a b k at hp
    induction hp generalizing x with
    | @stop a ht =>
      have hg := agree a x (src.mono (Nat.zero_le _) hx)
      exact ⟨x, Repeat.stop (fun ht' => ht (hg.mp ht')), by simpa only [Nat.zero_add] using hx⟩
    | @step a b z i j ht hb _ ih =>
      have hg := agree a x (src.mono (Nat.zero_le _) hx)
      obtain ⟨v, hq, hv⟩ := h.run hb hx
      obtain ⟨y, hr, hy⟩ := ih (by simpa only [Nat.zero_add] using hv)
      exact ⟨y, Repeat.step (hg.mpr ht) hq hr, hy⟩

/-- A disjoint frame retains its representation through the operation. -/
theorem first {H T : Type} (h : Capacity src dst p q used) (frame : Reserve H T) :
    Capacity (src.prod frame) (dst.prod frame) (p.first H) (q.first T) used where
  run := by
    intro a b x k n hp hx
    obtain ⟨y, hq, hy⟩ := h.run hp.1 hx.1
    exact ⟨(y, x.2), ⟨hq, rfl⟩, ⟨hy, hp.2 ▸ frame.mono (Nat.le_add_left _ _) hx.2⟩⟩

theorem second {H T : Type} (h : Capacity src dst p q used) (frame : Reserve H T) :
    Capacity (frame.prod src) (frame.prod dst) (p.second H) (q.second T) used where
  run := by
    intro a b x k n hp hx
    obtain ⟨y, hq, hy⟩ := h.run hp.1 hx.2
    exact ⟨(x.1, y), ⟨hq, rfl⟩, ⟨hp.2 ▸ frame.mono (Nat.le_add_left _ _) hx.1, hy⟩⟩

end Capacity
end Engine.Kernel
