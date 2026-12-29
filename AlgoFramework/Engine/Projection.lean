import Engine.Expansion
import Engine.KernelMap

/-! A concrete kernel can retain private state across calls. Its input
and output projections identify the corresponding public values. -/

namespace Engine.Kernel

structure Projection {A B X Y : Type} (read : X → A) (out : Y → B)
    (p : Kernel A B) (q : Kernel X Y) (c : Nat) : Prop where
  run : ∀ {x y k}, p.run (read x) y k →
    ∃ z j, q.run x z j ∧ out z = y ∧ j ≤ c * k

namespace Projection
variable {A B C X Y Z : Type} {read : X → A} {out : Y → B}
  {p : Kernel A B} {q : Kernel X Y} {c d : Nat}

theorem action (read : X → A) (out : Y → B) (f : A → B) (g : X → Y)
    (h : ∀ x, out (g x) = f (read x)) :
    Projection read out (act f) (act g) 1 where
  run := by
    intro x y k hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨g x, 1, ⟨rfl, rfl⟩, h x, by simp⟩

theorem ofExpansion {q : Kernel A B} (h : Expansion p q c) :
    Projection id id p q c where
  run := by
    intro x y k hp
    obtain ⟨j, hq, hj⟩ := h.run x y k hp
    exact ⟨y, j, hq, rfl, hj⟩

theorem refl (p : Kernel A B) : Projection id id p p 1 :=
  ofExpansion (Expansion.refl p)

theorem thenDo {view : Z → C} {r : Kernel B C} {s : Kernel Y Z}
    (h : Projection read out p q c) (next : Projection out view r s d) :
    Projection read view (p.thenDo r) (q.thenDo s) (max c d) where
  run := by
    intro x z k hp
    obtain ⟨y, i, j, hleft, hright, rfl⟩ := hp
    obtain ⟨mid, i', hq, hm, hi⟩ := h.run hleft
    obtain ⟨last, j', hs, hl, hj⟩ := next.run (hm ▸ hright)
    refine ⟨last, i' + j', ⟨mid, i', j', hq, hs, rfl⟩, hl, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (Nat.le_trans hi (Nat.mul_le_mul_right i (Nat.le_max_left _ _)))
      (Nat.le_trans hj (Nat.mul_le_mul_right j (Nat.le_max_right _ _)))

/-- The final public projection may be supplied by the caller of the
concrete kernel, so the concrete kernel needs no extra action. -/
theorem map (h : Projection read out p q c) (f : B → C) :
    Projection read (fun y => f (out y)) (p.map f) q c where
  run := by
    intro x z k hp
    obtain ⟨y, i, j, hr, hf, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨v, n, hq, hv, hn⟩ := h.run hr
    exact ⟨v, n, hq, congrArg f hv, Nat.le_trans hn (Nat.mul_le_mul_left c (Nat.le_add_right _ _))⟩

theorem trans {U V : Type} {read' : U → X} {out' : V → Y} {r : Kernel U V}
    (h : Projection read out p q c) (next : Projection read' out' q r d) :
    Projection (fun x => read (read' x)) (fun y => out (out' y)) p r (c * d) where
  run := by
    intro x y k hp
    obtain ⟨mid, i, hq, hm, hi⟩ := h.run hp
    obtain ⟨last, j, hr, hl, hj⟩ := next.run hq
    refine ⟨last, j, hr, (congrArg out hl).trans hm, ?_⟩
    calc
      j ≤ d * i := hj
      _ ≤ d * (c * k) := Nat.mul_le_mul_left d hi
      _ = (c * d) * k := by rw [← Nat.mul_assoc, Nat.mul_comm d c]

theorem branch {r : Kernel A B} {s : Kernel X Y}
    (h : Projection read out p q c) (next : Projection read out r s d) (g : A → Prop) :
    Projection read out (branch g p r) (branch (fun x => g (read x)) q s)
      (max 1 (max c d)) where
  run := by
    intro x y k hp
    have hguard : 1 ≤ max 1 (max c d) := Nat.le_max_left _ _
    have hc : c ≤ max 1 (max c d) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hd : d ≤ max 1 (max c d) :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    rcases hp with ⟨hg, i, hp, rfl⟩ | ⟨hg, i, hr, rfl⟩
    · obtain ⟨z, j, hq, hz, hj⟩ := h.run hp
      refine ⟨z, 1 + j, Or.inl ⟨hg, j, hq, rfl⟩, hz, ?_⟩
      have hbound := Nat.le_trans hj (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · obtain ⟨z, j, hs, hz, hj⟩ := next.run hr
      refine ⟨z, 1 + j, Or.inr ⟨hg, j, hs, rfl⟩, hz, ?_⟩
      have hbound := Nat.le_trans hj (Nat.mul_le_mul_right i hd)
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem loop {p : Kernel A A} {q : Kernel X X}
    (h : Projection read read p q c) (g : A → Prop) :
    Projection read read (loop g p) (loop (fun x => g (read x)) q) (max 1 c) where
  run := by
    intro x y k hp
    change Repeat g p (read x) y k at hp
    generalize he : read x = a at hp
    have hc : c ≤ max 1 c := Nat.le_max_right _ _
    have hg : 1 ≤ max 1 c := Nat.le_max_left _ _
    induction hp generalizing x with
    | @stop a hf =>
      exact ⟨x, 1, Repeat.stop (by simpa [he] using hf), he, by simpa using hg⟩
    | @step a b z i j ht hb htail ih =>
      obtain ⟨mid, i', hq, hm, hi⟩ := h.run (x := x) (show p.run (read x) b i by rwa [he])
      obtain ⟨last, j', hr, hl, hj⟩ := ih hm
      refine ⟨last, 1 + i' + j', Repeat.step (by simpa [he] using ht) hq hr, hl, ?_⟩
      have hbound := Nat.le_trans hi (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

theorem first (h : Projection read out p q c) (H : Type) :
    Projection (fun x : X × H => (read x.1, x.2)) (fun y : Y × H => (out y.1, y.2))
      (p.first H) (q.first H) c where
  run := by
    intro x y k hp
    obtain ⟨z, j, hq, hz, hj⟩ := h.run (x := x.1) hp.1
    exact ⟨(z, x.2), j, ⟨hq, rfl⟩, Prod.ext hz hp.2.symm, hj⟩

theorem second (h : Projection read out p q c) (H : Type) :
    Projection (fun x : H × X => (x.1, read x.2)) (fun y : H × Y => (y.1, out y.2))
      (p.second H) (q.second H) c where
  run := by
    intro x y k hp
    obtain ⟨z, j, hq, hz, hj⟩ := h.run (x := x.2) hp.1
    exact ⟨(x.1, z), j, ⟨hq, rfl⟩, Prod.ext hp.2.symm hz, hj⟩

theorem solves (h : Projection read out p q c) {P : A → B → Prop} {budget : A → Nat}
    (s : p.Solves P budget) :
    q.Solves (fun x y => P (read x) (out y)) (fun x => c * budget (read x)) := by
  intro x
  obtain ⟨y, k, hp, hy, hk⟩ := s (read x)
  obtain ⟨z, j, hq, hz, hj⟩ := h.run (x := x) hp
  refine ⟨z, j, hq, ?_, Nat.le_trans hj (Nat.mul_le_mul_left c hk)⟩
  change P (read x) (out z)
  rwa [hz]

/-- Execute a kernel on the public second component, preserving private
storage in the first component. -/
theorem secondHidden (p : Kernel A B) (Hidden : Type) :
    Projection (@Prod.snd Hidden A) (@Prod.snd Hidden B) p (p.second Hidden) 1 where
  run := by
    intro x y k hp
    exact ⟨(x.1, y), k, ⟨hp, rfl⟩, rfl, by simp⟩

theorem thenSecond {H : Type} {q : Kernel X (H × B)}
    (h : Projection read Prod.snd p q c) (r : Kernel B C) :
    Projection read Prod.snd (p.thenDo r) (q.thenDo (r.second H)) (max c 1) :=
  h.thenDo (secondHidden r H)

end Projection
end Engine.Kernel
