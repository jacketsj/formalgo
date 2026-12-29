import Engine.Projection
import Engine.Call
import Engine.Promise

/-! A relation identifies meaningful concrete representations. A
successful public run can be realized on each related input, with a
related result and a uniform multiplicative work bound. -/
namespace Engine.Kernel

structure Refinement {A B X Y : Type} (input : X → A → Prop) (output : Y → B → Prop)
    (p : Kernel A B) (q : Kernel X Y) (c : Nat) : Prop where
  run : ∀ {x a b k}, input x a → p.run a b k →
    ∃ y j, q.run x y j ∧ output y b ∧ j ≤ c * k

namespace Refinement

variable {A B C X Y Z : Type} {input : X → A → Prop} {output : Y → B → Prop}
  {p : Kernel A B} {q : Kernel X Y} {c d : Nat}

theorem ofExpansion {p q : Kernel A B} (h : Expansion p q c) :
    Refinement Eq Eq p q c where
  run := by
    rintro x a b k rfl hp
    obtain ⟨j, hq, hj⟩ := h.run x b k hp
    exact ⟨b, j, hq, rfl, hj⟩

theorem refl (p : Kernel A B) : Refinement Eq Eq p p 1 :=
  ofExpansion (Expansion.refl p)

theorem ofProjection {read : X → A} {out : Y → B} (h : Projection read out p q c) :
    Refinement (fun x a => read x = a) (fun y b => out y = b) p q c where
  run := by
    intro x a b k hx hp
    rw [← hx] at hp
    exact h.run hp

theorem action (input : X → A → Prop) (output : Y → B → Prop)
    (f : A → B) (g : X → Y) (related : ∀ x a, input x a → output (g x) (f a)) :
    Refinement input output (act f) (act g) 1 where
  run := by
    rintro x a _ _ hx ⟨rfl, rfl⟩
    exact ⟨g x, 1, ⟨rfl, rfl⟩, related x a hx, by simp⟩

/-- An arbitrary concrete implementation can refine a priced mathematical
call by a local specification on related inputs. -/
theorem ofCall (input : X → A → Prop) (output : Y → B → Prop)
    (f : A → B) (time : A → Nat) (q : Kernel X Y) (c : Nat)
    (cert : ∀ x a, input x a → q.Meets x (fun y => output y (f a)) (c * (time a + 1))) :
    Refinement input output (Kernel.call f time) q c where
  run := by
    rintro x a _ _ hx ⟨rfl, rfl⟩
    exact cert x a hx

theorem call (input : X → A → Prop) (output : Y → B → Prop)
    (f : A → B) (time : A → Nat) (g : X → Y) (price : X → Nat) (c : Nat)
    (related : ∀ x a, input x a → output (g x) (f a))
    (paid : ∀ x a, input x a → price x + 1 ≤ c * (time a + 1)) :
    Refinement input output (Kernel.call f time) (Kernel.call g price) c :=
  ofCall input output f time (Kernel.call g price) c (fun x a hx =>
    ⟨g x, price x + 1, call_run g price x, related x a hx, paid x a hx⟩)

theorem callAction (input : X → A → Prop) (output : Y → B → Prop)
    (f : A → B) (time : A → Nat) (g : X → Y)
    (related : ∀ x a, input x a → output (g x) (f a)) :
    Refinement input output (Kernel.call f time) (act g) 1 :=
  ofCall input output f time (act g) 1 (fun x a hx =>
    ⟨g x, 1, ⟨rfl, rfl⟩, related x a hx, by simp⟩)

/-- Restrict the admissible representations, forget output facts, or
enlarge the work allowance. -/
theorem adapt {input' : X → A → Prop} {output' : Y → B → Prop}
    (h : Refinement input output p q c)
    (pre : ∀ x a, input' x a → input x a) (post : ∀ y b, output y b → output' y b)
    (le : c ≤ d) : Refinement input' output' p q d where
  run := by
    intro x a b k hx hp
    obtain ⟨y, j, hq, hy, hj⟩ := h.run (pre x a hx) hp
    exact ⟨y, j, hq, post y b hy, Nat.le_trans hj (Nat.mul_le_mul_right k le)⟩

theorem thenDo {view : Z → C → Prop} {r : Kernel B C} {s : Kernel Y Z}
    (h : Refinement input output p q c) (next : Refinement output view r s d) :
    Refinement input view (p.thenDo r) (q.thenDo s) (max c d) where
  run := by
    intro x a z k hx hp
    obtain ⟨b, i, j, hl, hr, rfl⟩ := hp
    obtain ⟨mid, i', hq, hm, hi⟩ := h.run hx hl
    obtain ⟨y, j', hs, hy, hj⟩ := next.run hm hr
    refine ⟨y, i' + j', ⟨mid, i', j', hq, hs, rfl⟩, hy, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (Nat.le_trans hi (Nat.mul_le_mul_right i (Nat.le_max_left _ _)))
      (Nat.le_trans hj (Nat.mul_le_mul_right j (Nat.le_max_right _ _)))

/-- Compose successive representation changes, retaining witnesses for the
intermediate representation only in the proof. -/
theorem trans {U V : Type} {in' : U → X → Prop} {out' : V → Y → Prop}
    {r : Kernel U V} (h : Refinement input output p q c) (next : Refinement in' out' q r d) :
    Refinement (fun u a => ∃ x, in' u x ∧ input x a)
      (fun v b => ∃ y, out' v y ∧ output y b) p r (c * d) where
  run := by
    rintro u a b k ⟨x, hu, hx⟩ hp
    obtain ⟨y, j, hq, hy, hj⟩ := h.run hx hp
    obtain ⟨v, i, hr, hv, hi⟩ := next.run hu hq
    refine ⟨v, i, hr, ⟨y, hv, hy⟩, ?_⟩
    calc
      i ≤ d * j := hi
      _ ≤ d * (c * k) := Nat.mul_le_mul_left d hj
      _ = (c * d) * k := by rw [← Nat.mul_assoc, Nat.mul_comm d c]

theorem branch {r : Kernel A B} {s : Kernel X Y}
    (h : Refinement input output p q c) (next : Refinement input output r s d)
    (g : A → Prop) (test : X → Prop) (agree : ∀ x a, input x a → (test x ↔ g a)) :
    Refinement input output (Kernel.branch g p r) (Kernel.branch test q s)
      (max 1 (max c d)) where
  run := by
    intro x a b k hx hp
    have hg := agree x a hx
    have hg' : 1 ≤ max 1 (max c d) := Nat.le_max_left _ _
    have hc : c ≤ max 1 (max c d) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hd : d ≤ max 1 (max c d) :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    rcases hp with ⟨ht, i, hp, rfl⟩ | ⟨ht, i, hp, rfl⟩
    · obtain ⟨y, j, hq, hy, hj⟩ := h.run hx hp
      refine ⟨y, 1 + j, Or.inl ⟨hg.mpr ht, j, hq, rfl⟩, hy, ?_⟩
      have hbound := Nat.le_trans hj (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · obtain ⟨y, j, hq, hy, hj⟩ := next.run hx hp
      refine ⟨y, 1 + j, Or.inr ⟨fun h' => ht (hg.mp h'), j, hq, rfl⟩, hy, ?_⟩
      have hbound := Nat.le_trans hj (Nat.mul_le_mul_right i hd)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- A loop body may assume the guard as well as the representation
relation when it is called. -/
theorem loopOn {input : X → A → Prop} {p : Kernel A A} {q : Kernel X X}
    (g : A → Prop) (test : X → Prop)
    (h : Refinement (fun x a => input x a ∧ g a) input p q c)
    (agree : ∀ x a, input x a → (test x ↔ g a)) :
    Refinement input input (Kernel.loop g p) (Kernel.loop test q) (max 1 c) where
  run := by
    intro x a b k hx hp
    change Repeat g p a b k at hp
    have hc : c ≤ max 1 c := Nat.le_max_right _ _
    have hg : 1 ≤ max 1 c := Nat.le_max_left _ _
    induction hp generalizing x with
    | @stop a hf =>
      exact ⟨x, 1, Repeat.stop (fun ht => hf ((agree x a hx).mp ht)), hx, by simp⟩
    | @step a b z i j ht hb htail ih =>
      obtain ⟨mid, i', hq, hm, hi⟩ := h.run ⟨hx, ht⟩ hb
      obtain ⟨last, j', hr, hl, hj⟩ := ih hm
      refine ⟨last, 1 + i' + j', Repeat.step ((agree x a hx).mpr ht) hq hr, hl, ?_⟩
      have hbound := Nat.le_trans hi (Nat.mul_le_mul_right i hc)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

theorem loop {input : X → A → Prop} {p : Kernel A A} {q : Kernel X X}
    (h : Refinement input input p q c) (g : A → Prop) (test : X → Prop)
    (agree : ∀ x a, input x a → (test x ↔ g a)) :
    Refinement input input (Kernel.loop g p) (Kernel.loop test q) (max 1 c) :=
  loopOn g test (h.adapt (fun _ _ hx => hx.1) (fun _ _ hy => hy) le_rfl) agree

/-- Preserve an arbitrary related frame during the call. -/
theorem first {H T : Type} (h : Refinement input output p q c) (frame : T → H → Prop) :
    Refinement (fun x a => input x.1 a.1 ∧ frame x.2 a.2)
      (fun y b => output y.1 b.1 ∧ frame y.2 b.2) (p.first H) (q.first T) c where
  run := by
    intro x a b k hx hp
    obtain ⟨y, j, hq, hy, hj⟩ := h.run hx.1 hp.1
    exact ⟨(y, x.2), j, ⟨hq, rfl⟩, ⟨hy, hp.2 ▸ hx.2⟩, hj⟩

theorem second {H T : Type} (h : Refinement input output p q c) (frame : T → H → Prop) :
    Refinement (fun x a => frame x.1 a.1 ∧ input x.2 a.2)
      (fun y b => frame y.1 b.1 ∧ output y.2 b.2) (p.second H) (q.second T) c where
  run := by
    intro x a b k hx hp
    obtain ⟨y, j, hq, hy, hj⟩ := h.run hx.2 hp.1
    exact ⟨(x.1, y), j, ⟨hq, rfl⟩, ⟨hp.2 ▸ hx.1, hy⟩, hj⟩

/-- Transport a successful public run, retaining the related public
result as a logical witness. -/
theorem meets (h : Refinement input output p q c) {x : X} {a : A} {P : B → Prop} {n : Nat}
    (related : input x a) (source : p.Meets a P n) :
    q.Meets x (fun y => ∃ b, output y b ∧ P b) (c * n) := by
  obtain ⟨b, k, hp, hb, hk⟩ := source
  obtain ⟨y, j, hq, hy, hj⟩ := h.run related hp
  exact ⟨y, j, hq, ⟨b, hy, hb⟩, Nat.le_trans hj (Nat.mul_le_mul_left c hk)⟩

theorem expansion {p q : Kernel A B} (h : Refinement Eq Eq p q c) : Expansion p q c where
  run := by
    intro x y k hp
    obtain ⟨z, j, hq, rfl, hj⟩ := h.run rfl hp
    exact ⟨j, hq, hj⟩

theorem solves {p q : Kernel A B} (h : Refinement Eq Eq p q c)
    {goal : A → B → Prop} {time : A → Nat} (source : p.Solves goal time) :
    q.Solves goal (fun x => c * time x) :=
  h.expansion.solves source

theorem runsFor {p q : Kernel A B} (h : Refinement Eq Eq p q c)
    {valid : A → Prop} {goal : A → B → Prop} {time : A → Nat}
    (source : p.RunsFor valid goal time) : q.RunsFor valid goal time := by
  obtain ⟨K, hk⟩ := source
  refine ⟨c * K, fun x a ha => ?_⟩
  simpa only [Nat.mul_assoc] using h.expansion.meets (hk x a ha)

end Refinement
end Engine.Kernel
