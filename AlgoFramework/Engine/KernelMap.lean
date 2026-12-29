import Engine.KernelLaws

/-! Ordinary input and output functions are actions in their own right.
The mathematical proof sees one step at either end. A compiler must
realize those functions before it may issue a time theorem. -/
namespace Engine.Kernel
variable {A B C D : Type} {p : Kernel A B} {P : A → B → Prop} {time : A → Nat}

def map (p : Kernel A B) (f : B → C) : Kernel A C := p.thenDo (act f)
def prepare (p : Kernel A B) (f : C → A) : Kernel C B := (act f).thenDo p

theorem solves_act (f : A → B) (valid : ∀ x, P x (f x)) :
    (act f).Solves P (fun _ => 1) :=
  fun x => meets_act f (valid x)

theorem Meets.map {x : A} {Q : B → Prop} {goal : C → Prop} {n : Nat}
    (h : p.Meets x Q n) (f : B → C) (post : ∀ y, Q y → goal (f y)) :
    (p.map f).Meets x goal (n + 1) :=
  h.thenDo fun y hy => meets_act f (post y hy)

theorem Meets.prepare {x : C} {Q : B → Prop} {n : Nat} (f : C → A)
    (h : p.Meets (f x) Q n) : (p.prepare f).Meets x Q (1 + n) :=
  (meets_act f (P := (· = f x)) (x := x) rfl).thenDo (by rintro _ rfl; exact h)

theorem Solves.map {goal : A → C → Prop} (h : p.Solves P time) (f : B → C)
    (post : ∀ x y, P x y → goal x (f y)) :
    (p.map f).Solves goal (fun x => time x + 1) :=
  fun x => (h x).map f (post x)

theorem Solves.prepare (h : p.Solves P time) (f : C → A) :
    (p.prepare f).Solves (fun x => P (f x)) (fun x => 1 + time (f x)) :=
  fun _ => Meets.prepare f (h _)

/-- A projection may be performed by the final encoder. This lemma
gives the precise postcondition it must satisfy, using the same budget. -/
theorem Solves.beforeMap {f : B → C} {goal : A → C → Prop}
    (h : (p.map f).Solves goal time) :
    p.Solves (fun x y => goal x (f y)) time := by
  intro x
  obtain ⟨_, _, ⟨y, k, _, run, ⟨rfl, rfl⟩, rfl⟩, good, le⟩ := h x
  exact ⟨y, k, run, good, by omega⟩

end Engine.Kernel
