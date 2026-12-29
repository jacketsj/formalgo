import Engine.Library.StoredProgram

/-! A pure preparation or observation can reuse a routine's existing
workspace. For stored procedures, both actions may also extend the store. -/

namespace Engine.Routine

variable {W X Y Z : Type}

/-- Prepare a routine's argument while retaining its existing scratch. -/
def prepare (p : Routine X Y) (f : W → X) : Routine W Y where
  Scratch := p.Scratch
  start := p.start
  run H := (p.run H).prepare (fun z => ((f z.1.1, z.1.2), z.2))

/-- Observe a routine's result while retaining its existing scratch. -/
def map (p : Routine X Y) (g : Y → Z) : Routine X Z where
  Scratch := p.Scratch
  start := p.start
  run H := (p.run H).map (fun z => ((g z.1.1, z.1.2), z.2))

variable {p : Routine X Y} {P : Y → Prop} {n : Nat}

theorem Meets.prepare {x : W} (f : W → X) (h : p.Meets (f x) P n) :
    (p.prepare f).Meets x P (1 + n) := by
  intro H data
  exact Kernel.Meets.prepare (x := ((x, data), p.start))
    (fun z => ((f z.1.1, z.1.2), z.2)) (h data)

theorem Meets.map {x : X} {goal : Z → Prop} (h : p.Meets x P n) (g : Y → Z)
    (post : ∀ y, P y → goal (g y)) : (p.map g).Meets x goal (n + 1) := by
  intro H data
  exact (h data).map (fun z => ((g z.1.1, z.1.2), z.2))
    (fun _ hy => ⟨post _ hy.1, hy.2⟩)

end Engine.Routine

namespace Engine.Stored.Program

open BinaryStore

variable {α A B C X Y Z : Type} {s : Stored α A X} {t : Stored α B Y}
  {u : Stored α C Z} {f : A → Charged B}

/-- Prepare a stored procedure's argument without introducing a new
workspace alongside its existing scratch. -/
def precompose {arg : C → A} (p : Program s t f) (input : Write u s arg) :
    Program u t (fun a => f (arg a)) where
  code := p.code.prepare (fun x => input.run x.1 x.2)
  factor := p.factor + 1
  ok := by
    intro x a hx
    obtain ⟨wf, ⟨left, ext⟩, rep⟩ := input.ok hx.1 hx.2
    have work := Routine.Meets.prepare (x := x) (fun x => input.run x.1 x.2)
      (p.ok ⟨wf, rep⟩)
    refine work.weaken ?_ ?_
    · rintro y ⟨hy, right, e⟩
      exact ⟨hy, left ++ right, by rw [e, ext, List.append_assoc]⟩
    · rw [Nat.add_mul]
      omega

/-- Observe a stored procedure's result by a final write, using the same
private workspace as the procedure itself. -/
def postcompose {g : B → C} (p : Program s t f) (output : Write t u g) :
    Program s u (fun a => (f a).map g) where
  code := p.code.map (fun x => output.run x.1 x.2)
  factor := p.factor + 1
  ok := by
    intro x a hx
    refine ((p.ok hx).map (fun x => output.run x.1 x.2) ?_).weaken (fun _ hy => hy) ?_
    · rintro y ⟨hy, left, ext⟩
      obtain ⟨wf, ⟨right, e⟩, rep⟩ := output.ok hy.1 hy.2
      exact ⟨⟨wf, rep⟩, left ++ right, by rw [e, ext, List.append_assoc]⟩
    · simp only [Charged.map_cost, Nat.add_mul, Nat.one_mul]
      omega

end Engine.Stored.Program
