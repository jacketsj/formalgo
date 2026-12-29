import Engine.Routine
import Engine.Charged
import Engine.Library.StoredExtension
import Engine.RecursionFrame

/-! # Interpreting charged functions under persistent storage

A function can retain its entire argument across a call. The representation
of every retained value stays valid because a call only extends the store.
The implementation's private workspace belongs to the routine and can be
reused at each request. No stored address occurs in a source function. -/

namespace Engine.Stored
open BinaryStore

/-- Realization of a logical operation. The uniform constant accounts for
the fixed number of primitive actions at each call site. -/
structure Program {α A B X Y : Type} (s : Stored α A X) (t : Stored α B Y)
    (f : A → Charged B) where
  code : Routine (Store α × X) (Store α × Y)
  factor : Nat
  ok : ∀ {x a}, StateRep s x a → code.Meets x
    (fun y => StateRep t y (f a).value ∧ ∃ rest, y.1 = x.1 ++ rest)
    (factor * ((f a).cost + 1))

namespace Program
variable {α A B C X Y Z : Type} {s : Stored α A X} {t : Stored α B Y} {u : Stored α C Z}
  {f : A → Charged B}

/-- All nonrecursive constructors and observations use the write interface.
A read is a write with empty extension. -/
def action {g : A → B} (p : Write s t g) : Program s t (fun a => .free (g a)) where
  code := Routine.act fun x => p.run x.1 x.2
  factor := 1
  ok h := by
    obtain ⟨wf,ext,rep⟩ := p.ok h.1 h.2
    exact Routine.meets_act _ ⟨⟨wf,rep⟩,ext⟩

/-- Run a recursive procedure, retaining all previously constructed data. -/
def recurse {F G : Type} [Inhabited A] [Inhabited F] [Inhabited B]
    [Inhabited X] [Inhabited G] [Inhabited Y]
    {frame : Stored α F G} {step : A → Decision A F B} {resume : F → B → B}
    {result : A → B} {rank : A → Nat}
    (p : DecisionCode s s frame t step)
    (q : Write (frame.prod t) t (fun z => resume z.1 z.2))
    (solved : (Recursion.ofDecision step resume).Solves (fun _ => True) result rank) :
    Program s t (fun a => .pay (rank a) (result a)) where
  code := {
    Scratch := List G
    start := []
    run H := ((p.physical q).carry H).planWithFrames
  }
  factor := 4
  ok := by
    intro x a h H data
    have work := (p.extending q solved h trivial).carry data
    refine work.weaken (fun _ hy => ⟨⟨hy.1.1, hy.1.2.2⟩, hy.2, hy.1.2.1⟩) ?_
    change 4 * rank a + 3 ≤ 4 * (rank a + 1)
    omega

/-- Copy a handle into the caller's retained context. Subtrees remain
shared regardless of how many times the continuation uses the argument. -/
private def retain (r : Routine (Store α × X) (Store α × Y)) :
    Routine (Store α × X) (Store α × X × Y) where
  Scratch := r.Scratch
  start := r.start
  run H :=
    ((r.run (X × H)).prepare (fun z => ((z.1.1, z.1.1.2, z.1.2),z.2))).map
      (fun z => (((z.1.1.1, z.1.2.1, z.1.1.2),z.1.2.2),z.2))

def keep (p : Program s t f) :
    Program s (s.prod t) (fun a => (f a).map (fun b => (a,b))) where
  code := retain p.code
  factor := p.factor + 2
  ok := by
    intro x a h H data
    have run := (p.ok h (x.2,data)).prepare (x := ((x,data),p.code.start))
      (fun z : ((Store α × X) × H) × p.code.Scratch =>
        ((z.1.1, z.1.1.2, z.1.2), z.2))
    refine (run.map (fun z => (((z.1.1.1, z.1.2.1, z.1.1.2),z.1.2.2),z.2))
      (fun z hz => ?_)).weaken (fun _ hv => hv) ?_
    · obtain ⟨⟨⟨wf, rep⟩, ⟨rest,ext⟩⟩, eq, empty⟩ := hz
      have old : s.rep z.1.1.1 z.1.2.1 a := by
        rw [eq,ext]
        exact s.extend h.2 rest
      exact ⟨⟨⟨wf, old, rep⟩, rest,ext⟩, congrArg Prod.snd eq, empty⟩
    · simp only [Charged.map_cost, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega

/-- Sequence dependent operations and account for the second price at
the first result. -/
def thenDo {g : B → Charged C} (p : Program s t f) (q : Program t u g) :
    Program s u (fun a => (f a).thenDo g) where
  code := p.code.thenDo q.code
  factor := p.factor + q.factor + 4
  ok := by
    intro x a h
    have run := (p.ok h).thenDo (r := q.code)
      (R := fun z => StateRep u z (g (f a).value).value ∧ ∃ rest, z.1 = x.1 ++ rest)
      (m := q.factor * ((g (f a).value).cost + 1)) (by
        rintro y ⟨hy, left, e⟩
        refine (q.ok hy).weaken ?_ le_rfl
        rintro z ⟨hz, right, e'⟩
        exact ⟨hz, left ++ right, by rw [e', e, List.append_assoc]⟩)
    refine run.weaken (fun _ hz => hz) ?_
    simp only [Charged.thenDo_cost, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- Bind a call result in an environment which may still use its input. -/
def bind {g : A × B → Charged C} (p : Program s t f) (q : Program (s.prod t) u g) :
    Program s u (fun a => (f a).thenDo (fun b => g (a,b))) :=
  p.keep.thenDo q

/-- A branch pays for the selected computation alone. -/
def branch {g : A → Bool} {k : A → Charged B} (test : Read s (plain α Bool) g)
    (p : Program s t f) (q : Program s t k) :
    Program s t (fun a => if g a then f a else k a) where
  code := Routine.branch (fun x => test.run x.1 x.2 = true) p.code q.code
  factor := max p.factor q.factor + 3
  ok := by
    intro x a h
    have eq : test.run x.1 x.2 = g a := test.ok h.1 h.2
    split
    · rename_i pos
      refine ((p.ok h).branch_true (q := q.code)
        (g := fun x => test.run x.1 x.2 = true) (eq.trans pos)).weaken (fun _ hy => hy) ?_
      have := Nat.mul_le_mul_right ((f a).cost + 1) (Nat.le_max_left p.factor q.factor)
      rw [Nat.add_mul]
      omega
    · rename_i neg
      refine ((q.ok h).branch_false (p := p.code)
        (g := fun x => test.run x.1 x.2 = true) (fun h => neg (eq.symm.trans h))).weaken
          (fun _ hy => hy) ?_
      have := Nat.mul_le_mul_right ((k a).cost + 1) (Nat.le_max_right p.factor q.factor)
      rw [Nat.add_mul]
      omega

end Program
end Engine.Stored
