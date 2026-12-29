import Engine.KernelMap

/-! A routine has its own reusable workspace. Its local specification is
uniform in the caller's retained data. Composing routines gives each
routine a fixed part of the shared workspace. -/

namespace Engine

structure Routine (X Y : Type) where
  Scratch : Type
  start : Scratch
  run : ∀ H : Type, Kernel ((X × H) × Scratch) ((Y × H) × Scratch)

namespace Routine

variable {X Y Z : Type}

/-- A successful routine run preserves the caller's data and returns its
private workspace to its initial state. -/
def Meets (p : Routine X Y) (x : X) (P : Y → Prop) (n : Nat) : Prop :=
  ∀ ⦃H : Type⦄ (h : H), (p.run H).Meets ((x, h), p.start)
    (fun z => P z.1.1 ∧ z.1.2 = h ∧ z.2 = p.start) n

/-- A pure action uses a single unused scratch cell. -/
def act (f : X → Y) : Routine X Y where
  Scratch := Nat
  start := 0
  run _ := Kernel.act (fun s => ((f s.1.1, s.1.2), s.2))

private def runLeft (p : Routine X Y) (H S : Type) :
    Kernel ((X × H) × (p.Scratch × S)) ((Y × H) × (p.Scratch × S)) :=
  (((p.run H).first S).prepare (fun s => ((s.1, s.2.1), s.2.2))).map
    (fun s => (s.1.1, (s.1.2, s.2)))

private def runRight (q : Routine X Y) (H S : Type) :
    Kernel ((X × H) × (S × q.Scratch)) ((Y × H) × (S × q.Scratch)) :=
  ((q.run (H × S)).prepare (fun s => ((s.1.1, (s.1.2, s.2.1)), s.2.2))).map
    (fun s => ((s.1.1, s.1.2.1), (s.1.2.2, s.2)))

/-- Sequential composition reuses both private workspaces in a fixed order. -/
def thenDo (p : Routine X Y) (q : Routine Y Z) : Routine X Z where
  Scratch := p.Scratch × q.Scratch
  start := (p.start, q.start)
  run H := (runLeft p H q.Scratch).thenDo (runRight q H p.Scratch)

/-- Both branches have a fixed private workspace, and only the chosen
branch executes. -/
def branch (g : X → Prop) (p q : Routine X Y) : Routine X Y where
  Scratch := p.Scratch × q.Scratch
  start := (p.start, q.start)
  run H := Kernel.branch (fun s => g s.1.1)
    (runLeft p H q.Scratch) (runRight q H p.Scratch)

variable {p q : Routine X Y} {x : X} {P Q : Y → Prop} {n m : Nat}

theorem Meets.weaken (h : p.Meets x P n) (post : ∀ y, P y → Q y) (bound : n ≤ m) :
    p.Meets x Q m := by
  intro H data
  exact (h data).weaken (fun _ hy => ⟨post _ hy.1, hy.2⟩) bound

theorem meets_act (f : X → Y) (h : P (f x)) : (act f).Meets x P 1 := by
  intro H data
  exact Kernel.meets_act _ ⟨h, rfl, rfl⟩

private theorem meets_runLeft (h : p.Meets x P n) {H S : Type} (data : H) (s : S) :
    (runLeft p H S).Meets ((x, data), (p.start, s))
      (fun z => P z.1.1 ∧ z.1.2 = data ∧ z.2 = (p.start, s)) (n + 2) := by
  have work := ((h data).first s).prepare (x := ((x, data), (p.start, s)))
    (fun z : (X × H) × (p.Scratch × S) => ((z.1, z.2.1), z.2.2))
  exact (work.map (fun z => (z.1.1, (z.1.2, z.2))) (fun _ hz =>
    ⟨hz.1.1, hz.1.2.1, Prod.ext hz.1.2.2 hz.2⟩)).weaken (fun _ hz => hz) (by omega)

private theorem meets_runRight (h : p.Meets x P n) {H S : Type} (data : H) (s : S) :
    (runRight p H S).Meets ((x, data), (s, p.start))
      (fun z => P z.1.1 ∧ z.1.2 = data ∧ z.2 = (s, p.start)) (n + 2) := by
  have work := (h (data, s)).prepare (x := ((x, data), (s, p.start)))
    (fun z : (X × H) × (S × p.Scratch) => ((z.1.1, (z.1.2, z.2.1)), z.2.2))
  exact (work.map (fun z => ((z.1.1, z.1.2.1), (z.1.2.2, z.2))) (fun _ hz =>
    ⟨hz.1, congrArg Prod.fst hz.2.1, Prod.ext (congrArg Prod.snd hz.2.1) hz.2.2⟩)).weaken
    (fun _ hz => hz) (by omega)

theorem Meets.thenDo {r : Routine Y Z} {R : Z → Prop} (h : p.Meets x P n)
    (next : ∀ y, P y → r.Meets y R m) : (p.thenDo r).Meets x R (n + m + 4) := by
  intro H data
  have work := (meets_runLeft h data r.start).thenDo (r := runRight r H p.Scratch)
    (fun z hz => by
      rcases z with ⟨⟨y, data'⟩, s⟩
      obtain ⟨hy, hd, hs⟩ := hz
      change data' = data at hd
      change s = (p.start, r.start) at hs
      subst data'
      subst s
      exact meets_runRight (next y hy) data p.start)
  exact work.weaken (fun _ hy => hy) (by omega)

theorem Meets.branch_true {g : X → Prop} (h : p.Meets x P n) (hg : g x) :
    (branch g p q).Meets x P (n + 3) := by
  intro H data
  exact ((meets_runLeft h data q.start).branch_true (q := runRight q H p.Scratch)
    (g := fun s => g s.1.1) hg).weaken (fun _ hy => hy) (by omega)

theorem Meets.branch_false {g : X → Prop} (h : q.Meets x P n) (hg : ¬ g x) :
    (branch g p q).Meets x P (n + 3) := by
  intro H data
  exact ((meets_runRight h data p.start).branch_false (p := runLeft p H q.Scratch)
    (g := fun s => g s.1.1) hg).weaken (fun _ hy => hy) (by omega)

end Routine

end Engine
