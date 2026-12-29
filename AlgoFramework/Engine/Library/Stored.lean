import Engine.Library.BinaryStore

/-! Interpret mathematical values and functions using ordinary data and
persistent references into an append-only binary tree store. -/
namespace Engine

structure Stored (α A X : Type) where
  rep : BinaryStore.Store α → X → A → Prop
  extend : ∀ {rows x a}, rep rows x a → ∀ rest, rep (rows ++ rest) x a

namespace Stored

open BinaryStore
variable {α A B C X Y Z : Type}

def plain (α A : Type) : Stored α A A where
  rep _ x a := x = a
  extend h _ := h

def tree (α : Type) : Stored α (BinaryTree α) Nat where
  rep := BinaryStore.Rep
  extend := BinaryStore.Rep.extend

def prod (s : Stored α A X) (t : Stored α B Y) : Stored α (A × B) (X × Y) where
  rep rows x a := s.rep rows x.1 a.1 ∧ t.rep rows x.2 a.2
  extend h rest := ⟨s.extend h.1 rest, t.extend h.2 rest⟩

/-- A read interprets a pure function using the current table. -/
structure Read (s : Stored α A X) (t : Stored α B Y) (f : A → B) where
  run : Store α → X → Y
  ok : ∀ {rows x a}, WellFormed rows → s.rep rows x a →
    t.rep rows (run rows x) (f a)

/-- A write may append rows while interpreting a pure function. -/
structure Write (s : Stored α A X) (t : Stored α B Y) (f : A → B) where
  run : Store α → X → Store α × Y
  ok : ∀ {rows x a}, WellFormed rows → s.rep rows x a →
    WellFormed (run rows x).1 ∧ (∃ rest, (run rows x).1 = rows ++ rest) ∧
    t.rep (run rows x).1 (run rows x).2 (f a)

namespace Read

def id (s : Stored α A X) : Read s s (fun a => a) where
  run _ x := x
  ok _ h := h

def pure (α : Type) (f : A → B) : Read (plain α A) (plain α B) f where
  run _ x := f x
  ok _ h := congrArg f h

def fst (s : Stored α A X) (t : Stored α B Y) : Read (s.prod t) s Prod.fst where
  run _ x := x.1
  ok _ h := h.1

def snd (s : Stored α A X) (t : Stored α B Y) : Read (s.prod t) t Prod.snd where
  run _ x := x.2
  ok _ h := h.2

def constant (s : Stored α A X) (b : B) : Read s (plain α B) (fun _ => b) where
  run _ _ := b
  ok _ _ := rfl

def pair {s : Stored α A X} {t : Stored α B Y} {u : Stored α C Z}
    {f : A → B} {g : A → C} (p : Read s t f) (q : Read s u g) :
    Read s (t.prod u) (fun a => (f a, g a)) where
  run rows x := (p.run rows x, q.run rows x)
  ok wf h := ⟨p.ok wf h, q.ok wf h⟩

def comp {s : Stored α A X} {t : Stored α B Y} {u : Stored α C Z}
    {f : A → B} {g : B → C} (p : Read s t f) (q : Read t u g) :
    Read s u (fun a => g (f a)) where
  run rows x := q.run rows (p.run rows x)
  ok wf h := q.ok wf (p.ok wf h)

def ite {s : Stored α A X} {t : Stored α B Y} {g : A → Bool}
    {f k : A → B} (guard : Read s (plain α Bool) g)
    (yes : Read s t f) (no : Read s t k) :
    Read s t (fun a => if g a then f a else k a) where
  run rows x := if guard.run rows x then yes.run rows x else no.run rows x
  ok wf h := by
    have eq : guard.run _ _ = g _ := guard.ok wf h
    simp only [eq]
    split
    · exact yes.ok wf h
    · exact no.ok wf h

def nil (s : Stored α A X) : Read s (tree α) (fun _ => BinaryTree.nil) where
  run _ _ := BinaryStore.empty
  ok _ _ := Rep.empty _

/-- Inspect a tree while retaining the original input as case context. -/
def caseTree {s : Stored α A X} {t : Stored α B Y}
    {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Read s t n)
    (nodeCase : Read (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g) :
    Read s t (fun a => match f a with
      | .nil => n a
      | .node v l r => g (a, v, l, r)) where
  run rows x := match inspect? rows (scrutinee.run rows x) with
    | none => nilCase.run rows x
    | some row => nodeCase.run rows (x, row)
  ok := by
    intro rows x a wf h
    have hr : Rep rows (scrutinee.run rows x) (f a) := scrutinee.ok wf h
    cases he : f a with
    | nil =>
      rw [he] at hr
      have hz := Rep.nil_iff.mp hr
      simp only [hz, inspect?_empty]
      exact nilCase.ok wf h
    | node v l r =>
      rw [he] at hr
      obtain ⟨left, right, hi, hl, hh⟩ := Rep.inspect_some wf hr
      simp only [hi]
      exact nodeCase.ok wf ⟨h, rfl, hl, hh⟩

def toWrite {s : Stored α A X} {t : Stored α B Y} {f : A → B}
    (p : Read s t f) : Write s t f where
  run rows x := (rows, p.run rows x)
  ok wf h := ⟨wf, ⟨[], by simp⟩, p.ok wf h⟩

end Read

namespace Write

def id (s : Stored α A X) := (Read.id s).toWrite

def pure (α : Type) (f : A → B) := (Read.pure α f).toWrite

def fst (s : Stored α A X) (t : Stored α B Y) := (Read.fst s t).toWrite

def snd (s : Stored α A X) (t : Stored α B Y) := (Read.snd s t).toWrite

def constant (s : Stored α A X) (b : B) := (Read.constant s b).toWrite

def nil (s : Stored α A X) := (Read.nil s).toWrite

def comp {s : Stored α A X} {t : Stored α B Y} {u : Stored α C Z}
    {f : A → B} {g : B → C} (p : Write s t f) (q : Write t u g) :
    Write s u (fun a => g (f a)) where
  run rows x :=
    let result := p.run rows x
    q.run result.1 result.2
  ok wf h := by
    obtain ⟨wp, ⟨rest, hp⟩, rp⟩ := p.ok wf h
    obtain ⟨wq, ⟨more, hq⟩, rq⟩ := q.ok wp rp
    exact ⟨wq, ⟨rest ++ more, by rw [hq, hp, List.append_assoc]⟩, rq⟩

def pair {s : Stored α A X} {t : Stored α B Y} {u : Stored α C Z}
    {f : A → B} {g : A → C} (p : Write s t f) (q : Write s u g) :
    Write s (t.prod u) (fun a => (f a, g a)) where
  run rows x :=
    let first := p.run rows x
    let second := q.run first.1 x
    (second.1, first.2, second.2)
  ok := by
    intro rows x a wf h
    obtain ⟨wp, ⟨rest, hp⟩, rp⟩ := p.ok wf h
    have kept : s.rep (p.run rows x).1 x a := hp ▸ s.extend h rest
    obtain ⟨wq, ⟨more, hq⟩, rq⟩ := q.ok wp kept
    refine ⟨wq, ⟨rest ++ more, ?_⟩, ?_, rq⟩
    · change (q.run (p.run rows x).1 x).1 = _
      rw [hq, hp, List.append_assoc]
    · change t.rep (q.run (p.run rows x).1 x).1 (p.run rows x).2 (f a)
      rw [hq]
      exact t.extend rp more

def ite {s : Stored α A X} {t : Stored α B Y} {g : A → Bool}
    {f k : A → B} (guard : Read s (plain α Bool) g)
    (yes : Write s t f) (no : Write s t k) :
    Write s t (fun a => if g a then f a else k a) where
  run rows x := if guard.run rows x then yes.run rows x else no.run rows x
  ok wf h := by
    have eq : guard.run _ _ = g _ := guard.ok wf h
    simp only [eq]
    split
    · exact yes.ok wf h
    · exact no.ok wf h

/-- Inspect an existing tree and execute one of two allocating branches. -/
def caseTree {s : Stored α A X} {t : Stored α B Y}
    {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Write s t n)
    (nodeCase : Write (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g) :
    Write s t (fun a => match f a with
      | .nil => n a
      | .node v l r => g (a, v, l, r)) where
  run rows x := match inspect? rows (scrutinee.run rows x) with
    | none => nilCase.run rows x
    | some row => nodeCase.run rows (x, row)
  ok := by
    intro rows x a wf h
    have hr : Rep rows (scrutinee.run rows x) (f a) := scrutinee.ok wf h
    cases he : f a with
    | nil =>
      rw [he] at hr
      have hz := Rep.nil_iff.mp hr
      simp only [hz, inspect?_empty]
      exact nilCase.ok wf h
    | node v l r =>
      rw [he] at hr
      obtain ⟨left, right, hi, hl, hh⟩ := Rep.inspect_some wf hr
      simp only [hi]
      exact nodeCase.ok wf ⟨h, rfl, hl, hh⟩

/-- Allocate a parent for two already represented children. -/
def node (α : Type) :
    Write ((plain α α).prod ((tree α).prod (tree α))) (tree α)
      (fun a => BinaryTree.node a.1 a.2.1 a.2.2) where
  run rows x := BinaryStore.node rows x.1 x.2.1 x.2.2
  ok := by
    intro rows x a wf h
    obtain ⟨eq, hl, hr⟩ := h
    change x.1 = a.1 at eq
    have hn := node_ok wf x.1 hl hr
    refine ⟨hn.1, ⟨[x], rfl⟩, ?_⟩
    rw [← eq]
    exact hn.2

end Write
end Stored
end Engine
