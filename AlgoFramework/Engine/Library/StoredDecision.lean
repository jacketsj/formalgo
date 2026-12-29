import Engine.Library.Stored
import Engine.RecursiveDecision

/-! Persistent stored representations supply all the local laws needed by
a descent-and-unwind plan. -/
namespace Engine.Stored

open BinaryStore

variable {α A F B X G Y : Type}

/-- A store together with a physical value represents a logical value. -/
def StateRep (s : Stored α A X) (x : Store α × X) (a : A) : Prop :=
  WellFormed x.1 ∧ s.rep x.1 x.2 a

/-- A physical decision either retains represented descent data, or
returns a computation for the terminal allocation. The computation is
deferred until the base operation of the recursion plan. -/
def DecisionRep (s : Stored α A X) (frame : Stored α F G) (t : Stored α B Y)
    (rows : Store α) :
    Decision X G (Unit → Store α × Y) → Decision A F B → Prop
  | .done result, .done b =>
    WellFormed (result ()).1 ∧ (∃ rest, (result ()).1 = rows ++ rest) ∧
      t.rep (result ()).1 (result ()).2 b
  | .next x g, .next a f => s.rep rows x a ∧ frame.rep rows g f
  | _, _ => False

/-- A single decision can be implemented compositionally, with representations
required only for the fields of the branch actually chosen. -/
structure DecisionCode {D W : Type} (input : Stored α D W)
    (s : Stored α A X) (frame : Stored α F G)
    (t : Stored α B Y) (step : D → Decision A F B) where
  run : Store α → W → Decision X G (Unit → Store α × Y)
  ok : ∀ {rows x a}, WellFormed rows → input.rep rows x a →
    DecisionRep s frame t rows (run rows x) (step a)

namespace DecisionCode

variable {D W : Type} {input : Stored α D W}
  {s : Stored α A X} {frame : Stored α F G} {t : Stored α B Y}

def done {f : D → B} (result : Write input t f) :
    DecisionCode input s frame t (fun a => Decision.done (f a)) where
  run rows x := .done (fun _ => result.run rows x)
  ok wf h := result.ok wf h

def next {child : D → A} {save : D → F}
    (arg : Read input s child) (saved : Read input frame save) :
    DecisionCode input s frame t (fun a => Decision.next (child a) (save a)) where
  run rows x := .next (arg.run rows x) (saved.run rows x)
  ok wf h := ⟨arg.ok wf h, saved.ok wf h⟩

def ite {guard : D → Bool} {yes no : D → Decision A F B}
    (test : Read input (plain α Bool) guard)
    (p : DecisionCode input s frame t yes) (q : DecisionCode input s frame t no) :
    DecisionCode input s frame t (fun a => if guard a then yes a else no a) where
  run rows x := if test.run rows x then p.run rows x else q.run rows x
  ok wf h := by
    have eq : test.run _ _ = guard _ := test.ok wf h
    simp only [eq]
    split
    · exact p.ok wf h
    · exact q.ok wf h

def caseTree {f : D → BinaryTree α} {n : D → Decision A F B}
    {g : D × (α × BinaryTree α × BinaryTree α) → Decision A F B}
    (scrutinee : Read input (tree α) f)
    (nilCase : DecisionCode input s frame t n)
    (nodeCase : DecisionCode
      (input.prod ((plain α α).prod ((tree α).prod (tree α)))) s frame t g) :
    DecisionCode input s frame t (fun a => match f a with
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

variable {step : A → Decision A F B} {resume : F → B → B}

def physical [Inhabited X] [Inhabited G] [Inhabited Y]
    (code : DecisionCode s s frame t step)
    (combine : Write (frame.prod t) t (fun p => resume p.1 p.2)) :
    Recursion (Store α × X) G (Store α × Y) where
  done x := (code.run x.1 x.2).isDone = true
  base x := match code.run x.1 x.2 with
    | .done result => result ()
    | .next _ _ => (x.1, default)
  child x := (x.1, match code.run x.1 x.2 with
    | .done _ => default
    | .next arg _ => arg)
  save x := match code.run x.1 x.2 with
    | .done _ => default
    | .next _ saved => saved
  combine g y := combine.run y.1 (g, y.2)

variable [Inhabited A] [Inhabited F] [Inhabited B]
  [Inhabited X] [Inhabited G] [Inhabited Y]

theorem represents (code : DecisionCode s s frame t step)
    (combine : Write (frame.prod t) t (fun p => resume p.1 p.2)) :
    (Recursion.ofDecision step resume).PersistentRepresents (code.physical combine)
      (StateRep s) (fun x => frame.rep x.1) (fun y => frame.rep y.1) (StateRep t) where
  test := by
    intro x a h
    have ok := code.ok h.1 h.2
    cases hp : code.run x.1 x.2 <;> cases ha : step a <;>
      simp_all [DecisionRep, physical, Recursion.ofDecision, Decision.isDone]
  base := by
    intro x a h hd
    have ok := code.ok h.1 h.2
    cases hp : code.run x.1 x.2 <;> cases ha : step a <;>
      simp_all [DecisionRep, physical, Recursion.ofDecision, Decision.isDone, StateRep]
  child := by
    intro x a h hd
    have ok := code.ok h.1 h.2
    cases hp : code.run x.1 x.2 <;> cases ha : step a <;>
      simp_all [DecisionRep, physical, Recursion.ofDecision, Decision.isDone, StateRep]
  save := by
    intro x a h hd
    have ok := code.ok h.1 h.2
    cases hp : code.run x.1 x.2 <;> cases ha : step a <;>
      simp_all [DecisionRep, physical, Recursion.ofDecision, Decision.isDone]
  descFrame := fun _ _ _ _ _ _ hf => hf
  baseFrame := by
    intro x a h hd g f hf
    have ok := code.ok h.1 h.2
    cases hp : code.run x.1 x.2 with
    | done result =>
      cases ha : step a with
      | done b =>
        simp only [hp, ha, DecisionRep] at ok
        obtain ⟨_, ⟨rest, eq⟩, _⟩ := ok
        change frame.rep (match code.run x.1 x.2 with
          | .done result => result ()
          | .next _ _ => (x.1, default)).1 g f
        rw [hp, eq]
        exact frame.extend hf rest
      | next arg saved => simp [hp, ha, DecisionRep] at ok
    | next arg saved =>
      cases ha : step a with
      | done b => simp [hp, ha, DecisionRep] at ok
      | next a' f' => simp [Recursion.ofDecision, ha, Decision.isDone] at hd
  combine := by
    intro y b g f h hf
    obtain ⟨wf, _, rep⟩ := combine.ok h.1
      (show (frame.prod t).rep y.1 (g, y.2) (f, b) from ⟨hf, h.2⟩)
    exact ⟨wf, rep⟩
  unwindFrame := by
    intro y b g f h hf g' f' held
    obtain ⟨_, ⟨rest, eq⟩, _⟩ := combine.ok h.1
      (show (frame.prod t).rep y.1 (g, y.2) (f, b) from ⟨hf, h.2⟩)
    change frame.rep (combine.run y.1 (g, y.2)).1 g' f'
    rw [eq]
    exact frame.extend held rest

theorem meets (code : DecisionCode s s frame t step)
    (combine : Write (frame.prod t) t (fun p => resume p.1 p.2))
    {valid : A → Prop} {post : A → B → Prop} {rank : A → Nat}
    (contract : Decision.Contract step resume valid post rank)
    {x : Store α × X} {a : A} (related : StateRep s x a) (ha : valid a) :
    (code.physical combine).plan.Meets x
      (fun y => StateRep t y (Decision.eval step resume rank a)) (4 * rank a + 5) :=
  (code.represents combine).meets contract.solves related ha

theorem meetsWithFrames (code : DecisionCode s s frame t step)
    (combine : Write (frame.prod t) t (fun p => resume p.1 p.2))
    {valid : A → Prop} {post : A → B → Prop} {rank : A → Nat}
    (contract : Decision.Contract step resume valid post rank)
    {x : Store α × X} {a : A} (related : StateRep s x a) (ha : valid a) :
    (code.physical combine).planWithFrames.Meets (x, [])
      (fun y => StateRep t y.1 (Decision.eval step resume rank a) ∧ y.2 = [])
      (4 * rank a + 3) :=
  (code.represents combine).meetsWithFrames contract.solves related ha

end DecisionCode
end Engine.Stored
