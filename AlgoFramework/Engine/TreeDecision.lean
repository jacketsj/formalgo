import Engine.RecursiveDecision
import Engine.Tree

/-! A traversal may stop at a node or follow just one of its children.
The mathematical recursion reuses the same input and frame interfaces
as general recursive decisions, with height as its automatic rank. -/

namespace Engine

/-- A node either returns a result or chooses a child to visit. The
continuing cases supply the next parameter and a saved frame. -/
inductive TreeDecision (P F Y : Type) where
  | done (result : Y)
  | left (param : P) (frame : F)
  | right (param : P) (frame : F)

/-- A recursion along a single path in a binary tree. Frames can
retain whatever parts of the current node are needed when resuming. -/
structure TreeRecursion (α P F Y : Type) where
  leaf : P → Y
  node : P → α → BinaryTree α → BinaryTree α → TreeDecision P F Y
  resume : F → Y → Y

namespace TreeRecursion
variable {α P F Y : Type}

/-- The structural mathematical function, with a varying parameter
and no auxiliary fuel argument. -/
def eval (q : TreeRecursion α P F Y) (p : P) (t : BinaryTree α) : Y :=
  match t with
  | .nil => q.leaf p
  | .node a l r =>
    match q.node p a l r with
    | .done y => y
    | .left next frame => q.resume frame (q.eval next l)
    | .right next frame => q.resume frame (q.eval next r)
termination_by structural t

@[simp] theorem eval_nil (q : TreeRecursion α P F Y) (p : P) :
    q.eval p .nil = q.leaf p := rfl

theorem eval_node (q : TreeRecursion α P F Y) (p : P) (a : α) (l r : BinaryTree α) :
    q.eval p (.node a l r) =
      match q.node p a l r with
      | .done y => y
      | .left next frame => q.resume frame (q.eval next l)
      | .right next frame => q.resume frame (q.eval next r) := rfl

/-- Translate a node's decision into a general recursive decision. -/
def step (q : TreeRecursion α P F Y) :
    P × BinaryTree α → Decision (P × BinaryTree α) F Y
  | (p, .nil) => .done (q.leaf p)
  | (p, .node a l r) =>
    match q.node p a l r with
    | .done y => .done y
    | .left next frame => .next (next, l) frame
    | .right next frame => .next (next, r) frame

/-- Local correctness for a traversal. In the continuing cases only
the selected child must satisfy the input promise. The continuation
accepts any admissible result of that child's recursive call. -/
structure Contract (q : TreeRecursion α P F Y) (valid : P → BinaryTree α → Prop)
    (post : P → BinaryTree α → Y → Prop) : Prop where
  leaf : ∀ p, valid p .nil → post p .nil (q.leaf p)
  done : ∀ p a l r y, valid p (.node a l r) → q.node p a l r = .done y →
    post p (.node a l r) y
  left : ∀ p a l r next frame, valid p (.node a l r) → q.node p a l r = .left next frame →
    valid next l ∧ (∀ y, post next l y → post p (.node a l r) (q.resume frame y))
  right : ∀ p a l r next frame, valid p (.node a l r) → q.node p a l r = .right next frame →
    valid next r ∧ (∀ y, post next r y → post p (.node a l r) (q.resume frame y))

namespace Contract
variable {q : TreeRecursion α P F Y} {valid : P → BinaryTree α → Prop}
  {post : P → BinaryTree α → Y → Prop}

/-- Establish the postcondition of the structural mathematical
function from the four local cases. -/
theorem correct (h : q.Contract valid post) {p : P} {t : BinaryTree α} (hv : valid p t) :
    post p t (q.eval p t) := by
  induction t generalizing p with
  | nil => exact h.leaf p hv
  | node a l r il ir =>
    rw [eval_node]
    cases he : q.node p a l r with
    | done y => exact h.done p a l r y hv he
    | left next frame =>
      obtain ⟨ok, resume⟩ := h.left p a l r next frame hv he
      exact resume _ (il ok)
    | right next frame =>
      obtain ⟨ok, resume⟩ := h.right p a l r next frame hv he
      exact resume _ (ir ok)

/-- Structural descent supplies every rank inequality required by the
general recursive decision contract. -/
theorem decision (h : q.Contract valid post) :
    Decision.Contract q.step q.resume (fun x => valid x.1 x.2)
      (fun x => post x.1 x.2) (fun x => x.2.height) where
  done := by
    rintro ⟨p, t⟩ y hv eq
    cases t with
    | nil =>
      cases eq
      exact h.leaf p hv
    | node a l r =>
      cases he : q.node p a l r with
      | done result =>
        simp only [step, he] at eq
        cases eq
        exact h.done p a l r _ hv he
      | left next frame => simp [step, he] at eq
      | right next frame => simp [step, he] at eq
  next := by
    rintro ⟨p, t⟩ ⟨p', t'⟩ frame hv eq
    cases t with
    | nil => simp [step] at eq
    | node a l r =>
      cases he : q.node p a l r with
      | done y => simp [step, he] at eq
      | left next saved =>
        obtain ⟨ok, resume⟩ := h.left p a l r next saved hv he
        have drop := Tree.height_left_lt a l r
        simp only [step, he] at eq
        cases eq
        exact ⟨ok, drop, resume⟩
      | right next saved =>
        obtain ⟨ok, resume⟩ := h.right p a l r next saved hv he
        have drop := Tree.height_right_lt a l r
        simp only [step, he] at eq
        cases eq
        exact ⟨ok, drop, resume⟩

end Contract

private theorem total (q : TreeRecursion α P F Y) :
    q.Contract (fun _ _ => True) (fun _ _ _ => True) where
  leaf _ _ := trivial
  done _ _ _ _ _ _ _ := trivial
  left _ _ _ _ _ _ _ _ := ⟨trivial, fun _ _ => trivial⟩
  right _ _ _ _ _ _ _ _ := ⟨trivial, fun _ _ => trivial⟩

/-- The structural evaluator agrees with the general rank-bounded
evaluator using the tree's height. -/
theorem eval_eq_decision [Inhabited Y] (q : TreeRecursion α P F Y)
    (p : P) (t : BinaryTree α) :
    Decision.eval q.step q.resume (fun x => x.2.height) (p, t) = q.eval p t := by
  induction t generalizing p with
  | nil => rfl
  | node a l r il ir =>
    rw [eval_node]
    cases he : q.node p a l r with
    | done y =>
      exact Decision.eval_done (by simp [step, he])
    | left next frame =>
      rw [q.total.decision.eval_next (a := (next, l)) (frame := frame) trivial
        (by simp [step, he]), il]
    | right next frame =>
      rw [q.total.decision.eval_next (a := (next, r)) (frame := frame) trivial
        (by simp [step, he]), ir]

variable [Inhabited P] [Inhabited F] [Inhabited Y]

/-- Connect the structural recursion to the general descent and unwind
plan, including the represented recursion interfaces. -/
def recursion (q : TreeRecursion α P F Y) : Recursion (P × BinaryTree α) F Y :=
  Recursion.ofDecision q.step q.resume

namespace Contract

variable {q : TreeRecursion α P F Y} {valid : P → BinaryTree α → Prop}
  {post : P → BinaryTree α → Y → Prop}

theorem solves (h : q.Contract valid post) :
    q.recursion.Solves (fun x => valid x.1 x.2) (fun x => q.eval x.1 x.2)
      (fun x => x.2.height) := by
  have eq : Decision.eval q.step q.resume (fun x => x.2.height) =
      (fun x => q.eval x.1 x.2) := funext (fun x => q.eval_eq_decision x.1 x.2)
  rw [← eq]
  exact h.decision.solves

/-- The plan realizes the structural postcondition at linear work
in the original tree height. -/
theorem meets (h : q.Contract valid post) {p : P} {t : BinaryTree α} (hv : valid p t) :
    q.recursion.plan.Meets (p, t) (post p t) (4 * t.height + 5) :=
  (h.solves.meets (a := (p, t)) hv).weaken (fun _ eq => eq.symm ▸ h.correct hv) le_rfl

theorem meetsWithFrames (h : q.Contract valid post) {p : P} {t : BinaryTree α} (hv : valid p t) :
    q.recursion.planWithFrames.Meets ((p, t), [])
      (fun y => post p t y.1 ∧ y.2 = []) (4 * t.height + 3) :=
  (h.solves.meetsWithFrames (a := (p, t)) hv).weaken
    (fun _ hy => ⟨hy.1.symm ▸ h.correct hv, hy.2⟩) le_rfl

theorem runsFor (h : q.Contract valid post) :
    q.recursion.plan.RunsFor (fun x => valid x.1 x.2) (fun x => post x.1 x.2)
      (fun x => x.2.height) :=
  ⟨5, by
    rintro ⟨p,t⟩ _ ⟨rfl, hv⟩
    exact (h.meets hv).weaken (fun _ hy => hy) (by simp only; omega)⟩

end Contract

/-- Structural descent always terminates, regardless of the desired
postcondition. -/
theorem solves (q : TreeRecursion α P F Y) :
    q.recursion.Solves (fun _ => True) (fun x => q.eval x.1 x.2) (fun x => x.2.height) :=
  q.total.solves

/-- The structural traversal as a reusable algorithm. -/
def algorithm (q : TreeRecursion α P F Y) :
    Algorithm (fun x : P × BinaryTree α => q.eval x.1 x.2) where
  kernel := q.recursion.plan
  cost x := 4 * x.2.height + 5
  correct x := q.solves.meets (a := x) trivial

end TreeRecursion

end Engine
