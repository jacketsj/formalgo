import Engine.RecursivePlan
import Engine.Promise
import Engine.Algorithm

/-! A recursive decision either returns a result immediately or calls
one child and saves the information needed to resume. Local contracts
justify the mathematical function and its iterative recursion plan. -/

namespace Engine

/-- A single recursive call with a saved continuation frame. -/
inductive Decision (X F Y : Type) where
  | done (result : Y)
  | next (arg : X) (frame : F)

namespace Decision

variable {X F Y : Type}

/-- Test whether the decision already contains its result. -/
def isDone : Decision X F Y → Bool
  | .done _ => true
  | .next _ _ => false

/-- A bounded mathematical evaluator. Fuel counts decisions, including
the terminal decision. -/
def evalFuel [Inhabited Y] (step : X → Decision X F Y) (resume : F → Y → Y) :
    Nat → X → Y
  | 0, _ => default
  | n + 1, x =>
    match step x with
    | .done y => y
    | .next a frame => resume frame (evalFuel step resume n a)

/-- The mathematical recursive function associated to a rank. -/
def eval [Inhabited Y] (step : X → Decision X F Y) (resume : F → Y → Y)
    (rank : X → Nat) (x : X) : Y :=
  evalFuel step resume (rank x + 1) x

/-- A local input promise, rank decrease, and postcondition for the
saved continuation. The resumed result must satisfy the postcondition
for any child result satisfying the child's postcondition. -/
structure Contract (step : X → Decision X F Y) (resume : F → Y → Y)
    (valid : X → Prop) (post : X → Y → Prop) (rank : X → Nat) : Prop where
  done : ∀ x y, valid x → step x = .done y → post x y
  next : ∀ x a frame, valid x → step x = .next a frame →
    valid a ∧ rank a < rank x ∧ (∀ y, post a y → post x (resume frame y))

theorem eval_done [Inhabited Y] {step : X → Decision X F Y} {resume : F → Y → Y}
    {rank : X → Nat} {x : X} {y : Y} (h : step x = .done y) :
    eval step resume rank x = y := by
  simp [eval, evalFuel, h]

end Decision

namespace Recursion
variable {X F Y : Type} [Inhabited X] [Inhabited F] [Inhabited Y]

/-- Interpret a decision as the existing descent and unwind interface.
Each unused projection has a total default. -/
def ofDecision (step : X → Decision X F Y) (resume : F → Y → Y) : Recursion X F Y where
  done x := (step x).isDone = true
  base x := match step x with
    | .done y => y
    | .next _ _ => default
  child x := match step x with
    | .done _ => default
    | .next a _ => a
  save x := match step x with
    | .done _ => default
    | .next _ frame => frame
  combine := resume

end Recursion

namespace Decision.Contract
variable {X F Y : Type} [Inhabited Y]
  {step : X → Decision X F Y} {resume : F → Y → Y}
  {valid : X → Prop} {post : X → Y → Prop} {rank : X → Nat}

private theorem fuel_laws (h : Contract step resume valid post rank)
    {x : X} {n m : Nat} (hx : valid x) (hn : rank x < n) (hm : rank x < m) :
    evalFuel step resume n x = evalFuel step resume m x ∧
      post x (evalFuel step resume n x) := by
  induction n generalizing x m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases hs : step x with
      | done y => simp [evalFuel, hs, h.done x y hx hs]
      | next a frame =>
        obtain ⟨ha, drop, keep⟩ := h.next x a frame hx hs
        obtain ⟨equal, correct⟩ := ih ha (by omega) (by omega : rank a < m)
        simp only [evalFuel, hs]
        exact ⟨congrArg (resume frame) equal, keep _ correct⟩

/-- Sufficient decision bounds give the same result on promised inputs. -/
theorem fuel_stable (h : Contract step resume valid post rank)
    {x : X} (hx : valid x) {n m : Nat} (hn : rank x < n) (hm : rank x < m) :
    evalFuel step resume n x = evalFuel step resume m x :=
  (h.fuel_laws hx hn hm).1

theorem correct (h : Contract step resume valid post rank) {x : X} (hx : valid x) :
    post x (eval step resume rank x) :=
  (h.fuel_laws hx (Nat.lt_succ_self _) (Nat.lt_succ_self _)).2

/-- On a promised input, the evaluator obeys the recursive equation. -/
theorem eval_next (h : Contract step resume valid post rank)
    {x a : X} {frame : F} (hx : valid x) (hs : step x = .next a frame) :
    eval step resume rank x = resume frame (eval step resume rank a) := by
  obtain ⟨ha, drop, _⟩ := h.next x a frame hx hs
  unfold eval
  simp only [evalFuel, hs]
  rw [h.fuel_stable ha drop (Nat.lt_succ_self _)]
  rfl

variable [Inhabited X] [Inhabited F]

/-- The local decision proof supplies the abstract recurrence proof
used by represented and persistent recursion plans. -/
theorem solves (h : Contract step resume valid post rank) :
    (Recursion.ofDecision step resume).Solves valid (eval step resume rank) rank where
  base_eq x _ hd := by
    cases hs : step x with
    | done y => simpa [Recursion.ofDecision, hs] using (eval_done (resume := resume)
        (rank := rank) hs)
    | next a frame => simp [Recursion.ofDecision, hs, isDone] at hd
  step_eq x hx more := by
    cases hs : step x with
    | done y => simp [Recursion.ofDecision, hs, isDone] at more
    | next a frame => simpa [Recursion.ofDecision, hs] using h.eval_next hx hs
  child_valid x hx more := by
    cases hs : step x with
    | done y => simp [Recursion.ofDecision, hs, isDone] at more
    | next a frame => simpa [Recursion.ofDecision, hs] using (h.next x a frame hx hs).1
  drop x hx more := by
    cases hs : step x with
    | done y => simp [Recursion.ofDecision, hs, isDone] at more
    | next a frame => simpa [Recursion.ofDecision, hs] using (h.next x a frame hx hs).2.1

/-- The descent and unwind plan realizes the promised postcondition. -/
theorem meets (h : Contract step resume valid post rank) {x : X} (hx : valid x) :
    (Recursion.ofDecision step resume).plan.Meets x (post x) (4 * rank x + 5) :=
  (h.solves.meets hx).weaken (fun _ eq => eq.symm ▸ h.correct hx) le_rfl

/-- Use an existing empty frame stack and return it empty. -/
theorem meetsWithFrames (h : Contract step resume valid post rank) {x : X} (hx : valid x) :
    (Recursion.ofDecision step resume).planWithFrames.Meets (x, [])
      (fun y => post x y.1 ∧ y.2 = []) (4 * rank x + 3) :=
  (h.solves.meetsWithFrames hx).weaken
    (fun _ hy => ⟨hy.1.symm ▸ h.correct hx, hy.2⟩) le_rfl

/-- The rank supplies a uniform work estimate on promised inputs. -/
theorem runsFor (h : Contract step resume valid post rank) :
    (Recursion.ofDecision step resume).plan.RunsFor valid post rank :=
  ⟨5, by
    rintro x _ ⟨rfl, hx⟩
    exact (h.meets hx).weaken (fun _ hy => hy) (by omega)⟩

/-- When all inputs are valid, use the plan compositionally as an
algorithm computing the mathematical evaluator. -/
def algorithm (h : Contract step resume (fun _ => True) post rank) :
    Algorithm (eval step resume rank) where
  kernel := (Recursion.ofDecision step resume).plan
  cost x := 4 * rank x + 5
  correct x := h.solves.meets (a := x) trivial

end Decision.Contract

end Engine
