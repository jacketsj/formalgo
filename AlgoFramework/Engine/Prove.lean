import Engine.Maintain
import Engine.RuleSpec

/-! Local proof automation. No lowering or cost model is imported here. -/

/-- Normalize equations, split branches, use arithmetic and congruence closure.
When the proof needs a mathematical lemma, leave only the normalized obligation. -/
macro "establish" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intros
    try simp_all +zetaDelta [$ds,*]
    all_goals first
      | rfl
      | assumption
      | omega
      | (split_ifs <;> (try simp_all +zetaDelta [$ds,*]) <;> omega)
      | grind
      | (split <;> simp_all +zetaDelta [$ds,*] <;> grind)
      | (split_ifs <;> (try simp_all +zetaDelta [$ds,*]) <;> grind)
      | skip))

/-- Check the initial state and one request under a proposed abstraction. -/
macro "model_by " abs:term " with " "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply Engine.Rule.Implements.of_abstraction $abs <;> establish [$ds,*]))

namespace Engine

/-- List induction aligned with an online algorithm. Every step appends one event. -/
@[elab_as_elim] theorem prefixes {α : Type*} {motive : List α → Prop}
    (xs : List α) (empty : motive []) (append : ∀ ys x, motive ys → motive (ys ++ [x])) :
    motive xs := by
  suffices h : ∀ ys : List α, motive ys.reverse from by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact empty
  | cons x ys ih => simpa using append _ x ih

end Engine

/-- Compare several left folds or a fold and a mathematical property of
the consumed input. Induction hypotheses refer to the same prefix. -/
macro "by_prefix " xs:Lean.Parser.Tactic.elimTarget " with " "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    induction $xs using Engine.prefixes <;>
      establish [List.foldl_append, List.sum_append, List.filter_cons, $ds,*]))

/-- Simulate under a relation that need only hold on reachable states. -/
macro "relate_by " rel:term " with " "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply Engine.Rule.Implements.of_relation $rel <;> establish [$ds,*]))
