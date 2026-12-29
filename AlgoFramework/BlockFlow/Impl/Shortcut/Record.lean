import BlockFlow.Gen.Shortcut.Arc
import BlockFlow.Spec.Eval

/-!
# Opaque weighted-record shortcut operation

LRW Appendix A sparse matching, D12. Endpoints are structural fields,
and the weight is an opaque scalar. Two comparisons determine which
record, if any, has an unused positive portion; one subtraction
computes that portion. Loops are discarded by endpoint equality.
At exact replies this implements the proved Arc.splice operation.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

/-- An indexed directed record with an opaque weight. -/
structure Record (A V : Type) where
  tail : V
  head : V
  amount : A

namespace Record

variable {A V : Type} [DecidableEq V]

/-- Interpret the exact scalar record. -/
def arc (r : Record ℝ V) : Arc V := ⟨r.tail, r.head, r.amount⟩

/-- Vertex of one directed incidence stack. -/
def endpoint (r : Record A V) (dir : Bool) : V := if dir then r.head else r.tail

/-- A replacement shortcut with the matched weight; a loop is discarded. -/
def join (a b : Record A V) (q : A) : List (Record A V) :=
  if a.tail = b.head then [] else [⟨a.tail, b.head, q⟩]

/-- Shortcut two adjacent weighted records. At most one remainder is
ever emitted, even on inconsistent shape-level comparison replies. -/
def splice (a b : Record A V) : Method (OpRet A) (List (Record A V)) := do
  let ab : Bool ← Method.ask (R := OpRet A) (.le a.amount b.amount)
  let ba : Bool ← Method.ask (R := OpRet A) (.le b.amount a.amount)
  if ab then
    if ba then pure (join a b a.amount)
    else
      let left ← Method.ask (R := OpRet A) (.sub b.amount a.amount)
      pure ({b with amount := left} :: join a b a.amount)
  else
    let left ← Method.ask (R := OpRet A) (.sub a.amount b.amount)
    pure ({a with amount := left} :: join a b b.amount)

-- Sketch: Two comparisons followed by at most one subtraction.
theorem splice_within (a b : Record A V) (hCost : ℕ) :
    (splice a b).Within (opFee hCost) 3 := by
  intro ab ba
  cases ab <;> cases ba
  all_goals first | exact fun _ => Nat.le_refl _ | exact Nat.le_succ _

-- Sketch: Every reply path emits at most one remainder and one shortcut.
theorem splice_size (a b : Record A V) :
    (splice a b).Ensures (fun es => es.length ≤ 2) := by
  intro ab ba
  cases ab <;> cases ba
  all_goals
    first
    | intro left
      change (join a b _).length + 1 ≤ 2
      unfold join
      split <;> simp
    | change (join a b a.amount).length ≤ 2
      unfold join
      split <;> simp


-- Sketch: Compare the exact scalar amounts. The minimum is the exhausted
-- amount, the other record remains iff its amount is larger, and endpoint
-- equality decides whether the shortcut itself is a loop.
theorem splice_eval (a b : Record ℝ V) :
    (evalExact (splice a b)).map arc = a.arc.splice b.arc := by
  unfold splice Arc.splice Arc.leftover Arc.taken Arc.joined
  simp only [evalExact_bind, evalExact_ask, evalOp]
  by_cases h₁ : a.amount ≤ b.amount
  · by_cases h₂ : b.amount ≤ a.amount
    · have he := le_antisymm h₁ h₂
      simp [arc, join, he]
      split_ifs <;> rfl
    · have hl : a.amount < b.amount := lt_of_not_ge h₂
      simp [h₁, h₂, arc, hl, join]
      split_ifs <;> rfl
  · have hl : b.amount < a.amount := lt_of_not_ge h₁
    simp [h₁, hl, min_eq_right hl.le, arc, join]
    split_ifs <;> rfl

end Record
end BlockFlow.Impl.Shortcut
