import BlockFlow.Impl.Shortcut.Record
import BlockFlow.Spec.RationalData

/-!
# Rational shortcut records

Only the record amount depends on scalar arithmetic. Endpoint
projection, loop deletion and the remainder's endpoints are shared.
The two exact comparisons and optional subtraction therefore commute
with lifting a rational amount into the real representation.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec

variable {V : Type}

/-- Cast the amount, retaining both endpoints. -/
def Record.toReal (a : Record ℚ V) : Record ℝ V := ⟨a.tail, a.head, a.amount⟩

abbrev Record.RatRep (a : Record ℚ V) (b : Record ℝ V) : Prop := a.toReal = b

abbrev Record.ListRep (a : List (Record ℚ V)) (b : List (Record ℝ V)) : Prop := a.map Record.toReal = b

-- Sketch: The cast does not alter the structural endpoint selector.
theorem Record.endpoint_toReal (a : Record ℚ V) (dir : Bool) : a.toReal.endpoint dir = a.endpoint dir := by
  cases dir <;> rfl

variable [DecidableEq V]

-- Sketch: The join omits the same loop, otherwise casting the
-- emitted singleton changes only its amount.
theorem Record.join_toReal (a b : Record ℚ V) {u : ℚ} {v : ℝ} (h : ScalarRep u v) :
    (a.join b u).map Record.toReal = a.toReal.join b.toReal v := by
  unfold Record.join Record.toReal
  split
  · rfl
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    cases a; cases b; simp_all [ScalarRep]

-- Sketch: Both scalar comparisons are equal. The same branch
-- emits its optional remainder, with the related subtraction.
theorem Record.splice_rat (a b : Record ℚ V) :
    RatLink Record.ListRep (Record.splice a b) (Record.splice a.toReal b.toReal) := by
  unfold Record.splice
  refine (ratLink_le (show ScalarRep a.amount a.toReal.amount from rfl)
    (show ScalarRep b.amount b.toReal.amount from rfl)).bind_eq fun (ab : Bool) => ?_
  refine (ratLink_le (show ScalarRep b.amount b.toReal.amount from rfl)
    (show ScalarRep a.amount a.toReal.amount from rfl)).bind_eq fun (ba : Bool) => ?_
  cases ab <;> cases ba
  · refine (ratLink_sub (show ScalarRep a.amount a.toReal.amount from rfl)
      (show ScalarRep b.amount b.toReal.amount from rfl)).bind fun x y hxy => ?_
    apply RatLink.pure
    unfold Record.ListRep
    rw [List.map_cons, Record.join_toReal a b (show ScalarRep b.amount b.toReal.amount from rfl)]
    congr 2
    simpa [Record.toReal, ScalarRep] using hxy
  · refine (ratLink_sub (show ScalarRep a.amount a.toReal.amount from rfl)
      (show ScalarRep b.amount b.toReal.amount from rfl)).bind fun x y hxy => ?_
    apply RatLink.pure
    unfold Record.ListRep
    rw [List.map_cons, Record.join_toReal a b (show ScalarRep b.amount b.toReal.amount from rfl)]
    congr 2
    simpa [Record.toReal, ScalarRep] using hxy
  · refine (ratLink_sub (show ScalarRep b.amount b.toReal.amount from rfl)
      (show ScalarRep a.amount a.toReal.amount from rfl)).bind fun x y hxy => ?_
    apply RatLink.pure
    unfold Record.ListRep
    rw [List.map_cons, Record.join_toReal a b (show ScalarRep a.amount a.toReal.amount from rfl)]
    congr 2
    simpa [Record.toReal, ScalarRep] using hxy
  · exact RatLink.pure (Record.join_toReal a b (show ScalarRep a.amount a.toReal.amount from rfl))

end BlockFlow.Impl.Shortcut
