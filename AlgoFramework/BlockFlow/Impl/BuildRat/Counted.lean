import BlockFlow.Impl.BuildRat.Measured
import BlockFlow.Impl.BuildDataCost
import Engine.MethodPostprocess

/-! The finite rational interpreter retains its actual scalar request
count. Unsupported nonlinear operations terminate immediately, and their
attempt is retained in the count. Successful sparse builder paths also
retain the independent structural charge of the measured builder. -/

namespace BlockFlow.Spec
open Engine

/-- Execute the actual rational reply branch and charge every attempted
scalar operation, including one unsupported request on a failed path. -/
def evalRatCount {A : Type} : Method (OpRet ℚ) A → Charged (Option A)
  | .done a => Charged.free (some a)
  | .call q k => match replyRat q with
    | none => Charged.pay 1 none
    | some x => (evalRatCount (k x)).thenDo (Charged.pay 1)

/-- Erasing the arithmetic count leaves exactly the rational interpreter. -/
-- Sketch: Both methods follow the same actual reply at each node.
theorem evalRatCount_value {A : Type} (p : Method (OpRet ℚ) A) :
    (evalRatCount p).value=evalRat p := by
  induction p with
  | done => rfl
  | call q k ih =>
    change (evalRatCount (.call q k)).value=(replyRat q).bind (fun x => evalRat (k x))
    unfold evalRatCount
    cases replyRat q with
    | none => rfl
    | some x => exact ih x

/-- The exact count on a successful rational path satisfies every
account of its request tree. -/
-- Sketch: Each interpreted continuation inherits the account with
-- one additional operation.
theorem evalRatCount_accounts {A : Type} (p : Method (OpRet ℚ) A) (P : A → ℕ → Prop)
    (h : p.Accounts (fun _ => 1) P) (a : A) (he : (evalRatCount p).value=some a) :
    P a (evalRatCount p).cost := by
  induction p generalizing P with
  | done x =>
    have hx : x=a := Option.some.inj he
    subst x
    exact h
  | call q k ih =>
    unfold evalRatCount at he ⊢
    cases hx : replyRat q with
    | none => simp [hx,Charged.pay] at he
    | some x =>
      simp only [hx] at he ⊢
      have h' := ih x (fun a t => P a (1+t)) (h x) he
      change P a ((evalRatCount (k x)).cost+1)
      simpa only [Nat.add_comm 1] using h'

end BlockFlow.Spec

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Spec
variable {n m J L K : ℕ}

/-- A successful measured build carries its exact arithmetic count. -/
def counted (x : IpmIn ℚ n m J L K) := evalRatCount (Build.dataWork x)

-- Sketch: Erasure through the rational reply interpreter.
theorem counted_value (x : IpmIn ℚ n m J L K) : (counted x).value=build x := evalRatCount_value _

/-- The scalar allowance depends only on actual sparse list visits. -/
def arithmeticFee (x : IpmIn ℚ n m J L K) : ℕ :=
  100*(n+m+J+K+1)+20*∑ k, ((x.cuts k).map (fun u => (vinc x u).length+2)).sum+
    ∑ v, (x.inc v).length+2*∑ j, (x.members j).length+J

-- Sketch: Erase the independent local structural work, apply the
-- scalar request theorem, then follow the actual rational path.
theorem counted_cost (x : IpmIn ℚ n m J L K) : (counted x).cost ≤ arithmeticFee x := by
  have hw : (Build.dataWork x).Within (fun _ => 1) (arithmeticFee x) := by
    rw [←Method.within_map_iff (Build.dataWork x) Charged.value,Build.dataWork_erase,Build.data_eq]
    have he : opFee (V:=ℚ) 1 = (fun _ => 1) := by funext q; cases q <;> rfl
    rw [←he]
    exact buildDataM_within x 1
  obtain ⟨z,hz,_,_,_,_⟩ := build_spec x
  exact evalRatCount_accounts _ _ hw z ((counted_value x).trans hz)

end BlockFlow.Impl.BuildRat
