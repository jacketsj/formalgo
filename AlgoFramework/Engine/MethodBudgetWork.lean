import Engine.MethodBudgetTrace
import Engine.MethodGatherWork
import Engine.Library.MergeSort.Work

/-!
# Measured prepaid guards

The guard visits precisely the affordable request prefix and tests
the next unaffordable request once. Count those tests explicitly,
including an abort, and preserve the exact unused scalar budget.
A fixed-size measured subroutine reserves its proven complete-path
local allowance on an abort, since the aborted prefix is extendible
to a completed path when the reply types are inhabited.
-/

namespace Engine.Method

open Engine

variable {Q A B : Type} {R : Q → Type}

/-- The actual scalar fee guard, counting each visited comparison
and the terminal branch. -/
def budgetedCount (price : Q → ℕ) (b : ℕ) : Method R A →
    Method R (Charged (Option A × ℕ))
  | .done a => pure (Charged.pay 1 (some a,b))
  | .call q k =>
    if price q ≤ b then .call q fun x => do
      let z ← budgetedCount price (b-price q) (k x)
      pure ⟨z.value,z.cost+1⟩
    else pure (Charged.pay 1 (none,b))

/-- Erase the guard's count to recover its remaining-credit trace. -/
-- Sketch: Both branches debit the same scalar fee and retain the
-- same result tag and remaining allowance.
theorem budgetedCount_erase (price : Q → ℕ) (b : ℕ) (p : Method R A) :
    Charged.value <$> budgetedCount price b p = budgetedTrace price b p := by
  induction p generalizing b with
  | done a => rfl
  | call q k ih =>
    simp only [budgetedCount, budgetedTrace]
    split
    · change Method.call q (fun x => Charged.value <$> (do
          let z ← budgetedCount price (b-price q) (k x)
          pure (⟨z.value,z.cost+1⟩ : Charged (Option A × ℕ)))) =
        Method.call q (fun x => budgetedTrace price (b-price q) (k x))
      congr 1
      funext x
      simp only [bind_pure_comp]
      rw [Functor.map_map]
      exact ih x _
    · rfl

/-- With unit-minimum request fees, every tested affordable call is
paid for, and there is at most one final terminal or abort charge. -/
-- Sketch: Debit the current scalar fee, apply induction to the
-- continuation, and add its current guard check.
theorem budgetedCount_cost (price : Q → ℕ) (hprice : ∀ q, 1 ≤ price q)
    (b : ℕ) (p : Method R A) :
    (budgetedCount price b p).Ensures (fun z =>
      z.value.2 ≤ b ∧ z.cost ≤ b-z.value.2+1) := by
  induction p generalizing b with
  | done a => simp [budgetedCount]
  | call q k ih =>
    unfold budgetedCount
    split
    next h =>
      intro x
      rw [ensures_bind]
      refine (ih x (b-price q)).weaken ?_
      intro z hz
      change z.value.2 ≤ b ∧ z.cost+1 ≤ b-z.value.2+1
      have hp := hprice q
      omega
    next _ => simp

/-- Mapping a successful value commutes with the remaining-credit
trace, including abort behavior. -/
-- Sketch: Induct through affordable calls and leave abort unchanged.
theorem budgetedTrace_map (price : Q → ℕ) (b : ℕ) (f : A → B) (p : Method R A) :
    (fun z => (z.1.map f,z.2)) <$> budgetedTrace price b p =
      budgetedTrace price b (f <$> p) := by
  induction p generalizing b with
  | done a => rfl
  | call q k ih =>
    change _ = budgetedTrace price b (Method.call q fun x => f <$> k x)
    simp only [budgetedTrace]
    split
    · exact congrArg (Method.call q) (funext fun x => ih x (b-price q))
    · rfl

/-- A prefix residual follows actual replies until the guard
completes or stops at an unaffordable request. -/
inductive GuardPath (price : Q → ℕ) :
    ℕ → Method R A → Option A → ℕ → Method R A → Prop where
  | done (b : ℕ) (a : A) : GuardPath price b (.done a) (some a) b (.done a)
  | abort (b : ℕ) (q : Q) (k : R q → Method R A) (h : b < price q) :
      GuardPath price b (.call q k) none b (.call q k)
  | step (b : ℕ) (q : Q) (k : R q → Method R A) (x : R q)
      (h : price q ≤ b) {o : Option A} {r : ℕ} {tail : Method R A}
      (rest : GuardPath price (b-price q) (k x) o r tail) :
        GuardPath price b (.call q k) o r tail

/-- Every guard result follows an actual prefix, with exactly the
stated remaining credit and residual continuation. -/
-- Sketch: Construct the path along the recursive guard evaluation.
theorem budgetedTrace_path (price : Q → ℕ) (b : ℕ) (p : Method R A) :
    (budgetedTrace price b p).Ensures (fun z =>
      ∃ tail, GuardPath price b p z.1 z.2 tail) := by
  induction p generalizing b with
  | done a => exact ⟨_, .done b a⟩
  | call q k ih =>
    unfold budgetedTrace
    split
    next h =>
      intro x
      exact (ih x (b-price q)).weaken fun _ hz =>
        ⟨hz.choose, .step b q k x h hz.choose_spec⟩
    next h =>
      exact ⟨_, .abort b q k (Nat.lt_of_not_ge h)⟩

/-- A completed-path postcondition holds at the residual of every
actual guard prefix. -/
-- Sketch: Follow only the selected replies in the original method.
theorem GuardPath.residual {price : Q → ℕ} {b r : ℕ} {o : Option A}
    {p tail : Method R A} (h : GuardPath price b p o r tail)
    {P : A → Prop} (hp : p.Ensures P) : tail.Ensures P := by
  induction h with
  | done => exact hp
  | abort => exact hp
  | step _ _ _ x _ _ ih => exact ih (hp x)

/-- A residual method with inhabited replies has a full
continuation to a result satisfying its completed-path postcondition. -/
-- Sketch: Follow an inhabitant at each remaining request.
theorem completes (hR : ∀ q, Nonempty (R q)) (p : Method R A) {P : A → Prop}
    (hp : p.Ensures P) : ∃ a, P a := by
  induction p with
  | done a => exact ⟨a,hp⟩
  | call q k ih =>
    obtain ⟨x⟩ := hR q
    exact ih x (hp x)

/-- Every partial guard path extends to a completed reply of its
original continuation. A uniform completion allowance dominates
each prefix of a monotone local charge. -/
-- Sketch: Restrict the postcondition to the same residual branch,
-- then complete it using inhabited replies.
theorem GuardPath.completes {price : Q → ℕ} {b r : ℕ} {o : Option A}
    {p tail : Method R A} (h : GuardPath price b p o r tail)
    (hR : ∀ q, Nonempty (R q)) {P : A → Prop} (hp : p.Ensures P) :
    ∃ a, P a :=
  Method.completes hR tail (h.residual hp)

/-- Run a fixed-size measured subroutine under a scalar cap.
Reserve its full local allowance on an abort. On success retain
its recorded local work. Add the guard count in both branches. -/
def capMeasured (price : Q → ℕ) (b reserve : ℕ) (p : Method R (Charged A)) :
    Method R (Charged (Option A × ℕ)) :=
  (fun z =>
    match z.value.1 with
    | none => Charged.pay (z.cost+reserve) (none,z.value.2)
    | some a => Charged.pay (z.cost+a.cost) (some a.value,z.value.2)) <$>
      budgetedCount price b p

/-- The capped measured subroutine performs exactly the guarded
numerical requests. -/
-- Sketch: Compose guard erasure with mapping compatibility.
theorem capMeasured_erase (price : Q → ℕ) (b reserve : ℕ) (p : Method R (Charged A)) :
    Charged.value <$> capMeasured price b reserve p =
      budgetedTrace price b (Charged.value <$> p) := by
  rw [capMeasured]
  have h : (fun z : Charged (Option (Charged A) × ℕ) =>
      (match z.value.1 with
      | none => Charged.pay (z.cost+reserve) (none,z.value.2)
      | some a => Charged.pay (z.cost+a.cost) (some a.value,z.value.2)).value) =
      (fun z => (z.value.1.map Charged.value,z.value.2)) := by
    funext z
    cases z.value.1 <;> rfl
  rw [Functor.map_map, h]
  have he := budgetedCount_erase price b p
  have hm := budgetedTrace_map price b Charged.value p
  rw [← he] at hm
  rw [Functor.map_map] at hm
  exact hm

/-- Structural reserve and paid guard checks bound the output
charge regardless of success or failure. -/
-- Sketch: Use the subroutine's work postcondition on success and
-- reserve the whole bound on failure.
theorem capMeasured_cost (price : Q → ℕ) (hprice : ∀ q, 1 ≤ price q)
    (b reserve : ℕ) (p : Method R (Charged A))
    (hp : p.Ensures (fun z => z.cost ≤ reserve)) :
    (capMeasured price b reserve p).Ensures (fun z =>
      z.value.2 ≤ b ∧ z.cost ≤ reserve+(b-z.value.2)+1) := by
  have hs := budgetedTrace_success price b hp
  rw [← budgetedCount_erase price b p, ensures_map] at hs
  have hc := budgetedCount_cost price hprice b p
  rw [capMeasured, ensures_map]
  refine (Method.ensures_both hc hs).weaken ?_
  intro z hz
  cases h : z.value.1
  · exact ⟨hz.1.1, by simp only [h, Charged.pay_cost, Charged.pay_value]; omega⟩
  · rename_i a
    have ha := hz.2 a h
    exact ⟨hz.1.1, by simp only [h, Charged.pay_cost, Charged.pay_value]; omega⟩

end Engine.Method
