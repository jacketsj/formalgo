import BlockFlow.Impl.Finite.OuterReadout

/-!
# Applying the owned numerical solver to a represented point

The runner receives only the encoded solver input and the finite
readout arguments. Its cost is split between the counted solver
traversal and the two sparse updates. The same theorem applies to
any prepared system whose answer implies the strict margins.
-/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.Independent
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep BlockFlow.Gen BlockFlow.Gen.Curvature

variable {n m J L K : ℕ} {V : Type}

def execute (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (u : ParameterData) (input : Retry.Input) :
    Charged (Option (PointData n m J)) :=
  (Charged.pay (Retry.controllerWork input) (Retry.flagResult input)).thenDo
    (readout p x S N u)

variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s : IpmState I}
variable (p : PointData I.n I.m I.J) (S : ℕ) (st : I.Stage) (Γ : ℝ)
variable {hτ : 0 ≤ st.tau}
variable (c : TrimmedCallInput (p.model S st Γ) d.w d.L d.ε hτ) (k : ℕ)
variable (x : IpmIn V I.n I.m I.J c.cuts.length I.K)

structure StepSpec (F : List (Fin 2) → Charged (Option (PointData I.n I.m I.J)))
    (phase : Phase) (r bits retries : ℕ) (budget : ℝ) : Prop where
  cost : ∀ xs, ((F xs).cost : ℝ) ≤ budget
  valid : ∀ xs, xs.length = bits → ∀ q, (F xs).value = some q →
    ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r (q.model S st (Γ / 10))
  failure : (Law.uniform (Fin 2)).probability bits
    (fun xs => (F xs).value = none) ≤ (1 / 4 : ℚ) ^ retries

-- Sketch: Read the natural flag once. A successful buffer supplies
-- the strict margins for the sparse point update. A failed tape
-- remains exactly a failure after readout.
theorem execute_spec
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r + 1) s)
    (hS : sharpGrid d.R ≤ S) (hst : st = s.st) (hΓ : Γ = 5 * s.Γ)
    (hi : ∀ w e, e ∈ x.inc w ↔ x.tail e = w ∨ x.head e = w)
    (ht : x.tail = I.G.tail) (hh : x.head = I.G.head)
    (hc : ∀ j : Fin c.cuts.length, (x.cuts j).toFinset = c.cuts.get j)
    (hD : (c.overlap : ℝ) ≤ dyadicScale d.R ^ 8)
    (u : ParameterData) (hα : (u.alpha : Fraction).model = c.params.alpha)
    (hstep : u.h.model = c.params.h) (retries : ℕ) (B : ℝ)
    (h : (trimmedProgram d c k).Answers retries (trimmedRefines d c k) B) :
    let a := trimmedProgram d c k
    StepSpec d S st Γ (fun xs => execute p x S a.n u (a.retryInput retries xs))
      phase r (retries * a.bitCount) retries
      (B + ((1 + 150 * (I.n + I.m + I.J + c.cuts.length + Point.volume x + 1) : ℕ) : ℝ)) := by
  intro a
  have he (xs : List (Fin 2)) :
      (execute p x S a.n u (a.retryInput retries xs)).value =
        (a.ownedAnswer retries xs).map (fun z => (unpack p x S a.n u z).value) :=
    readout_value _ _ _ _ _ _
  constructor
  · intro xs
    rw [execute, Charged.thenDo_cost, Charged.pay_cost, Nat.cast_add]
    exact add_le_add (h.charge xs) (Nat.cast_le.mpr (readout_cost _ _ _ _ _ _))
  · intro xs hlen q hq
    rw [he] at hq
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact updatePlan_correct d hs p S hS st Γ hst hΓ c k x hi ht hh hc hD
      u.alpha u.h hα hstep z (h.safe xs hlen z hz)
  · simp only [he, Option.map_eq_none_iff]
    exact h.failure

end BlockFlow.Impl.Finite.Outer
