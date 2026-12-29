import BlockFlow.Impl.Runtime.GuardAdvance

/-!
# Measured retry controller for capped indexed trials

Keep the scalar credit through initialization, the visited tape
prefix and the exact residual comparison. A new retry is begun
only after a successful completed check. Count the actual guard
checks, draw traversal and retry dispatch. The physical numerical
state operations are handled by the finite solver representation;
the controller does not charge an eager full-tape conversion.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q K : ℕ}

/-- One initialized attempt, retaining the consumed prefix meter. -/
def attemptGuardWork (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D) (b : ℕ) :
    Method (OpRet V) (Charged (Option ((Fin N → V) × (Fin p → V)) × ℕ)) := do
  let z ← Method.budgetedCount (opFee hCost) b ((buildM d).link (fProv cf h))
  match z.value.1 with
  | none => pure (Charged.pay (z.cost+3) (none,z.value.2))
  | some init =>
    let a ← advanceGuardWork d cf h rate cut D up down bis hCost g K 0 (by omega) init z.value.2
    pure ⟨(a.value.1.map fun s => (s.r,s.v),a.value.2),z.cost+a.cost+3⟩

/-- The attempt returns the same numerical result and remaining
credit as its indexed trace. -/
-- Sketch: Project initialization, the measured cursor, and the
-- final iterate readout at the actual returned state.
theorem attemptGuardWork_erase (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D) (b : ℕ) :
    Charged.value <$> attemptGuardWork d cf h rate cut D up down bis hCost g b =
      Method.budgetedTrace (opFee hCost) b
        ((attemptIndexed d rate cut D up down bis g).link (fProv cf h)) := by
  rw [attemptIndexed, Method.link_bind, Method.budgetedTrace_bind,
    ← Method.budgetedCount_erase]
  simp only [attemptGuardWork, ←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext z
  cases hval : z.value.1 with
  | none => rfl
  | some init =>
    simp only [Method.link_bind, Method.budgetedTrace_bind]
    rw [← advanceGuardWork_erase d cf h rate cut D up down bis hCost g K 0 (by omega)
      init z.value.2]
    simp only [←bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext a
    cases a.value.1 <;> rfl

/-- A single attempt's controller work is bounded by its actual
scalar credit consumed plus a constant terminal allowance. -/
-- Sketch: Add the initialization guard, cursor bound and
-- the constant dispatch/readout fee.
theorem attemptGuardWork_cost (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (hc : 1 ≤ hCost) (g : Fin K → Fin D × Fin D) (b : ℕ) :
    (attemptGuardWork d cf h rate cut D up down bis hCost g b).Ensures
      (fun z => z.value.2 ≤ b ∧ z.cost ≤ 8*(b-z.value.2)+13) := by
  unfold attemptGuardWork
  rw [Method.ensures_bind]
  refine (Method.budgetedCount_cost (opFee hCost) (opFee_one_le hCost hc) b
    ((buildM d).link (fProv cf h))).weaken ?_
  intro z hz
  cases hval : z.value.1 with
  | none =>
    change z.value.2 ≤ b ∧ z.cost+3 ≤ 8*(b-z.value.2)+13
    omega
  | some init =>
    rw [Method.ensures_bind]
    refine (advanceGuardWork_cost d cf h rate cut D up down bis hCost hc g K 0
      (by omega) init z.value.2).weaken ?_
    intro a ha
    change a.value.2 ≤ b ∧ z.cost+a.cost+3 ≤ 8*(b-a.value.2)+13
    omega

/-- Guard each retry and its residual check. The two option layers
distinguish scalar-budget abort from a completed unsuccessful solve. -/
def solveGuardWork (d : SysData V N p q) (cf : FCoefs V N) (h eta rate cut : V)
    (D up down bis hCost : ℕ) :
    List (Fin K → Fin D × Fin D) → ℕ →
      Method (OpRet V) (Charged (Option (Option ((Fin N → V) × (Fin p → V))) × ℕ))
  | [], b => pure (Charged.pay 1 (some none,b))
  | g :: gs, b => do
    let z ← attemptGuardWork d cf h rate cut D up down bis hCost g b
    match z.value.1 with
    | none => pure (Charged.pay (z.cost+3) (none,z.value.2))
    | some a =>
      let ok ← Method.budgetedCount (opFee hCost) z.value.2
        ((residualCheckM d eta a.1 a.2).link (fProv cf h))
      match ok.value.1 with
      | none => pure (Charged.pay (z.cost+ok.cost+4) (none,ok.value.2))
      | some true => pure (Charged.pay (z.cost+ok.cost+4) (some (some a),ok.value.2))
      | some false =>
        let r ← solveGuardWork d cf h eta rate cut D up down bis hCost gs ok.value.2
        pure ⟨r.value,z.cost+ok.cost+r.cost+4⟩

/-- The metered retries are the exact original capped indexed solver. -/
-- Sketch: Substitute the projected attempt, projected residual
-- guard and recursive retry trace, at the same branch values.
theorem solveGuardWork_erase (d : SysData V N p q) (cf : FCoefs V N)
    (h eta rate cut : V) (D up down bis hCost : ℕ)
    (gs : List (Fin K → Fin D × Fin D)) (b : ℕ) :
    Charged.value <$> solveGuardWork d cf h eta rate cut D up down bis hCost gs b =
      Method.budgetedTrace (opFee hCost) b (solveIndexed d cf h eta rate cut D up down bis K gs) := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih =>
    rw [solveIndexed, Method.budgetedTrace_bind, ← attemptGuardWork_erase]
    simp only [solveGuardWork, ←bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext z
    cases hz : z.value.1 with
    | none => rfl
    | some a =>
      dsimp only
      rw [Method.budgetedTrace_bind, ← Method.budgetedCount_erase]
      simp only [←bind_pure_comp, bind_assoc, pure_bind]
      congr 1
      funext ok
      cases hok : ok.value.1 with
      | none => rfl
      | some check =>
        cases check
        · simp only [if_false, bind_assoc, pure_bind]
          rw [bind_pure_comp]
          exact ih _
        · rfl

/-- Across the whole retry list only paid-prefix work and a
constant per visited retry are charged. A large tape length never
inflates the control work of an aborted or early-stopping attempt. -/
-- Sketch: Add the attempt envelope and residual guard checks;
-- debit the same scalar credit before each recursive retry.
theorem solveGuardWork_cost (d : SysData V N p q) (cf : FCoefs V N)
    (h eta rate cut : V) (D up down bis hCost : ℕ) (hc : 1 ≤ hCost)
    (gs : List (Fin K → Fin D × Fin D)) (b : ℕ) :
    (solveGuardWork d cf h eta rate cut D up down bis hCost gs b).Ensures
      (fun z => z.value.2 ≤ b ∧ z.cost ≤ 8*(b-z.value.2)+18*gs.length+1) := by
  induction gs generalizing b with
  | nil => simp [solveGuardWork]
  | cons g gs ih =>
    simp only [solveGuardWork, Method.ensures_bind, List.length_cons]
    refine (attemptGuardWork_cost d cf h rate cut D up down bis hCost hc g b).weaken ?_
    intro z hz
    cases hval : z.value.1 with
    | none =>
      change z.value.2 ≤ b ∧ z.cost+3 ≤ 8*(b-z.value.2)+18*(gs.length+1)+1
      omega
    | some a =>
      rw [Method.ensures_bind]
      refine (Method.budgetedCount_cost (opFee hCost) (opFee_one_le hCost hc) z.value.2
        ((residualCheckM d eta a.1 a.2).link (fProv cf h))).weaken ?_
      intro ok hok
      cases hcheck : ok.value.1 with
      | none =>
        change ok.value.2 ≤ b ∧ z.cost+ok.cost+4 ≤ 8*(b-ok.value.2)+18*(gs.length+1)+1
        omega
      | some check =>
        cases check
        · rw [Method.ensures_bind]
          refine (ih ok.value.2).weaken ?_
          intro r hr
          change r.value.2 ≤ b ∧ z.cost+ok.cost+r.cost+4 ≤
            8*(b-r.value.2)+18*(gs.length+1)+1
          omega
        · change ok.value.2 ≤ b ∧ z.cost+ok.cost+4 ≤ 8*(b-ok.value.2)+18*(gs.length+1)+1
          omega

end BlockFlow.Impl.Runtime
