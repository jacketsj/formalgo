import BlockFlow.Applications.Circuit.Local.Work

/-! # Reusable static circuit provider

The prepared layout, inverse ranks and localized DAGs are actual
stored tables. Preparing them costs one sparse membership pass,
one inverse pass and one conversion per original gate. A later
full or single-block provider is given the prepared record and
never reruns those passes. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable Finset

variable {J K : Nat}

structure Prepared (key : Fin J→Fin K) (C : ∀ B,BlockCost key B) where
  layout : Layout J K
  valid : Valid layout key
  ranks : Vector Nat J
  rank_valid : RankRep layout ranks
  table : Table layout
  table_valid : ∀ B,table.get B=(localize valid ranks rank_valid B (C B)).value

/-- All static preparation is performed only once. -/
def prepareCircuits (key : Fin J→Fin K) (C : ∀ B,BlockCost key B) : Charged (Prepared key C) :=
  let lp := CostTable.preparePlan key
  let hl : Valid lp.value key := by rw [preparePlan_value]; exact rows_valid key
  let rp := rankPlan lp.value
  let hr := rankPlan_rep hl
  let cp := tablePlan hl rp.value hr C
  ⟨⟨lp.value,hl,rp.value,hr,cp.value,tablePlan_get hl rp.value hr C⟩,lp.cost+rp.cost+cp.cost⟩

-- Sketch: Add the three actual preparation bills. The inverse
-- and the row layout use exactly J group entries and K rows.
theorem prepareCircuits_cost (key : Fin J→Fin K) (C : ∀ B,BlockCost key B) :
    (prepareCircuits key C).cost ≤ 18*J+13*K+6*(∑ B,(C B).circuit.size) := by
  let lp := CostTable.preparePlan key
  have hl : Valid lp.value key := by rw [preparePlan_value]; exact rows_valid key
  let rp := rankPlan lp.value
  let hr := rankPlan_rep hl
  have h₁ := preparePlan_cost key
  change lp.cost ≤ _ at h₁
  have h₂ := rankPlan_cost hl
  change rp.cost ≤ _ at h₂
  have h₃ := tablePlan_cost hl rp.value hr C
  change lp.cost+rp.cost+(tablePlan hl rp.value hr C).cost ≤ _
  omega

variable {key : Fin J→Fin K} {C : ∀ B,BlockCost key B} {V : Type}

/-- Local oracle using an already prepared circuit table. -/
def Prepared.calls (p : Prepared key C) (literal : ℝ→V) : Calls p.layout V := Local.calls p.table literal

-- Sketch: The representation certificate identifies each already
-- stored circuit. This equality observes the calls, without
-- carrying out the reference preparation during actual queries.
theorem Prepared.calls_eq (p : Prepared key C) (literal : ℝ→V) :
    p.calls literal=Local.calls (tablePlan p.valid p.ranks p.rank_valid C).value literal := by
  funext B u
  unfold Prepared.calls Local.calls
  rw [p.table_valid B,tablePlan_get]

/-- Cost and gradient provider over the complete original input. -/
def Prepared.fullM (p : Prepared key C) (literal : ℝ→V) (x : Fin J→V) : Method (OpRet V) (V×(Fin J→V)) :=
  CostTable.fullM p.layout (p.calls literal) x

def Prepared.fullCountedM (p : Prepared key C) (literal : ℝ→V) (x : Fin J→V) :
    Method (OpRet V) (Charged (V×(Fin J→V))) :=
  CostTable.fullCountedM p.layout (p.calls literal) x

theorem Prepared.calls_accounts (p : Prepared key C) (literal : ℝ→V) (B : Fin K)
    (u : Fin (width p.layout B)→V) (hCost : Nat) :
    (p.calls literal B u).Accounts (opFee hCost) (fun z t=>z.cost+t ≤ 26*(C B).circuit.size+width p.layout B+8) := by
  rw [p.calls_eq literal]
  exact prepared_calls_accounts p.valid p.ranks p.rank_valid C literal B u hCost

theorem Prepared.full_accounts (p : Prepared key C) (literal : ℝ→V) (x : Fin J→V) (hCost : Nat) :
    (p.fullCountedM literal x).Accounts (opFee hCost) (fun z t=>z.cost+t ≤ 12*J+13*K+26*(∑ B,(C B).circuit.size)+3) := by
  unfold Prepared.fullCountedM
  rw [p.calls_eq]
  exact fullCircuit_accounts p.valid p.ranks p.rank_valid C literal x hCost

-- Sketch: The measured full call bounds the ordinary method's scalar
-- requests as well, because the recorded structural charge is nonnegative.
theorem Prepared.full_within (p : Prepared key C) (literal : ℝ→V) (x : Fin J→V) (hCost : Nat) :
    (p.fullM literal x).Within (opFee hCost) (12*J+13*K+26*(∑ B,(C B).circuit.size)+3) := by
  have hw : (p.fullCountedM literal x).Within (opFee hCost) (12*J+13*K+26*(∑ B,(C B).circuit.size)+3) :=
    (p.full_accounts literal x hCost).weaken (fun _ _ h=>by omega)
  exact Method.Within.map hw Charged.value

variable {n m : Nat} (P : Partition m J K) (N : Network n m) (C₀ : ∀ B,BlockCost P.block B)

-- Sketch: The actual stored local circuits have the exact
-- observation of their individually localized source circuits.
-- Hence the local provider contract holds for the prepared data.
theorem Prepared.localSpec (p : Prepared P.block C₀) :
    LocalSpec (problem P N C₀) p.valid p.ranks p.rank_valid (p.calls id) := by
  rw [p.calls_eq]
  exact calls_spec P N C₀ p.valid p.ranks p.rank_valid

theorem Prepared.full_correct (p : Prepared P.block C₀) (x : Fin J→ℝ) (hx : ∀ j,0 < x j) :
    evalExact (p.fullM id x)=((problem P N C₀).totalCost x,Gen.Curvature.costGrad (problem P N C₀).totalCost x) :=
  fullM_correct (problem P N C₀) p.valid p.ranks p.rank_valid _ (Prepared.localSpec P N C₀ p) x hx
    ((has_gradient P N C₀ x hx).differentiableAt)

end BlockFlow.Applications.Circuit.Local
