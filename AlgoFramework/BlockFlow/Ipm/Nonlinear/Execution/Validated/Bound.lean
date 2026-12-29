import BlockFlow.Ipm.Nonlinear.Execution.Validated.Refine
import BlockFlow.Ipm.Driver.CutSize

/-! # Public hierarchy and structural validation allowance

The existing measured hierarchy has a near-linear polynomial
coefficient in the logarithm of the data scale. The extra sparse
member packing and validation cost has a linear coefficient
in that same logarithm. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Validated

open Engine Spec Gen Driver Approx.Level Execution.Hierarchy

variable {I : BlockInstance} (d : Problem I)

noncomputable def extraFee (a : Nat) := chargedCombinedFee d a + validationFee d

/-- The recorded hierarchy charges, consumed bits and validation
charge share the stated public allowance on every replay path. -/
theorem familyM_combined_accounts (a : Nat) (X : I.Coord → ℝ)
    (hX : InRange I d.R X) (xs : List Nat) (i hCost : Nat) :
    (familyM d a X xs i).Accounts (opFee hCost)
      (fun z t => i ≤ z.1.2 ∧ t+(z.1.2-i)+z.2+
        (guardPlan (cutOverlap d.R) z.1.1).cost ≤ extraFee d a) :=
  (familyM_accounts d a X hX xs i hCost).weaken (fun _ _ h => by
    unfold extraFee chargedCombinedFee
    omega)

-- Sketch: All paths retain at most logarithmically many partition
-- layers. Connectedness bounds the split vertex count by a
-- constant times the original number of edges.
theorem validationFee_le :
    validationFee d ≤ 6416*(I.m+1)*(scaleBits d.R+1) := by
  let M := I.m+1
  let E := scaleBits d.R+1
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hn := Work.size_le d.connected hm
  have hN : I.n+I.m ≤ 3*M := by dsimp [M]; omega
  have hL : levelCountBound (cutSize d.R) ≤ 112*E := by
    unfold levelCountBound E
    linarith [cut_logCount_le d.data.two_le]
  have hE : 1 ≤ E := by dsimp [E]; omega
  have hM : 1 ≤ M := by dsimp [M]; omega
  have h1 : I.n+I.m ≤ 3*M*E :=
    hN.trans (by simpa using Nat.mul_le_mul_left (3*M) hE)
  have h2 := Nat.mul_le_mul hL hN
  have h3 : 23 ≤ 23*M*E := by
    exact (by simpa using Nat.mul_le_mul_left 23 hM : 23 ≤ 23*M).trans
      (by simpa using Nat.mul_le_mul_left (23*M) hE)
  unfold validationFee guardBudget
  calc
    _ ≤ 3*(3*M*E)+19*((112*E)*(3*M))+23*M*E :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h1)
        (Nat.mul_le_mul_left 19 h2)) h3
    _ = _ := by dsimp [M,E]; ring

theorem extraFee_poly (a : Nat) :
    ∃ C k : Nat, ∀ {I : BlockInstance} (d : Problem I),
      extraFee d a ≤ C*(I.m+1)*(scaleBits d.R+1)^k := by
  obtain ⟨C,j,hC⟩ := chargedCombinedFee_poly a
  refine ⟨C+6416,max j 1,?_⟩
  intro I d
  let e := scaleBits d.R+1
  have he : 1 ≤ e := by dsimp [e]; omega
  have hbase : scaleBits d.R ≤ e := Nat.le_succ _
  have hc : chargedCombinedFee d a ≤ C*(I.m+1)*e^(max j 1) :=
    (hC d).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hbase j).trans (Nat.pow_le_pow_right he (le_max_left _ _))))
  have he' : e ≤ e^(max j 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right he (le_max_right j 1)
  have hv : validationFee d ≤ 6416*(I.m+1)*e^(max j 1) :=
    (validationFee_le d).trans (Nat.mul_le_mul_left _ he')
  unfold extraFee
  exact (Nat.add_le_add hc hv).trans_eq (by dsimp [e]; ring)

end BlockFlow.Ipm.Nonlinear.Execution.Validated
