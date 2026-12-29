import Engine.Wide.ArithmeticExact

/-! # Polynomial simulated arithmetic cost

The two slower operations supply independently verified polynomial
prices. Only the selected operation is evaluated, so its exact
result-width premise suffices. Every other branch and the final
bit clamp have a linear width charge.
-/
namespace Engine.Wide.VM

open Engine MachineKit.Control

-- Sketch: Seven fixed tests choose one already priced region.
-- The selected branch alone incurs its arithmetic charge.
theorem dispatch_region_le (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·))
    (x : Args) (B : Nat)
    (h0 : x.1=0 → literalRegion.plan.cost x ≤ B)
    (h1 : x.1=1 → (operandRegion Bits.addRegion).plan.cost x ≤ B)
    (h2 : x.1=2 → (operandRegion Bits.subRegion).plan.cost x ≤ B)
    (h3 : x.1=3 → (operandRegion mul.code).plan.cost x ≤ B)
    (h4 : x.1=4 → (operandRegion div.code).plan.cost x ≤ B)
    (h5 : x.1=5 → (operandRegion Bits.lessRegion).plan.cost x ≤ B)
    (h11 : x.1=11 → equalityRegion.plan.cost x ≤ B)
    (hcopy : copyRegion.plan.cost x ≤ B) :
    (dispatchRegion mul div).plan.cost x ≤ B+7 := by
  simp only [dispatchRegion,VerifiedRegion.branch_cost]
  split_ifs with he0 he1 he2 he3 he4 he5 he11
  · have h := h0 he0; omega
  · have h := h1 he1; omega
  · have h := h2 he2; omega
  · have h := h3 he3; omega
  · have h := h4 he4; omega
  · have h := h5 he5; omega
  · have h := h11 he11; omega
  · omega

-- Sketch: Take a common exponent at least one and at least both
-- supplied exponents. Add the linear charge of the final clamp,
-- scalar control, and operand framing.
theorem dispatch_priced (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) :
    ∃ K d : Nat, ∀ op c L a b, a < 2^L → b < 2^L →
      (op=2 → b ≤ a) → calculate op c a b < 2^L →
      (code mul div).plan.cost (op,c,L,Bits.encode L a,Bits.encode L b) ≤ K*(L+1)^d := by
  obtain ⟨Km,dm,hm⟩ := mul.priced
  obtain ⟨Kd,dd,hd⟩ := div.priced
  let e := max 1 (max dm dd)
  refine ⟨Km+Kd+40,e,?_⟩
  intro op c L a b ha hb hs hc
  let X := L+1
  let x : Args := (op,c,L,Bits.encode L a,Bits.encode L b)
  let U := (Km+Kd+20)*X^e
  have hX : 1 ≤ X := Nat.succ_pos L
  have hpow : X ≤ X^e := by
    simpa using Nat.pow_le_pow_right hX (le_max_left 1 (max dm dd))
  have hpow₁ : 1 ≤ X^e := hX.trans hpow
  have hmPow : X^dm ≤ X^e := Nat.pow_le_pow_right hX ((le_max_left dm dd).trans (le_max_right 1 _))
  have hdPow : X^dd ≤ X^e := Nat.pow_le_pow_right hX ((le_max_right dm dd).trans (le_max_right 1 _))
  have hU : 20*X ≤ U := calc
    _ ≤ 20*X^e := Nat.mul_le_mul_left _ hpow
    _ ≤ _ := by unfold U; exact Nat.mul_le_mul_right _ (by omega)
  have hmU : Km*X^e+2 ≤ U := by
    unfold U
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hdU : Kd*X^e+2 ≤ U := by
    unfold U
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have h0 : x.1=0 → literalRegion.plan.cost x ≤ U := by
    intro _
    rw [literal_region_work]
    change 3*L+9 ≤ U
    exact (show 3*L+9 ≤ 20*X by unfold X; omega).trans hU
  have h1 : x.1=1 → (operandRegion Bits.addRegion).plan.cost x ≤ U := by
    intro _
    rw [operand_region_work]
    have h := Bits.addCost (Bits.encode L a,Bits.encode L b)
    simp only [Bits.length_encode] at h
    change 1+Bits.addRegion.plan.cost (Bits.encode L a,Bits.encode L b)+1 ≤ U
    unfold X at hU
    omega
  have h2 : x.1=2 → (operandRegion Bits.subRegion).plan.cost x ≤ U := by
    intro _
    rw [operand_region_work]
    have h := Bits.subCost (Bits.encode L a,Bits.encode L b)
    simp only [Bits.length_encode] at h
    change 1+Bits.subRegion.plan.cost (Bits.encode L a,Bits.encode L b)+1 ≤ U
    unfold X at hU
    omega
  have h3 : x.1=3 → (operandRegion mul.code).plan.cost x ≤ U := by
    intro he
    have he' : op=3 := he
    have hprod : a*b < 2^L := by simpa [calculate,he'] using hc
    have h := (hm L a b ha hb hprod).trans (Nat.mul_le_mul_left Km hmPow)
    rw [operand_region_work]
    change 1+mul.code.plan.cost (Bits.encode L a,Bits.encode L b)+1 ≤ U
    omega
  have h4 : x.1=4 → (operandRegion div.code).plan.cost x ≤ U := by
    intro he
    have he' : op=4 := he
    have hquot : a/b < 2^L := by simpa [calculate,he'] using hc
    have h := (hd L a b ha hb hquot).trans (Nat.mul_le_mul_left Kd hdPow)
    rw [operand_region_work]
    change 1+div.code.plan.cost (Bits.encode L a,Bits.encode L b)+1 ≤ U
    omega
  have h5 : x.1=5 → (operandRegion Bits.lessRegion).plan.cost x ≤ U := by
    intro _
    rw [operand_region_work]
    have h := Bits.lessCost (Bits.encode L a,Bits.encode L b)
    simp only [Bits.length_encode] at h
    change 1+Bits.lessRegion.plan.cost (Bits.encode L a,Bits.encode L b)+1 ≤ U
    unfold X at hU
    omega
  have h11 : x.1=11 → equalityRegion.plan.cost x ≤ U := by
    intro _
    rw [equality_region_work]
    change 2*(Bits.encode L a).length+7 ≤ U
    rw [Bits.length_encode]
    unfold X at hU
    omega
  have hcopy : copyRegion.plan.cost x ≤ U := by
    rw [copy_region_work]
    unfold X at hU
    omega
  have hraw := dispatch_region_le mul div x U h0 h1 h2 h3 h4 h5 h11 hcopy
  change (code mul div).plan.cost x ≤ (Km+Kd+40)*X^e
  rw [dispatch_work]
  change 1+(dispatchRegion mul div).plan.cost x+(3*L+5) ≤_
  have hlin : 3*L+13 ≤ 20*X^e :=
    (show 3*L+13 ≤ 20*X by unfold X; omega).trans (Nat.mul_le_mul_left _ hpow)
  unfold U at hraw
  rw [Nat.add_mul,Nat.add_mul] at hraw ⊢
  omega

/-- Assemble the complete arithmetic service from its two
independently checked wide binary operations. -/
noncomputable def makeArithmetic (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) : Arithmetic where
  out := dispatch mul div
  code := code mul div
  safe := dispatch_safe mul div
  exact_result := dispatch_exact mul div
  priced := dispatch_priced mul div

end Engine.Wide.VM
