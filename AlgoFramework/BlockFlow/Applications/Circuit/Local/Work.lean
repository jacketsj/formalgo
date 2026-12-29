import BlockFlow.Applications.Circuit.Local.Provider
import BlockFlow.Ipm.Nonlinear.CostTable.Arity

/-! # Local circuit work in the complete cost service

Every reverse pass uses its localized input table. The sum of
these dimensions equals the original number of groups. The full
provider's measured bill is therefore linear in the total stored
circuit topology, plus linear group and block overhead. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Ipm.Nonlinear.CostTable Finset

variable {J K : Nat} {L : Layout J K} {key : Fin J→Fin K} {V : Type}

-- Sketch: The stored reindexed circuit has the original gate
-- count but the selected row width. Substitute these sizes into
-- the verified combined reverse-pass allowance.
theorem prepared_calls_accounts (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) (literal : ℝ→V) (B : Fin K) (u : Fin (width L B)→V) (hCost : Nat) :
    (calls (tablePlan h ranks hr C).value literal B u).Accounts (opFee hCost)
      (fun r t=>r.cost+t ≤ 26*(C B).circuit.size+width L B+8) := by
  have hl := calls_accounts (tablePlan h ranks hr C).value literal B u hCost
  exact hl.weaken fun _ _ ht=>by simpa only [tablePlan_get,localize_size] using ht

-- Sketch: Add the actual local oracle bills. Their width terms
-- sum to J, and their topology terms sum to the original stored
-- total gate count. No K-times-J term remains.
theorem fullCircuit_accounts (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) (literal : ℝ→V) (x : Fin J→V) (hCost : Nat) :
    (fullCountedM L (calls (tablePlan h ranks hr C).value literal) x).Accounts (opFee hCost)
      (fun r t=>r.cost+t ≤ 12*J+13*K+26*(∑ B,(C B).circuit.size)+3) := by
  have ha := fullCountedM_accounts_sum h (calls (tablePlan h ranks hr C).value literal) x hCost
    (fun B=>26*(C B).circuit.size+width L B+8) (fun B u=>prepared_calls_accounts h ranks hr C literal B u hCost)
  refine ha.weaken fun _ _ ht=>?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,width_sum h] at ht
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at ht
  omega

-- Sketch: For a uniform per-block gate bound s and arity k,
-- the original circuit service price has no global dimension
-- in any individual call. This is the convenient public bound.
theorem fullCircuit_uniform (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) (literal : ℝ→V) (x : Fin J→V) (hCost s k : Nat)
    (hs : ∀ B,(C B).circuit.size ≤ s) (hk : ∀ B,width L B ≤ k) :
    (fullCountedM L (calls (tablePlan h ranks hr C).value literal) x).Accounts (opFee hCost)
      (fun r t=>r.cost+t ≤ fullFee J K (26*s+k+8)) := by
  apply fullCountedM_accounts h
  intro B u
  exact (prepared_calls_accounts h ranks hr C literal B u hCost).weaken fun _ _ hu=>by
    have hs' := hs B
    have hk' := hk B
    omega

end BlockFlow.Applications.Circuit.Local
