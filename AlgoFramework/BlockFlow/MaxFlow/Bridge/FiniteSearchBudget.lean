import BlockFlow.MaxFlow.Bridge.FiniteResource
import BlockFlow.Impl.Finite.OuterSearchWork

/-!
# Near-linear budgets for finite binary search

Add the three recorded charges before applying the polynomial
closure rules. Multiplying by either the number of thresholds
or the number of controller actions preserves linear dependence
on the edge count.
-/

namespace BlockFlow.MaxFlow.Input.Resource

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Impl.Finite.Outer

def total (z : FiniteWork) := z.structural + z.rational + z.integer

theorem total_mono {x y : FiniteWork} (h : x ≤ y) : total x ≤ total y :=
  Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2

theorem total_add (x y : FiniteWork) : total (x+y) = total x + total y := by
  change total (FiniteWork.add x y) = _
  unfold total FiniteWork.add
  dsimp only
  omega

theorem total_scale (n : ℕ) (x : FiniteWork) : total (FiniteWork.scale n x) = n * total x := by
  simp [total, FiniteWork.scale, Nat.mul_add]

theorem total_mk (x y z : ℕ) : total ⟨x,y,z⟩ = x+y+z := rfl

theorem Linear.mono {f g : Input → ℕ} (hf : Linear f) (h : ∀ P, g P ≤ f P) : Linear g := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨a,ha,fun P => (h P).trans (he P)⟩

theorem constant (k : ℕ) : Small (fun _ => k) := PolynomialIn.const inputBits k

theorem fixed (k : ℕ) : Linear (fun _ => k) := ofSmall (constant k)

theorem capacityBits : Small (fun P => P.normalized.capSum.log2) := by
  refine search.mono fun P => ?_
  let n := P.normalized.capSum
  change n.log2 ≤ Nat.clog 2 (n+1)
  by_cases h : n = 0
  · rw [h]; exact Nat.zero_le _
  rw [← ceil_bits_eq (by omega : 1 < n+1), Nat.add_sub_cancel]
  omega

theorem grid : Linear (fun P =>
    P.normalized.gridDataBudget (100*ell P) + P.normalized.gridDecisionBudget (100*ell P)) :=
  (Linear.left ((constant 600).mul (((constant 100).mul bits).add (constant 1)))
    ((size.add edges).add (fixed 1))).mono fun P =>
      P.normalized.gridDecisionBudget_linear _

theorem boundary : Linear (fun P => P.normalized.finiteBoundaryBill (ell P)) :=
  (Linear.left (constant 40) ((size.add reduced).add (fixed 1))).add
    (grid.mono (g := fun P => P.normalized.gridDecisionBudget (100*ell P))
      fun _ => Nat.le_add_left _ _)

variable {bill : Input → FiniteWork}

theorem action (h : Linear (fun P => total (bill P))) :
    Linear (fun P => total (P.normalized.finiteActionBill (ell P) (bill P))) := by
  simp only [finiteActionBill, total_add, total_mk]
  exact ((fixed (2+0)).add
    ((((Linear.left (constant 1380) reduced).mul bits).add (fixed 20)).add boundary)).add h

theorem threshold (g : ℕ) (h : Linear (fun P => total (bill P))) :
    Linear (fun P => total (P.normalized.finiteThresholdBill (ell P) g (bill P))) := by
  have hdata := grid.mono (g := fun P => P.normalized.gridDataBudget (100*ell P))
    fun _ => Nat.le_add_right _ _
  simp only [finiteThresholdBill,total_add,total_scale,total_mk]
  refine Linear.add ?_ (Linear.left fuel (action h))
  refine (fixed (3+0)).add ((Linear.add (Linear.add (Linear.add ?_ size)
    (Linear.left (constant 83) reduced)) (fixed 13)))
  refine Linear.add (Linear.add ?_ hdata) (ofSmall (((constant (2*g)).mul bits).add (constant 1)))
  exact ((Linear.left (constant 3) edges).add (ofSmall ((constant 2).mul bits))).add (fixed 12)

-- Sketch: The cache initialization is linear. Every search
-- iteration pays for at most one full threshold execution.
theorem searchWork (g : ℕ) (h : Linear (fun P => total (bill P))) :
    Linear (fun P => total (P.normalized.finiteSearchBill (ell P) g (bill P))) := by
  simp only [finiteSearchBill,finiteSearchStepBill,total_add,total_scale,total_mk]
  refine Linear.add ?_ (Linear.left (search.add (constant 1))
    ((fixed (4+0+0)).add (threshold g h)))
  exact (fixed (1+0)).add (((Linear.left (constant 4) edges).add
    (ofSmall ((constant 2).mul capacityBits))).add (fixed 8))

theorem searchDigits {b : Input → ℕ} (h : Linear b) :
    Linear (fun P => (P.normalized.searchBudget+1)*((loopLimits (ell P)).fuel*b P)) :=
  Linear.left (search.add (constant 1)) (Linear.left fuel h)

end BlockFlow.MaxFlow.Input.Resource
