import BlockFlow.Ipm.Nonlinear.Oracle.BlockMap
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

/-! # Public price for one local response

The finite root schedule uses O(k² b₀) bisections in each
of O(k² b₀) visits. The actual block map costs O(k+T), where
T is the separately priced original cost-gradient callback.
Bounding both existing schedules gives the claimed local
response price without an exact square-root oracle. -/
namespace BlockFlow.Ipm.Nonlinear.OracleWork
open Oracle Rbcd.BlockSolver.Arithmetic Rbcd.Ellipsoid.Solver
open Rbcd.Ellipsoid.Solver.Dense

/-- Uniform scalar bound for one response on a block of arity at
most k, with a dyadic bit bound b₀ for the radii and H fee. -/
def responseFee (k b₀ T : Nat) := 400000*k^2*(k^2+T)*b₀^2

-- Sketch: Bound the public visit count, root exponent and
-- bisection rounds by fixed multiples of k² b₀. Each actual
-- visit then costs at most 3300 k² b₀ + T. The additional fixed
-- requests and the product of these bounds fit responseFee.
theorem serviceFee_le (n k' k B b₀ hCost T : Nat)
    (hk : 1 ≤ k) (hn : n ≤ k+2) (hlocal : k' ≤ k)
    (hb : 1 ≤ b₀) (hB : B ≤ b₀) (hH : hCost ≤ b₀) :
    serviceFee n B (B+B) hCost (blockFee k' T) ≤ responseFee k b₀ T := by
  let A := k^2*b₀
  have hk2 : k ≤ k^2 := by nlinarith
  have h1k2 : 1 ≤ k^2 := hk.trans hk2
  have hk2A : k^2 ≤ A := by unfold A; exact Nat.le_mul_of_pos_right _ (by omega)
  have hkA : k ≤ A := hk2.trans hk2A
  have hbA : b₀ ≤ A := by unfold A; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1A : 1 ≤ A := hk.trans hkA
  have hn3 : n ≤ 3*k := by omega
  have hn4 : n+1 ≤ 4*k := by omega
  let K := roundedFuel n (B+B)
  have hK : K ≤ 97*A := by
    calc
      _ = 4*n*(n+1)*(B+B)+1 := rfl
      _ ≤ 4*(3*k)*(4*k)*(2*b₀)+1 := by gcongr <;> omega
      _ = 96*A+1 := by unfold A; ring
      _ ≤ 97*A := by omega
  let M := rootExponent n B K
  have hM : M ≤ 392*A := by
    change B+4*K+n ≤ 392*A
    omega
  have hround : Root.rounds n M ≤ 789*A := by
    unfold Root.rounds
    omega
  have hquad : 7*n^2 ≤ 63*A := by
    calc
      _ ≤ 7*(3*k)^2 := by gcongr
      _ = 63*k^2 := by ring
      _ ≤ 63*A := Nat.mul_le_mul_left _ hk2A
  have hhCost : n*(hCost+3) ≤ 12*A := by
    calc
      _ ≤ (3*k)*(4*b₀) := by gcongr <;> omega
      _ = 12*(k*b₀) := by ring
      _ ≤ 12*A := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk2)
  have hF : blockFee k' T ≤ 14*A+T := by unfold blockFee; omega
  have hstep : (5*n+2+(n+2)+(blockFee k' T+n*(hCost+3)))+
      (7*n^2+7*n+9+(3+4*Root.rounds n M)) ≤ 3300*A+T := by omega
  unfold serviceFee responseFee
  change 1+(3+K*((5*n+2+(n+2)+(blockFee k' T+n*(hCost+3)))+
      (7*n^2+7*n+9+(3+4*Root.rounds n M)))) ≤ 400000*k^2*(k^2+T)*b₀^2
  have hBT : A*T ≤ k^2*T*b₀^2 := by
    calc
      _ = (k^2*T)*b₀ := by unfold A; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  have hAA : 1 ≤ A*A := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  calc
    _ ≤ 4+(97*A)*(3300*A+T) := by
      have hm := Nat.mul_le_mul hK hstep
      omega
    _ = 4+320100*(A*A)+97*(A*T) := by ring
    _ ≤ 400000*(A*A)+400000*(k^2*T*b₀^2) := by omega
    _ = _ := by unfold A; ring

end BlockFlow.Ipm.Nonlinear.OracleWork
