import BlockFlow.Ipm.Nonlinear.Parameters.Trim

/-! # Scalar and structural accounting for the nonlinear trim

The independent measured trim reads only the prepared membership
tables and stored state arrays. Use the existing member-volume
allowance for the multipliers, the flow gather bill for adjustment,
and add two scalar requests and three local records for Γ.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Impl.Runtime BlockFlow.Impl.Stage Finset
variable {V : Type} [Inhabited V] {n m J : Nat}

/-- Uniform scalar allowance for the multiplier call. -/
def multiplierFee (m J depth : Nat) :=
  20*(J+1)+20*(depth+2)*(m+J)

/-- Uniform scalar allowance for the complete nonlinear trim. -/
def nonlinearTrimFee (m J depth : Nat) := multiplierFee m J depth+1+4*m+2

-- Sketch: The fixed member rows are traversed once per bisection
-- and once for the initial load check. The represented sparse
-- membership bound pays the sum of the per-row allowances.
theorem multipliersPlain_within (b : Context V n m J J) (f : Frame V n m J) (depth hCost : Nat)
    (hs : b.Sparse) :
    (trimLamM (trimInput (trimContextAt b f) f) depth).Within (opFee hCost) (multiplierFee m J depth) := by
  let x := trimInput (trimContextAt b f) f
  have hm : (∑ j,(x.members j).length) ≤ m := hs.2
  have hsum : (∑ j,((x.members j).length+1)) ≤ m+J := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    simp only [Nat.cast_id]
    omega
  refine (trimLamM_within x depth hCost).mono ?_
  unfold multiplierFee
  gcongr

theorem multipliersM_within (b : Context V n m J J) (f : Frame V n m J) (depth hCost : Nat)
    (hs : b.Sparse) :
    (multipliersM b f depth).Within (opFee hCost) (multiplierFee m J depth) := by
  apply (Method.within_map_iff (multipliersM b f depth) Charged.value _ _).mp
  rw [multipliersM_erase]
  exact multipliersPlain_within b f depth hCost hs

theorem multipliersM_cost (b : Context V n m J J) (f : Frame V n m J) (depth : Nat)
    (hs : b.Sparse) :
    (multipliersM b f depth).Ensures (fun z=>z.cost ≤ (4+8*depth)*m+(13+6*depth)*J+1) :=
  trimLamWork_static_cost _ _ _ hs

-- Sketch: The composed scalar request tree is exactly the
-- ordinary trim method plus the fixed two-request budget update.
theorem trimStateM_within (b : Context V n m J J) (f : Frame V n m J) (gamma : V)
    (depth hCost : Nat) (hs : b.Sparse) :
    (trimStateM b f gamma depth).Within (opFee hCost) (nonlinearTrimFee m J depth) := by
  apply (Method.within_map_iff (trimStateM b f gamma depth) Charged.value _ _).mp
  rw [trimStateM_erase]
  unfold trimStatePlainM nonlinearTrimFee
  refine ((multipliersPlain_within b f depth hCost hs).bind (m:=1+m*4+2) ?_).mono (by omega)
  intro lam
  refine (adjust_within b f lam hCost).bind (m:=2) ?_
  intro g
  exact (Method.within_ask (R:=OpRet V) (.const 5) (opFee hCost)).bind (m:=1) fun five=>
    (Method.within_ask (R:=OpRet V) (.mul five gamma) (opFee hCost)).bind
      (m:=0) (fun _=>Method.within_pure _ _)

-- Sketch: Sum the two existing measured subprograms and the
-- three fixed local charges for the updated output record.
theorem trimStateM_cost (b : Context V n m J J) (f : Frame V n m J) (gamma : V)
    (depth : Nat) (hs : b.Sparse) :
    (trimStateM b f gamma depth).Ensures (fun z=>z.cost ≤ trimWorkFee m J depth+3) := by
  unfold trimStateM trimWorkFee
  have he : (4+8*depth)*m+(13+6*depth)*J+1+(10*m+3)+3 =
      ((4+8*depth)*m+(13+6*depth)*J+1)+(10*m+3+(1+(1+1))) := by omega
  rw [he]
  apply Method.bindWork_cost _ _ _ _ (multipliersM_cost b f depth hs)
  intro lam
  apply Method.bindWork_cost _ _ _ _ (adjustWork_cost b f lam)
  intro g
  apply Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..)
  intro five
  exact Method.bindWork_cost _ _ 1 1 (Method.localWork_cost ..) (fun _=>le_rfl)

-- Sketch: The group count is at most the edge count and the
-- schedule depth is 75 log₂ B. Substitute these bounds into
-- the explicit scalar polynomial, absorbing fixed fees for ell≥1.
theorem nonlinearTrimFee_le {m J ell : Nat} (hm : 1 ≤ m) (hJ : J ≤ m) (he : 1 ≤ ell) :
    nonlinearTrimFee m J (75*ell) ≤ 3130*m*ell := by
  unfold nonlinearTrimFee multiplierFee
  have h1 : 20*(J+1) ≤ 40*m := by omega
  have h2 : 20*(75*ell+2)*(m+J) ≤ 20*(75*ell+2)*(2*m) := by
    gcongr
    omega
  have h3 : 20*(75*ell+2)*(2*m)=3000*(m*ell)+80*m := by ring
  have h4 : m ≤ m*ell := by simpa using Nat.mul_le_mul_left m he
  rw [h3] at h2
  rw [Nat.mul_assoc 3130 m ell]
  omega

end BlockFlow.Ipm.Nonlinear.Parameters
