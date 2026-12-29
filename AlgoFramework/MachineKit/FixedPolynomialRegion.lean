import MachineKit.VerifiedMoving

/-! Realize a polynomial chosen when the program is proved.
The exponent and coefficient are static construction parameters,
so neither is an unbounded runtime exponent. The coefficient
has a binary construction using only fixed doubling and addition,
and the input is multiplied once for each fixed exponent step. -/
namespace MachineKit.Control.VerifiedRegion
open Engine

private noncomputable def powStart := verified_moving_action(fun x : ℕ=>(1,x))
private noncomputable def powNext := verified_moving_action(fun x : ℕ × ℕ=>(x.1*x.2,x.2))
private noncomputable def powEnd := verified_moving_action(fun x : ℕ × ℕ=>x.1)

/-- Compute the fixed power with its original base retained.
The actual scalar program has one multiplication per exponent. -/
noncomputable def fixedPowerKeep : (d : ℕ) → VerifiedRegion (fun x : ℕ=>(x^d,x))
  | 0 => powStart.congr (fun x=>by simp)
  | d+1 => ((fixedPowerKeep d).thenDo powNext).congr (fun x=>by simp [pow_succ])
noncomputable def fixedPower (d : ℕ) : VerifiedRegion (fun x : ℕ=>x^d) :=
  (fixedPowerKeep d).thenDo powEnd

private noncomputable def scaleZero := verified_moving_action(fun x : ℕ=>(0,x))
private noncomputable def scaleEven := verified_moving_action(fun x : ℕ × ℕ=>(2*x.1,x.2))
private noncomputable def scaleOdd := verified_moving_action(fun x : ℕ × ℕ=>(2*x.1+x.2,x.2))

/-- Compute a static natural coefficient times the actual input.
The coefficient's binary representation determines the finite
program at construction time, including even and odd steps. -/
noncomputable def fixedScaleKeep (c : ℕ) : VerifiedRegion (fun x : ℕ=>(c*x,x)) :=
  if h : c=0 then scaleZero.congr (fun x=>by simp [h])
  else if he : c%2=0 then
    ((fixedScaleKeep (c/2)).thenDo scaleEven).congr (fun x=>by
      have hc := Nat.mod_add_div c 2
      have hc' : 2*(c/2)=c := by omega
      change (2*(c/2*x),x)=(c*x,x)
      rw [←Nat.mul_assoc,hc'])
  else ((fixedScaleKeep (c/2)).thenDo scaleOdd).congr (fun x=>by
      have hc := Nat.mod_add_div c 2
      have hc' : c%2=1 := by omega
      have hc'' : 2*(c/2)+1=c := by omega
      change (2*(c/2*x)+x,x)=(c*x,x)
      apply Prod.ext
      · calc
          2*(c/2*x)+x = (2*(c/2)+1)*x := by rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
          _ = c*x := by rw [hc'']
      · rfl)
termination_by c
decreasing_by all_goals exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

noncomputable def fixedScale (c : ℕ) : VerifiedRegion (fun x : ℕ=>c*x) :=
  (fixedScaleKeep c).thenDo powEnd
private noncomputable def plusTwo := verified_moving_action(fun x : ℕ=>x+2)
/-- A actual polynomial cap generator, built from fixed
scalar additions and multiplications. -/
noncomputable def polynomial (c d : ℕ) : VerifiedRegion (fun x : ℕ=>c*(x+2)^d) :=
  (plusTwo.thenDo (fixedPower d)).thenDo (fixedScale c)

end MachineKit.Control.VerifiedRegion
