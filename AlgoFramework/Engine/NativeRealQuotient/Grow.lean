import Engine.NativeRealQuotient.State

/-!
# Find an enclosing dyadic quotient place

Starting from any dyadic place, double it until the corresponding
scaled divisor exceeds the natural remainder. The control graph is
fixed and the actual comparison bit terminates the loop. A bound on
the number of doublings suffices to certify termination and work.
-/
namespace Engine.NativeReal.Quotient
open Formalgo

/-- Double the natural place and recompute the scaled-divisor test. -/
def growBody (r : Nat) : Code := (binary .add r r r).thenDo (probe r)

def growLoop (r : Nat) : Code := CodeFragment.repeatUntil (equal (r+7) (r+4)) (growBody r)

-- Sketch: Doubling a power of two computes the next exact place;
-- use the common product/comparison scan at its new value.
theorem growBody_runs {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t) :
    ∃ u, (growBody r).Runs sem t u 3 ∧ Frame r d (b+1) q z u ∧
      u.read (r+7) = (if z < 2^(b+1)*d then 1 else 0) ∧ PreservesOutside t u (reserved r) := by
  let v := t.write r ((2^(b+1):Nat):ℝ)
  have hv : (binary .add r r r).Runs sem t v 1 := by
    have hval : evalOp .add (t.read r) (t.read r) = ((2^(b+1):Nat):ℝ) := by
      rw [h.place]
      push_cast
      simp only [evalOp,pow_succ]
      ring
    simpa only [v,hval] using binary_runs t .add r r r
  obtain ⟨u,hu,hf,_,hflag,hout⟩ := probe_runs (h.setPlace (b+1))
  refine ⟨u,hv.thenDo hu,hf,hflag,?_⟩
  exact reserved_trans (by simpa [v] using reserved_write r 0 (by decide) t ((2^(b+1):Nat):ℝ)) hout

-- Sketch: A successful comparison stops immediately. If the
-- comparison fails, the enclosing upper bound forces positive
-- remaining fuel. The body doubles the place and preserves all
-- other live registers; induction accounts for the suffix.
theorem growLoop_runs (fuel : Nat) {r d b q z : Nat} {t : Memory}
    (h : Frame r d b q z t) (hflag : t.read (r+7) = (if z < 2^b*d then 1 else 0))
    (hbound : z < 2^(b+fuel)*d) :
    ∃ b' k u, b' ≤ b+fuel ∧ b ≤ b' ∧ z < 2^b'*d ∧ k ≤ 4*fuel+1 ∧
      (growLoop r).Runs sem t u k ∧ Frame r d b' q z u ∧ PreservesOutside t u (reserved r) := by
  induction fuel generalizing b t with
  | zero =>
    have hb : z < 2^b*d := by simpa using hbound
    have ht : sem.exec (equal (r+7) (r+4)) t = (some true,t) :=
      equal_true t _ _ (by rw [hflag,h.one,if_pos hb])
    exact ⟨b,1,t,by omega,le_rfl,hb,by omega,CodeFragment.until_stop ht,h,fun _ _ => rfl⟩
  | succ fuel ih =>
    by_cases hb : z < 2^b*d
    · have ht : sem.exec (equal (r+7) (r+4)) t = (some true,t) :=
        equal_true t _ _ (by rw [hflag,h.one,if_pos hb])
      exact ⟨b,1,t,by omega,le_rfl,hb,by omega,CodeFragment.until_stop ht,h,fun _ _ => rfl⟩
    · have ht : sem.exec (equal (r+7) (r+4)) t = (some false,t) :=
        equal_false t _ _ (by rw [hflag,h.one,if_neg hb]; norm_num)
      obtain ⟨v,hv,hf,hflag',hframe⟩ := growBody_runs h
      obtain ⟨b',k,u,hb',hle,hz,hk,hu,hf',hrest⟩ := ih hf hflag'
        (by simpa only [show b+1+fuel = b+(fuel+1) by omega] using hbound)
      exact ⟨b',3+k+1,u,by omega,by omega,hz,by omega,CodeFragment.until_step ht hv hu,hf',
        reserved_trans hframe hrest⟩

end Engine.NativeReal.Quotient
