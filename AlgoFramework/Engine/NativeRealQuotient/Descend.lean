import Engine.NativeRealQuotient.State

/-!
# Descend the dyadic quotient places

On each iteration halve an exact positive even power of two. The
new scaled divisor either exceeds the current remainder or can
be subtracted exactly. In the latter case add the corresponding
place to the quotient. The integer invariant q*d+z is preserved,
and the remainder fits under the next scaled divisor.
-/
namespace Engine.NativeReal.Quotient
open Formalgo

/-- The nontrivial branch subtracts one scaled divisor and adds
its dyadic place to the quotient. -/
def accept (r : Nat) : Code :=
  (binary .sub (r+2) (r+2) (r+6)).thenDo (binary .add (r+3) (r+3) r)

/-- A single step from place 2^(b+1) to place 2^b. -/
def descendBody (r : Nat) : Code :=
  ((binary .div r r (r+5)).thenDo (probe r)).thenDo
    (CodeFragment.choose (equal (r+7) (r+4)) (CodeFragment.skip Instruction) (accept r))

def descendLoop (r : Nat) : Code := CodeFragment.repeatUntil (equal r (r+4)) (descendBody r)

-- Sketch: If the remainder dominates the scaled divisor, native
-- subtraction equals natural subtraction; the new quotient is the
-- old one plus the current exact dyadic place.
theorem accept_runs {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t)
    (hp : t.read (r+6) = ((2^b*d:Nat):ℝ)) (hz : 2^b*d ≤ z) :
    ∃ u, (accept r).Runs sem t u 2 ∧ Frame r d b (q+2^b) (z-2^b*d) u ∧
      PreservesOutside t u (reserved r) := by
  let v := t.write (r+2) ((z-2^b*d:Nat):ℝ)
  have hv : (binary .sub (r+2) (r+2) (r+6)).Runs sem t v 1 := by
    have he : evalOp .sub (t.read (r+2)) (t.read (r+6)) = ((z-2^b*d:Nat):ℝ) := by
      rw [h.rem,hp,Nat.cast_sub hz]
      rfl
    simpa only [v,he] using binary_runs t .sub (r+2) (r+2) (r+6)
  have hq : v.read (r+3) = (q:ℝ) := by simpa [v,Tape.write] using h.quo
  have hplace : v.read r = ((2^b:Nat):ℝ) := by simpa [v,Tape.write] using h.place
  let u := v.write (r+3) ((q+2^b:Nat):ℝ)
  have hu : (binary .add (r+3) (r+3) r).Runs sem v u 1 := by
    have he : evalOp .add (v.read (r+3)) (v.read r) = ((q+2^b:Nat):ℝ) := by
      rw [hq,hplace,Nat.cast_add]
      rfl
    simpa only [u,he] using binary_runs v .add (r+3) (r+3) r
  exact ⟨u,hv.thenDo hu,h.setValues _ _,reserved_trans
    (reserved_write r 2 (by decide) t _) (reserved_write r 3 (by decide) v _)⟩

-- Sketch: Native division by two exactly halves the even place.
-- The probe decides whether one scaled divisor fits. The original
-- bound z<2*(place*d) ensures the remainder is below place*d in
-- either branch, and the compensated sum q*d+z remains identical.
theorem descendBody_runs {r d b q z : Nat} {t : Memory} (h : Frame r d (b+1) q z t)
    (hz : z < 2^(b+1)*d) :
    ∃ q' z' k u, (descendBody r).Runs sem t u k ∧ k ≤ 6 ∧ Frame r d b q' z' u ∧
      q'*d+z' = q*d+z ∧ z' < 2^b*d ∧ PreservesOutside t u (reserved r) := by
  let v := t.write r ((2^b:Nat):ℝ)
  have hv : (binary .div r r (r+5)).Runs sem t v 1 := by
    have he : evalOp .div (t.read r) (t.read (r+5)) = ((2^b:Nat):ℝ) := by
      rw [h.place,h.two]
      push_cast
      simp [evalOp,pow_succ]
    simpa only [v,he] using binary_runs t .div r r (r+5)
  have hvf := h.setPlace b
  have hframe : PreservesOutside t v (reserved r) := by
    simpa [v] using reserved_write r 0 (by decide) t ((2^b:Nat):ℝ)
  obtain ⟨u,hu,hf,hprod,hflag,hfr⟩ := probe_runs hvf
  by_cases hs : z < 2^b*d
  · have ht : sem.exec (equal (r+7) (r+4)) u = (some true,u) :=
      equal_true u _ _ (by rw [hflag,hf.one,if_pos hs])
    have hc : (CodeFragment.choose (equal (r+7) (r+4)) (CodeFragment.skip Instruction)
        (accept r)).Runs sem u u 1 := CodeFragment.Runs.choose_true ht (CodeFragment.runs_skip sem u)
    exact ⟨q,z,4,u,(hv.thenDo hu).thenDo hc,by decide,hf,rfl,hs,reserved_trans hframe hfr⟩
  · have hge : 2^b*d ≤ z := le_of_not_gt hs
    have ht : sem.exec (equal (r+7) (r+4)) u = (some false,u) :=
      equal_false u _ _ (by rw [hflag,hf.one,if_neg hs]; norm_num)
    obtain ⟨w,hw,hwf,hwfr⟩ := accept_runs hf hprod hge
    have hc : (CodeFragment.choose (equal (r+7) (r+4)) (CodeFragment.skip Instruction)
        (accept r)).Runs sem u w 3 := CodeFragment.Runs.choose_false ht hw
    refine ⟨q+2^b,z-2^b*d,6,w,(hv.thenDo hu).thenDo hc,by decide,hwf,?_,?_,
      reserved_trans (reserved_trans hframe hfr) hwfr⟩
    · rw [Nat.add_mul]
      omega
    · rw [pow_succ] at hz
      have h := (show 2^b*2*d = 2*(2^b*d) by ring)
      rw [h] at hz
      omega

-- Sketch: A dyadic place equal to one is the terminal state. Any
-- larger power permits the body, which preserves the division
-- invariant and lowers the exponent by one. Accumulate its at
-- most six instructions and the equality test for each iteration.
theorem descendLoop_runs {r d b q z : Nat} {t : Memory} (h : Frame r d b q z t)
    (hz : z < 2^b*d) :
    ∃ q' z' k u, (descendLoop r).Runs sem t u k ∧ k ≤ 7*b+1 ∧ Frame r d 0 q' z' u ∧
      q'*d+z' = q*d+z ∧ z' < d ∧ PreservesOutside t u (reserved r) := by
  induction b generalizing t q z with
  | zero =>
    have ht : sem.exec (equal r (r+4)) t = (some true,t) :=
      equal_true t _ _ (by rw [h.place,h.one]; norm_num)
    exact ⟨q,z,1,t,CodeFragment.until_stop ht,by omega,h,rfl,by simpa using hz,fun _ _ => rfl⟩
  | succ b ih =>
    have ht : sem.exec (equal r (r+4)) t = (some false,t) := by
      apply equal_false
      rw [h.place,h.one]
      have hgt : 1 < (2:Nat)^(b+1) := Nat.one_lt_pow (by omega) (by decide)
      exact_mod_cast hgt.ne'
    obtain ⟨q₁,z₁,k₁,v,hv,hk₁,hvf,hval,hrem,hframe⟩ := descendBody_runs h hz
    obtain ⟨q₂,z₂,k₂,u,hu,hk₂,huf,hval',hrem',hrest⟩ := ih hvf hrem
    exact ⟨q₂,z₂,k₁+k₂+1,u,CodeFragment.until_step ht hv hu,by omega,huf,
      hval'.trans hval,hrem',reserved_trans hframe hrest⟩

end Engine.NativeReal.Quotient
