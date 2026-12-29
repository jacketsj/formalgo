import Engine.NativeRealQuotient.Grow
import Engine.NativeRealQuotient.Descend

/-!
# Full native natural quotient and remainder

The actual computation starts at place one, accumulates the least
sufficient dyadic enclosure by doubling, then descends into the
quotient bits. Zero divisors follow natural division semantics by
leaving quotient zero and retaining the dividend as remainder.
The implementation does not assume a real floor instruction.
-/
namespace Engine.NativeReal.Quotient
open Formalgo

/-- Execute the positive-divisor routine on a prepared register
frame, with an explicit zero-divisor branch. -/
def decideCode (r : Nat) : Code :=
  CodeFragment.choose (equal (r+1) (r+3)) (CodeFragment.skip Instruction)
    (((probe r).thenDo (growLoop r)).thenDo (descendLoop r))

-- Sketch: The preserved sum and final remainder bound identify
-- the Euclidean quotient and remainder by the standard identities.
theorem division_result {a d q z : Nat} (hd : 0 < d) (h : q*d+z = a) (hz : z < d) :
    q = a/d ∧ z = a%d := by
  subst a
  rw [Nat.add_comm (q*d) z,Nat.add_mul_div_right z q hd,Nat.div_eq_of_lt hz,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hz]
  exact ⟨rfl,rfl⟩

-- Sketch: Zero divisor produces the prescribed zero quotient.
-- Otherwise z<2^fuel ensures a sufficient scaled dyadic place.
-- The grow and descend traces visit at most that many places,
-- then their exact integer invariant identifies the result.
theorem decideCode_runs (fuel : Nat) {r d a : Nat} {t : Memory}
    (h : Frame r d 0 0 a t) (hbound : a < 2^fuel) :
    ∃ u k, (decideCode r).Runs sem t u k ∧ k ≤ 11*fuel+5 ∧
      Frame r d 0 (a/d) (a%d) u ∧ PreservesOutside t u (reserved r) := by
  by_cases hzero : d=0
  · subst d
    have ht : sem.exec (equal (r+1) (r+3)) t = (some true,t) :=
      equal_true t _ _ (by rw [h.divisor,h.quo])
    exact ⟨t,1,CodeFragment.Runs.choose_true ht (CodeFragment.runs_skip sem t),by omega,
      by simpa using h,fun _ _ => rfl⟩
  · have hd : 0 < d := Nat.pos_of_ne_zero hzero
    have ht : sem.exec (equal (r+1) (r+3)) t = (some false,t) :=
      equal_false t _ _ (by rw [h.divisor,h.quo]; exact_mod_cast hzero)
    obtain ⟨v,hv,hvf,_,hflag,hframe⟩ := probe_runs h
    have hb : a < 2^(0+fuel)*d := by
      rw [Nat.zero_add]
      exact hbound.trans_le (Nat.le_mul_of_pos_right _ hd)
    obtain ⟨b,k₁,w,hb',_,hrem,hk₁,hw,hwf,hwfr⟩ := growLoop_runs fuel hvf hflag hb
    obtain ⟨q,z,k₂,u,hu,hk₂,huf,hval,hrem',hufr⟩ := descendLoop_runs hwf hrem
    have hcorrect := division_result hd (by simpa using hval) hrem'
    rw [hcorrect.1,hcorrect.2] at huf
    exact ⟨u,2+k₁+k₂+1,CodeFragment.Runs.choose_false ht ((hv.thenDo hw).thenDo hu),by omega,
      huf,reserved_trans (reserved_trans hframe hwfr) hufr⟩

/-- Initialize the six live registers from arbitrary natural-valued
scalar input cells outside the eight-cell scratch block. -/
def setup (r dividend divisor : Nat) : Code :=
  (((((copy (r+1) divisor).thenDo (copy (r+2) dividend)).thenDo (constant r 1)).thenDo
    (constant (r+3) 0)).thenDo (constant (r+4) 1)).thenDo (constant (r+5) 2)

-- Sketch: Two native copies and four constants establish the
-- exact initial register frame. Source cells are outside the scratch
-- block and the entire setup preserves all external memory.
theorem setup_runs (r dividend divisor a d : Nat) (t : Memory)
    (ha : t.read dividend = (a:ℝ)) (hd : t.read divisor = (d:ℝ))
    (hA : ¬reserved r dividend) :
    ∃ u, (setup r dividend divisor).Runs sem t u 6 ∧ Frame r d 0 0 a u ∧
      PreservesOutside t u (reserved r) := by
  let t₁ := t.write (r+1) (d:ℝ)
  have h₁ : (copy (r+1) divisor).Runs sem t t₁ 1 := by
    simpa only [t₁,hd] using copy_runs t (r+1) divisor
  have ha' : t₁.read dividend = (a:ℝ) := by
    have hne : dividend ≠ r+1 := by
      intro h
      apply hA
      unfold reserved
      omega
    simpa [t₁,Tape.write,hne] using ha
  let t₂ := t₁.write (r+2) (a:ℝ)
  have h₂ : (copy (r+2) dividend).Runs sem t₁ t₂ 1 := by
    simpa only [t₂,ha'] using copy_runs t₁ (r+2) dividend
  let t₃ := t₂.write r 1
  let t₄ := t₃.write (r+3) 0
  let t₅ := t₄.write (r+4) 1
  let u := t₅.write (r+5) 2
  refine ⟨u,(((((h₁.thenDo h₂).thenDo (constant_runs t₂ r 1)).thenDo
    (constant_runs t₃ (r+3) 0)).thenDo (constant_runs t₄ (r+4) 1)).thenDo
      (constant_runs t₅ (r+5) 2)),?_,?_⟩
  · constructor <;> simp [u,t₅,t₄,t₃,t₂,t₁,Tape.write]
  · exact reserved_trans (reserved_trans (reserved_trans (reserved_trans
      (reserved_trans (reserved_write r 1 (by decide) t _) (reserved_write r 2 (by decide) t₁ _))
        (by simpa [t₃] using reserved_write r 0 (by decide) t₂ (1:ℝ)))
      (reserved_write r 3 (by decide) t₃ _)) (reserved_write r 4 (by decide) t₄ _))
      (reserved_write r 5 (by decide) t₅ _)

/-- Compute a natural quotient into the destination. The remainder
remains in the scratch register r+2 for additional use. -/
def code (r dividend divisor dst : Nat) : Code :=
  ((setup r dividend divisor).thenDo (decideCode r)).thenDo (copy dst (r+3))

-- Sketch: Establish the initial frame, execute the finite dyadic
-- division, and copy the quotient out of scratch. Its physical
-- cost includes all setup, test and output instructions.
theorem code_runs (r dividend divisor dst a d fuel : Nat) (t : Memory)
    (ha : t.read dividend = (a:ℝ)) (hd : t.read divisor = (d:ℝ))
    (hA : ¬reserved r dividend) (hDst : ¬reserved r dst) (hbound : a < 2^fuel) :
    ∃ u k, (code r dividend divisor dst).Runs sem t u k ∧ k ≤ 11*fuel+12 ∧
      u.read dst = ((a/d:Nat):ℝ) ∧ u.read (r+2) = ((a%d:Nat):ℝ) ∧
      PreservesOutside t u (fun j => reserved r j ∨ j=dst) := by
  obtain ⟨v,hv,hf,hframe⟩ := setup_runs r dividend divisor a d t ha hd hA
  obtain ⟨w,k,hw,hk,hwf,hrest⟩ := decideCode_runs fuel hf hbound
  let u := w.write dst ((a/d:Nat):ℝ)
  have hu : (copy dst (r+3)).Runs sem w u 1 := by
    simpa only [u,hwf.quo] using copy_runs w dst (r+3)
  have hne : r+2 ≠ dst := by
    intro h
    apply hDst
    unfold reserved
    omega
  exact ⟨u,6+k+1,(hv.thenDo hw).thenDo hu,by omega,by simp [u,Tape.write],
    by simpa [u,Tape.write,hne] using hwf.rem,
    (reserved_trans hframe hrest).trans (PreservesOutside.write w dst _)⟩

-- Sketch: The ceiling logarithm of an enclosing natural cap
-- provides the sufficient dyadic place without being computed
-- by the algorithm itself.
theorem code_runs_cap (r dividend divisor dst a d W : Nat) (t : Memory)
    (ha : t.read dividend = (a:ℝ)) (hd : t.read divisor = (d:ℝ))
    (hA : ¬reserved r dividend) (hDst : ¬reserved r dst) (hbound : a < W) :
    ∃ u k, (code r dividend divisor dst).Runs sem t u k ∧ k ≤ 11*Nat.clog 2 W+12 ∧
      u.read dst = ((a/d:Nat):ℝ) ∧ u.read (r+2) = ((a%d:Nat):ℝ) ∧
      PreservesOutside t u (fun j => reserved r j ∨ j=dst) :=
  code_runs r dividend divisor dst a d _ t ha hd hA hDst
    (hbound.trans_le (Nat.le_pow_clog (by decide) W))

end Engine.NativeReal.Quotient
