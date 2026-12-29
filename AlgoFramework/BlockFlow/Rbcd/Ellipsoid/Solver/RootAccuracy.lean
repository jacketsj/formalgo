import BlockFlow.Rbcd.Ellipsoid.Solver.RootBisect
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedGeometry

/-! The exact real-RAM interpretation of the finite bisection
method encloses the square root after every comparison. The
interval shrinks by two per step, and public dyadic bounds on the
root give the relative certificate needed by the rounded cut. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Root
open Engine BlockFlow.Spec

theorem stepM_eval (t : ℝ) (s : ℝ × ℝ) :
    evalExact (stepM t 2 s)=
      (let m := (s.1+s.2)/2; if m^2 ≤ t then (m,s.2) else (s.1,m)) := by
  unfold stepM
  simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure,pow_two,decide_eq_true_eq]

/-- Bracketing invariant plus the exact interval-length formula. -/
theorem bisectM_bracket (t : ℝ) (ht : 0 ≤ t) (k : Nat) (s : ℝ × ℝ)
    (hlo : 0 ≤ s.1) (hl : s.1 ≤ Real.sqrt t) (hh : Real.sqrt t ≤ s.2) :
    let out := evalExact (bisectM t 2 k s)
    0 ≤ out.1 ∧ out.1 ≤ Real.sqrt t ∧ Real.sqrt t ≤ out.2 ∧ out.2-out.1=(s.2-s.1)/(2^k) := by
  induction k generalizing s with
  | zero => simpa [bisectM] using And.intro hlo (And.intro hl (And.intro hh (show s.2-s.1=s.2-s.1 from rfl)))
  | succ k ih =>
    rw [bisectM,evalExact_bind,stepM_eval]
    let mid := (s.1+s.2)/2
    have hm : 0 ≤ mid := by unfold mid; linarith
    have hb : mid^2 ≤ t ↔ mid ≤ Real.sqrt t := by
      rw [← sq_le_sq₀ hm (Real.sqrt_nonneg _),Real.sq_sqrt ht]
    change (let out := evalExact (bisectM t 2 k (if mid^2 ≤ t then (mid,s.2) else (s.1,mid)));
      0 ≤ out.1 ∧ out.1 ≤ Real.sqrt t ∧ Real.sqrt t ≤ out.2 ∧ out.2-out.1=(s.2-s.1)/(2^(k+1)))
    split
    · rename_i h
      obtain ⟨h0,h1,h2,h3⟩ := ih (mid,s.2) hm (hb.mp h) hh
      refine ⟨h0,h1,h2,h3.trans ?_⟩
      dsimp only
      rw [pow_succ]
      unfold mid
      ring
    · rename_i h
      obtain ⟨h0,h1,h2,h3⟩ := ih (s.1,mid) hlo hl (le_of_not_ge (fun hh=>h (hb.mpr hh)))
      refine ⟨h0,h1,h2,h3.trans ?_⟩
      dsimp only
      rw [pow_succ]
      unfold mid
      ring

-- Sketch: The midpoint upper endpoint has additive error at most
-- the full interval length. The stated number of halvings is enough
-- for that length to be below the required relative margin.
theorem rootM_close (n M : Nat) (t : ℝ) (ht : 0<t)
    (hl : ((2:ℝ)^M)⁻¹ ≤ Real.sqrt t) (hh : Real.sqrt t ≤ (2:ℝ)^M) :
    RootClose (n:ℝ) t (evalExact (rootM n M t)) := by
  have hbr := bisectM_bracket t ht.le (rounds n M) (0,(2:ℝ)^M) le_rfl (Real.sqrt_nonneg _) hh
  let s := evalExact (bisectM t 2 (rounds n M) (0,(2:ℝ)^M))
  change 0 ≤ s.1 ∧ s.1 ≤ Real.sqrt t ∧ Real.sqrt t ≤ s.2 ∧ s.2-s.1=((2:ℝ)^M-0)/(2^(rounds n M)) at hbr
  have he : evalExact (rootM n M t)=s.2 := by
    unfold rootM
    simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,Rat.cast_pow,Rat.cast_ofNat,evalExact_pure]
    rfl
  rw [he]
  refine ⟨ht,hbr.2.2.1,?_⟩
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    clear he hbr s
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : (0:ℝ)<2^M := by positivity
  have hq : (0:ℝ)<2^n := by positivity
  have hw : (2:ℝ)^M/(2^(rounds n M)) ≤ rootMargin n*Real.sqrt t := by
    calc
      _ = ((2:ℝ)^M)⁻¹/(4*2^n) := by
        unfold rounds
        rw [pow_add,pow_add,show 2*M=M+M by omega,pow_add]
        norm_num
        field_simp
      _  ≤  ((2:ℝ)^M)⁻¹/(4*((n:ℝ)+1)) := by
        apply div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity)
        linarith
      _  ≤  Real.sqrt t/(4*((n:ℝ)+1)) := div_le_div_of_nonneg_right hl (by positivity)
      _ = _ := by unfold rootMargin; ring
  rw [sub_zero] at hbr
  nlinarith [hbr.2.2.2,hbr.2.1]

end BlockFlow.Rbcd.Ellipsoid.Solver.Root
