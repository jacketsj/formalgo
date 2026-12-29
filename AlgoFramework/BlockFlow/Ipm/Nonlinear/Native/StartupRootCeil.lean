import BlockFlow.Ipm.Nonlinear.Native.StartupSquareSearch

/-! # Compute a square-root-divided integer ceiling at runtime

The squared threshold S²/ε is formed by two field instructions.
Doubling obtains a sufficient dyadic upper bound, and the integer
square search returns its exact square-root ceiling. This is the
numerical count used by the public trial schedule.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.RootCeil

open Engine NativeReal Formalgo BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear.Parameters

def region (r j : ℕ) : Prop := r ≤ j ∧ j < r+18

def prepare (r scale eps : ℕ) : Code :=
  (binary .mul r scale scale).thenDo (binary .div r r eps)

def code (r scale eps : ℕ) : Code :=
  ((prepare r scale eps).thenDo (Scale.Doubling.code (r+1) r)).thenDo
    (SquareSearch.code (r+6) r (r+2))

variable {r scale eps : ℕ} {S ε : ℝ} {t : Memory}

-- Sketch: Form S² and divide by the unchanged positive ε. The
-- square-root target is represented only via this squared scalar.
theorem prepare_runs (hs : t.read scale = S) (he : t.read eps = ε)
    (hs' : ¬region r scale) (he' : ¬region r eps) :
    ∃ u, (prepare r scale eps).Runs sem t u 2 ∧ u.read r = S^2/ε ∧
      PreservesOutside t u (fun j => j=r) := by
  let v := t.write r (S^2)
  have hv : (binary .mul r scale scale).Runs sem t v 1 := by
    simpa [v,evalOp,hs,pow_two] using binary_runs t .mul r scale scale
  let u := v.write r (S^2/ε)
  have hvε : v.read eps = ε := by
    unfold region at he'
    simp [v,Tape.write,he,show eps ≠ r by omega]
  have hu : (binary .div r r eps).Runs sem v u 1 := by
    have hr : v.read r = S^2 := by simp [v,Tape.write]
    simpa [u,evalOp,hr,hvε] using binary_runs v .div r r eps
  refine ⟨u,hv.thenDo hu,by simp [u,Tape.write],?_⟩
  intro j hj
  simp [u,v,Tape.write,hj]

theorem target_eq (hs : 0 ≤ S) (he : 0 < ε) :
    SquareSearch.target (S^2/ε) = ⌈S/Real.sqrt ε⌉₊ := by
  unfold SquareSearch.target
  rw [Real.sqrt_div (sq_nonneg S),Real.sqrt_sq hs]

-- Sketch: A dyadic power B ≥ max(1,q) also satisfies B² ≥ q.
-- The binary search therefore covers the desired ceiling. Both
-- adaptive loops count their own terminal tests.
theorem runs (hs : t.read scale = S) (he : t.read eps = ε)
    (hs' : ¬region r scale) (he' : ¬region r eps) (hS : 0 ≤ S) (hε : 0 < ε) :
    let q := S^2/ε
    ∃ u, (code r scale eps).Runs sem t u (27*scaleBits q+22) ∧
      u.read (r+6) = (⌈S/Real.sqrt ε⌉₊ : ℕ) ∧ PreservesOutside t u (region r) := by
  intro q
  obtain ⟨v,hv,hq,hf⟩ := prepare_runs hs he hs' he'
  obtain ⟨w,hw,hk,hB,_,hkeep⟩ := Scale.Doubling.runs (r := r+1) (input := r)
    (by unfold Scale.Doubling.region; omega) hq
  have hqw : w.read r = q := (hkeep _ (by unfold Scale.Doubling.region; omega)).trans hq
  have hpos : 0 ≤ q := div_nonneg (sq_nonneg S) hε.le
  have hpow : (1:ℝ) ≤ dyadicScale q := one_le_pow₀ (by norm_num)
  have hbound : SquareSearch.target q ≤ 2^scaleBits q := by
    apply (SquareSearch.target_le hpos _).mpr
    rw [Nat.cast_pow,Nat.cast_ofNat]
    change q ≤ (dyadicScale q)^2
    exact (le_dyadicScale q).trans (by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hpow) hpow)
  obtain ⟨u,hu,hres,hend⟩ := SquareSearch.runs (r := r+6) (source := r) (upper := r+2)
    hqw hB (by unfold SquareSearch.region; omega) (by unfold SquareSearch.region; omega) hpos hbound
  refine ⟨u,?_,?_,?_⟩
  · rw [show 27*scaleBits q+22 = (2+(4*scaleBits q+6))+(23*scaleBits q+14) by omega]
    exact (hv.thenDo hw).thenDo hu
  · exact hres.trans (congrArg (fun n : ℕ => (n:ℝ)) (target_eq hS hε))
  · refine ((hf.trans hkeep).trans hend).mono ?_
    intro j hj
    unfold Scale.Doubling.region SquareSearch.region region at *
    rcases hj with (h|h)|h <;> omega

end BlockFlow.Ipm.Nonlinear.Native.Startup.RootCeil
