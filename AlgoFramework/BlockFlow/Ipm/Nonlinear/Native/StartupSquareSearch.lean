import BlockFlow.Ipm.Nonlinear.Native.StartupSquareStep

/-! # Exact integer search for a square-root threshold

Keep a closed integer interval whose length is a power of two.
Each native body halves the length and uses a square comparison
to select the half containing the integer ceiling. At length one,
one final square comparison resolves the endpoint. No square-root
operation is present in the executable code.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.SquareSearch

open Engine NativeReal IndexedExpr Formalgo

def init (r upper : ℕ) : Code :=
  (((constant r 0).thenDo (copy (r+1) upper)).thenDo (constant (r+2) 1)).thenDo
    (constant (r+3) 2)

def loop (r source : ℕ) : Code := CodeFragment.repeatUntil (equal (r+1) (r+2)) (body r source)

def finishValue (r source : ℕ) : IndexedExpr :=
  .app .add (.reg r) (.app .less (.app .mul (.reg r) (.reg r)) (.reg source))

def finish (r source : ℕ) : Code := IndexedExpr.assign (r+4) (.lit (r:ℝ)) (finishValue r source)

def code (r source upper : ℕ) : Code := ((init r upper).thenDo (loop r source)).thenDo (finish r source)

variable {r source upper l k : ℕ} {q : ℝ} {t : Memory}

-- Sketch: The supplied upper power comes from an actual dyadic
-- doubling or schedule computation. Initialize the lower endpoint
-- at zero without evaluating the mathematical threshold.
theorem init_runs (hsrc : t.read source = q) (hub : t.read upper = (2:ℝ)^k)
    (hs : ¬region r source) (hu : ¬region r upper) :
    ∃ u, (init r upper).Runs sem t u 4 ∧ State r source q 0 k u ∧
      PreservesOutside t u (region r) := by
  let t₁ := t.write r 0
  let t₂ := t₁.write (r+1) ((2:ℝ)^k)
  have hcopy : (copy (r+1) upper).Runs sem t₁ t₂ 1 := by
    unfold region at hu
    simpa [t₁,t₂,Tape.write,hub,show upper ≠ r by omega] using copy_runs t₁ (r+1) upper
  let t₃ := t₂.write (r+2) 1
  let u := t₃.write (r+3) 2
  have hf : PreservesOutside t u (region r) := by
    intro j hj
    unfold region at hj
    simp [u,t₃,t₂,t₁,Tape.write,show j ≠ r by omega,show j ≠ r+1 by omega,
      show j ≠ r+2 by omega,show j ≠ r+3 by omega]
  refine ⟨u,(((constant_runs t r 0).thenDo hcopy).thenDo
    (constant_runs t₂ (r+2) 1)).thenDo (constant_runs t₃ (r+3) 2),?_,hf⟩
  exact ⟨(hf _ hs).trans hsrc,by simp [u,t₃,t₂,t₁,Tape.write],
    by simp [u,t₃,t₂,t₁,Tape.write],by simp [u,t₃,Tape.write],by simp [u,Tape.write]⟩

-- Sketch: At a midpoint, failure of its squared threshold means
-- the target is larger than that midpoint. Otherwise the left
-- half contains the target. Both new closed intervals have the
-- same halved dyadic width.
theorem nextLo_bounds (hq : 0 ≤ q) (hl : l ≤ target q) (hu : target q ≤ l+2^(k+1)) :
    nextLo q l k ≤ target q ∧ target q ≤ nextLo q l k+2^k := by
  unfold nextLo
  rw [pow_succ] at hu
  split
  next h =>
    have hn : ¬target q ≤ l+2^k := mt ((target_le hq _).mp) (not_le_of_gt h)
    omega
  next h => exact ⟨hl,(target_le hq _).mpr (le_of_not_gt h)⟩

-- Sketch: The runtime equality test stops exactly when the width
-- is one. Earlier iterations take the charged body, preserving the
-- interval invariant until the remaining exponent reaches zero.
theorem State.loop_runs (h : State r source q l k t) (hsep : ¬region r source)
    (hq : 0 ≤ q) (hl : l ≤ target q) (hu : target q ≤ l+2^k) :
    ∃ u l', (loop r source).Runs sem t u (23*k+1) ∧ State r source q l' 0 u ∧
      l' ≤ target q ∧ target q ≤ l'+1 ∧ PreservesOutside t u (region r) := by
  induction k generalizing t l with
  | zero =>
    have he : t.read (r+1) = t.read (r+2) := by rw [h.width,h.one,pow_zero]
    exact ⟨t,l,CodeFragment.until_stop (equal_true t _ _ he),h,hl,
      by simpa using hu,fun _ _ => rfl⟩
  | succ k ih =>
    have he : t.read (r+1) ≠ t.read (r+2) := by
      rw [h.width,h.one,pow_succ]
      have hpow : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      linarith
    obtain ⟨v,hv,hs,hf⟩ := h.advance hsep
    obtain ⟨hL,hU⟩ := nextLo_bounds hq hl hu
    obtain ⟨u,l',hu',ht,hl',hh',hkeep⟩ := ih hs hL hU
    refine ⟨u,l',?_,ht,hl',hh',(hf.trans hkeep).mono (fun _ h => h.elim id id)⟩
    rw [show 23*(k+1)+1 = 22+(23*k+1)+1 by omega]
    exact CodeFragment.until_step (equal_false t _ _ he) hv hu'

-- Sketch: At width one the lower endpoint either already passes
-- the square test, or the upper endpoint is precisely one larger.
theorem State.finish_runs (h : State r source q l 0 t) (hsep : ¬region r source)
    (hq : 0 ≤ q) (hl : l ≤ target q) (hu : target q ≤ l+1) :
    ∃ u, (finish r source).Runs sem t u 9 ∧ u.read r = (target q:ℝ) ∧
      PreservesOutside t u (region r) := by
  have hlo : Computes t (fun j => ¬scratch (r+4) 8 j) (.reg r) (l:ℝ) :=
    .reg (by unfold scratch; omega) h.lower
  have hx : Computes t (fun j => ¬scratch (r+4) 8 j) (.reg source) q :=
    .reg (by unfold region at hsep; unfold scratch; omega) h.input
  have hv := hlo.add (Computes.app .less (hlo.mul hlo) hx)
  have he : (l:ℝ)+evalOp .less ((l:ℝ)*(l:ℝ)) q = (target q:ℝ) := by
    rw [← pow_two]
    change (l:ℝ) + (if (l:ℝ)^2 < q then 1 else 0) = _
    split
    next hlt =>
      have hn : ¬target q ≤ l := mt ((target_le hq _).mp) (not_le_of_gt hlt)
      rw [show target q=l+1 by omega]
      simp
    next hn =>
      have ht := (target_le hq _).mpr (le_of_not_gt hn)
      rw [show target q=l by omega]; simp
  obtain ⟨u,hv',hread,hf⟩ := IndexedExpr.assign_runs
    (Computes.lit (t := t) (R := fun j => ¬scratch (r+4) 8 j) (r:ℝ)) (he ▸ hv)
    (r+4) 8 (fun _ h => h) (by change 1 ≤ 8; decide) (by simp [finishValue,space])
  refine ⟨u,hv',hread,hf.mono ?_⟩
  intro i hi
  unfold scratch region at *
  rcases hi with h|h <;> omega

/-- Compute the exact ceiling of the square root using a supplied
power-of-two upper bound. The bound is a represented scalar;
its natural exponent is needed only in the correctness theorem. -/
theorem runs (hsrc : t.read source = q) (hub : t.read upper = (2:ℝ)^k)
    (hs : ¬region r source) (hu : ¬region r upper) (hq : 0 ≤ q)
    (hbound : target q ≤ 2^k) :
    ∃ u, (code r source upper).Runs sem t u (23*k+14) ∧
      u.read r = (target q:ℝ) ∧ PreservesOutside t u (region r) := by
  obtain ⟨v,hv,hstate,hf⟩ := init_runs hsrc hub hs hu
  obtain ⟨w,l',hw,hstate',hl,hh,hkeep⟩ := hstate.loop_runs hs hq (Nat.zero_le _) (by simpa using hbound)
  obtain ⟨u,hr,he,hend⟩ := hstate'.finish_runs hs hq hl hh
  refine ⟨u,?_,he,((hf.trans hkeep).trans hend).mono (fun _ h => h.elim (fun h => h.elim id id) id)⟩
  rw [show 23*k+14 = (4+(23*k+1))+9 by omega]
  exact (hv.thenDo hw).thenDo hr

end BlockFlow.Ipm.Nonlinear.Native.Startup.SquareSearch
