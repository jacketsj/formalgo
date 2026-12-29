import BlockFlow.Ipm.Nonlinear.Native.StartupDerived
import BlockFlow.Ipm.Nonlinear.Parameters.SquareCeil

/-! # Native bisection for a squared integer threshold

Track a natural lower endpoint and a power-of-two interval length
in real RAM cells. A midpoint square test selects the next lower
endpoint using a comparison bit. The interval length halves by
exact division, so no floor operation or real-to-integer conversion
is needed.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.SquareSearch

open Engine NativeReal IndexedExpr Formalgo

/-- Four retained scalar registers and eight expression scratch cells. -/
def region (r i : ℕ) : Prop := r ≤ i ∧ i < r+12

noncomputable def target (q : ℝ) : ℕ := ⌈Real.sqrt q⌉₊

theorem target_le {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : target q ≤ n ↔ q ≤ (n:ℝ)^2 := by
  unfold target
  rw [Nat.ceil_le,← sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _),Real.sq_sqrt hq]

structure State (r source : ℕ) (q : ℝ) (l k : ℕ) (t : Memory) : Prop where
  input : t.read source = q
  lower : t.read r = l
  width : t.read (r+1) = (2:ℝ)^k
  one : t.read (r+2) = 1
  two : t.read (r+3) = 2

noncomputable def nextLo (q : ℝ) (l k : ℕ) : ℕ :=
  if ((l+2^k:ℕ):ℝ)^2 < q then l+2^k else l

def half (r : ℕ) : IndexedExpr := .app .div (.reg (r+1)) (.reg (r+3))
def mid (r : ℕ) : IndexedExpr := .app .add (.reg r) (half r)
def test (r source : ℕ) : IndexedExpr := .app .less (.app .mul (mid r) (mid r)) (.reg source)
def value (r source : ℕ) : IndexedExpr := .app .add (.reg r) (.app .mul (half r) (test r source))

def body (r source : ℕ) : Code :=
  (IndexedExpr.assign (r+4) (.lit (r:ℝ)) (value r source)).thenDo
    (binary .div (r+1) (r+1) (r+3))

variable {r source l k : ℕ} {q : ℝ} {t : Memory}

-- Sketch: Read the lower endpoint, exact half-width and source
-- scalar. The comparison returns one exactly when the midpoint
-- remains below the desired threshold, selecting the next lower
-- endpoint by multiplication with the half-width.
theorem State.value_computes (h : State r source q l (k+1) t) (hsep : ¬region r source) :
    Computes t (fun j => ¬scratch (r+4) 8 j) (value r source) (nextLo q l k : ℝ) := by
  have hlo : Computes t (fun j => ¬scratch (r+4) 8 j) (.reg r) (l:ℝ) :=
    .reg (by unfold scratch; omega) h.lower
  have hw : Computes t (fun j => ¬scratch (r+4) 8 j) (.reg (r+1)) ((2:ℝ)^(k+1)) :=
    .reg (by unfold scratch; omega) h.width
  have htwo : Computes t (fun j => ¬scratch (r+4) 8 j) (.reg (r+3)) 2 :=
    .reg (by unfold scratch; omega) h.two
  have hq : Computes t (fun j => ¬scratch (r+4) 8 j) (.reg source) q :=
    .reg (by unfold region at hsep; unfold scratch; omega) h.input
  have hh : Computes t (fun j => ¬scratch (r+4) 8 j) (half r) ((2:ℝ)^k) := by
    have he : (2:ℝ)^(k+1)/2 = 2^k := by rw [pow_succ]; ring
    exact he ▸ Computes.app .div hw htwo
  have hm : Computes t (fun j => ¬scratch (r+4) 8 j) (mid r) ((l+2^k:ℕ):ℝ) := by
    have hc : (l:ℝ)+(2:ℝ)^k = ((l+2^k:ℕ):ℝ) := by push_cast; rfl
    exact hc ▸ hlo.add hh
  have hv := hlo.add (hh.mul (Computes.app .less (hm.mul hm) hq))
  have heq : (l:ℝ)+(2:ℝ)^k*evalOp .less (((l+2^k:ℕ):ℝ)*((l+2^k:ℕ):ℝ)) q =
      (nextLo q l k:ℝ) := by
    unfold evalOp nextLo
    rw [← pow_two]
    split_ifs <;> simp [Nat.cast_add,Nat.cast_pow]
  exact heq ▸ hv

-- Sketch: The assignment changes only the lower endpoint and
-- scratch; then one exact division halves the retained width.
theorem State.advance (h : State r source q l (k+1) t) (hsep : ¬region r source) :
    ∃ u, (body r source).Runs sem t u 22 ∧ State r source q (nextLo q l k) k u ∧
      PreservesOutside t u (region r) := by
  obtain ⟨v,hv,hlo,hf⟩ := IndexedExpr.assign_runs
    (Computes.lit (t := t) (R := fun j => ¬scratch (r+4) 8 j) (r:ℝ))
    (h.value_computes hsep) (r+4) 8 (fun _ h => h)
    (by change 1 ≤ 8; decide) (by simp [value,test,mid,half,space])
  have hkeep : ∀ i, i ≠ r → ¬scratch (r+4) 8 i → v.read i = t.read i :=
    fun i hi hs => hf _ (not_or.mpr ⟨hs,hi⟩)
  have hw := (hkeep (r+1) (by omega) (by unfold scratch; omega)).trans h.width
  have htwo := (hkeep (r+3) (by omega) (by unfold scratch; omega)).trans h.two
  let u := v.write (r+1) ((2:ℝ)^k)
  have hlast : (binary .div (r+1) (r+1) (r+3)).Runs sem v u 1 := by
    have he : (2:ℝ)^(k+1)/2 = 2^k := by rw [pow_succ]; ring
    simpa [u,evalOp,hw,htwo,he] using binary_runs v .div (r+1) (r+1) (r+3)
  refine ⟨u,?_,?_,?_⟩
  · exact hv.thenDo hlast
  · have hs : v.read source = q := by
      unfold region at hsep
      exact (hkeep source (by omega) (by unfold scratch; omega)).trans h.input
    refine ⟨?_,?_,?_,?_,?_⟩
    · unfold region at hsep
      simp [u,Tape.write,hs,show source ≠ r+1 by omega]
    · simp [u,Tape.write,hlo]
    · simp [u,Tape.write]
    · have he := (hkeep (r+2) (by omega) (by unfold scratch; omega)).trans h.one
      simp [u,Tape.write,he]
    · simp [u,Tape.write,htwo]
  · refine (hf.trans (PreservesOutside.write v (r+1) _)).mono ?_
    intro i hi
    unfold scratch region at *
    rcases hi with (h|h)|h <;> omega

end BlockFlow.Ipm.Nonlinear.Native.Startup.SquareSearch
