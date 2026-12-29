import BlockFlow.Ipm.Nonlinear.Native.CertificateLookup
import BlockFlow.Block.Certificate

/-! # Native edge correction for the price certificate

For each edge, read the group gradient, coefficient and two vertex
prices to form its reduced gradient. Minimizing its affine term over
the original box selects the lower endpoint for a nonnegative reduced
gradient and the upper endpoint otherwise. The native less instruction
returns the selector as zero or one.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Certificate

open Engine NativeReal IndexedExpr IndexLoop

/-- The correction is accumulated into a single allocated cell. -/
abbrev output (base : ℕ) : Segment := ⟨base,1⟩

def gradient (r : ℕ) : IndexedExpr := lookup (r+10) (column r (r+3))
def price (r j : ℕ) : IndexedExpr := lookup (r+11) (column r j)

def marginal (r : ℕ) : IndexedExpr :=
  .app .sub (.app .mul (column r (r+6)) (gradient r))
    (.app .sub (price r (r+8)) (price r (r+9)))

def endpoint (r : ℕ) : IndexedExpr :=
  .app .add (column r (r+4)) (.app .mul
    (.app .sub (column r (r+5)) (column r (r+4)))
    (.app .less (marginal r) (.lit 0)))

def pointer (r : ℕ) : IndexedExpr := .reg (r+12)

def value (r : ℕ) : IndexedExpr :=
  .app .add (.fetch (pointer r))
    (.app .mul (marginal r) (.app .sub (endpoint r) (column r (r+7))))

def plan (r : ℕ) : Scatter.Plan where
  cursor := r
  temp := r+14
  capacity := 16
  pointer := pointer r
  value := value r
  gap := by omega
  fitsP := by simp [pointer,space]
  fitsV := by simp [value,endpoint,marginal,gradient,price,pointer,lookup,column,space]

def code (r : ℕ) := (plan r).initialize (r+12) (r+13)

/-- The expression has a constant cost per edge, independent of all
read-only column lengths and the location of the output. -/
theorem plan_cost (r : ℕ) : (plan r).cost = 84 := by rfl

/-- Mathematical edge marginal for a supplied gradient vector. -/
def reduced (I : BlockInstance) (g : Fin I.J → ℝ) (p : Fin I.n → ℝ) (e : Fin I.m) : ℝ :=
  I.coeff e * g (I.group e) - I.G.grad p e

noncomputable def term (I : BlockInstance) (f : Fin I.m → ℝ)
    (g : Fin I.J → ℝ) (p : Fin I.n → ℝ) (e : Fin I.m) : ℝ :=
  min (-(reduced I g p e * (f e-I.lower e))) (reduced I g p e * (I.upper e-f e))

-- Sketch: The difference between the two endpoint values is the
-- product of the marginal and the positive interval width. Its sign
-- identifies which endpoint attains the minimum, even for f outside
-- the box. The Boolean selector has the native less semantics.
theorem endpoint_term {lo hi f d : ℝ} (h : lo ≤ hi) :
    d*(lo+(hi-lo)*evalOp .less d 0-f) = min (-(d*(f-lo))) (d*(hi-f)) := by
  unfold evalOp
  by_cases hd : d < 0
  · rw [if_pos hd,min_eq_right]
    · ring
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hd.le (sub_nonneg.mpr h)]
  · rw [if_neg hd,min_eq_left]
    · ring
    · nlinarith [mul_nonneg (le_of_not_gt hd) (sub_nonneg.mpr h)]

end BlockFlow.Ipm.Nonlinear.Native.Certificate
