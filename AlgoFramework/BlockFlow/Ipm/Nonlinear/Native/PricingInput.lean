import BlockFlow.Ipm.Nonlinear.Native.CertificateObjective

/-! # Input contract for a native objective and price check

The first 28 control cells belong to the objective service.
The certificate scan uses another 30 cells and puts its correction
in cell 58. Cells 59 and 60 receive the objective and the rejection
flag. Cells 61 through 63 supply the objective pointer and tolerances.
Cell 64 holds the comparison threshold. All offsets are relative to r.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal IndexedExpr
open Applications Applications.Circuit.Reverse.Native
open Gen.Curvature

variable {m : ℕ}

/-- A protected column is above all registers and below the bank. -/
def Saved (r base : ℕ) (t : Memory) (j : ℕ) (x : Fin m → ℝ) : Prop :=
  ∃ a : ℕ, t.read j = a ∧ r+65 ≤ a ∧ a+m ≤ base ∧ ∀ i : Fin m, t.read (a+i.val) = x i

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)
    (y : Fin I.n → ℝ) (ε δ : ℝ)

structure Input (r base p : ℕ) (t : Memory) : Prop where
  objective : Objective.Installed I c f r base p t
  gap : r+65 ≤ base
  cursor : IndexLoop.Cursor (r+28) I.m 0 t
  groups : Saved r base t (r+31) (fun i => (I.group i).val)
  lower : Saved r base t (r+32) I.lower
  upper : Saved r base t (r+33) I.upper
  coeff : Saved r base t (r+34) I.coeff
  flow : Saved r base t (r+35) f
  head : Saved r base t (r+36) (fun i => (I.G.head i).val)
  tail : Saved r base t (r+37) (fun i => (I.G.tail i).val)
  gradient : t.read (r+38) = Certificate.gradientBase I c base
  prices : Saved r base t (r+39) y
  outBase : t.read (r+40) = ((r+58:ℕ):ℝ)
  count : t.read (r+41) = 1
  pointer : t.read (r+61) = Objective.valueCell I c base
  relative : t.read (r+62) = ε
  additive : t.read (r+63) = δ

def kept (r base : ℕ) (t u : Memory) :=
  ∀ i, r+28 ≤ i → i < base → u.read i = t.read i

variable {r base : ℕ} {t u : Memory}

theorem protect (h : PreservesOutside t u (Objective.writes I c r base)) :
    kept r base t u := by
  intro i hi hi'
  apply h
  simp only [Objective.writes,Scatter.Plan.writeSet,Loads.plan,scratch,
    RegisterProgram.reserved,Objective.registers,Segment.contains]
  omega

abbrev region (r : ℕ) := (Certificate.plan (r+28)).writeSet (Certificate.output (r+58))

theorem region_bounds {i : ℕ} (h : region r i) : i = r+28 ∨ (r+42 ≤ i ∧ i ≤ r+58) := by
  simp only [region,Scatter.Plan.writeSet,Certificate.plan,scratch,
    Segment.contains,Certificate.output] at h
  omega

theorem Saved.column {j : ℕ} {x : Fin m → ℝ} (h : Saved r base t j x)
    (hf : kept r base t u) (hb : r+65 ≤ base) (hj : r+31 ≤ j) (hk : j ≤ r+39) :
    Column (Certificate.plan (r+28)) (Certificate.output (r+58)) u j x := by
  obtain ⟨a,ha,hl,hu,he⟩ := h
  refine ⟨fun h => by have := region_bounds h; omega,a,
    (hf j (by omega) (by omega)).trans ha,fun i =>
    ⟨fun h => by have := region_bounds h; omega,
      (hf _ (by omega) (by omega)).trans (he i)⟩⟩

end BlockFlow.Ipm.Nonlinear.Native.Pricing
