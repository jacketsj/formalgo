import BlockFlow.Ipm.Nonlinear.Native.ScalePlan

/-! # Native scale scan with protected input columns

The input data can reside anywhere outside the writable cells. The
objective pointer in particular can address an already computed cost
without copying it or re-running the circuit. The data-scale pass
never modifies the original edge, cost or numerical inputs.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Scale

open Engine NativeReal IndexedExpr IndexLoop

variable {I : BlockInstance} {r base : ℕ} {t : Memory}
    {f : Fin I.m → ℝ} {L ε δ : ℝ}

structure Input (I : BlockInstance) (r base : ℕ) (t : Memory)
    (f : Fin I.m → ℝ) (L ε δ : ℝ) : Prop where
  after : r+46 ≤ base
  cursor : Cursor r I.m 0 t
  lowerData : Column (plan r) (output base) t (r+3) I.lower
  upperData : Column (plan r) (output base) t (r+4) I.upper
  coeffData : Column (plan r) (output base) t (r+5) I.coeff
  flowData : Column (plan r) (output base) t (r+6) f
  outBase : t.read (r+7) = base
  count : t.read (r+8) = 1
  vertices : t.read (r+9) = I.n
  curvature : t.read (r+10) = L
  relative : t.read (r+11) = ε
  additive : t.read (r+12) = δ
  objective : ∃ o : ℕ, t.read (r+13) = o ∧
    ¬(plan r).writeSet (output base) o ∧ t.read o = I.objective f

variable {a : Fin (output base).length → ℝ} {u : Memory}

theorem Input.fixed (h : Input I r base t f L ε δ) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 13) :
    ¬(plan r).writeSet (output base) (r+k) := by
  have := h.after
  simp only [Scatter.Plan.writeSet,plan,scratch,Segment.contains]
  omega

theorem Input.readReg (h : Input I r base t f L ε δ)
    (hu : Scatter.State (plan r) (output base) t a u)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 13) {v : ℝ} (hv : t.read (r+k) = v) :
    Computes u (plan r).active (.reg (r+k)) v :=
  .reg (active_of_fixed (h.fixed hk hk')) ((hu.2 _ (h.fixed hk hk')).trans hv)

theorem Input.readPointer (h : Input I r base t f L ε δ)
    (hu : Scatter.State (plan r) (output base) t a u) :
    Computes u (plan r).active (pointer r) (base : ℝ) :=
  h.readReg hu (by decide) (by decide) h.outBase

theorem Input.readSum (h : Input I r base t f L ε δ)
    (hu : Scatter.State (plan r) (output base) t a u) :
    Computes u (plan r).active (.fetch (pointer r)) (a 0) := by
  have ha : (plan r).active base := by
    have := h.after
    simp only [Scatter.Plan.active,plan,scratch]
    omega
  have h0 := hu.1 (0 : Fin (output base).length)
  exact .fetch (h.readPointer hu) ha (by simpa [Segment.addr] using h0)

-- Sketch: Five edge terms come from four read-only columns;
-- the native arithmetic implements their exact mathematical maximum.
theorem Input.edge (h : Input I r base t f L ε δ) (i : Fin I.m)
    (hu : Scatter.State (plan r) (output base) t a u) (hi₀ : Cursor r I.m i.val u) :
    Computes u (plan r).active (edge r) (I.edgeScale f i) := by
  have hlo := h.lowerData.get hu i hi₀
  have hhi := h.upperData.get hu i hi₀
  have hc := h.coeffData.get hu i hi₀
  have hf := h.flowData.get hu i hi₀
  exact computes_max (computes_max (hhi.sub hlo) (computes_max hc (computes_reciprocal hc)))
    (computes_max (computes_reciprocal (hf.sub hlo)) (computes_reciprocal (hhi.sub hf)))

theorem Input.correct (h : Input I r base t f L ε δ) :
    Scatter.Correct (plan r) (output base) t (fun _ => 0)
      (fun a i => a 0 + I.edgeScale f i) := by
  intro a u i hu hi
  exact ⟨by simpa [Segment.addr,plan] using h.readPointer hu,
    (h.readSum hu).add (h.edge i hu hi)⟩

/-- The final arithmetic consumes the already accumulated edge sum
and the original scalar data, all preserved by the first pass. -/
theorem Input.combine (h : Input I r base t f L ε δ)
    (hu : Scatter.State (plan r) (output base) t a u)
    (hs : a 0 = ∑ i, I.edgeScale f i) :
    Computes u (plan r).active (combine r) (max 2 (I.R f L ε δ)) := by
  have hn : Computes u (plan r).active (.reg (r+9)) (I.n : ℝ) :=
    h.readReg hu (by decide) (by decide) h.vertices
  have hm : Computes u (plan r).active (.reg (r+1)) (I.m : ℝ) :=
    h.readReg hu (by decide) (by decide) h.cursor.limit
  have hL := h.readReg hu (k := 10) (by decide) (by decide) h.curvature
  have he := h.readReg hu (k := 11) (by decide) (by decide) h.relative
  have hd := h.readReg hu (k := 12) (by decide) (by decide) h.additive
  obtain ⟨o,ho,hkeep,hobj⟩ := h.objective
  have hv : Computes u (plan r).active (.fetch (.reg (r+13))) (I.objective f) :=
    .fetch (h.readReg hu (k := 13) (by decide) (by decide) ho) (active_of_fixed hkeep)
      ((hu.2 _ hkeep).trans hobj)
  have hsum : Computes u (plan r).active (.fetch (pointer r)) (∑ i, I.edgeScale f i) :=
    hs ▸ h.readSum hu
  exact computes_max (.lit 2) (computes_max
    (computes_max (computes_max (hn.add hm) hL)
      (computes_max (computes_reciprocal he) (computes_reciprocal hd)))
    (computes_max hv hsum))

end BlockFlow.Ipm.Nonlinear.Native.Scale
