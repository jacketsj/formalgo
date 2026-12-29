import BlockFlow.Ipm.Nonlinear.Native.CertificatePlan

/-! # Exact indexed certificate scan invariant

Seven edge columns and two independent lookup tables stay read
only. The gradient column can start at the gradient subarray of
an aggregate circuit's shared register bank, while price data can
live at any separately supplied base address.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Certificate

open Engine NativeReal IndexedExpr IndexLoop

variable {I : BlockInstance} {r base : ℕ} {t : Memory}
    {f : Fin I.m → ℝ} {g : Fin I.J → ℝ} {p : Fin I.n → ℝ}

/-- The physical input at arbitrary base addresses. The seven row
columns carry group, lower, upper, coefficient, flow, head and tail
in that order. Two further pointers address the gradient and prices. -/
structure Input (I : BlockInstance) (r base : ℕ) (t : Memory)
    (f : Fin I.m → ℝ) (g : Fin I.J → ℝ) (p : Fin I.n → ℝ) : Prop where
  after : r+30 ≤ base
  cursor : Cursor r I.m 0 t
  groupData : Column (plan r) (output base) t (r+3) (fun i => (I.group i).val)
  lowerData : Column (plan r) (output base) t (r+4) I.lower
  upperData : Column (plan r) (output base) t (r+5) I.upper
  coeffData : Column (plan r) (output base) t (r+6) I.coeff
  flowData : Column (plan r) (output base) t (r+7) f
  headData : Column (plan r) (output base) t (r+8) (fun i => (I.G.head i).val)
  tailData : Column (plan r) (output base) t (r+9) (fun i => (I.G.tail i).val)
  gradientData : Column (plan r) (output base) t (r+10) g
  priceData : Column (plan r) (output base) t (r+11) p
  outBase : t.read (r+12) = base
  count : t.read (r+13) = 1

variable {a : Fin (output base).length → ℝ} {u : Memory}

-- Sketch: The group's ID addresses the gradient, and the two
-- vertex IDs address the price table. The subtraction order agrees
-- with the graph's potential difference (head minus tail).
theorem Input.marginal (h : Input I r base t f g p)
    (i : Fin I.m) (hu : Scatter.State (plan r) (output base) t a u)
    (hi : Cursor r I.m i.val u) :
    Computes u (plan r).active (marginal r) (reduced I g p i) := by
  have hg := h.gradientData.lookup hu (I.group i) (h.groupData.get hu i hi)
  have hh := h.priceData.lookup hu (I.G.head i) (h.headData.get hu i hi)
  have ht := h.priceData.lookup hu (I.G.tail i) (h.tailData.get hu i hi)
  exact ((h.coeffData.get hu i hi).mul hg).sub (hh.sub ht)

-- Sketch: Native comparison selects the minimizing endpoint.
-- Multiply the selected endpoint's displacement from the current
-- flow by its marginal, then add to the one-cell accumulator.
theorem Input.correct (h : Input I r base t f g p) :
    Scatter.Correct (plan r) (output base) t (fun _ => 0)
      (fun a i => a 0 + term I f g p i) := by
  intro a u i hu hi
  have hb : ¬(plan r).writeSet (output base) (r+12) := by
    have := h.after
    simp only [Scatter.Plan.writeSet,plan,scratch,Segment.contains,output]
    omega
  have hp : Computes u (plan r).active (pointer r) (base : ℝ) :=
    .reg (active_of_fixed hb) ((hu.2 _ hb).trans h.outBase)
  have ha : (plan r).active base := by
    have := h.after
    simp only [Scatter.Plan.active,plan,scratch]
    omega
  have hread : u.read base = a 0 := by
    have he := hu.1 (0 : Fin (output base).length)
    simpa [output,Segment.addr] using he
  have hm := h.marginal i hu hi
  have hlo := h.lowerData.get hu i hi
  have hhi := h.upperData.get hu i hi
  have hflow := h.flowData.get hu i hi
  have hsel := hlo.add ((hhi.sub hlo).mul (Computes.app .less hm (.lit 0)))
  have hprod := hm.mul (hsel.sub hflow)
  have hterm : Computes u (plan r).active
      (.app .mul (Certificate.marginal r) (.app .sub (endpoint r) (column r (r+7))))
      (term I f g p i) := by
    rw [term,← endpoint_term (f := f i) (d := reduced I g p i) (I.lower_lt_upper i).le]
    exact hprod
  exact ⟨by simpa [output,Segment.addr,plan] using hp,
    (Computes.fetch hp ha hread).add hterm⟩

end BlockFlow.Ipm.Nonlinear.Native.Certificate
