import BlockFlow.Ipm.Nonlinear.Native.Column
import BlockFlow.Ipm.Nonlinear.Concrete.Load

/-! # Physical group-load computation

The code has the same control graph for every network. It reads
the group index in the current row, computes the shifted weighted
flow and adds it directly to that group. -/
namespace BlockFlow.Ipm.Nonlinear.Native

open Engine NativeReal IndexedExpr IndexLoop

namespace Loads

def pointer (r : ℕ) : IndexedExpr :=
  .app .add (.reg (r+7)) (column r (r+3))

def value (r : ℕ) : IndexedExpr :=
  .app .add (.fetch (pointer r)) (.app .mul (column r (r+5))
    (.app .sub (column r (r+6)) (column r (r+4))))

def plan (r : ℕ) : Scatter.Plan where
  cursor := r
  temp := r+9
  capacity := 8
  pointer := pointer r
  value := value r
  gap := by omega
  fitsP := by simp [pointer,column,space]
  fitsV := by simp [value,pointer,column,space]

variable {m : ℕ} {b : Segment} {r : ℕ} {t : Memory}

structure Input (r : ℕ) (b : Segment) (t : Memory) (group : Fin m → Fin b.length)
    (lower coeff flow : Fin m → ℝ) : Prop where
  after : r+17 ≤ b.base
  cursor : Cursor r m 0 t
  groupData : Column (plan r) b t (r+3) (fun i => (group i).val)
  lowerData : Column (plan r) b t (r+4) lower
  coeffData : Column (plan r) b t (r+5) coeff
  flowData : Column (plan r) b t (r+6) flow
  base : t.read (r+7) = b.base
  count : t.read (r+8) = b.length

variable {group : Fin m → Fin b.length} {lower coeff flow : Fin m → ℝ}

-- Sketch: The base and group ID are natural addresses. All three
-- numerical columns remain unchanged while loads accumulate.
theorem Input.correct (h : Input r b t group lower coeff flow) :
    Scatter.Correct (plan r) b t group
      (fun a i => a (group i) + coeff i * (flow i - lower i)) := by
  intro a u i hu hi
  have hb : ¬(plan r).writeSet b (r+7) := by
    have := h.after
    simp only [Scatter.Plan.writeSet,plan,scratch,Segment.contains]
    omega
  have hx : Computes u (plan r).active (pointer r) (b.addr (group i)) :=
    (Computes.reg (active_of_fixed hb) ((hu.2 _ hb).trans h.base)).nadd
      (h.groupData.get hu i hi)
  have ha : (plan r).active (b.addr (group i)) := by
    have := h.after
    simp only [Scatter.Plan.active,plan,scratch,Segment.addr]
    omega
  exact ⟨hx,(Computes.fetch hx ha (hu.1 _)).add
    ((h.coeffData.get hu i hi).mul ((h.flowData.get hu i hi).sub (h.lowerData.get hu i hi)))⟩

def code (r : ℕ) := (plan r).initialize (r+7) (r+8)

theorem Input.runs (h : Input r b t group lower coeff flow) :
    ∃ u, (code r).Runs sem t u (3*b.length+31*m+6) ∧
      b.Rep ((List.finRange m).foldl (Concrete.loadStep group lower coeff flow)
        (fun _ => 0)) u ∧ PreservesOutside t u ((plan r).writeSet b) ∧ Cursor r m m u := by
  rw [show 3*b.length+31*m+6 = 3*b.length+5+((29+2)*m+1) by omega]
  exact Scatter.initialized_runs (plan r) b t group _ h.after (by change 4 ≤ 8; decide)
    h.base h.count (by simp [plan]) (by simp [plan]) h.cursor h.correct

end Loads
end BlockFlow.Ipm.Nonlinear.Native
