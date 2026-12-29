import Engine.NativeRealAssign
import Engine.NativeRealIndexLoop
import Engine.NativeRealClear

/-! # Native scatter updates

A sequential pass updates an array at a computed index. Indices
may repeat. Each evaluation sees the preceding updates. -/
namespace Engine.NativeReal

open Formalgo

namespace Scatter
open IndexedExpr IndexLoop

structure Plan where
  cursor : ℕ
  temp : ℕ
  capacity : ℕ
  pointer : IndexedExpr
  value : IndexedExpr
  gap : cursor+3 ≤ temp
  fitsP : pointer.space ≤ capacity
  fitsV : 1+value.space ≤ capacity

def Plan.body (p : Plan) := assign p.temp p.pointer p.value
def Plan.cost (p : Plan) := p.pointer.work+p.value.work+1

def Plan.code (p : Plan) := IndexLoop.code p.cursor p.body

def Plan.writeSet (p : Plan) (b : Segment) (j : ℕ) : Prop :=
  j = p.cursor ∨ scratch p.temp p.capacity j ∨ b.contains j

def Plan.active (p : Plan) (j : ℕ) := ¬scratch p.temp p.capacity j

variable {m : ℕ} (p : Plan) (b : Segment) (t : Memory)
    (idx : Fin m → Fin b.length) (val : (Fin b.length → ℝ) → Fin m → ℝ)

def update (a : Fin b.length → ℝ) (i : Fin m) :=
  Function.update a (idx i) (val a i)

def State (a : Fin b.length → ℝ) (u : Memory) : Prop :=
  b.Rep a u ∧ PreservesOutside t u (p.writeSet b)

/-- Proof obligation for the two expressions in one iteration. -/
def Correct : Prop :=
  ∀ a u (i : Fin m), State p b t a u → Cursor p.cursor m i.val u →
    Computes u p.active p.pointer (b.addr (idx i)) ∧
    Computes u p.active p.value (val a i)

-- Sketch: The assignment changes a single output position, and
-- advancing the cursor preserves all cells of the represented vector.
theorem scan (hd : p.temp+p.capacity ≤ b.base)
    (hc : Correct p b t idx val) :
    Scan p.cursor p.cost p.body (State p b t) (update b idx val) := by
  have hg := p.gap
  constructor
  · intro a u x hu
    have hh := PreservesOutside.write u p.cursor x
    refine ⟨hh.rep hu.1 ?_,(hu.2.trans hh).mono (fun _ h => h.elim id Or.inl)⟩
    intro j hj
    unfold Segment.contains at hj
    omega
  · intro a u i hu hi
    obtain ⟨hx,hy⟩ := hc a u i hu hi
    have hb : ∀ j, b.contains j → p.active j := by
      intro j hj
      unfold Plan.active scratch
      unfold Segment.contains at hj
      omega
    obtain ⟨w,hw,hr,hf⟩ := assign_segment hu.1 hx hy p.temp p.capacity
      (fun _ h => h) p.fitsP p.fitsV hb
    refine ⟨w,hw,⟨hr,(hu.2.trans hf).mono (fun _ h => h.elim id Or.inr)⟩,?_⟩
    have keep : ∀ j, j < p.temp → w.read j = u.read j := by
      intro j hj
      apply hf
      unfold Segment.contains scratch
      omega
    exact ⟨(keep _ (by omega)).trans hi.index,(keep _ (by omega)).trans hi.limit,
      (keep _ (by omega)).trans hi.one⟩

/-- Clear an output array, then process all updates in input order. -/
def Plan.initialize (p : Plan) (base len : ℕ) :=
  (Clear.code p.temp base len).thenDo p.code

theorem initialized_runs {base len : ℕ} (hd : p.temp+p.capacity ≤ b.base)
    (hs : 4 ≤ p.capacity) (hb : t.read base = b.base) (hl : t.read len = b.length)
    (h₁ : base ≠ p.temp) (h₂ : len ≠ p.temp)
    (hi : Cursor p.cursor m 0 t) (hc : Correct p b t idx val) :
    ∃ u, (p.initialize base len).Runs sem t u (3*b.length+5+((p.cost+2)*m+1)) ∧
      b.Rep ((List.finRange m).foldl (update b idx val) (fun _ => 0)) u ∧
      PreservesOutside t u (p.writeSet b) ∧ Cursor p.cursor m m u := by
  obtain ⟨v,hv,hz,hf⟩ := Clear.runs hb hl h₁ h₂ (by
    intro j hj
    unfold Segment.contains at hj
    unfold Fill.reserved
    omega)
  have hg := p.gap
  have keep : ∀ j, j < p.temp → v.read j = t.read j := by
    intro j hj
    apply hf
    unfold Segment.contains Fill.reserved
    omega
  have hstart : Cursor p.cursor m 0 v :=
    ⟨(keep _ (by omega)).trans hi.index,(keep _ (by omega)).trans hi.limit,
      (keep _ (by omega)).trans hi.one⟩
  have hv' : State p b t (fun _ => 0) v := by
    refine ⟨hz,hf.mono ?_⟩
    intro j hj
    unfold Plan.writeSet scratch
    unfold Fill.reserved at hj
    rcases hj with h|h
    · right; left; omega
    · exact Or.inr (Or.inr h)
  obtain ⟨u,hu,hr,hend⟩ := (scan p b t idx val hd hc).runs _ v hv' hstart
  exact ⟨u,hv.thenDo hu,hr.1,hr.2,hend⟩

end Scatter
end Engine.NativeReal
