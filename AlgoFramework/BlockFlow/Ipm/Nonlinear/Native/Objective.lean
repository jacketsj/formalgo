import BlockFlow.Ipm.Nonlinear.Native.LoadPacked
import BlockFlow.Applications.Circuit.Reverse.NativeService
import BlockFlow.Block.Certificate

/-! # Feed computed group loads directly to a native circuit

The load pass stores its results at the start of the value and
gradient register bank. The circuit reads them in place. The
compiled stream and original edge columns remain available. -/
namespace BlockFlow.Ipm.Nonlinear.Native.Objective

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit Circuit.Reverse Circuit.Reverse.Native
open Spec Gen.Curvature

def code (r : ℕ) := (Loads.code r).thenDo (RegisterProgram.code (r+17))

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)

def registers (base : ℕ) : Segment := ⟨base,bankSize I.J c.size⟩

/-- The load reader and the interpreter require 17 and 11 control
cells. The shared data bank follows them. -/
structure Installed (r base p : ℕ) (t : Memory) : Prop where
  edges : Loads.Input r ⟨base,I.J⟩ t I.group I.lower I.coeff f
  after : r+28 ≤ base
  beyond : base+bankSize I.J c.size ≤ p
  start : t.read (r+17) = p
  stop : t.read (r+17+1) = ((p+4*(program c).length:ℕ):ℝ)
  one : t.read (r+17+2) = 1
  ops : Packed (registers I c base) p (program c) t

def writes (r base i : ℕ) : Prop :=
  (Loads.plan r).writeSet ⟨base,I.J⟩ i ∨
    reserved (r+17) i ∨ (registers I c base).contains i

variable {I c f} {r base p : ℕ} {t : Memory}

theorem Installed.ready (h : Installed I c f r base p t) :
    ∃ u, (Loads.code r).Runs sem t u (3*I.J+31*I.m+6) ∧
      (Segment.mk base I.J).Rep (I.load f) u ∧
      PreservesOutside t u ((Loads.plan r).writeSet ⟨base,I.J⟩) ∧
      u.read (r+17) = p ∧ u.read (r+17+1) = ((p+4*(program c).length:ℕ):ℝ) ∧
      u.read (r+17+2) = 1 ∧ Packed (registers I c base) p (program c) u := by
  obtain ⟨u,hu,hr,hf,_⟩ := h.edges.runs
  have ha := h.after
  have hb := h.beyond
  unfold bankSize at hb
  have keep : ∀ i, (r+17 ≤ i ∧ i < r+28) ∨ p ≤ i → u.read i = t.read i := by
    intro i hi
    apply hf
    simp only [Scatter.Plan.writeSet,Loads.plan,IndexedExpr.scratch,Segment.contains]
    omega
  refine ⟨u,hu,?_,hf,(keep _ (by omega)).trans h.start,(keep _ (by omega)).trans h.stop,
    (keep _ (by omega)).trans h.one,h.ops.frame (fun i hi _ => keep _ (Or.inr hi))⟩
  rw [← Concrete.loadM_eval I f, ← Loads.source]
  exact hr

def valueCell (I : BlockInstance) (c : Circuit I.J) (base : ℕ) :=
  (registers I c base).addr (slotReg I.J c.size (.val c.out))

def gradientCell (I : BlockInstance) (c : Circuit I.J) (base : ℕ) (j : Fin I.J) :=
  (registers I c base).addr (slotReg I.J c.size (.grad j))

-- Sketch: Read the first J cells as the circuit input. The
-- installed interpreter needs no hypothesis on its other work
-- cells, which can contain arbitrary values from earlier calls.
theorem Installed.runs (h : Installed I c f r base p t)
    (hc : c.SafeAtZero) (hx : I.load f ∈ posOrthant) :
    ∃ u w, w ≤ 31*I.m+30*I.J+189*c.size+7 ∧ (code r).Runs sem t u w ∧
      u.read (valueCell I c base) = c.cost (I.load f) ∧
      (∀ j, u.read (gradientCell I c base j) = costGrad c.cost (I.load f) j) ∧
      PreservesOutside t u (writes I c r base) := by
  obtain ⟨v,hv,hl,hf,hs,he,h1,hp⟩ := h.ready
  let b := registers I c base
  let reg := fun i => v.read (b.addr i)
  have hr : b.Rep reg v := fun _ => rfl
  have hreg : ∀ j, reg (inputReg c.size j) = I.load f j := fun j => hl j
  have ha := h.after
  have hb := h.beyond
  have hbank : ∀ i, b.contains i → ¬reserved (r+17) i := by
    intro i hi
    simp only [b,registers,Segment.contains] at hi
    unfold reserved
    omega
  have hstream : ∀ i, p ≤ i → i < p+4*(program c).length →
      ¬reserved (r+17) i ∧ ¬b.contains i := by
    intro i hi _
    simp only [b,registers,Segment.contains,reserved]
    omega
  obtain ⟨u,w,hw,hu,hy,hg,_,hh⟩ := service_runs c b (r+17) p (inputReg c.size)
    (slotReg I.J c.size) (slotReg_injective _ _) (fun j i => inputReg_disjoint j (.val i))
    _ reg hreg v hr hs he h1 hp hbank hstream
  have hg' := valueGradientM_correct c hc hx
  exact ⟨u,3*I.J+31*I.m+6+w,by omega,hv.thenDo hu,hy.trans hg'.1,fun j => (hg j).trans (hg'.2 j),
    hf.trans hh⟩

end BlockFlow.Ipm.Nonlinear.Native.Objective
