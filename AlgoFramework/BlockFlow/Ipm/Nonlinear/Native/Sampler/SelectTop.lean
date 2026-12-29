import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectLayout

/-!
# Top-level native draw in the two-level sampler workspace

The caller supplies the real rate bound and two previously
decoded dyadic words. Actual native arithmetic forms the first
threshold, and the sixteen-cell inner draw bank traverses the
maintained top tree without modifying the caller controls.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Spec

/-- The outer ten cells retain rate, words, dimensions and the
physical top-tree and column-table locations. -/
structure Inputs (s : Control) (Btop p q D table : Nat) (B : ℝ)
    (x : Fin D × Fin D) : Prop where
  tree : s 0=(Btop:ℝ)
  leaf : s 1=(STLeafStart (p+q+p):ℝ)
  levels : s 2=(STLevels (p+q+p):ℝ)
  rate : s 3=B
  denom : s 4=(D:ℝ)
  first : s 5=(x.1.val:ℝ)
  second : s 6=(x.2.val:ℝ)
  prices : s 7=(p:ℝ)
  blocks : s 8=(q:ℝ)
  columns : s 9=(table:ℝ)

/-- Prepare only the inner draw bank. The original pair and rate
are retained in the outer cells for any subsequent column draw. -/
def prepareTop : Lines :=
  [.move 16 0, .move 17 1, .move 20 2, .binary 27 .add 7 8,
   .binary 27 .add 27 7, .literal 21 1, .binary 19 .add 5 21,
   .binary 19 .mul 19 3, .binary 19 .div 19 4]

def top (r : Nat) : Engine.NativeReal.Code :=
  (emit prepareTop r).thenDo (Descend.draw (r+16))

-- Sketch: All nine operations write to the inner bank. Its
-- threshold is exactly the original scalar sampler threshold.
theorem prepared {s : Control} {Btop p q D table : Nat} {B : ℝ} {x : Fin D × Fin D}
    (h : Inputs s Btop p q D table B x) :
    let v := inner (run prepareTop s)
    v 0=(Btop:ℝ) ∧ v 1=(STLeafStart (p+q+p):ℝ) ∧
      v 3=(((x.1.val:ℝ)+1)*B/D) ∧
      v 4=(STLevels (p+q+p):ℝ) ∧ v 11=((p+q+p:Nat):ℝ) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp +decide [prepareTop,inner,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.tree,h.leaf,h.levels,h.rate,h.denom,h.first,h.prices,h.blocks,Nat.cast_add]

-- Sketch: Every target of the preparation lies at slot 16 or
-- beyond; therefore each outer control is left untouched.
theorem prepare_keeps (s : Control) (j : Fin 32) (hj : j.val<16) :
    run prepareTop s j=s j := by
  have h16 : j≠16 := by intro h; have := congrArg Fin.val h; omega
  have h17 : j≠17 := by intro h; have := congrArg Fin.val h; omega
  have h19 : j≠19 := by intro h; have := congrArg Fin.val h; omega
  have h20 : j≠20 := by intro h; have := congrArg Fin.val h; omega
  have h21 : j≠21 := by intro h; have := congrArg Fin.val h; omega
  have h27 : j≠27 := by intro h; have := congrArg Fin.val h; omega
  simp [prepareTop,read_step,Step.target,h16,h17,h19,h20,h21,h27]

-- Sketch: Prepare the inner bank, traverse the actual top heap,
-- and transfer its read-only frame to the full sampler workspace.
-- The result is in physical slot 28, while every outer input
-- control is unchanged.
theorem top_runs (r : Nat) {s : Control} {Btop p q D table : Nat} {B : ℝ} {x : Fin D × Fin D}
    {st : SumTreeState ℝ (p+q+p)} {t : Memory}
    (h : Inputs s Btop p q D table B x) (hB : r+32≤Btop)
    (ht : (workspace r).Rep s t) (hrep : HeapRep Btop (p+q+p) st.tree t)
    (hi : STTreeInv (p+q+p) st.weights st.tree) (hw : ∀ l, 0 ≤ st.weights l) :
    ∃ u, (top r).Runs sem t u (9*STLevels (p+q+p)+25) ∧
      u.read (r+28)=(Descend.pickWord (drawSpec st.weights (((x.1.val:ℝ)+1)*B/D)):ℝ) ∧
      (∀ j : Fin 32, j.val<16 → u.read (r+j.val)=s j) ∧
      PreservesOutside t u (workspace r).contains := by
  obtain ⟨v,hv,hstate,hframe⟩ := emit_runs prepareTop s r t ht
  obtain ⟨hb,hl,hu,hk,hn⟩ := prepared h
  obtain ⟨u,hr,hout,_,hrest⟩ := Descend.draw_runs (r+16) Btop (p+q+p)
    (((x.1.val:ℝ)+1)*B/D) (inner (run prepareTop s)) v st.tree st.weights
    hb hl hu hk hn (by omega) (inner_rep hstate) (heap_frame hrep hB hframe) hi hw
  refine ⟨u,?_,by simpa only [show r+16+12=r+28 by omega] using hout,?_,
    fun a ha => (hrest a (fun h => ha (inner_subset r a h))).trans (hframe a ha)⟩
  · simpa only [top,show prepareTop.length=9 by rfl,show 9+(9*STLevels (p+q+p)+16)=
      9*STLevels (p+q+p)+25 by omega] using hv.thenDo hr
  · intro j hj
    have hn : ¬(registers (r+16)).contains (r+j.val) := by
      change ¬(r+16≤r+j.val ∧ r+j.val<r+16+16)
      omega
    exact (hrest _ hn).trans ((hstate j).trans (prepare_keeps s j hj))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
