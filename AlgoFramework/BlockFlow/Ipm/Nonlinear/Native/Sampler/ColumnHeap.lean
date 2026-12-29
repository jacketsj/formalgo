import BlockFlow.Ipm.Nonlinear.Native.Sampler.BuildFromCount
import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectLayout

/-!
# Physical initialization of a compact column heap

Retain the actual contiguous key and weight array bases, length
and destination metadata record while computing the compact
tree's dyadic geometry. Save the two geometry fields before
the native tree build reuses its inner bank.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache
open Selection (Control workspace inner_rep inner_subset outside)

structure Inputs (s : Control) (B K W n R : Nat) : Prop where
  tree : s 0=(B:ℝ)
  keys : s 1=(K:ℝ)
  weights : s 2=(W:ℝ)
  count : s 3=(n:ℝ)
  row : s 4=(R:ℝ)

def prepare : Selection.Lines := [.move 16 0, .move 19 3, .move 20 2]
def saveGeometry : Selection.Lines := [.move 5 17, .move 6 18]

/-- Prepare the inner bank, compute the actual geometry, retain
it in outer slots five and six, then build the compact tree. -/
def heap (r : Nat) : Engine.NativeReal.Code :=
  (((emit prepare r).thenDo (Geometry.code (r+16))).thenDo (emit saveGeometry r)).thenDo
    (Build.loadTree (r+16))

def treeCell (B n a : Nat) : Prop := B≤a ∧ a<B+treeSpan n

-- Sketch: Both preparation and geometry setup retain the five
-- outer physical array/record controls, while filling exactly
-- the inner tree-construction interface.
theorem prepared {s : Control} {B K W n R : Nat} (h : Inputs s B K W n R) :
    (Selection.inner (run prepare s)) 0=(B:ℝ) ∧ (Selection.inner (run prepare s)) 3=(n:ℝ) ∧
      (Selection.inner (run prepare s)) 4=(W:ℝ) := by
  refine ⟨?_,?_,?_⟩ <;>
    simp +decide [prepare,Selection.inner,Selection.read_step,Step.target,Step.value,h.tree,h.count,h.weights]

-- Sketch: The record preparation writes only the inner bank.
theorem prepare_keeps (s : Control) (j : Fin 32) (hj : j.val<16) :
    run prepare s j=s j := by
  have hn₁ : j≠16 := by intro he; have := congrArg Fin.val he; omega
  have hn₂ : j≠19 := by intro he; have := congrArg Fin.val he; omega
  have hn₃ : j≠20 := by intro he; have := congrArg Fin.val he; omega
  simp [prepare,Selection.read_step,Step.target,hn₁,hn₂,hn₃]

-- Sketch: Saving the two geometry fields does not alter the
-- inner state from which the actual leaf/internal scans run.
theorem save_Selection.inner (s : Control) : Selection.inner (run saveGeometry s)=Selection.inner s := by
  funext j
  have h₅ : (⟨16+j.val,by omega⟩:Fin 32)≠5 := by intro h; have he := congrArg Fin.val h; change 16+j.val=5 at he; omega
  have h₆ : (⟨16+j.val,by omega⟩:Fin 32)≠6 := by intro h; have he := congrArg Fin.val h; change 16+j.val=6 at he; omega
  simp [Selection.inner,saveGeometry,Selection.read_step,Step.target,h₅,h₆]

-- Sketch: The actual Selection.inner geometry result is saved before
-- the linear tree reconstruction. Every original outer
-- control is preserved, as is the source weight array.
-- The only external modified cells are the compact heap.
theorem heap_runs (r : Nat) {B K W n R : Nat} (w : Fin n → ℝ) (s : Control) (t : Memory)
    (h : Inputs s B K W n R) (hB : r+32≤B) (hW : r+32≤W)
    (hdis : W+n≤B ∨ B+treeSpan n≤W)
    (ht : (workspace r).Rep s t) (hweights : ∀ j : Fin n, t.read (W+j.val)=w j) :
    let st := BlockFlow.Spec.evalExact (loadLeavesM w)
    ∃ u k, (heap r).Runs sem t u k ∧ k≤35*n+53 ∧ HeapRep B n st.tree u ∧
      (∀ j : Fin 32, j.val<5 → u.read (r+j.val)=s j) ∧
      u.read (r+5)=(STLeafStart n:ℝ) ∧ u.read (r+6)=(STLevels n:ℝ) ∧
      PreservesOutside t u (fun a => (workspace r).contains a ∨ treeCell B n a) := by
  obtain ⟨v,hv,hvstate,hframe⟩ := emit_runs prepare s r t ht
  obtain ⟨hb,hn,hw⟩ := prepared h
  obtain ⟨z,hzg,hgeom⟩ := Geometry.code_runs (Selection.inner (run prepare s)) B W n hb hw hn
  obtain ⟨g,hg,hgstate,hgframe⟩ := hzg (r+16) v (inner_rep hvstate)
  let sg : Control := fun j => g.read (r+j.val)
  have hsg : (workspace r).Rep sg g := fun _ => rfl
  have he : Selection.inner sg=z := by
    funext j
    simpa [Selection.inner,sg,LocalCode.segment,Segment.addr,Nat.add_assoc] using hgstate j
  obtain ⟨q,hq,hqstate,hqframe⟩ := emit_runs saveGeometry sg r g hsg
  have hinner : Selection.inner (run saveGeometry sg)=z := (save_Selection.inner sg).trans he
  have hstateQ : (registers (r+16)).Rep z q := hinner ▸ inner_rep hqstate
  have hkeepG : PreservesOutside v g (workspace r).contains := hgframe.mono (inner_subset r)
  have hweights' (j : Fin n) : q.read (W+j.val)=w j := by
    have hne := outside r (W+j.val) (by omega)
    exact (hqframe _ hne).trans ((hkeepG _ hne).trans ((hframe _ hne).trans (hweights j)))
  obtain ⟨u,k,hu,hcost,hheap,hrest⟩ := Build.loadTree_runs (r+16) B n W w z q
    hgeom.base hgeom.width hgeom.count hgeom.source (by omega) (by omega) hdis
    hstateQ hweights'
  have houter (j : Nat) (hj : j<16) : u.read (r+j)=q.read (r+j) := hrest _ (by
    rintro (hin | hin)
    · change r+16≤r+j ∧ r+j<r+16+16 at hin
      omega
    · omega)
  refine ⟨u,3+(4*(STLevels n-1)+6)+2+k,?_,?_,hheap,?_,?_,?_,?_⟩
  · exact ((hv.thenDo hg).thenDo hq).thenDo hu
  · have hlog := Nat.log_le_self 2 n
    unfold STLevels at *
    omega
  · intro j hj
    have hne₅ : j≠5 := by intro hh; have := congrArg Fin.val hh; omega
    have hne₆ : j≠6 := by intro hh; have := congrArg Fin.val hh; omega
    have hqj : q.read (r+j.val)=g.read (r+j.val) := (hqstate j).trans (by
      simp [saveGeometry,Selection.read_step,Step.target,hne₅,hne₆,sg])
    have hgj : g.read (r+j.val)=v.read (r+j.val) := hgframe _ (by
      change ¬(r+16≤r+j.val ∧ r+j.val<r+16+16)
      omega)
    exact (houter _ (by omega)).trans (hqj.trans (hgj.trans ((hvstate j).trans (prepare_keeps s j (by omega)))))
  · rw [houter 5 (by decide)]
    exact (hqstate (5:Fin 32)).trans (by
      simp +decide [saveGeometry,Selection.read_step,Step.target,Step.value,sg]
      exact (hgstate (1:Fin 16)).trans hgeom.width)
  · rw [houter 6 (by decide)]
    exact (hqstate (6:Fin 32)).trans (by
      simp +decide [saveGeometry,Selection.read_step,Step.target,Step.value,sg]
      exact (hgstate (2:Fin 16)).trans hgeom.level)
  · intro a ha
    have hout : ¬(workspace r).contains a := fun h => ha (.inl h)
    have hnot : ¬((registers (r+16)).contains a ∨ (B≤a ∧ a<B+treeSpan n)) := by
      rintro (hh | hh)
      · exact hout (inner_subset r a hh)
      · exact ha (.inr hh)
    exact (hrest a hnot).trans ((hqframe a hout).trans ((hkeepG a hout).trans (hframe a hout)))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild
