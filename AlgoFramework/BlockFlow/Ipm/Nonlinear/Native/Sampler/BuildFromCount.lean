import BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
import BlockFlow.Ipm.Nonlinear.Native.Sampler.Geometry

/-!
# Physical tree construction from the original leaf count

The native geometry pass computes its own dyadic leaf count and
level. Feed these actual register values into the linear tree
builder. The caller supplies only its allocated array bases,
count, and represented physical weights.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache

def loadFromCount (r : Nat) : Engine.NativeReal.Code :=
  (Geometry.code r).thenDo (loadTree r)

-- Sketch: Compute the dyadic geometry by an actual logarithmic
-- doubling loop, then execute both leaf scans and the internal
-- heap traversal. The source array survives the geometry pass.
theorem loadFromCount_runs (r B n S : Nat) (w : Fin n → ℝ) (s : State) (t : Memory)
    (hb : s 0=(B:ℝ)) (hn : s 3=(n:ℝ)) (hs : s 4=(S:ℝ))
    (hB : r+16≤B) (hS : r+16≤S) (hdis : S+n≤B ∨ B+treeSpan n≤S)
    (ht : (registers r).Rep s t) (hweights : ∀ j : Fin n, t.read (S+j.val)=w j) :
    let st := BlockFlow.Spec.evalExact (loadLeavesM w)
    ∃ u k, (loadFromCount r).Runs sem t u k ∧ k≤35*n+48 ∧ HeapRep B n st.tree u ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ (B≤a ∧ a<B+treeSpan n)) := by
  obtain ⟨v,hv,hgeom⟩ := Geometry.code_runs s B S n hb hs hn
  obtain ⟨q,hq,hstate,hframe⟩ := hv r t ht
  have hweights' (j : Fin n) : q.read (S+j.val)=w j :=
    (hframe _ (bank_outside r _ (by omega))).trans (hweights j)
  obtain ⟨u,k,hu,hcost,hnew,hrest⟩ := loadTree_runs r B n S w v q
    hgeom.base hgeom.width hgeom.count hgeom.source hB hS hdis hstate hweights'
  refine ⟨u,4*(STLevels n-1)+6+k,hq.thenDo hu,?_,hnew,
    fun a ha => (hrest a ha).trans (hframe a (fun h => ha (.inl h)))⟩
  have hlog := Nat.log_le_self 2 n
  unfold STLevels
  omega

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
