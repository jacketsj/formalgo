import BlockFlow.Ipm.Nonlinear.Oracle.Source
import BlockFlow.Rbcd.BlockSolver.Arithmetic.GradientExact

/-! # The actual block-map oracle

The method takes the prepared block arrays and local index map.
It uses a single independently priced cost-gradient callback,
then returns the scaled saddle residual on the selected fiber.
The proof connects this method to Arithmetic.FSpec for the system
constructed from the original IPM data. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Saddle Rbcd Rbcd.BlockSolver Engine BlockFlow.Spec

variable {S : SaddleSystem} {i : Fin S.q} {k : Nat} {V : Type}

def blockMapM [Inhabited V] (index : Fiber S i≃Fin k) (d : Data V k)
    (cost : CostCall V k) : Arithmetic.BlockCall S i V := fun r=>do
  let f ← blockM d cost (fun j=>r (index.symm j))
  pure (fun c=>f (index c))

-- Sketch: The layout change accesses only local vector entries.
-- Charge the already proved block arithmetic including the cost
-- oracle, then expose the result by a local indexing function.
theorem blockMapM_within [Inhabited V] (index : Fiber S i≃Fin k) (d : Data V k)
    (cost : CostCall V k) (r : Fiber S i→V) (hCost T : Nat)
    (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (blockMapM index d cost r).Within (opFee hCost) (blockFee k T) := by
  unfold blockMapM
  exact (blockM_within d cost _ hCost T hc).bind (m:=0) (fun _=>Method.within_pure _ _)

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

-- Sketch: The exact arithmetic moved-point gather reads the
-- selected coordinate of the zero extension. Flow and slack
-- coordinates have no cost contribution. For a load coordinate
-- the one supplied cost oracle gives the true local gradient.
-- The remaining formula is precisely system.F with factor X/(αh).
theorem blockMapM_spec (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (cost : CostCall ℝ k) (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost) :
    Arithmetic.FSpec sys i (blockMapM index (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) cost) := by
  intro x
  unfold blockMapM
  rw [evalExact_bind,blockM_eval]
  funext c
  let r : Vec ℝ k := fun j=>x (.inr (index.symm j))
  let d := sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index
  let z := movedValues d r
  let c' := coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val
  have hdir : (fun a : I.Coord=>put sys i 0 x (eC a))=
      extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r := funext fun a=>(extendDir_put_with (eC := eC) (eP := eP) (eB := eB) hyp hτ i index x a).symm
  change blockValue d (fun z=>evalExact (cost z)) r (index c)=
    X c'/(α*h)*(I.gradPsi gC st (moved I X h (fun a=>put sys i 0 x (eC a))) c'-I.AT y c')
  rw [hdir]
  have hz : z (index c)=moved I X h (extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r) c' := movedValues_source (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r c
  have hl : d.loads=isLoadCoord I c' := (load_key (eC := eC) (eP := eP) (eB := eB) hyp hτ i c).symm
  unfold blockValue
  dsimp only
  change d.base (index c)/(d.alpha*d.h)*
      (d.tau*(if d.loads then evalExact (cost z) else fun _=>0) (index c)+d.linear (index c)-d.mult (index c)/z (index c)-d.price (index c))=_
  have hb : d.base (index c)=X c' := by simp [d,c',sourceData]
  have hlin : d.linear (index c)=st.c c' := by simp [d,c',sourceData]
  have hm : d.mult (index c)=I.mult c' := by simp [d,c',sourceData]
  have hp : d.price (index c)=I.AT y c' := by simp [d,c',sourceData]
  rw [hb,hlin,hm,hp,hz,hl]
  change X c'/(α*h)*(st.tau*(if isLoadCoord I c' then evalExact (cost z) else fun _=>0) (index c)+st.c c'-
    I.mult c'/moved I X h (extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r) c'-I.AT y c')=_
  rcases he : c' with e|e|j
  · simp [isLoadCoord,BlockInstance.gradPsi,BlockInstance.mult]
  · simp [isLoadCoord,BlockInstance.gradPsi,BlockInstance.mult]
  · have hg := cost_source (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc r c he
    simp only [isLoadCoord,if_true,BlockInstance.gradPsi,BlockInstance.mult]
    change X (.inr (.inr j))/(α*h)*(st.tau*evalExact (cost z) (index c)+st.c (.inr (.inr j))-
      (I.groupSize j:ℝ)/moved I X h (extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r) (.inr (.inr j))-I.AT y (.inr (.inr j)))=_
    rw [hg]

/-- Canonical local enumeration for the mathematical law. The
actual opaque block map accepts any precomputed equivalent layout. -/
noncomputable def fiberIndex (S : SaddleSystem) (i : Fin S.q) : Fiber S i≃Fin (Fintype.card (Fiber S i)) :=
  Fintype.equivFin _

noncomputable def sourceBlockMap (i : Fin (sys).q)
    (cost : CostCall ℝ (Fintype.card (Fiber sys i))) : Arithmetic.BlockCall sys i ℝ :=
  blockMapM (fiberIndex sys i) (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i (fiberIndex sys i)) cost

theorem sourceBlockMap_spec (i : Fin (sys).q)
    (cost : CostCall ℝ (Fintype.card (Fiber sys i))) (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i (fiberIndex sys i) cost) :
    Arithmetic.FSpec sys i (sourceBlockMap (eC := eC) (eP := eP) (eB := eB) hyp hτ i cost) := blockMapM_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i _ cost hc

end BlockFlow.Ipm.Nonlinear.Oracle
