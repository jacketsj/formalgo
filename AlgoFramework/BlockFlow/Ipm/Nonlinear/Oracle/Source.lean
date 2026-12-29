import BlockFlow.Ipm.Nonlinear.Oracle.Layout
import BlockFlow.Ipm.Nonlinear.Oracle.Exact

/-! # Observation of local moved load data

Extending a local search direction by zero yields the moved
saddle point used in `system.F`. Inside the selected block its
coordinates are exactly those materialized by the arithmetic
method. Cost-gradient locality allows the separately supplied
oracle to use a dummy positive extension off the cost block. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Saddle Rbcd Rbcd.BlockSolver Engine BlockFlow.Spec

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

noncomputable def extendDir {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (r : Vec ℝ k) (d : I.Coord) : ℝ :=
  let c := eC d
  if hc : (sys).blk c=i then r (index ⟨c,hc⟩) else 0

theorem extendDir_put_with {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (x : Space sys i) (d : I.Coord) :
    extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index (fun j=>x (.inr (index.symm j))) d=
      put sys i 0 x (eC d) := by
  unfold extendDir put
  dsimp only
  split
  · simp only [Equiv.symm_apply_apply]
  · rfl

-- Sketch: At a represented local coordinate the zero-extension
-- condition holds by its fiber certificate. Hence the moved-cell
-- formula reads exactly the corresponding local input entry.
theorem movedValues_source {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (r : Vec ℝ k) (c : Fiber sys i) :
    movedValues (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) r (index c)=
      moved I X h (extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r) (coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val) := by
  unfold movedValues moved sourceData extendDir coordAt
  simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rw [dif_pos c.property]

-- Sketch: The same positive clamping rule applies outside the
-- barrier domain, so moved loads remain strictly positive for
-- all input directions (including on any domain-cut center).
theorem source_moved_pos {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (r : Vec ℝ k) : ∀ j,0 < I.loadOf (moved I X h (extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r)) j := by
  intro j
  unfold BlockInstance.loadOf moved
  apply mul_pos (hyp.pos _)
  split
  · assumption
  · norm_num

/-- Contract for the actual local cost-gradient oracle. Its
input is the positive, already materialized load vector, and
its result provides the local entries of the specified cost
mapping on the dummy positive extension. -/
def CostSpec {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) (cost : CostCall ℝ k) : Prop :=
  ∀ z, (∀ l,0 < z l) → ∀ c : Fiber sys i, ∀ j : Fin I.J,
    coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val=.inr (.inr j) →
    evalExact (cost z) (index c)=gC (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z) j

-- Sketch: All coordinates of the cost block of the selected
-- load appear in the same fiber. Their extended values equal
-- the actual moved coordinates by movedValues_source. Both
-- global extensions are positive, so GradLocal identifies the
-- selected component of the cost gradient.
theorem cost_source {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (cost : CostCall ℝ k) (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost) (r : Vec ℝ k)
    (c : Fiber sys i) {j : Fin I.J} (hj : coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val=.inr (.inr j)) :
    evalExact (cost (movedValues (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) r)) (index c)=
      gC (I.loadOf (moved I X h (extendDir (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r))) j := by
  let z := movedValues (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) r
  have hz := movedValues_pos _ r (source_base_pos (eC := eC) (eP := eP) (eB := eB) hyp hτ i index)
  rw [hc z hz c j hj]
  apply hyp.hlocal _ _ (extendLoad_pos (eC := eC) (eP := eP) (eB := eB) hyp hτ i index hz) (source_moved_pos (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r)
  intro j' he
  have hmem := same_load_fiber_with (eC := eC) (eP := eP) (eB := eB) hyp hτ i c hj he
  let c' : Fiber sys i := ⟨eC (.inr (.inr j')),hmem⟩
  change extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z j'=_
  unfold extendLoad
  dsimp only
  rw [dif_pos hmem]
  change movedValues (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) r (index c') = _
  rw [movedValues_source (eC := eC) (eP := eP) (eB := eB) hyp hτ i index r c']
  simp [coordAt,c',BlockInstance.loadOf]

/-- `extendDir_put_with` in the arbitrary numbering. -/
theorem extendDir_put {k : Nat} (i : Fin (system X y st gC cuts hyp hτ).q)
    (index : Fiber (system X y st gC cuts hyp hτ) i≃Fin k) (x : Space (system X y st gC cuts hyp hτ) i) (d : I.Coord) :
    extendDir (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _) hyp hτ i index (fun j=>x (.inr (index.symm j))) d=
      put (system X y st gC cuts hyp hτ) i 0 x (Fintype.equivFin I.Coord d) :=
  extendDir_put_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _) hyp hτ i index x d

end BlockFlow.Ipm.Nonlinear.Oracle
