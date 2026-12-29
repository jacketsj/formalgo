import BlockFlow.Ipm.Transport
import BlockFlow.Ipm.Nonlinear.Sparse.Build
import BlockFlow.Ipm.Driver.RefineWork

/-! # End-to-end scalar fee for preparing sparse system data -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Impl Engine Spec Saddle Cache Driver

-- Sketch: Each row of the prepared arrays stores just its nonzero
-- entries. Sum the proved support bound over the coordinate set.
theorem entries_le {S : Rbcd.SaddleSystem} {u : Input ℝ S.N S.p S.q}
    (hu : u.Rep S) {b : ℕ} (hs : S.RowSupport b) : entries u ≤ S.N * b := by
  rw [grouped_size]
  apply le_trans (b := ∑ _ : Fin S.N, b)
  · refine Finset.sum_le_sum fun c _ => ?_
    have he : ((u.weights c).map Prod.fst).toFinset =
        Finset.univ.filter (fun j => S.M c j ≠ 0) := by
      ext j
      simp [(hu.weights c).keys]
    have ht := hs c
    rw [← he, List.toFinset_card_of_nodup (hu.weights c).nodup, List.length_map] at ht
    exact ht
  · simp

variable {I : BlockInstance} {X : I.Coord → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {h α mu : ℝ}
    {y : I.Row → ℝ} {st : I.Stage} (hyp : Hyp I X cuts gC h α mu) (ht : 0 ≤ st.tau)
    {x : IpmIn ℝ I.n I.m I.J cuts.length I.J}

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp ht
local notation "rep" =>
  IpmIn.Rep (singles I) X y (stage st) (gC (I.loadOf X)) cuts α h mu x

def buildFee (I : BlockInstance) (b : ℕ) :=
  frameCost (singles I) b + (1 + ((2 * I.m + I.J) + (2 * I.m + I.J) * (2 * b + 1)))

-- Sketch: Link the first method before using the row count of its
-- actual output. The second method has an all-reply bound at that count.
theorem build_within_with (hx : rep) {b : ℕ} (ho : Gen.CutCoords.Overlap cuts b) (hCost : ℕ) :
    ((buildM x (coordNumberWith eC) (priceNumberWith eP) (sys).blk).link exact).Within
      (opFee hCost) (buildFee I b) := by
  let u := prepareM x (coordNumberWith eC) (priceNumberWith eP) (sys).blk
  have hpre : u.Within (opFee hCost) (frameCost (singles I) b) :=
    (frame_within hx ho hCost).1.bind (m := 0) fun _ => Method.within_pure _ _
  rw [buildM, Method.link_bind]
  unfold buildFee
  refine (link_exact_within hpre).bind_ensures (link_exact_eval u) ?_
  intro v hv
  subst v
  have hsize : (sys).N = 2 * I.m + I.J := by
    change Fintype.card I.Coord = _
    simp [BlockInstance.Coord, two_mul, add_assoc]
  have hn := entries_le (prepare_rep_with (eC := eC) (eP := eP) (eB := eB) hyp ht hx)
    (Ipm.Saddle.system_rowSupport_with (X := X) (y := y) (st := st) (gC := gC) (eC := eC) (eP := eP)
      (eB := eB) (hyp := hyp) (hτ := ht) ho)
  apply link_exact_within
  apply (aggregate_within (evalExact u) hCost).mono
  rw [← hsize]
  exact Nat.add_le_add_left (Nat.add_le_add_left hn _) _

/-- `build_within_with` in the arbitrary numbering. -/
theorem build_within (hx : rep) {b : ℕ} (ho : Gen.CutCoords.Overlap cuts b) (hCost : ℕ) :
    ((buildM x (coordNumber I) (priceNumber I cuts.length)
      (system X y st gC cuts hyp ht).blk).link exact).Within (opFee hCost) (buildFee I b) :=
  build_within_with hyp ht hx ho hCost

end BlockFlow.Ipm.Nonlinear.Sparse
