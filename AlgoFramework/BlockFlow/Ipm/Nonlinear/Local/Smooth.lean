import BlockFlow.Ipm.Nonlinear.Local.Point

/-! # Explicit local Lipschitz constants for the full nonlinear saddle map -/
namespace BlockFlow.Ipm.Nonlinear.Local

open Gen.Curvature Driver Saddle

variable {I : BlockInstance} {X : I.Coord → ℝ} {h α L B G μ : ℝ} {st : I.Stage}
  {y : I.Row → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}

-- Sketch: Cancel the price offsets and apply the relative gradient
-- estimate at the smaller of the requested distance and the radius.
theorem F_local (hc : CurvatureBound L I.totalCost) (ht : 0 < st.tau)
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α μ)
    (hb : 0 ≤ B) (hg : 0 ≤ G) (hbase : st.tau * I.totalCost (I.loadOf X) ≤ G)
    {s : Index I → ℝ} (hs : ∀ c, -1 / h < s c)
    (hj : I.Jmeas (costGrad I.totalCost) st X (point I X h s) ≤ B)
    (r : Index I → ℝ) (hr : ∀ c, -1 / h < r c)
    (hclose : ∀ c, |r c - s c| ≤ radius h L B)
    (δ : ℝ) (hd : ∀ c, |r c - s c| ≤ δ) (c : Index I) :
    let S := system X y st (costGrad I.totalCost) cuts hyp ht.le
    |S.F r c - S.F s c| ≤ lip I α L B G * δ := by
  let Z := point I X h s
  let W := point I X h r
  let i := (Fintype.equivFin I.Coord).symm c
  let g := I.gradPsi (costGrad I.totalCost) st
  let e := min δ (radius h L B)
  have he : ∀ a, |r a - s a| ≤ e := fun a => le_min (hd a) (hclose a)
  have he0 := (abs_nonneg _).trans (he c)
  have hL := zero_lt_one.trans_le hc.1
  have ha := hyp.α_pos
  have hh := hyp.h_pos
  have hz : I.Pos Z := point_pos hyp.pos hh hs
  have hw : I.Pos W := point_pos hyp.pos hh hr
  have hrat : ∀ j, X j / Z j ≤ B + 2 :=
    fun j => (ratio_bounds_of_progress hc st ht hyp.pos hz hj j).2
  have hsmall : 24 * L * (h * (B + 2) * e) ≤ 1 := by
    have hle : e ≤ radius h L B := min_le_right _ _
    unfold radius at hle
    linarith only [(le_div_iff₀ (by positivity)).mp hle]
  have hgrad := gradient hc ht.le hz hw (cost_growth hc ht hyp.pos hz hb hj hbase)
    (by positivity) hsmall (point_close hyp.pos hh hr hs hrat he) i
  let M := modulus I L (growth L B G)
  have hm : 0 ≤ M := by unfold M modulus growth; positivity
  have hzi : 0 < Z i := hz i
  have hxi := hyp.pos i
  change |X i / (α * h) * (g W i - I.AT y i) -
    X i / (α * h) * (g Z i - I.AT y i)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right,
    show X i / (α * h) * (g W i - g Z i) =
      X i / Z i / (α * h) * (Z i * (g W i - g Z i)) by field_simp,
    abs_mul, abs_of_pos (show 0 < X i / Z i / (α * h) by positivity)]
  calc
    _ ≤ (B + 2) / (α * h) * (M * (h * (B + 2) * e)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hrat i) (by positivity))
        hgrad (abs_nonneg _) (by positivity)
    _ = (M * (B + 2) ^ 2 / α) * e := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

/-- `F_local` in any numbering. -/
theorem F_local_with {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hc : CurvatureBound L I.totalCost) (ht : 0 < st.tau)
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α μ)
    (hb : 0 ≤ B) (hg : 0 ≤ G) (hbase : st.tau * I.totalCost (I.loadOf X) ≤ G)
    {s : Index I → ℝ} (hs : ∀ c, -1 / h < s c)
    (hj : I.Jmeas (costGrad I.totalCost) st X (pointWith I eC X h s) ≤ B)
    (r : Index I → ℝ) (hr : ∀ c, -1 / h < r c)
    (hclose : ∀ c, |r c - s c| ≤ radius h L B)
    (δ : ℝ) (hd : ∀ c, |r c - s c| ≤ δ) (c : Index I) :
    let S := systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp ht.le
    |S.F r c - S.F s c| ≤ lip I α L B G * δ := by
  intro S
  change |(systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp ht.le).F r c -
    (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp ht.le).F s c| ≤ _
  rw [systemWith_F, systemWith_F]
  rw [pointWith_eq] at hj
  exact F_local hc ht hyp hb hg hbase (fun _ => hs _) hj _ (fun _ => hr _) (fun _ => hclose _)
    δ (fun _ => hd _) _

end BlockFlow.Ipm.Nonlinear.Local
