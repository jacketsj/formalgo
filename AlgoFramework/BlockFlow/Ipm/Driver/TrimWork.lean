import BlockFlow.Ipm.Driver.TrimSize

/-!
# L5: actual trimming work from represented group lists

Paper Lemma 3.1 and §6. The P4b trim scans each group's member list
in its bounded bisection. Representation partitions those lists
over the edges, so their total length is m. The actual logarithmic
trimDepth therefore gives an O(m log R) existing Within bound.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Impl BlockFlow.Spec Engine Finset

variable {I : BlockInstance}

/-- Every represented member list has exactly its group size. -/
-- Sketch: Its duplicate-free toFinset is exactly the group fiber.
theorem represented_member_len {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
    {w : Fin I.J → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
    {alpha h mu : ℝ} {x : IpmIn ℝ I.n I.m I.J cuts.length I.K}
    (hx : x.Rep I X y st w cuts alpha h mu) (j : Fin I.J) :
    (x.members j).length = I.groupSize j := by
  classical
  rcases hx with ⟨_, _, _, _, _, _, _, _, _, hmem, hnodup, _⟩
  have hset : (x.members j).toFinset = univ.filter (fun e => I.group e = j) := by
    ext e
    simp [hmem j e]
  rw [← List.toFinset_card_of_nodup (hnodup j), hset]
  rfl

/-- The trim's member-list scan size is m+J, including one extra
unit per group. -/
-- Sketch: Sum the member lengths using groupSize_sum; add the group count.
theorem represented_member_scan {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
    {w : Fin I.J → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
    {alpha h mu : ℝ} {x : IpmIn ℝ I.n I.m I.J cuts.length I.K}
    (hx : x.Rep I X y st w cuts alpha h mu) :
    ∑ j, ((x.members j).length + 1) = I.m + I.J := by
  have hs : ∑ j, I.groupSize j = I.m := by exact_mod_cast groupSize_sum I
  simp_rw [represented_member_len hx]
  rw [sum_add_distrib, hs]
  simp

/-- At a scheduled active state the actual trim method fits a
3120m·ceil(log₂ R) budget. -/
-- Sketch: In trimLamM_within substitute member scan m+J≤2m,
-- J+1≤2m, and trimDepth≤75·scaleBits R.
theorem trimM_active_within {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hData : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {w : Fin I.J → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
    {alpha h mu : ℝ} {x : IpmIn ℝ I.n I.m I.J cuts.length I.K}
    (hx : x.Rep I s.X s.y s.st w cuts alpha h mu) (hCost : ℕ) :
    (trimLamM x (trimDepth s)).Within (opFee hCost) (3120 * I.m * scaleBits R) := by
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hm1 : 1 ≤ I.m := by exact_mod_cast hm
  have hbits : 1 ≤ scaleBits R := scaleBits_pos hData.two_le
  have hdepth := active_trimDepth_le hf0 hcurv hm hData hs
  refine (trimLamM_within x (trimDepth s) hCost).mono ?_
  rw [represented_member_scan hx]
  calc
    20 * (I.J + 1) + 20 * (trimDepth s + 2) * (I.m + I.J) ≤
        40 * I.m + 20 * (75 * scaleBits R + 2) * (2 * I.m) := by
      have hJ1 : I.J + 1 ≤ 2 * I.m := by omega
      have hJ2 : I.m + I.J ≤ 2 * I.m := by omega
      have ha : 20 * (I.J + 1) ≤ 40 * I.m := by
        rw [show 40 * I.m = 20 * (2 * I.m) by ring]
        exact Nat.mul_le_mul_left 20 hJ1
      have hb : 20 * (trimDepth s + 2) * (I.m + I.J) ≤
          20 * (75 * scaleBits R + 2) * (2 * I.m) := by gcongr
      exact Nat.add_le_add ha hb
    _ ≤ 3120 * I.m * scaleBits R := by
      have h1 : 40 * I.m ≤ 40 * I.m * scaleBits R := by
        simpa using Nat.mul_le_mul_left (40 * I.m) hbits
      have hd : 75 * scaleBits R + 2 ≤ 77 * scaleBits R := by omega
      have h2 : 20 * (75 * scaleBits R + 2) * (2 * I.m) ≤
          20 * (77 * scaleBits R) * (2 * I.m) := by gcongr
      calc
        _ ≤ 40 * I.m * scaleBits R + 20 * (77 * scaleBits R) * (2 * I.m) :=
          Nat.add_le_add h1 h2
        _ = _ := by ring

end BlockFlow.Ipm.Driver
