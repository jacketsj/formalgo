import BlockFlow.Word.Exit.Sem
import Engine.Library.ForestWords.Size
import BlockFlow.Impl.Fair.ForestWords.MaximumCost

/-! # The charge of the exit region -/

namespace BlockFlow.Word.Exit.Region
open Engine Engine.Library Engine.FixedGrid Engine.Coordinates MachineKit.Control
open Formalgo BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Fair BlockFlow.Word.Eval
open BlockFlow.Word.Exit.Pass Engine.FlagRetry.Glue
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

set_option maxRecDepth 8192

variable {Store : Type} [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
  [Loader Store] [MachineKit.Control.Layout.MetricBound Store]

theorem wired_cost {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [Formalgo.Code A ℕ] {g : A → B} (w : Wire g) (h : w.order.Nodup) (x : A) :
    (wired w h).plan.cost x = 1 := rfl

theorem opaque_cost {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [Formalgo.Code A ℕ] {f : A → B} (r : VerifiedRegion f) (x : A) :
    (opq r).plan.cost x = r.plan.cost x := rfl

theorem forest_fst (x : ForestWords.Maximum.Input) :
    (ForestWords.Maximum.output x).1 = x.1 := rfl

theorem forest_order_length (x : ForestWords.Maximum.Input) :
    (ForestWords.Maximum.output x).2.2.length = x.1.1 :=
  (Engine.Library.ForestWords.graphOutput_length (ForestWords.Maximum.selected x)).2

theorem blend_length (x : ExitWords.BlendInput) :
    (ExitWords.blendOutput x).length = x.2.1.length := by
  simp [ExitWords.blendOutput]

set_option maxHeartbeats 4000000 in
-- Unfolding every stage of one block.
theorem step_cost (E : Evaluator Store) (y : Loop Store) :
    (stepRegion E).plan.cost y ≤ stepWork E y := by
  unfold stepRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opaque_cost]
  simp only [s1, s2, s3, s4, s5, s6, s7, fn, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, wired_cost]
  simp only [headRegion_cost, pointRegion_cost, costRegion_cost, scatterRegion_cost,
    tickRegion_cost, pointWork, scatterWork]
  unfold stepWork request
  change 1 + 1 + (1 + (3 * (Coordinates.read y.2.2.2.2.1.dir y.2.1).2 + 4)) +
      (1 + E.region.plan.cost (y.2.2.2.2.2, request y.2.2.2.2.1 y.2.1)) + (1 + 1) +
      (1 + (4 * (Coordinates.read y.2.2.2.2.1.dir y.2.1).2 + 3)) + (1 + 1) + 1 ≤
    7 * (Coordinates.read y.2.2.2.2.1.dir y.2.1).2 + 24 +
      E.region.plan.cost (y.2.2.2.2.2, request y.2.2.2.2.1 y.2.1)
  omega

set_option maxHeartbeats 4000000 in
-- Unfolding every stage up to the check.
theorem pre_cost (E : Evaluator Store) (z : Store × Call)
    (hcap : (capC z.2).length = mC z.2) (hdemand : (demandC z.2).length = nC z.2)
    (hy : (yC z.2).length = nC z.2) :
    (preRegion E).plan.cost z ≤
      ForestWords.Maximum.work (forestIn z.2) + 80 * (nC z.2 + mC z.2 + 1) := by
  unfold preRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opaque_cost]
  simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, fn,
    VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, wired_cost]
  simp only [capRegion_cost, priceRegion_cost, weightRegion_cost, oneRegion_cost,
    blendRegion_cost, forestRegion_cost, routeCapRegion_cost, copyRegion_cost,
    residualRegion_cost, routeRegion_cost, addRegion_cost, marginRegion_cost, zeroRegion_cost,
    balanceRegion_cost, compareRegion_cost, priceWork, capWork, weightWork, blendWork,
    routeCapWork, copyWork, Engine.Library.ForestWords.Residual.work,
    Engine.Library.ForestWords.Route.work, addWork, marginWork, zeroWork, balanceWork,
    compareWork]
  simp only [List.length_map, List.length_range, forest_fst, forest_order_length, blend_length]
  simp only [forestIn, wtsS, graphC, mC, nC, capC, demandC, yC, flowC, slackC, sortC]
    at hcap hdemand hy ⊢
  omega

set_option maxHeartbeats 4000000 in
-- Unfolding the stages of the reply.
theorem post_cost (E : Evaluator Store) (flag : ℕ) (k : Kept Store) :
    (postRegion E).plan.cost (flag, k) ≤ 3 * k.1.length + 3 * k.2.2.1.length + 20 := by
  unfold postRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opaque_cost]
  simp only [q1, q2, q3, fn, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, wired_cost]
  simp only [addRegion_cost, gatherRegion_cost, addWork, gatherWork]
  omega

theorem charge_le (E : Evaluator Store) (price : Loop Store → ℕ) (k : ℕ) (y : Loop Store)
    (c : ℕ → ℕ) (h : ∀ j < k, price ((step E)^[j] y) ≤ c j) :
    Countdown.charge never (step E) price k y ≤
      (∑ j ∈ Finset.range k, (c j + 2)) + 1 := by
  induction k generalizing y c with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge, never, if_pos rfl, Finset.sum_range_succ']
    have h0 := h 0 (Nat.succ_pos _)
    have := ih (step E y) (fun j => c (j + 1)) (fun j hj => h (j + 1) (by omega))
    simp only [Function.iterate_zero, id_eq] at h0
    omega

theorem loop_cost (E : Evaluator Store) (c : Call) (s : Store) (T : ℕ)
    (hT : ∀ j < countS c, E.region.plan.cost (s, request (envS c) j) ≤ T) :
    (loopRegion E).plan.cost (startS c s) ≤
      (∑ j ∈ Finset.range (countS c), (7 * (Coordinates.read (dirC c) j).2 + 26 + T)) + 1 := by
  rw [loopRegion_cost]
  have h := charge_le E (stepRegion E).plan.cost (countS c) (startS c s)
    (fun j => 7 * (Coordinates.read (dirC c) j).2 + 24 + T) (fun j hj => by
      refine (step_cost E _).trans ?_
      obtain ⟨hi, he, hs⟩ := iterate_step E j (startS c s)
      unfold stepWork
      rw [hi, he, hs]
      change 7 * (Coordinates.read (dirC c) (0 + j)).2 + 24 +
        E.region.plan.cost (s, request (envS c) (0 + j)) ≤ _
      rw [Nat.zero_add]
      exact Nat.add_le_add_left (hT j hj) _)
  refine h.trans (Nat.add_le_add_right (Finset.sum_le_sum fun j _ => by omega) 1)

set_option maxHeartbeats 4000000 in
-- Unfolding the stages of the evaluator pass.
theorem verdict_cost (E : Evaluator Store) (s : Store) (c : Call) (bad : ℕ) :
    (verdictRegion E).plan.cost (bad, liveS s c) ≤
      (loopRegion E).plan.cost (startS c s) + 3 * (zerosC c).length + 8 * mC c +
        10 * Nat.log2 (ZC c) + 80 := by
  unfold verdictRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opaque_cost]
  simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, fn, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, wired_cost]
  simp only [copyRegion_cost, loadRegion_cost, logRegion_cost, add2Region_cost,
    tableFillRegion_cost, tableRegion_cost, lengthRegion_cost, mulRegion_cost, gapRegion_cost,
    testRegion_cost, copyWork, loadWork, logWork, tableFillWork, tableWork, gapWork]
  change 1 + (3 * (zerosC c).length + 4) + (1 + (4 * mC c + 3)) +
    (1 + (2 * Nat.log2 (ZC c) + 3)) + (1 + 1) + (1 + (3 * (Nat.log2 (ZC c) + 2) + 4)) +
    (1 + (4 * (Nat.log2 (ZC c) + 2) + 3)) + (1 + 1) + (1 + 1) +
    (1 + (loopRegion E).plan.cost (startS c s)) + (1 + (4 * mC c + 3)) + (1 + 1) ≤ _
  omega

theorem log2_ceiling (b : ℕ) : (Engine.RationalWords.Rank.ceiling b).log2 ≤ 3 * b.log2 + 4 := by
  refine BlockFlow.Impl.Fair.ForestWords.log2_pow_le ?_
  have h : b ≤ 2 ^ (b.log2 + 1) := (Nat.lt_log2_self (n := b)).le
  have h3 := Nat.pow_le_pow_left h 3
  have e : (2 ^ (b.log2 + 1)) ^ 3 * 2 = 2 ^ (3 * b.log2 + 4) := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  unfold Engine.RationalWords.Rank.ceiling
  have h2 : (b + b) * (b * b) = b ^ 3 * 2 := by ring
  rw [h2, ← e]
  exact Nat.mul_le_mul_right 2 h3

theorem forest_work_le {n m : ℕ} (g : Euler.Input n m)
    (x : ForestWords.Maximum.Input) (hg : x.1 = ArcRowsWords.sourceInput g)
    (hw : x.2.1.length = m) :
    ForestWords.Maximum.work x ≤
      800 * (n + m + 1) * (n.log2 + m.log2 + x.2.2.log2 + 3) := by
  have hn : n ≤ 2 ^ (n.log2 + m.log2 + 2) :=
    (Nat.lt_log2_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : m ≤ 2 ^ (n.log2 + m.log2 + 2) :=
    (Nat.lt_log2_self (n := m)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsel : (ForestWords.Maximum.selected x) =
      (ArcRowsWords.sourceInput g, (ForestWords.Maximum.selected x).2) := by
    rw [← hg]
    rfl
  have hgraph := BlockFlow.Impl.Fair.ForestWords.graphWork_le g
    (ForestWords.Maximum.selected x).2 hn hm
  rw [← hsel] at hgraph
  have horder : (ForestWords.Maximum.ordered x).2.length = m := by
    rw [ForestWords.Maximum.order_length, hw]
  have hn1 : x.1.1 = n := by
    rw [hg]
    rfl
  have hkr : Engine.Library.UnionFindWords.Kruskal.work (ForestWords.Maximum.ordered x) ≤
      30 * (n + m + 1) * (n.log2 + m.log2 + 3) := by
    unfold Engine.Library.UnionFindWords.Kruskal.work Engine.Library.UnionFindWords.Kruskal.limit
      Engine.Library.UnionFindWords.Kruskal.n Engine.Library.UnionFindWords.Kruskal.m
    have hm1 : x.1.2.1 = m := by
      rw [hg]
      rfl
    rw [horder, show (ForestWords.Maximum.ordered x).1 = x.1 from rfl, hn1, hm1]
    have hl : n.log2 ≤ n.log2 + m.log2 := Nat.le_add_right _ _
    have hp := Nat.mul_le_mul_right m hl
    nlinarith
  have hlen : (ForestWords.Maximum.sortInput x).1.length = m := by
    simp [ForestWords.Maximum.sortInput, hw]
  have hcap := log2_ceiling x.2.2
  have hsort : Engine.RationalWords.Rank.Sort.work (ForestWords.Maximum.sortInput x) ≤
      120 * (m + 1) * (x.2.2.log2 + 3) := by
    unfold Engine.RationalWords.Rank.Sort.work
    rw [hlen, show (ForestWords.Maximum.sortInput x).2 = x.2.2 from rfl]
    set L := (Engine.RationalWords.Rank.ceiling x.2.2).log2 with hL
    set a := x.2.2.log2
    have h1 := Nat.mul_le_mul_left m (show 4 * L + 10 ≤ 12 * a + 26 by omega)
    have h2 := Nat.mul_le_mul_right (5 * m + 18) (show L + 1 ≤ 3 * a + 5 by omega)
    nlinarith
  unfold ForestWords.Maximum.work
  rw [hw]
  set a := x.2.2.log2
  set p := n.log2
  set q := m.log2
  have e1 : 120 * (m + 1) * (a + 3) ≤ 120 * (n + m + 1) * (p + q + a + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 : 30 * (n + m + 1) * (p + q + 3) ≤ 30 * (n + m + 1) * (p + q + a + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e3 : 200 * (n + m + 1) * (p + q + 2 + 1) ≤ 200 * (n + m + 1) * (p + q + a + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e4 : 2 * m + 6 + 2 ≤ 10 * (n + m + 1) * (p + q + a + 3) :=
    le_trans (show 2 * m + 6 + 2 ≤ 10 * (n + m + 1) by omega)
      (Nat.le_mul_of_pos_right _ (by omega))
  nlinarith only [e1, e2, e3, e4, hsort, hkr, hgraph]

theorem exit_cost_raw (E : Evaluator Store) (s : Store) (c : Call) (T : ℕ)
    (hcap : (capC c).length = mC c) (hdemand : (demandC c).length = nC c)
    (hy : (yC c).length = nC c) (hlower : (lowerC c).length = mC c)
    (hT : badS c = 0 → ∀ j < countS c, E.region.plan.cost (s, request (envS c) j) ≤ T) :
    (exitRegion E).plan.cost (s, c) ≤
      ForestWords.Maximum.work (forestIn c) +
        (∑ j ∈ Finset.range (countS c), (7 * (Coordinates.read (dirC c) j).2 + 26 + T)) +
        100 * (nC c + mC c + (zerosC c).length + (collapseC c).length +
          Nat.log2 (ZC c) + 3) := by
  have h1 := pre_cost E (s, c) hcap hdemand hy
  dsimp only at h1
  have h2 : (checkedRegion E).plan.cost (badS c, liveS s c) ≤
      (∑ j ∈ Finset.range (countS c), (7 * (Coordinates.read (dirC c) j).2 + 26 + T)) +
        3 * (zerosC c).length + 8 * mC c + 10 * Nat.log2 (ZC c) + 90 := by
    unfold checkedRegion
    rw [VerifiedRegion.branch_cost]
    dsimp only
    split
    · next hb =>
      have h3 := verdict_cost E s c (badS c)
      have h4 := loop_cost E c s T (hT hb)
      omega
    · have : (opq (skipRegion E)).plan.cost (badS c, liveS s c) = 1 := rfl
      omega
  have h5 : ∃ flag k, fn (checkedRegion E) (badS c, liveS s c) = (flag, k) ∧
      k.1 = lowerC c ∧ k.2.2.1 = collapseC c := by
    change ∃ flag k, (if badS c = 0 then fn (verdictRegion E) (badS c, liveS s c)
      else fn (opq (skipRegion E)) (badS c, liveS s c)) = (flag, k) ∧ _
    split
    · exact ⟨_, _, verdict_eq E s c (badS c), rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨flag, k, hk, hk1, hk2⟩ := h5
  have h6 := post_cost E flag k
  rw [hk1, hk2, hlower] at h6
  change (preRegion E).plan.cost (s, c) + (checkedRegion E).plan.cost (preF E (s, c)) +
    (postRegion E).plan.cost (fn (checkedRegion E) (preF E (s, c))) ≤ _
  rw [pre_eq]
  dsimp only
  rw [hk]
  omega

end BlockFlow.Word.Exit.Region
