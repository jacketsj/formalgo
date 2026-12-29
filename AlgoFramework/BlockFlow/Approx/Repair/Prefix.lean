import BlockFlow.Approx.Repair.Degree
import BlockFlow.Approx.Repair.Cancel

/-!
# Exterior routing invariant at each recursive depth (L10, D22)

LRW §5.4's Diamond assumption needs to hold before each fair-cut call.
Maintain from the root a routing of the current exterior with sink rate
2dη against the top partition degree and congestion 2dK (d is depth).
For a split, a routing of the newly exposed boundary costs K and sinks
at most η times the parent weighting. Combine 1+η copies of the parent's
exterior routing with this split routing. The extra η of parent sources
cancels the extra exterior component of the split sinks. With 2dη≤1,
both new bounds increase by at most two units. Prune to either child's
exact exterior source weighting. Thus the next oracle call's Diamond is
obtained using only already-completed calls.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- Exterior sources routed to sinks bounded by a multiple of the top degree. -/
def ExteriorRouting (P : Fin n → ℕ) (A : Finset (Fin n)) (rate κ : ℝ) : Prop :=
  ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ rate * degIn G c (CrossP G P) v) ∧
    Routable G c (fun v => t v - exterior G c A v) κ

-- Sketch: The full vertex set has empty exterior, so its exterior routing is the zero flow.
theorem exteriorRouting_initial (P : Fin n → ℕ) : ExteriorRouting G c P univ 0 0 := by
  refine ⟨fun _ => 0, by simp, fun _ => 0, ?_, ?_⟩
  · intro v
    simp [exterior, cmg_capTo_empty, Digraph.inflow]
  · intro e
    simp

-- Sketch: Rate at most one makes every sink at most its top degree, exactly the
-- sink bound in Diamond. The source expressions coincide by definition of exterior.
theorem exteriorRouting_diamond (hc : ∀ e, 0 < c e) {P : Fin n → ℕ} {A : Finset (Fin n)}
    {rate κ : ℝ} (hrate : rate ≤ 1) (hr : ExteriorRouting G c P A rate κ) : Diamond G c P A κ := by
  obtain ⟨t, ht, hroute⟩ := hr
  refine ⟨t, fun v => ⟨(ht v).1, ?_⟩, hroute⟩
  have hd := x4e_degIn_nonneg G c hc (CrossP G P) v
  simpa using (ht v).2.trans (mul_le_mul_of_nonneg_right hrate hd)

-- Sketch: Let E denote the parent's exterior, S the induced split degree, p and q
-- the parent/split sink vectors. Add (1+η)g_parent to g_split. Adding either child's
-- exterior to the combined divergence is at most (1+η)p + q − ηE, bounded by
-- ((1+η)2dη + η)·degTop since q ≤ η·(degTop+E). The coefficient is at most
-- 2(d+1)η as 2dη≤1. Congestion follows by the same arithmetic, and
-- `adjust_sources` extracts the exact child exterior routing with these bounds.
theorem exteriorRouting_child (hc : ∀ e, 0 < c e) (P : Fin n → ℕ)
    {A U C : Finset (Fin n)} (hUA : U ⊆ A) (hchild : C = U ∨ C = A \ U)
    (depth : ℕ) {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (hdepth : 2 * (depth : ℝ) * η ≤ 1)
    (hparent : ExteriorRouting G c P A (2 * depth * η) (2 * depth * K))
    (hsplit : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ η * dW G c P A v) ∧
      Routable G (indCap G c A) (fun v => t v - splitDegree G c A U v) K) :
    ExteriorRouting G c P C (2 * (depth + 1 : ℕ) * η) (2 * (depth + 1 : ℕ) * K) := by
  let top : Fin n → ℝ := degIn G c (CrossP G P)
  let dp : ℝ := depth
  let rate' := 2 * (dp + 1) * η
  let κ' := 2 * (dp + 1) * K
  let E := exterior G c A
  let EC := exterior G c C
  let S := splitDegree G c A U
  have htop0 : ∀ v, 0 ≤ top v := x4e_degIn_nonneg G c hc (CrossP G P)
  have hdp : 0 ≤ dp := Nat.cast_nonneg _
  have hκ' : 0 ≤ κ' := by dsimp [κ']; positivity
  have hr' : 0 ≤ rate' := by dsimp [rate']; positivity
  have honeη : 0 ≤ 1 + η := by linarith
  have hcoefK : (1 + η) * (2 * dp * K) + K ≤ κ' := by
    unfold κ'
    nlinarith [mul_le_mul_of_nonneg_right hdepth hK]
  have hcoefη : (1 + η) * (2 * dp * η) + η ≤ rate' := by
    unfold rate'
    nlinarith [mul_le_mul_of_nonneg_right hdepth hη]
  obtain ⟨p, hp, f, hfdiv, hfedge⟩ := hparent
  obtain ⟨q, hq, hqroute⟩ := hsplit
  have hcap : ∀ e, indCap G c A e ≤ c e := by
    intro e
    unfold indCap
    split_ifs
    · exact le_rfl
    · exact (hc e).le
  obtain ⟨g, hgdiv, hgedge⟩ := cmg_routable_mono G (indCap G c A) hcap hK hqroute
  let b : Fin n → ℝ := fun v => (1 + η) * (p v - E v) + q v - S v
  have hroute : Routable G c b κ' := by
    refine ⟨(1 + η) • f + g, ?_, ?_⟩
    · intro v
      rw [G.inflow_add, G.inflow_smul, hfdiv, hgdiv]
      unfold b E S
      ring
    · intro e
      calc
        _ ≤ |(1 + η) * f e| + |g e| := abs_add_le _ _
        _ = (1 + η) * |f e| + |g e| := by rw [abs_mul, abs_of_nonneg honeη]
        _ ≤ (1 + η) * ((2 * dp * K) * c e) + K * c e :=
          add_le_add (mul_le_mul_of_nonneg_left (hfedge e) honeη) (hgedge e)
        _ = ((1 + η) * (2 * dp * K) + K) * c e := by ring
        _ ≤ κ' * c e := mul_le_mul_of_nonneg_right hcoefK (hc e).le
  have hbudget : ∀ v, b v + EC v ≤ rate' * top v := by
    intro v
    have hchild_le := child_exterior_le G c (fun e => (hc e).le) hUA hchild v
    have hq_le : q v ≤ η * (top v + E v) := (hq v).2.trans
      (mul_le_mul_of_nonneg_left (parent_weight_le_top_exterior G c (fun e => (hc e).le) P A v) hη)
    have hp_le : (1 + η) * p v ≤ (1 + η) * (2 * dp * η * top v) :=
      mul_le_mul_of_nonneg_left (hp v).2 honeη
    change EC v ≤ E v + S v at hchild_le
    calc
      b v + EC v ≤ (1 + η) * p v + q v - η * E v := by unfold b; linarith
      _ ≤ (1 + η) * (2 * dp * η * top v) + η * (top v + E v) - η * E v := by linarith
      _ = ((1 + η) * (2 * dp * η) + η) * top v := by ring
      _ ≤ rate' * top v := mul_le_mul_of_nonneg_right hcoefη (htop0 v)
  obtain ⟨t, ht, htr⟩ := adjust_sources G c hκ' hroute
    (exterior_nonneg G c (fun e => (hc e).le) C) (fun v => mul_nonneg hr' (htop0 v)) hbudget
  refine ⟨t, ?_, ?_⟩
  · intro v
    simpa [rate', dp, top, Nat.cast_add] using ht v
  · simpa [κ', dp, Nat.cast_add, EC] using htr

end BlockFlow.Approx.Repair
