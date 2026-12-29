import BlockFlow.Impl.Point.Events
import BlockFlow.Gen.CutOverlap

/-!
# Input traversal sizes for refinement

Each original edge occurs in at most two incidence lists and one
group. Charge each occurrence in a cut by the actual degree of its
vertex, then use the overlap certificate. This also covers loops,
parallel edges, repeated cuts and isolated vertices.
-/

namespace BlockFlow.Impl.Point

open Finset BlockFlow.Gen.CutCoords

variable {n m J L K : ℕ} {V : Type} (x : IpmIn V n m J L K)

-- Sketch: Reindex the sum by edge occurrences using the nodup property.
private theorem length_rows {N : ℕ} (r : Fin N → List (Fin m)) (h : ∀ i, (r i).Nodup) :
    (∑ i, (r i).length) = ∑ e : Fin m, ∑ i, if e ∈ r i then 1 else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have he : (univ.filter fun e => e ∈ r i) = (r i).toFinset := by ext; simp
  rw [he, List.toFinset_card_of_nodup (h i)]

-- Sketch: Dominate each indicator by the sum of the two endpoint indicators.
theorem length_inc_le (h : ∀ v e, e ∈ x.inc v → x.tail e = v ∨ x.head e = v)
    (hn : ∀ v, (x.inc v).Nodup) :
    (∑ v, (x.inc v).length) ≤ 2 * m := by
  rw [length_rows x.inc hn]
  calc
    _ ≤ ∑ e : Fin m, ∑ v : Fin n,
        ((if x.tail e = v then 1 else 0) + (if x.head e = v then 1 else 0)) := by
      refine sum_le_sum fun e _ => sum_le_sum fun v _ => ?_
      by_cases he : e ∈ x.inc v
      · rcases h v e he with rfl | rfl <;> simp [he]
      · simp [he]
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm]

-- Sketch: The group field is a function, so exactly one group contributes.
theorem length_members_eq (h : ∀ j e, e ∈ x.members j ↔ x.group e = j)
    (hn : ∀ j, (x.members j).Nodup) :
    (∑ j, (x.members j).length) = m := by
  rw [length_rows x.members hn]
  simp [h]

-- Sketch: Original vertices account for at most two incidences per edge.
-- Each of the m midpoint rows contributes one more.
theorem volume_le {cuts : List (Finset (Fin (n + m)))} (hL : L = cuts.length)
    (hc : ∀ k, (x.cuts k).toFinset = cuts.get (Fin.cast hL k) ∧ (x.cuts k).Nodup)
    {d : ℕ} (hd : Overlap cuts d) (hi : (∑ v, (x.inc v).length) ≤ 2 * m) :
    volume x ≤ d * (2 * n + 5 * m) := by
  subst L
  let w (u : Fin (n + m)) := (vinc x u).length + 2
  have hw : ∑ u, w u ≤ 2 * n + 5 * m := by
    rw [Fin.sum_univ_add]
    simp only [w, vinc, Fin.addCases_left, Fin.addCases_right, List.length_singleton,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  refine le_trans (le_trans ?_ (hd.weighted w)) (Nat.mul_le_mul_left _ hw)
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  rw [← List.sum_toFinset _ (hc k).2, (hc k).1]
  rfl

-- Sketch: Project the list invariants directly from the input relation.
theorem represented_sizes {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {α h μ : ℝ}
    {cuts : List (Finset (Fin (I.n + I.m)))}
    {x : IpmIn ℝ I.n I.m I.J cuts.length I.K} (hx : x.Rep I X y st w cuts α h μ)
    {d : ℕ} (hd : Overlap cuts d) :
    (∑ v, (x.inc v).length) ≤ 2 * I.m ∧
    (∑ j, (x.members j).length) = I.m ∧
    volume x ≤ d * (2 * I.n + 5 * I.m) := by
  obtain ⟨ht, hh, hg, _, _, _, _, hinc, hn, hmem, hm, hc, _⟩ := hx
  have hi := length_inc_le x (fun v e he => by rw [ht, hh]; exact (hinc v e).mp he) hn
  exact ⟨hi, length_members_eq x (by rw [hg]; exact hmem) hm, volume_le x rfl hc hd hi⟩

end BlockFlow.Impl.Point
