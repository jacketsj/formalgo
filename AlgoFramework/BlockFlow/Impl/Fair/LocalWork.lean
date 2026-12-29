import BlockFlow.Impl.Fair.PackedPairWork
import BlockFlow.Impl.Fair.CMGProvider

/-!
# Charged local fair-pair work

The comparison sort, union-find scan, and represented forest traversal
are actual charged plans. Their local storage work is independent of
the magnitudes of the opaque capacities, and the final correction
uses exactly one postorder traversal. The final materialization is
one further edge scan.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRoute.Discovery
open BlockFlow.Gen.ForestSelect BlockFlow.Approx.Level

variable {n m : ℕ}

/-- Uniform local storage-work envelope for the complete
maximum spanning forest constructor. -/
-- Sketch: Bound the sort depth and union-find rank by the same
-- enclosing logarithm; charge DFS linearly in vertices and edges.
theorem maxForestBudget_le {J : ℕ} (hJ : 1 ≤ J)
    (hn : Nat.clog 2 n ≤ 2 * J) (hm : Nat.clog 2 m ≤ 2 * J) :
    maxForestBudget n m ≤ 192 * J * (n + m + 1) := by
  have hk : UnionFind.findLimit n ≤ 3 * J := by
    have h := Nat.log_le_clog 2 n
    unfold UnionFind.findLimit
    rw [Nat.log2_eq_log_two]
    omega
  have hsort : Method.sortLocalBudget m ≤ 38 * (J * m) + 2 := by
    unfold Method.sortLocalBudget
    have h₁ : 12 * m * (Nat.clog 2 m + 1) ≤ 36 * (J * m) := by
      calc
        _ ≤ 12 * m * (3 * J) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h₂ : m ≤ J * m := by simpa using Nat.mul_le_mul_right m hJ
    omega
  have hscan : scanBudget n m m ≤
      9 * J + 2 * n + m + 3 + 36 * (J * m) := by
    unfold scanBudget
    have h₁ : (6 * UnionFind.findLimit n + 18) * m ≤ 36 * J * m :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc 36] at h₁
    omega
  have hn' : n ≤ J * n := by simpa using Nat.mul_le_mul_right n hJ
  have hm' : m ≤ J * m := by simpa using Nat.mul_le_mul_right m hJ
  unfold maxForestBudget Discovery.workBudget Discovery.tickCharge Discovery.ticks
  rw [show 192 * J * (n + m + 1) = 192 * (J * n) + 192 * (J * m) + 192 * J by ring]
  omega

/-- The actual charged maximum forest constructor fits the
near-linear local storage budget on every comparison reply. -/
-- Sketch: Compose its pathwise charged-work theorem with the envelope.
theorem maxForestM_local_work {V : Type} (x : Euler.Input n m) (c : Fin m → V)
    {J : ℕ} (hJ : 1 ≤ J) (hn : Nat.clog 2 n ≤ 2 * J)
    (hm : Nat.clog 2 m ≤ 2 * J) :
    (maxForestM x c).Ensures (fun z => z.cost ≤ 192 * J * (n + m + 1)) :=
  (maxForestM_work x c).weaken (fun _ hz => hz.trans (maxForestBudget_le hJ hn hm))

/-- The final postorder route has a linear storage budget for
every forest returned by the actual constructor. -/
-- Sketch: All returned postorders have exactly n entries.
theorem forestRoute_local_work {V : Type} (x : Euler.Input n m)
    (c : Fin m → V) (b : Fin n → V) :
    (do let p ← maxForestM x c
        scalarRouteM x p.value b).Ensures (fun z => z.cost ≤ 16 * n + m) := by
  simp only [Method.ensures_bind]
  refine (maxForestM_length x c).weaken ?_
  intro p hp
  exact (scalarRouteM_work x p.value b).weaken (fun z hz => by
    rw [hp] at hz
    omega)

end BlockFlow.Impl.Fair
