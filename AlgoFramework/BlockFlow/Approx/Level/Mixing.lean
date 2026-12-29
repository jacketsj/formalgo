import BlockFlow.Approx.Level.Demand
import BlockFlow.Approx.Level.Combine
import BlockFlow.Approx.Level.Split

/-!
# L10: simultaneous mixing on a clustering subtree

LRW §5.4, property (2). Recursive siblings route inside disjoint
induced subgraphs and so share the same congestion budget. A completed
child from the D22 repair may use its entire parent. Reserve one more
copy of the local mixing cost at each such depth.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Simultaneous mixing inside a cell with k levels left to recurse. -/
def MixesPartition (p : Params G c) (A : Finset (Fin n)) (k : ℕ) (Q : Fin n → ℕ) : Prop :=
  ∀ b, LocalDemand G c p.top A Q b → Routable G (indCap G c A) b (k * p.mixCost)

variable (p : Params G c) {A : Finset (Fin n)} {s : Split n}

/-- A zero-volume leaf needs no routing. -/
-- Sketch: In a single cell each absolute demand is bounded by zero.
theorem mixes_leaf (A : Finset (Fin n)) (k q : ℕ) (hz : ∀ v, dW G c p.top A v = 0) :
    MixesPartition p A k (fun _ => q) := by
  intro b h
  have hb : ∀ v, 0 = b v := fun v =>
    (abs_eq_zero.mp (le_antisymm ((h.single.2 v).trans (hz v).le) (abs_nonneg _))).symm
  have hcap := cmg_indCap_nonneg G c (fun e => (p.pos e).le) A
  exact route_congr G _ hb (route_mono G _ hcap
    (mul_nonneg (Nat.cast_nonneg _) p.mixCost_pos.le) (route_zero G _))

-- Sketch: Restrict a simultaneous demand to each child. Distinct
-- low bits in the joined labels keep the cell sums unchanged.
theorem mixes_join (h : Split.Valid p A s) (k : ℕ) {l r : Fin n → ℕ}
    (hl : MixesPartition p s.U k l)
    (hr : s.recurRight = true → MixesPartition p (A \ s.U) k r)
    (hfin : s.recurRight = false → r = fun _ => 0) :
    MixesPartition p A (k + 1) (join s.U l r) := by
  intro b hb
  have hL := hl _ (hb.restrict h.subset (fun _ hv => cell_left h.subset hv))
  have hR : LocalDemand G c p.top (A \ s.U) r (restrictTo (A \ s.U) b) :=
    hb.restrict sdiff_subset (fun _ hv => cell_right hv)
  have hc := fun e => (p.pos e).le
  have hκ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.mixCost_pos.le
  apply route_congr G _ (hb.split s.U)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  cases he : s.recurRight with
  | true =>
    exact route_mono G _ (cmg_indCap_nonneg G c hc A) (le_add_of_nonneg_right p.mixCost_pos.le)
      (route_siblings G c hc h.subset hκ hL (hr he _ hR))
  | false =>
    rw [hfin he] at hR
    exact route_add G _ (cmg_routable_mono G _ (cmg_indCap_mono G c hc h.subset) hκ hL)
      (h.finished he _ hR.single.1 hR.single.2)

end BlockFlow.Approx.Level
