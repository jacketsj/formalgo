import BlockFlow.Impl.Fair.TraceBox
import BlockFlow.Impl.Fair.GridForest
import BlockFlow.Gen.ForestRoute.PostorderInvariant

/-!
# Operand widths throughout postorder correction

Even a malformed postorder cannot increase the absolute residual
mass. The signed transfer is written to the correction buffer,
and the child is cleared after the parent write.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute Finset

def mass (r : Vector ℚ n) : ℚ := ∑ i, |vectorFn r i|

-- Sketch: Isolate the overwritten entry from the sum.
theorem mass_set (r : Vector ℚ n) (i : Fin n) (a : ℚ) :
    mass (r.set i.val a) = mass r - |vectorFn r i| + |a| := by
  have heq : (fun v => |vectorFn (r.set i.val a) v|) =
      Function.update (fun v => |vectorFn r v|) i |a| := by
    funext v
    by_cases h : v = i <;> simp [vectorFn_set, Function.update, h]
  unfold mass
  rw [heq, sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  linarith [sum_erase_add univ (fun v => |vectorFn r v|) (mem_univ i)]

-- Sketch: A coincident parent and child leave zero. Otherwise
-- apply the triangle inequality to the two original cells.
theorem transfer (r : Vector ℚ n) (u v : Fin n) :
    mass ((r.set u.val (vectorFn r u + vectorFn r v)).set v.val 0) ≤ mass r := by
  rw [mass_set, mass_set, vectorFn_set, abs_zero]
  split
  · linarith [abs_nonneg (vectorFn r u)]
  · linarith [abs_add_le (vectorFn r u) (vectorFn r v)]

theorem write {x : Vector ℚ n} (h : Cells D w (Method.readVector x)) (i : Fin n)
    {a : ℚ} (ha : GridValue D w a) : Cells D w (Method.readVector (x.set i.val a)) := by
  rw [Method.readVector_set]
  intro j
  by_cases he : j = i
  · simpa [he] using ha
  · simpa [he] using h j

structure Forest (D w : ℕ) (s : ScalarRouteState ℚ n m) : Prop where
  grid : Grid.VectorOn D s.residual
  bound : mass s.residual ≤ (2 : ℚ)^w
  corr : Cells D w (Method.readVector s.correction)

theorem Forest.cell {s : ScalarRouteState ℚ n m} (h : Forest D w s) (v : Fin n) :
    GridValue D w (vectorFn s.residual v) :=
  ⟨h.grid v, le_trans (single_le_sum
    (fun i _ => abs_nonneg (vectorFn s.residual i)) (mem_univ v)) h.bound⟩

variable (x : Euler.Input n m) (p : Postorder n m)

theorem routeStep (v : Fin n) {s : ScalarRouteState ℚ n m} (h : Forest D w s)
    (hd : GridSize d D) (hw : d+w+1 ≤ W) :
    RatRun W (scalarRouteStepM x p 0 v s) (fun z => Forest D w z.value) := by
  unfold scalarRouteStepM
  split
  · exact RatRun.pure h
  · rename_i a _
    let u := x.graph.head a
    have hu := h.cell u
    have hv := h.cell v
    let t := vectorFn s.residual u + vectorFn s.residual v
    refine RatRun.atValue (ratWidthTrace_ask W
      (.add (vectorFn s.residual u) (vectorFn s.residual v))
      ⟨(hu.width hd).mono hw,(hv.width hd).mono hw⟩) t rfl ?_
    have hg := (h.grid.set u (hu.grid.add hv.grid)).set v (Denom.zero D)
    have hm := (transfer s.residual u v).trans h.bound
    split
    · refine (negate hv hd hw).bind fun z hz => ?_
      exact RatRun.pure ⟨hg, hm, write h.corr a.1 hz⟩
    · exact RatRun.pure ⟨hg, hm, write h.corr a.1 hv⟩

theorem routeFold (vs : List (Fin n)) {s : ScalarRouteState ℚ n m} (h : Forest D w s)
    (hd : GridSize d D) (hw : d+w+1 ≤ W) :
    RatRun W (scalarRouteFoldM x p 0 vs s) (fun z => Forest D w z.value) := by
  induction vs generalizing s with
  | nil => exact RatRun.pure h
  | cons v vs ih =>
    rw [scalarRouteFoldM]
    refine (routeStep x p v h hd hw).bind fun a ha => ?_
    exact (ih ha).bind fun _ hb => RatRun.pure hb

-- Sketch: The starting absolute mass is bounded by the
-- vertex count times the uniform entry allowance.
theorem route {b : Fin n → ℚ} (h : Cells D w b)
    (hd : GridSize d D) (hn : n ≤ 2 ^ l) (hw : d+(l+w)+1 ≤ W) :
    RatRun W (scalarRouteM x p b)
      (fun z => Cells D (l+w) (Method.readVector z.value)) := by
  unfold scalarRouteM
  refine literal (zero_width (by omega)) ?_
  simp only [vectorPlan_value, Charged.pay_value]
  have hb : Grid.VectorOn D (Vector.ofFn b) := by
    intro i
    simpa [Method.readVector] using (h i).grid
  have hm : mass (Vector.ofFn b) ≤ (2 : ℚ)^(l+w) := by
    calc
      _ ≤ ∑ _ : Fin n, (2 : ℚ)^w := by
        apply sum_le_sum
        intro i _
        simpa [vectorFn] using (h i).mag
      _ = n * (2 : ℚ)^w := by simp
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have hz : Cells D (l+w) (Method.readVector (Vector.replicate m 0)) := by
    intro i
    simpa [Method.readVector] using (GridValue.zero (w := l+w) (D := D))
  have hs : Forest D (l+w) (ScalarRouteState.mk (Vector.ofFn b) (Vector.replicate m 0)) :=
    ⟨hb, hm, hz⟩
  exact (routeFold x p p.vertices hs hd hw).bind fun _ ha => RatRun.pure ha.corr

end BlockFlow.Impl.Fair.Trace
