import BlockFlow.Gen.ForestRoute.PostorderInvariant
import BlockFlow.Gen.IntegerRange

/-!
# Intermediate integer ranges of incidence and postorder routing

Residual construction adds or subtracts one supplied edge
numerator at a time. The postorder route transfers the full
residual from a child to its parent. The residual vector's
sum of absolute values does not increase, hence every
exported correction also fits the initial sum. This argument
applies to arbitrary rounded integer words, including scalar
reply paths on which their rounding is inaccurate.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- Every residual-scan prefix has magnitude at most the initial
demand bound plus its length times the edge-numerator bound. -/
-- Sketch: Use the residual list-sum identity; an incidence term
-- at a fixed vertex is zero or one signed edge numerator.
theorem residualFold_range (x : Euler.Input n m) (M : Vector ℤ m)
    (es : List (Fin m)) (d : Vector ℤ n) {H C : ℤ} (hC : 0 ≤ C)
    (hM : ∀ e, |vectorFn M e| ≤ C) (hd : ∀ v, |vectorFn d v| ≤ H) :
    ∀ v, |vectorFn (residualFold x M es d).value v| ≤ H + es.length * C := by
  intro v
  rw [residualFold_entry]
  refine (abs_add_le _ _).trans (add_le_add (hd v) (absListSum_le _ C ?_ es))
  intro e
  by_cases hu : x.graph.src e = v <;> by_cases hv : x.graph.dst e = v <;>
    simp [hu, hv, hC, hM e]

/-- The two-incidence scan's full residual vector has the
corresponding uniform bound. -/
-- Sketch: Its edge list has length m.
theorem residualPlan_range (x : Euler.Input n m) (M : Vector ℤ m)
    (d : Vector ℤ n) {H C : ℤ} (hC : 0 ≤ C)
    (hM : ∀ e, |vectorFn M e| ≤ C) (hd : ∀ v, |vectorFn d v| ≤ H) :
    ∀ v, |vectorFn (residualPlan x M d).value v| ≤ H + m * C := by
  simpa [residualPlan] using residualFold_range x M (List.finRange m) d hC hM hd

/-- Total absolute mass of an integer vertex table. -/
def absMass (r : Vector ℤ n) : ℤ :=
  ∑ v, |vectorFn r v|

/-- Each residual entry is bounded by its table's absolute mass. -/
-- Sketch: It is one term in the nonnegative sum.
theorem absMass_entry (r : Vector ℤ n) (v : Fin n) :
    |vectorFn r v| ≤ absMass r :=
  single_le_sum (fun w _ => abs_nonneg (vectorFn r w)) (mem_univ v)

/-- A uniform residual-entry bound induces the corresponding mass bound. -/
-- Sketch: Sum the common inequality over all n indices.
theorem absMass_le (r : Vector ℤ n) {C : ℤ} (h : ∀ v, |vectorFn r v| ≤ C) :
    absMass r ≤ n * C := by
  unfold absMass
  calc
    _ ≤ ∑ _ : Fin n, C := sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- Exact mass update on one indexed write. -/
-- Sketch: Split the finite sum into the changed entry and all others.
theorem absMass_set (r : Vector ℤ n) (i : Fin n) (a : ℤ) :
    absMass (r.set i.val a) = absMass r - |vectorFn r i| + |a| := by
  have heq : (fun v => |vectorFn (r.set i.val a) v|) =
      Function.update (fun v => |vectorFn r v|) i |a| := by
    funext v
    by_cases h : v = i <;> simp [vectorFn_set, Function.update, h]
  unfold absMass
  rw [heq, sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  have hh := sum_erase_add univ (fun v => |vectorFn r v|) (mem_univ i)
  omega

/-- A local postorder transfer never increases residual absolute mass. -/
-- Sketch: When parent and child differ, their combined absolute
-- value is replaced by that of their sum. Coincident indices
-- yield zero at that index after the final write.
theorem routeStep_mass (x : Euler.Input n m) (p : Postorder n m)
    (v : Fin n) (s : RouteState n m) :
    absMass (routeStep x p v s).residual ≤ absMass s.residual := by
  cases ha : p.parent v with
  | none => simp [routeStep, ha]
  | some a =>
    let u := x.graph.head a
    let q := vectorFn s.residual v
    change absMass (routeStep x p v s).residual ≤ _
    rw [routeStep, ha]
    change absMass ((s.residual.set u.val (vectorFn s.residual u + q)).set v.val 0) ≤ _
    rw [absMass_set, absMass_set]
    by_cases h : v = u
    · rw [vectorFn_set, if_pos h, abs_zero]
      have h0 := abs_nonneg (vectorFn s.residual u)
      omega
    · rw [vectorFn_set, if_neg h, abs_zero]
      have hh := abs_add_le (vectorFn s.residual u) q
      dsimp [q] at hh ⊢
      omega

/-- Bounds throughout postorder accumulation. Corrections already
emitted and the full remaining residual mass share the same bound. -/
structure RouteState.Range (s : RouteState n m) (C : ℤ) : Prop where
  residual : absMass s.residual ≤ C
  correction : ∀ e, |vectorFn s.correction e| ≤ C

/-- One postorder step preserves the bounds, even without assuming
that the residual data have a feasible exact routing. -/
-- Sketch: Residual mass cannot grow. A newly written edge
-- correction is a signed copy of one old residual entry.
theorem RouteState.Range.step {s : RouteState n m} {C : ℤ} (h : s.Range C)
    (x : Euler.Input n m) (p : Postorder n m) (v : Fin n) :
    (routeStep x p v s).Range C := by
  refine ⟨(routeStep_mass x p v s).trans h.residual, ?_⟩
  intro e
  cases ha : p.parent v with
  | none => simpa [routeStep, ha] using h.correction e
  | some a =>
    have hq := (absMass_entry s.residual v).trans h.residual
    simp only [routeStep, ha, vectorFn_set]
    split
    · cases a.2 <;> simpa using hq
    · exact h.correction e

/-- Every prefix of the actual charged postorder traversal
retains the residual and correction bounds. -/
-- Sketch: Apply the local invariant across the fold.
theorem routeFold_range (x : Euler.Input n m) (p : Postorder n m)
    (vs : List (Fin n)) (s : RouteState n m) {C : ℤ} (h : s.Range C) :
    (routeFold x p vs s).value.Range C := by
  induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih _ (h.step x p v)

/-- With zero initial corrections, every generated correction
fits the total absolute demand mass, independently of the forest. -/
-- Sketch: Initialize the range invariant and apply the fold.
theorem routePlan_range (x : Euler.Input n m) (p : Postorder n m)
    (d : Vector ℤ n) :
    ∀ e, |vectorFn (routePlan x p d).value e| ≤ absMass d := by
  have h0 : 0 ≤ absMass d := sum_nonneg fun _ _ => abs_nonneg _
  have h : (⟨d, Vector.replicate m 0⟩ : RouteState n m).Range (absMass d) :=
    ⟨le_rfl, fun _ => by simpa [vectorFn] using h0⟩
  exact (routeFold_range x p p.vertices _ h).correction

end BlockFlow.Gen.ForestRoute
