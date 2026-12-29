import BlockFlow.Applications.Circuit.Precision.CircuitRoutes
import BlockFlow.Applications.Circuit.Reverse.Derivative

/-! # Normalized routes represent the actual directional derivative

Write directions as x times a bounded relative direction. A vertex's
normalized tangent is its directional derivative divided by its saved
value. At a zero vertex both the value and derivative are zero by the
relative derivative bound, so the normalized tangent is zero there.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Gen.Curvature

variable {J n : Nat}

-- Sketch: Cancel the positive factors in the chain rule at
-- product and quotient gates. At a sum, cancellation remains
-- valid for zero operands because those derivatives vanish.
theorem route_tangent_exact (g : Gate J n) (v : Vector ℝ n)
    (x dir : Fin J → ℝ) (d : Fin n → ℝ) (w : Vector ℝ n)
    (hx : ∀ j, 0 < x j) (hv : ∀ i : Fin n, 0 ≤ v[i.val])
    (hd : g.Defined v) (hz : ∀ i : Fin n, v[i.val] = 0 → d i = 0)
    (hw : ∀ i : Fin n, w[i.val] = d i/v[i.val]) :
    (route g v id).tangent dir w =
      Reverse.tangent g v (fun j => x j*dir j) d / g.eval x v := by
  have hcancel : ∀ i : Fin n, v[i.val]*w[i.val] = d i := by
    intro i
    rw [hw]
    by_cases h : v[i.val] = 0
    · simp [h,hz i h]
    · field_simp
  cases g with
  | input j =>
    simp only [route,Route.tangent,Reverse.tangent,Gate.eval]
    field_simp [(hx j).ne']
  | constant a ha => simp [route,Route.tangent,Reverse.tangent,Gate.eval]
  | add i j =>
    by_cases h : v[i.val]+v[j.val] = 0
    · simp [route,h,Route.tangent,Reverse.tangent,Gate.eval]
    · simp only [route,h,if_false,id_eq,Route.tangent,Reverse.tangent,Gate.eval]
      have hcomp : 1-v[i.val]/(v[i.val]+v[j.val]) = v[j.val]/(v[i.val]+v[j.val]) := by
        field_simp [h]
        ring
      rw [hcomp]
      calc
        _ = (v[i.val]*w[i.val]+v[j.val]*w[j.val])/(v[i.val]+v[j.val]) := by
          ring
        _ = _ := by rw [hcancel i,hcancel j]
  | mul i j =>
    by_cases h : v[i.val]*v[j.val] = 0
    · simp [route,h,Route.tangent,Reverse.tangent,Gate.eval]
    · have hi : v[i.val] ≠ 0 := fun h0 => h (by simp [h0])
      have hj : v[j.val] ≠ 0 := fun h0 => h (by simp [h0])
      simp only [route,h,if_false,Route.tangent,Reverse.tangent,Gate.eval,one_mul,hw]
      field_simp [hi,hj]
  | div i j =>
    change v[j.val] ≠ 0 at hd
    by_cases h : v[i.val] = 0
    · simp [route,h,Route.tangent,Reverse.tangent,Gate.eval]
    · simp only [route,h,if_false,Route.tangent,Reverse.tangent,Gate.eval,one_mul,neg_one_mul,hw]
      field_simp [h,hd]
      ring

-- Sketch: The shared prefix retains its value table and its
-- normalized derivative table. Apply the analytic tangent
-- identity at the next gate and use the zero-derivative bound
-- for possible vanishing predecessors.
theorem exact_tangents (d : DAG J n) (x dir : Fin J → ℝ)
    (hs : d.Defined (fun _ => 0)) (hx : x ∈ posOrthant)
    (hdir : ∀ j, |dir j| ≤ 1) :
    ∀ i : Fin n, (Routes.tangents dir (routes id d (d.values x)))[i.val] =
      deriv (d.vertexLine x (fun j => x j*dir j) i) 0 / (d.values x)[i.val] := by
  induction d with
  | empty => intro i; exact i.elim0
  | @snoc n d g ih =>
    have hpop : ((d.snoc g).values x).pop = d.values x := by simp [DAG.values]
    have hprev := ih hs.1
    have hh : ∀ j, |x j*dir j| ≤ x j := by
      intro j
      rw [abs_mul,abs_of_nonneg (hx j).le]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hdir j) (hx j).le
    have hz : ∀ i : Fin n, (d.values x)[i.val] = 0 →
        deriv (d.vertexLine x (fun j => x j*dir j) i) 0 = 0 := by
      intro i hi
      have hb := d.jet_bounds x (fun j => x j*dir j) hs.1 hx hh i
      apply (hb.zero_fields ?_).1
      simp [Bounds.jet,DAG.vertexLine,hi]
    have hd : g.Defined (d.values x) :=
      ((d.snoc g).defined_of_safe hs (fun j => (hx j).le)).2
    intro i
    cases i using Fin.lastCases with
    | cast i =>
      simp only [routes,hpop,Routes.tangents,Fin.val_castSucc,
        Vector.getElem_push_lt i.isLt,DAG.vertexLine_prior,DAG.values_prior]
      exact hprev i
    | last =>
      simp only [routes,hpop,Routes.tangents,Fin.val_last,Vector.getElem_push_eq,DAG.values_last]
      rw [Reverse.vertex_tangent d g hs hx]
      exact route_tangent_exact g (d.values x) x dir _ _ hx
        (fun i => d.values_nonneg hs.1 (fun j => (hx j).le) i) hd hz hprev

end BlockFlow.Applications.Circuit.Precision
