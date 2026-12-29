import BlockFlow.Approx.Fair.Row
import BlockFlow.Approx.Fair.Sweep
import BlockFlow.Gen.Weights.Budget

/-!
# L8: a multiplicative-weights response from a residual sweep

D26. Sum the signed coefficients of the normalized cuts at each
vertex. Saturate the directed box in the resulting gradient. If
the weighted gain is positive, a lower threshold violates the
demand constraint. Only thresholds at vertex values are needed.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {I : Type} [Fintype I]
    (G : Digraph n m) (b : Fin n → ℝ) (u : Box m) (rows : I → Row n m)

/-- Potentials obtained by adding the weighted signed coefficients
of all rows containing the vertex. -/
noncomputable def potential (w : I × Bool → ℝ) (v : Fin n) : ℝ :=
  ∑ i : I × Bool, if v ∈ (rows i.1).cut then
    w i * (if i.2 then 1 else -1) / (3 * (rows i.1).scale G b) else 0

-- Sketch: Exchange the vertex and row sums, then restrict the
-- inner sum to the corresponding cut.
theorem pairing_eq (w : I × Bool → ℝ) (h : Fin m → ℝ) :
    ∑ v, potential G b rows w v * (b v - G.inflow h v) =
      ∑ i : I × Bool, w i * (rows i.1).gain G b h i.2 := by
  simp only [potential, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← mul_sum, Row.gain, Row.error, cutDemand]
  split_ifs <;> ring

/-- A cut that precludes routing b in the directed box. -/
def Violation (X : Finset (Fin n)) : Prop :=
  residual G u X < -cutDemand b X

/-- Candidate thresholds giving an infeasibility certificate.
A sorted sweep can test the prefixes at all distinct vertex values. -/
noncomputable def candidates (p : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter fun v => Violation G b u (lower p (p v))

-- Sketch: A violating threshold is nonempty since residual
-- capacities are nonnegative. Its largest vertex value gives
-- exactly the same cut.
theorem candidates_nonempty {c : Fin m → ℝ} (hu : u.Valid c) (hb : ZeroSum b)
    (p : Fin n → ℝ) (hp : 0 < ∑ v, p v * (b v - G.inflow (boxOptimizer G u p) v)) :
    (candidates G b u p).Nonempty := by
  obtain ⟨a, ha⟩ := exists_residual_cut_of_pairing G u p hb hp
  have hn : (lower p a).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at ha
    simp only [cutDemand, sum_empty, neg_zero] at ha
    exact (not_lt_of_ge (residual_nonneg G hu _)) ha
  obtain ⟨v, hv, hmax⟩ := exists_max_image (lower p a) p hn
  have he : lower p (p v) = lower p a := by
    ext j
    rw [mem_lower, mem_lower]
    exact ⟨fun hj => hj.trans ((mem_lower p a v).mp hv),
      fun hj => hmax j ((mem_lower p a j).mpr hj)⟩
  refine ⟨v, ?_⟩
  simp only [candidates, mem_filter, mem_univ, true_and, he, Violation]
  exact ha

/-- Return the first violating threshold in vertex index order,
or continue with the maximizing vector. -/
noncomputable def response (p : Fin n → ℝ) : Finset (Fin n) ⊕ (Fin m → ℝ) :=
  if hn : (candidates G b u p).Nonempty then
    .inl (lower p (p ((candidates G b u p).min' hn)))
  else .inr (boxOptimizer G u p)

/-- The game compares both signs of each normalized measurement. -/
noncomputable def rowGame :
    Weights.Game (I × Bool) (Fin m → ℝ) (Finset (Fin n)) where
  gain h i := (rows i.1).gain G b h i.2
  respond w := response G b u (potential G b rows w)

-- Sketch: A returned cut belongs to the candidate list. If that
-- list is empty, positive weighted gain would contradict the sweep.
theorem rowGame_contract {c : Fin m → ℝ} (hu : u.Valid c) (hb : ZeroSum b)
    (hw : ∀ i e, u.width e ≤ (rows i).cap e) :
    (rowGame G b u rows).Contract u.Fits (Violation G b u) where
  bounded h hh i := (rows i.1).gain_le G b hu hh (hw i.1) i.2
  stop w _ X hx := by
    classical
    simp only [rowGame, response] at hx
    split at hx
    next hn =>
      cases hx
      exact (mem_filter.mp (min'_mem _ hn)).2
    next => contradiction
  play w _ h hh := by
    simp only [rowGame, response] at hh
    split at hh
    next => contradiction
    next hn =>
      cases hh
      refine ⟨boxOptimizer_fits G hu _, ?_⟩
      simp only [rowGame, ← pairing_eq]
      exact le_of_not_gt (fun hp => hn (candidates_nonempty G b u hu hb _ hp))

end BlockFlow.Approx.Fair
