import BlockFlow.Gen.Shortcut.Scale
import BlockFlow.Approx.FlowMatrix

/-!
# Bridge from sparse endpoint witnesses to flow-matrix routability

The shortcut algorithm provides one ghost route per endpoint record.
Group them by ordered endpoint pair purely in the proof. The triangle
inequality bounds the total grouped load by the sparse-record load.
Symmetrization then gives the undirected matching routability required
by `CMGMatching` without materializing a dense commodity matrix.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: Induct on the coupled record/witness list. Add the first vector
-- only to its own ordered pair, preserving every other pair's divergence.
-- Summing absolute loads costs at most that first vector's load once.
private theorem pairMass_routes {es : List (Arc (Fin n))} {fs : List (Fin m → ℝ)}
    (h : List.Forall₂ (Route G id) es fs) :
    ∃ F : Fin n → Fin n → Fin m → ℝ,
      (∀ u v w, G.inflow (F u v) w = pairMass es u v * pairDemand u v w) ∧
      ∀ e, ∑ u, ∑ v, |F u v e| ≤ load fs e := by
  induction h with
  | nil =>
    refine ⟨fun _ _ _ => 0, ?_, ?_⟩
    · intro u v w; simp [pairMass, mass, Digraph.inflow]
    · intro e; simp [load]
  | @cons a f es fs hr ht ih =>
    obtain ⟨F, hdiv, hload⟩ := ih
    let g (u v : Fin n) : Fin m → ℝ := if a.tail = u ∧ a.head = v then f else fun _ => 0
    refine ⟨fun u v => g u v + F u v, ?_, ?_⟩
    · intro u v w
      rw [G.inflow_add, hdiv, pairMass_cons]
      by_cases hp : a.tail = u ∧ a.head = v
      · have he := hr w
        rw [show g u v = f from if_pos hp, if_pos hp]
        simp only [Arc.demand, id_eq, hp.1, hp.2] at he
        rw [he]
        unfold pairDemand
        simp only [eq_comm (a := w) (b := v), eq_comm (a := w) (b := u)]
        split_ifs <;> ring
      · simp [g, hp, Digraph.inflow]
    · intro e
      simp only [Pi.add_apply]
      calc
        _ ≤ ∑ u, ∑ v, (|g u v e| + |F u v e|) := sum_le_sum
          (fun u _ => sum_le_sum (fun v _ => abs_add_le _ _))
        _ = (∑ u, ∑ v, |g u v e|) + ∑ u, ∑ v, |F u v e| := by simp_rw [sum_add_distrib]
        _ = |f e| + ∑ u, ∑ v, |F u v e| := by
          congr 1
          have he (u v : Fin n) : |g u v e| = if a.tail = u ∧ a.head = v then |f e| else 0 := by
            unfold g
            split_ifs <;> simp
          simp_rw [he]
          have hr (u : Fin n) : (∑ v : Fin n, if a.tail = u ∧ a.head = v then |f e| else 0) =
              if a.tail = u then |f e| else 0 := by
            by_cases hu : a.tail = u <;> simp [hu]
          simp [hr]
        _ ≤ load (f :: fs) e := by
          change |f e| + _ ≤ |f e| + load fs e
          exact add_le_add le_rfl (hload e)

-- Sketch: Use the grouped pair flows and the given edgewise sparse-load bound.
theorem pairMass_routable (c : Fin m → ℝ) (κ : ℝ) {es : List (Arc (Fin n))}
    (h : Routed G id (fun e => κ * c e) es) : PairRoutable G c (pairMass es) κ := by
  obtain ⟨fs, hf, hload⟩ := h
  obtain ⟨F, hdiv, hF⟩ := pairMass_routes G hf
  exact ⟨F, hdiv, fun e => (hF e).trans (hload e)⟩

-- Sketch: The symmetric pair (u,v) uses its directed flow plus the reverse of
-- the directed flow (v,u). Pair demands reverse sign when endpoints swap;
-- the summed absolute load of those two contributions costs at most 2κ.
theorem symMass_routable (c : Fin m → ℝ) (κ : ℝ) {es : List (Arc (Fin n))}
    (h : PairRoutable G c (pairMass es) κ) : PairRoutable G c (symMass es) (2 * κ) := by
  obtain ⟨F, hdiv, hload⟩ := h
  refine ⟨fun u v => F u v + (-1 : ℝ) • F v u, ?_, ?_⟩
  · intro u v w
    rw [G.inflow_add, G.inflow_smul, hdiv, hdiv]
    unfold symMass pairDemand
    split_ifs <;> ring
  · intro e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    calc
      _ ≤ ∑ u, ∑ v, (|F u v e| + |F v u e|) := sum_le_sum
        (fun u _ => sum_le_sum (fun v _ => by simpa only [abs_neg] using abs_add_le (F u v e) (-F v u e)))
      _ = (∑ u, ∑ v, |F u v e|) + ∑ u, ∑ v, |F v u e| := by simp_rw [sum_add_distrib]
      _ = (∑ u, ∑ v, |F u v e|) + ∑ u, ∑ v, |F u v e| := by
        congr 1
        rw [sum_comm]
      _ ≤ κ * c e + κ * c e := add_le_add (hload e) (hload e)
      _ = _ := by ring

-- Sketch: Compose the directed grouping and symmetrization load estimates.
theorem sparseMatching_routable (c : Fin m → ℝ) (κ : ℝ) {es : List (Arc (Fin n))}
    (h : Routed G id (fun e => κ * c e) es) : PairRoutable G c (symMass es) (2 * κ) :=
  symMass_routable G c κ (pairMass_routable G c κ h)

end BlockFlow.Approx
