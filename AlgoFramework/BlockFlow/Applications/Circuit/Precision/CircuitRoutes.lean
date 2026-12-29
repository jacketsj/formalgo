import BlockFlow.Applications.Circuit.Precision.Splits

/-! The normalized routing table uses the saved forward values.
The exact and rounded routes are constructed from the same DAG,
with the same predecessor indices and one record per vertex.
-/
namespace BlockFlow.Applications.Circuit.Precision

variable {J n : Nat}

noncomputable def routes (split : ℝ → ℝ) :
    {n : Nat} → DAG J n → Vector ℝ n → Routes J n
  | _, .empty, _ => .empty
  | _, .snoc d g, v => .snoc (routes split d v.pop) (route g v.pop split)

theorem routes_fit (d : DAG J n) (v : Vector ℝ n)
    (hv : ∀ i : Fin n, 0 ≤ v[i.val]) (split : ℝ → ℝ) {δ : ℝ} (hs : Split δ split) :
    (routes split d v).Fits d.degrees := by
  induction d with
  | empty => trivial
  | @snoc n d g ih =>
    simp only [routes,Routes.Fits,DAG.degrees_last]
    rw [show ((d.snoc g).degrees).pop = d.degrees by simp [DAG.degrees]]
    have hv' : ∀ i : Fin n, 0 ≤ v.pop[i.val] := by
      intro i
      exact (Vector.getElem_pop (xs := v) (i := i.val) (by omega)) ▸ hv i.castSucc
    exact ⟨ih v.pop hv',route_fits g v.pop d.degrees (fun i => (d.degree_bounds i).1) hv' split hs⟩

theorem routes_near (d : DAG J n) (v w : Vector ℝ n) {E δ : ℝ}
    (hE : 0 ≤ E) (hsmall : 2*E ≤ 1) (split : ℝ → ℝ) (hs : Split δ split)
    (h : ∀ i : Fin n, Rel E v[i.val] w[i.val]) :
    (routes id d v).Near (6*E+δ) (routes split d w) := by
  induction d with
  | empty => exact .empty
  | @snoc n d g ih =>
    have hp : ∀ i : Fin n, Rel E v.pop[i.val] w.pop[i.val] := by
      intro i
      have hv := Vector.getElem_pop (xs := v) (i := i.val) (by omega)
      have hw := Vector.getElem_pop (xs := w) (i := i.val) (by omega)
      exact hv ▸ hw ▸ h i.castSucc
    exact .snoc (ih v.pop w.pop hp) (route_near g v.pop w.pop hE hsmall hs hp)

/-- Uniform error allowance for the saved forward table when all
vertex degrees are bounded by Q. -/
theorem table_rel (d : DAG J n) (x : Fin J → ℝ)
    (round : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) (hr : Rounds η round)
    (hs : d.Defined (fun _ => 0)) (hx : x ∈ Nonneg J)
    (Q : Nat) (hQ : ∀ i : Fin n, d.degrees[i.val] ≤ Q) :
    ∀ i : Fin n, Rel ((n : ℝ)*η*Q) (d.values x)[i.val] (forward round x d)[i.val] := by
  intro i
  exact (forward_rel d x round hη hr hs hx i).mono
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hQ i) (by positivity))

end BlockFlow.Applications.Circuit.Precision
