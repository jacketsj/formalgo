import BlockFlow.Impl.Fair.Routing

/-!
# Exact correctness of the concrete directed routing method

The extended sparse table represents the mathematical fixed rows and
one progress-row constraint. Its cached scales and directed box
widths agree exactly. The MWU count is supplied for the requested
accuracy. Convert the actual answer on the extended row indexing to
the existing residual primitive's Option-indexed constraint contract.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords BlockFlow.Gen Finset

variable {n m L : ℕ} (G : Digraph n m) (d : RowData n m L)
variable (u : BoxData ℝ m) (c : Fin m → ℝ) (S : Vector Bool n)

/-- Mathematical capacities in the extended fixed-row indexing. -/
noncomputable def extendedCaps : Fin (L + 1) → Fin m → ℝ :=
  Fin.cases u.model.width (fun _ => c)

-- Sketch: Row zero is the progress cut, measured with the half-widths.
theorem model_zero :
    ((d.extend G S).model (extendedCaps (L := L) u c) 0) =
      ⟨cutSet S, u.model.width⟩ := by
  unfold RowData.model
  rw [extend_vertices_zero]
  simp [extendedCaps]

-- Sketch: A successor row is the corresponding original fixed row.
theorem model_succ (cuts : List (Finset (Fin n))) (hL : cuts.length = L)
    (h : d.Rep G cuts hL) (i : Fin cuts.length) :
    ((d.extend G S).model (extendedCaps (L := L) u c) (Fin.cast hL i).succ) =
      ⟨cuts.get i, c⟩ := by
  unfold RowData.model
  simp [RowData.extend, Buckets.row, extendedCaps]
  simpa [Buckets.row] using (h.vertices i).1

-- Sketch: A valid reference capacity dominates every extended row's
-- half-width (with equality on the progress row).
theorem extended_width (hu : u.model.Valid c) (i : Fin (L + 1)) (e : Fin m) :
    u.model.width e ≤ extendedCaps (L := L) u c i e := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [extendedCaps]
  · exact hu.width_le e

-- Sketch: The half-width is nonnegative for a valid directed box.
-- The width lower bound then gives nonnegative extended capacities.
theorem extended_nonneg (hu : u.model.Valid c) (i : Fin (L + 1)) (e : Fin m) :
    0 ≤ extendedCaps (L := L) u c i e := by
  have h : 0 ≤ u.model.width e := by
    unfold Box.width
    exact div_nonneg (add_nonneg (hu.fwd e) (hu.back e)) (by norm_num)
  exact h.trans (extended_width u c hu i e)

/- Sketch: The actual extended-row answer meets all original fixed
constraints at successor indices and the progress constraint at zero. -/
theorem answer_constraints (cuts : List (Finset (Fin n))) (hL : cuts.length = L)
    (h : d.Rep G cuts hL) (b : Fin n → ℝ) (η : ℝ)
    (out : Finset (Fin n) ⊕ (Fin m → ℝ))
    (hout : RoutingAnswer G b u.model ((d.extend G S).model (extendedCaps (L := L) u c)) η out) :
    RoutingAnswer G b u.model (constraints c cuts u.model (cutSet S)) η out := by
  cases out with
  | inl X => exact hout
  | inr f =>
    refine ⟨hout.1, ?_⟩
    intro i
    cases i with
    | none =>
      have hh := hout.2 0
      rw [model_zero G d u c S] at hh
      exact hh
    | some i =>
      have hh := hout.2 (Fin.cast hL i).succ
      rw [model_succ G d u c S cuts hL h i] at hh
      exact hh

-- Sketch: Exact shared constants and widths form the extended
-- capacity table. The sparse inverse-scale theorem and the actual
-- bounded response law then certify the returned cut or flow.
theorem routingM_correctAt (cuts : List (Finset (Fin n))) (hL : cuts.length = L)
    (h : d.Rep G cuts hL) (K : ℕ) (η : ℝ)
    (hK : Weights.rounds ((L + 1) * 2) (η / 36) ≤ K) :
    (routingM (V := ℝ) G d K).CorrectAt G cuts η := by
  intro b u c S huv hb hη hη1
  let ext := d.extend G S
  let caps := extendedCaps (L := L) u c
  have hw := extend_wellFormed G (h.wellFormed) S
  have hn := extended_nonneg (L := L) u c huv
  have hInv : evalExact (inversesM ext 0 1 3 b caps) = rowInv G b ext caps :=
    inversesM_eval G hw b caps hn
  let out := evalExact (solveWeightsM G ext ext.members u b 0 1 (η / 36) (rowInv G b ext caps) K)
  have hout := solveWeightsM_correct G ext u b caps hw huv hb (extended_width u c huv)
    (Nat.succ_pos _) hη hη1 K hK
  refine ⟨out, ?_, answer_constraints G d u c S cuts hL h b η (replyModel out) hout⟩
  unfold routingM
  simp only [evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, Rat.cast_one,
    Rat.cast_ofNat, evalExact_pure]
  erw [widthM_eval]
  change some (evalExact (solveWeightsM G ext ext.members u b 0 1 (η / 36)
    (evalExact (inversesM ext 0 1 3 b caps)) K)) = _
  rw [hInv]

end BlockFlow.Impl.Fair
