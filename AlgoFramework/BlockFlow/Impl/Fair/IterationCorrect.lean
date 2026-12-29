import BlockFlow.Impl.Fair.Iteration

/-!
# All admissible directed replies preserve the residual iteration

Link the exact scalar box, residual and target computations. Convert
the represented provider's violated-cut or accurate-flow contract to
the existing outer reply contract. Every advanced state inherits the
geometric and accumulated-accuracy invariant; exhausting fuel or
stopping at zero residual yields the final saturation certificate.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
variable (cuts : List (Finset (Fin n))) (s t : Fin n) (θ η : ℝ)
variable (call : RouteCall ℝ n m)

-- Sketch: The terminal target's violated cut separates s and t.
-- Its accurate flow meets the fixed rows and the extra progress row.
theorem routingAnswer_reply (u : Box m) (S : Finset (Fin n)) {τ : ℝ}
    (hu : u.Valid c) (ht : 0 < τ) {r : Finset (Fin n) ⊕ (Fin m → ℝ)}
    (h : RoutingAnswer G (target s t τ) u (constraints c cuts u S) η r) :
    Reply G c cuts u S s t τ η r := by
  cases r with
  | inl X => exact Violation.separates G hu ht h
  | inr f =>
    obtain ⟨hf, ha⟩ := h
    refine ⟨hf, ?_, ha none⟩
    intro C hC
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
    exact ha (some i)

/-- A stop returns the current state with no positive residual.
An advance preserves the invariant and consumes one call. -/
def StepPost (a : IterationData ℝ n m) :
    Sum (IterationData ℝ n m) (IterationData ℝ n m) → Prop
  | .inl d => d = a ∧ ¬ 0 < a.model.remaining G c θ
  | .inr d => IterationInv G c cuts s t θ η d.model ∧ d.count = a.count + 1

-- Sketch: The box and residual scans evaluate the reference state
-- quantities. On a positive residual, the exact directed provider
-- solves the half-residual terminal demand and the advance is one
-- legal invariant-preserving transition.
theorem stepM_correct (hcall : call.Correct G cuts) {a : IterationData ℝ n m}
    (ha : IterationInv G c cuts s t θ η a.model)
    (hη : 0 < η) (hη1 : η ≤ 1) (hθ : η ≤ θ / 4) :
    ∃ out, evalExact (stepM G c s t θ η call a) = some out ∧
      StepPost G c cuts s t θ η a out := by
  let u := evalExact (boxM G c a.flow a.cut θ)
  have hu : u.model = a.model.box G c θ := boxM_eval G c a.flow a.cut θ
  let rem := a.model.remaining G c θ
  have hr : evalExact (residualM G u a.cut) = rem := by
    rw [residualM_eval, hu]
    rfl
  by_cases hp : 0 < rem
  · let τ := rem / 2
    have huv : u.model.Valid c := by rw [hu]; exact residualBox_valid G ha.feasible a.model.cut θ
    obtain ⟨r, he, hcert⟩ := hcall (target s t τ) u c a.cut η huv (target_zeroSum s t τ) hη hη1
    let next := evalExact (advanceM G a u τ r)
    have hn : next.model = a.model.advance G c θ (replyModel r) :=
      advanceM_eval G c θ a u τ hu rfl r
    have hreply := routingAnswer_reply G c cuts s t η u.model (cutSet a.cut)
      huv (show 0 < τ by dsimp [τ]; positivity) hcert
    have hre : Reply G c cuts (a.model.box G c θ) a.model.cut s t τ η (replyModel r) := by
      rw [hu] at hreply
      exact hreply
    have hInv : IterationInv G c cuts s t θ η next.model := by
      rw [hn]
      exact ha.advance hη.le hθ hre
    have hcount : next.count = a.count + 1 := by
      change next.model.count = a.model.count + 1
      rw [hn]
      cases r <;> rfl
    refine ⟨.inr next, ?_, hInv, hcount⟩
    unfold stepM
    rw [evalExact_bind]
    simp only [evalExact_bind]
    erw [hr]
    simp only [evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, not_le.mpr hp, decide_false,
      Bool.false_eq_true, if_false, Rat.cast_ofNat]
    erw [targetM_eval, he]
    rw [evalExact_bind]
    rfl
  · refine ⟨.inl a, ?_, rfl, hp⟩
    unfold stepM
    rw [evalExact_bind]
    simp only [evalExact_bind]
    erw [hr]
    simp only [evalExact_ask, evalOp, Rat.cast_zero, le_of_not_gt hp, decide_true, if_true, evalExact_pure]

-- Sketch: Induct on the remaining fuel. Zero fuel means the exact
-- count has reached N. An early stop similarly discharges the stopping
-- guard. Each advance preserves the invariant and subtracts one fuel.
theorem iterateM_correct (hcall : call.Correct G cuts) {δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hgap : ∀ e, 0 < c e → δ ≤ c e)
    (hθ : 0 < θ) (hη : 0 < η) (hη1 : η ≤ 1) (hθ' : η ≤ θ / 4)
    (hN : iterationBudget c θ δ ≤ N) (fuel : ℕ) (a : IterationData ℝ n m)
    (ha : IterationInv G c cuts s t θ η a.model) (hf : a.count + fuel = N) :
    ∃ d, evalExact (iterateM G c s t θ η call fuel a) = some d ∧
      IterationSuccess G c cuts s t θ η N d.model := by
  induction fuel generalizing a with
  | zero =>
    refine ⟨a, rfl, ha.finish hθ hδ hgap hη.le hN ?_ ?_⟩
    · change a.count ≤ N
      omega
    · intro hmore
      have hlt := hmore.1
      change a.count < N at hlt
      omega
  | succ fuel ih =>
    obtain ⟨out, he, ho⟩ := stepM_correct G c cuts s t θ η call hcall ha hη hη1 hθ'
    cases out with
    | inl d =>
      obtain ⟨heq, hdone⟩ := ho
      subst d
      refine ⟨a, ?_, ha.finish hθ hδ hgap hη.le hN ?_ (fun h => hdone h.2)⟩
      · rw [iterateM, evalExact_bind, he]
        rfl
      · change a.count ≤ N
        omega
    | inr d =>
      obtain ⟨hd, hn⟩ := ho
      obtain ⟨e, he', hs⟩ := ih d hd (by omega)
      refine ⟨e, ?_, hs⟩
      rw [iterateM, evalExact_bind, he]
      exact he'

-- Sketch: The initial mask represents the singleton source. Its
-- zero-flow state satisfies the reference initial invariant.
theorem initialData_model : (initialData (V := ℝ) (m := m) s 0).model = IterationState.initial (m := m) s := by
  unfold initialData IterationData.model IterationState.initial
  congr 1
  ext v
  simp [cutSet]

-- Sketch: Start the bounded represented iteration at the initial
-- invariant. The successful output has directional saturation and
-- the accumulated fixed-row accuracy for the final correction.
theorem iterationM_correct (hcall : call.Correct G cuts) {δ : ℝ} {N : ℕ}
    (hst : s ≠ t) (hc : ∀ e, 0 ≤ c e)
    (hδ : 0 < δ) (hgap : ∀ e, 0 < c e → δ ≤ c e)
    (hθ : 0 < θ) (hη : 0 < η) (hη1 : η ≤ 1) (hθ' : η ≤ θ / 4)
    (hN : iterationBudget c θ δ ≤ N) :
    ∃ d, evalExact (iterationM G c s t θ η call N) = some d ∧
      IterationSuccess G c cuts s t θ η N d.model := by
  let a := initialData (V := ℝ) (m := m) s 0
  have ha : IterationInv G c cuts s t θ η a.model := by
    rw [initialData_model]
    exact IterationInv.initial hc hst
  unfold iterationM
  rw [evalExact_bind]
  simp only [evalExact_ask, evalOp, Rat.cast_zero]
  exact iterateM_correct G c cuts s t θ η call hcall hδ hgap hθ hη hη1 hθ' hN N a ha (by simp [a, initialData])

end BlockFlow.Impl.Fair
