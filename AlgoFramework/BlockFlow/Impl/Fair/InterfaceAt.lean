import BlockFlow.Impl.Fair.Interface

/-!
# Accuracy-specific residual-call contract

A finite scalar method receives an explicit iteration allowance.
It guarantees one fixed accuracy when that allowance is sufficient.
The outer iteration and correction separately use fixed accuracies.
A mathematical extension at other accuracies lets the existing
uniform-provider proof apply to the actual fixed-accuracy method.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords BlockFlow.Approx.Fair Finset

variable {n m : ℕ}

/-- Exact-linked provider contract at one fixed accuracy. -/
def RouteCall.CorrectAt (G : Digraph n m) (cuts : List (Finset (Fin n)))
    (call : RouteCall ℝ n m) (η : ℝ) : Prop :=
  ∀ (b : Fin n → ℝ) (u : BoxData ℝ m) (c : Fin m → ℝ) (S : Vector Bool n),
    u.model.Valid c → ZeroSum b → 0 < η → η ≤ 1 →
    ∃ out, evalExact (call b u c S η) = some out ∧
      RoutingAnswer G b u.model (constraints c cuts u.model (cutSet S))
        η (replyModel out)

-- Sketch: A uniform provider is valid at each individual accuracy.
theorem RouteCall.Correct.at {G : Digraph n m} {cuts : List (Finset (Fin n))}
    {call : RouteCall ℝ n m} (h : call.Correct G cuts) (η : ℝ) :
    call.CorrectAt G cuts η :=
  fun b u c S hu hb hη hη1 => h b u c S η hu hb hη hη1

/-- Mathematical relation between a cut/flow reply and represented data. -/
def representReply (r : Finset (Fin n) ⊕ (Fin m → ℝ)) :
    Vector Bool n ⊕ (Fin m → ℝ) :=
  r.map (fun X => Vector.ofFn fun v => decide (v ∈ X)) id

-- Sketch: The cut mask's finset is the original cut, and the flow
-- map is the identity.
theorem replyModel_representReply (r : Finset (Fin n) ⊕ (Fin m → ℝ)) :
    replyModel (representReply r) = r := by
  cases r with
  | inl X =>
    change Sum.inl (cutSet (Vector.ofFn (fun v => decide (v ∈ X)))) = Sum.inl X
    congr 1
    ext v
    simp [cutSet]
  | inr f => rfl

/-- Mathematical extension of an actual fixed-accuracy method. The
extension is used only to transport correctness through the earlier
uniform proof; actual method calls use the supplied provider. -/
noncomputable def RouteCall.extendAt (G : Digraph n m) (cuts : List (Finset (Fin n)))
    (call : RouteCall ℝ n m) (η : ℝ) : RouteCall ℝ n m :=
  fun b u c S ζ => if ζ = η then call b u c S ζ else
    pure (some (representReply (routeOrCut G b u.model (constraints c cuts u.model (cutSet S)) ζ)))

-- Sketch: At the fixed accuracy the extension asks precisely the
-- original opaque method's questions.
theorem RouteCall.extendAt_apply (G : Digraph n m) (cuts : List (Finset (Fin n)))
    (call : RouteCall ℝ n m) (η : ℝ) (b : Fin n → ℝ) (u : BoxData ℝ m)
    (c : Fin m → ℝ) (S : Vector Bool n) :
    call.extendAt G cuts η b u c S η = call b u c S η := by
  simp [RouteCall.extendAt]

-- Sketch: At the fixed accuracy use the actual provider contract.
-- At every other accuracy the mathematical reference theorem applies.
theorem RouteCall.extendAt_correct {G : Digraph n m} {cuts : List (Finset (Fin n))}
    {call : RouteCall ℝ n m} {η : ℝ} (h : call.CorrectAt G cuts η) :
    (call.extendAt G cuts η).Correct G cuts := by
  intro b u c S ζ hu hb hζ hζ1
  by_cases he : ζ = η
  · subst ζ
    rw [RouteCall.extendAt_apply]
    exact h b u c S hu hb hζ hζ1
  · let rows := constraints c cuts u.model (cutSet S)
    let r := routeOrCut G b u.model rows ζ
    refine ⟨representReply r, ?_, ?_⟩
    · simp [RouteCall.extendAt, he, r, rows, evalExact_pure]
    · rw [replyModel_representReply]
      exact routeOrCut_correct G b u.model rows hu hb (fun i e => by
        cases i
        · exact le_rfl
        · exact hu.width_le e) hζ hζ1

end BlockFlow.Impl.Fair
