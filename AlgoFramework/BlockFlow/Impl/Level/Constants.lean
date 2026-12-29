import BlockFlow.Impl.Level.Counts
import BlockFlow.Impl.Fair.LevelProvider

/-!
# Public rational constants for the opaque level

The prescribed tolerances and quality coefficients depend only on the
integer round/depth counts and the prefix length. Compute these public
rational constants and inject the four needed numerical values through
the scalar service. No capacity-dependent arithmetic is performed
outside that service.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level

/-- The four numerical inputs of a concrete represented level. -/
structure Constants (V : Type) where
  φ : V
  ε : V
  roundQ : V
  repairQ : V

/-- Public rational expressions prescribed by the level parameters. -/
def rationalConstants (T D L : ℕ) : Constants ℚ :=
  let φ : ℚ := 1 / (208 * ((D : ℚ) + 1) * T)
  let ε : ℚ := 1 / (18 * (T : ℚ) ^ 2)
  let γ := ε * φ / 2
  let K : ℚ := 4 * T + 1
  let mixCost := 2 + (1 + 24 * φ) * (2 * T / φ)
  let α := max 1 (D * mixCost)
  let β := max 1 (2 * D * K)
  let βRound := max 1 ((14 * φ + γ) * (2 * D * K + 2))
  let βRepair := max 1 (2 * T + (26 * φ * T + 13 * φ + γ) * (2 * D * K + 2))
  let quality (b : ℚ) := 1 + (1 + 2 * b + 2 * γ) * (16 * (L : ℚ) ^ 2 * α * β + 1) / γ
  ⟨φ, ε, quality βRound, quality βRepair⟩

/-- Inject the shared public constants in four scalar requests. -/
def constantsM {V : Type} (T D L : ℕ) : Method (OpRet V) (Constants V) := do
  let c := rationalConstants T D L
  let φ ← Method.ask (R := OpRet V) (.const c.φ)
  let ε ← Method.ask (R := OpRet V) (.const c.ε)
  let qRound ← Method.ask (R := OpRet V) (.const c.roundQ)
  let qRepair ← Method.ask (R := OpRet V) (.const c.repairQ)
  pure ⟨φ, ε, qRound, qRepair⟩

-- Sketch: Each of the four constant injections costs one request.
theorem constantsM_within {V : Type} (T D L hCost : ℕ) :
    (constantsM (V := V) T D L).Within (opFee hCost) 4 := by
  unfold constantsM
  exact (Method.within_ask _ _).bind (m := 3) fun _ =>
    (Method.within_ask _ _).bind (m := 2) fun _ =>
      (Method.within_ask _ _).bind (m := 1) fun _ =>
        (Method.within_ask _ _).bind (m := 0) fun _ => Method.within_pure _ _

variable {n m : ℕ} {G : BlockFlow.Digraph n m} {c : Fin m → ℝ}

/- Sketch: Rational-to-real casting commutes with each operation
and maximum in the explicit public expressions. -/
theorem constantsM_eval (p : Params G c) (L : ℕ) :
    evalExact (constantsM (V := ℝ) p.T p.depth L) =
      ⟨p.φ, p.ε, p.auxQuality L p.α p.β p.roundβ, p.auxQuality L p.α p.β p.repairβ⟩ := by
  unfold constantsM
  simp only [evalExact_bind, evalExact_ask, evalExact_pure, evalOp]
  unfold rationalConstants Params.auxQuality Params.roundβ Params.repairβ
    Params.α Params.β Params.mixCost Params.K Params.γ Params.ε Params.φ CMGContext.ε
  push_cast
  rfl

end BlockFlow.Impl.Level
