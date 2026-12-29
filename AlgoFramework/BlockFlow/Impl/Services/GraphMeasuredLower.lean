import BlockFlow.Impl.Services.GraphStructuralPolylog
import BlockFlow.Impl.Services.MeasuredLink

/-!
# Measured graph-channel installation

The restricted service preserves the structural charge of every
hierarchy request, including rejected shapes. It expands sign tapes
through the same individual-bit channel. The tape record materializing
passes were included in the node charge. The numerical operations,
settings and independent solver bits are supplied by their usual
handlers; this meter isolates the graph channel's share.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V]

/-- Charge the shape guard for every cut request, in addition to
the complete graph-channel charge when the guard succeeds. -/
def graphLowerCoefficient (a B : ℕ) : ℕ := graphStructuralCoefficient a B + 4

-- Sketch: Adding the shape-guard price preserves the polynomial form.
theorem graphLowerCoefficient_polylog (a : ℕ) : Polylog (graphLowerCoefficient a) :=
  (graphStructuralCoefficient_polylog a).add (PolynomialIn.const _ 4)

/-- Lower a request and retain the graph channel's actual charge. -/
def graphMeasuredLower (a : ℕ) (f : Controls V) (t : Scope) :
    ∀ q : Sampling.Ask V, Method (Reply V) (Sampling.Answer V q × ℕ)
  | .op q => do
    let out ← scalar q
    pure (out, 0)
  | .settings x => do
    let out ← (f x).link scalar
    pure (out, 0)
  | .bit => do
    let out ← bit
    pure (out, 0)
  | .cuts r =>
    if t.matchesRequest r then do
      let out ← (fullMeasuredGraphM a r).link hierarchy
      pure (out.1, out.2 + 4)
    else pure (none, 4)

-- Sketch: Non-graph handlers return their original replies.
-- A legal graph request erases its full measured graph and links
-- the same scalar and sign-tape channels.
theorem graphMeasuredLower_value (a : ℕ) (f : Controls V) (t : Scope) (q : Sampling.Ask V) :
    Prod.fst <$> graphMeasuredLower a f t q =
      ((withEagerHierarchy a f).restrict t).lower q := by
  cases q with
  | op q => rfl
  | settings x =>
    change Prod.fst <$> ((f x).link scalar >>= fun y => pure (y, 0)) = (f x).link scalar
    simp only [← bind_pure_comp, bind_assoc, pure_bind, bind_pure]
  | bit => rfl
  | cuts r =>
    simp only [graphMeasuredLower, Program.lower, Program.restrict, withEagerHierarchy]
    split
    · rw [← bind_pure_comp, bind_assoc]
      simp only [pure_bind]
      rw [bind_pure_comp, Method.map_link]
      rfl
    · rfl

-- Sketch: On an accepted graph request the three shape fields match
-- the scope. Its measured charge has the uniform graph bound; add
-- the four-unit shape guard. Every other handler has zero graph fee.
theorem graphMeasuredLower_work (a : ℕ) (f : Controls V) (t : Scope) (hCost : ℕ)
    (q : Sampling.Ask V) :
    (graphMeasuredLower a f t q).Ensures (fun out =>
      out.2 ≤ Sampling.fee hCost (t.graphFee (graphLowerCoefficient a)) 0 q) := by
  cases q with
  | op q => exact fun _ => Nat.zero_le _
  | settings x =>
    change ((f x).link scalar >>= fun y => pure (y, 0)).Ensures _
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro out
    exact (Method.ensures_pure _ _).mpr (Nat.zero_le _)
  | bit => exact fun _ => Nat.zero_le _
  | cuts r =>
    simp only [graphMeasuredLower]
    split
    · rename_i h
      have hh : r.n = t.n ∧ r.m = t.m ∧ r.ell = t.ell := by
        simpa [Scope.matchesRequest] using h
      rw [Method.ensures_bind]
      refine ((fullMeasuredGraphM_work a r).link _).weaken ?_
      intro out hout
      change out.2 ≤ graphStructuralCoefficient a (Online.bound r.ell) * (1 + r.n + 5 * r.m) at hout
      have he : graphStructuralCoefficient a (Online.bound r.ell) * (1 + r.n + 5 * r.m) =
          graphStructuralCoefficient a (Online.bound t.ell) * (1 + t.n + 5 * t.m) := by
        rw [hh.1, hh.2.1, hh.2.2]
      rw [he] at hout
      apply (Method.ensures_pure _ _).mpr
      let w := 1 + t.n + 5 * t.m
      let C := graphStructuralCoefficient a (Online.bound t.ell)
      have hw : 1 ≤ w := by unfold w; omega
      change out.2 ≤ C * w at hout
      change out.2 + 4 ≤ t.graphFee (graphLowerCoefficient a)
      unfold Scope.graphFee graphLowerCoefficient
      rw [show 1 + (t.n + t.m) + 2 * (t.m + t.m) = w by unfold w; omega]
      change _ ≤ 1 + (t.m + t.m) + (C + 4) * w
      rw [Nat.add_mul]
      have h4 : 4 ≤ 4 * w := by omega
      omega
    · apply (Method.ensures_pure _ _).mpr
      change 4 ≤ t.graphFee (graphLowerCoefficient a)
      unfold Scope.graphFee graphLowerCoefficient
      rw [Nat.add_mul]
      omega

end BlockFlow.Impl.Services
