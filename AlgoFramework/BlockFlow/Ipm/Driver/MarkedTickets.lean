import BlockFlow.Ipm.Driver.Payload
import BlockFlow.Ipm.Driver.HierarchyOracle

/-!
# Conditional payloads at the actual public-depth trim

This is a mathematical distribution of inputs to the numerical
method. It uses the bounded oracle's failure marker and a canonical
enumeration for the analysis. The numerical method does not inspect
the marker's justification or the success proofs.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime BlockFlow.Gen

/-- A model enumeration when only the list of sets is known. -/
noncomputable def enumerate {n : ℕ} (cs : List (Finset (Fin n))) :=
  Vector.ofFn fun i : Fin cs.length => (cs.get i).toList

-- Sketch: Each enumerated index is the original cut with no repeats.
theorem enumerate_rows {n : ℕ} (cs : List (Finset (Fin n))) :
    Layout.Rows cs (enumerate cs) := by
  intro i
  simp [enumerate, Buckets.row, Finset.nodup_toList]

variable {q : ℝ} {L : ℕ} {δ : ℝ≥0∞} (oracle : BoundedOracle I d.R q L δ)
    (t : ℕ) {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)

/-- Tickets from the sparse oracle followed by independent solver attempts. -/
noncomputable def markedTickets : PMF (Option (Ticket ℝ)) :=
  let h := d.multipliers_ok hs
  let X := (trimState s (d.multipliers s)).X
  (oracle.draw X (d.inRange hs h)).bind fun
    | none => PMF.pure none
    | some reply =>
      let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
        d.singleton hs h reply.val oracle.quality_nonneg reply.property
      d.payloads c (enumerate c.cuts) t

-- Sketch: At a valid trim invoke the bounded oracle. For a successful
-- family the prepared trial distribution gives the conditional bound.
theorem marked_almost :
    Almost (d.markedTickets oracle t hs) (fun u =>
      d.Improved s (evalExact (improve d.context (view s) d.depth u)))
      (δ + ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  let h := d.multipliers_ok hs
  have hx := d.inRange hs h
  unfold markedTickets
  refine (oracle.almost _ hx).bind ?_
  rintro (_ | reply) _ hgood
  · exact False.elim (hgood rfl)
  · let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs h reply.val oracle.quality_nonneg reply.property
    exact d.payloads_almost c (enumerate c.cuts) hs rfl (enumerate_rows _) t

end BlockFlow.Ipm.Driver.LinearProblem
