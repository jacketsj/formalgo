import BlockFlow.Impl.Hierarchy.RationalHierarchyWidth
import BlockFlow.Impl.Level.RationalConcreteWidth

/-!
# Concrete hierarchy width on a common original capacity grid

Each represented prefix reuses the original capacities. Its row
layout therefore supplies a checked public level trace, using the
uniform concrete fair provider contract and public width polynomial.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Gen.IncidentPack

variable {n m D M B a q : ℕ}

/-- Sketch: The checked packed level applies at every represented
prefix, while the original capacity accessor and bounded prefix
length remain unchanged. Apply the finite prefix trace theorem. -/
theorem roundedBuilderRat_trace_checked (G : Digraph n m) (c : Fin m → ℚ)
    (hfair : Level.FairTraceAvailable B (gameExponent a) q)
    (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : M ≤ 2^q)
    (hn : n ≤ B) (hm : m ≤ B) :
    Level.WidthTrace (Level.hierarchyWidthPolynomial B (gameExponent a) q)
      (roundedBuilderRat G c B a) := by
  refine roundedBuilderRat_trace G c B a hn hm ?_
  intro s hL
  let d := (refinementDataPlan s).value
  exact Level.roundedPublicLevel_trace_checked (d.input (Incidence.make G) c) hfair
    (by rw [d.input_capacity]; exact hc) hD hDb hMb hn hm hL

end BlockFlow.Impl.Hierarchy
