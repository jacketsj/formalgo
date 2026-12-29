import BlockFlow.MaxFlow.Driver.Runtime
import BlockFlow.Impl.Layout.IndexPlan

/-!
# Charged static context for the reduced numerical driver

The singleton reduction fixes both group and block indices to identity.
The prepared base scalar views are attached to the actual charged
incidence/group/index construction. The scalar query method remains
the existing staticM.
-/

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Impl.Runtime

variable (P : Input)

/-- Attach the existing base to the explicitly charged static indexes. -/
def staticContextPlan {V : Type}
    (b : Layout.Base V P.n P.redEdges P.redEdges P.redEdges) :
    Charged (Context V P.n P.redEdges P.redEdges P.redEdges) :=
  (Layout.indexPlan b.tail b.head id id Function.surjective_id).thenDo fun i =>
    Charged.pay 1 ⟨b, i⟩

/-- The charged context value is the original numerical context. -/
-- Sketch: Substitute the exact charged index-plan value.
theorem staticContextPlan_value {V : Type}
    (b : Layout.Base V P.n P.redEdges P.redEdges P.redEdges) :
    (P.staticContextPlan b).value = P.staticContext b := by
  simp only [staticContextPlan, Charged.thenDo_value, Charged.pay_value,
    Layout.indexPlan_value, staticContext]

/-- The entire static index setup is linear in the reduced vertex
and edge counts, including both group and inverse tables. -/
-- Sketch: All three original edge, group and block counts coincide.
theorem staticContextPlan_cost {V : Type}
    (b : Layout.Base V P.n P.redEdges P.redEdges P.redEdges) :
    (P.staticContextPlan b).cost ≤ P.n + 44 * P.redEdges + 6 := by
  have h := Layout.indexPlan_cost b.tail b.head
    (id : Fin P.redEdges → Fin P.redEdges) id Function.surjective_id
  simp only [staticContextPlan, Charged.thenDo_cost, Charged.pay_cost]
  omega

end BlockFlow.MaxFlow.Input
