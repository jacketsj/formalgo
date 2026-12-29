import BlockFlow.Impl.Fair.RationalMWU
import BlockFlow.Impl.Fair.RationalNormalize
import BlockFlow.Impl.Fair.Routing

/-!
# Directed fair routing over finite scalars

The call lifts a common capacity vector and one box-width row to
the extended family. The mask, iteration count and all list orders
are shared between the two executions.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

def Routes (p : RouteCall ℚ n m) (q : RouteCall ℝ n m) : Prop :=
  ∀ b u c S η, Mapped (Option.map (Sum.map id (tableMap real))) (p b u c S η)
    (q (tableMap real b) (box u) (tableMap real c) S (real η))

theorem width (u : BoxData ℚ m) (t : ℚ) :
    Mapped (tableMap real) (widthM u t) (widthM (box u) (real t)) :=
  gatherReal fun e => (add (u.fwd e) (u.back e)).bind fun s => div s t

theorem extendCaps (w c : Fin m → ℚ) :
    tableMap (tableMap real) (Fin.cases w (fun _ : Fin L => c)) =
      Fin.cases (tableMap real w) (fun _ : Fin L => tableMap real c) := by
  funext i
  cases i using Fin.cases <;> rfl

-- Sketch: Compute exactly the same extension and members, then
-- apply the row normalization and full multiplicative-weights links.
theorem routing (G : Digraph n m) (d : RowData n m L) (k : ℕ) :
    Routes (routingM G d k) (routingM G d k) := by
  intro b u c S η
  unfold routingM
  refine (const 0).bind fun z => ?_
  refine (const 1).bind fun o => ?_
  refine (const 2).bind fun t => ?_
  refine (const 3).bind fun s => ?_
  refine (const 36).bind fun h => ?_
  refine (div η h).bind fun ρ => ?_
  refine (width u t).bind fun w => ?_
  let ext := d.extend G S
  have he := inverses ext z o s b (Fin.cases w (fun _ : Fin L => c))
  rw [extendCaps] at he
  refine he.bind fun v => ?_
  refine (solve G ext ext.members u b z o ρ v k).bind fun out => ?_
  exact Mapped.pure _

end BlockFlow.Impl.Fair.Rational
