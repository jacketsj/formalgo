import BlockFlow.Impl.Fair.GridMean
import BlockFlow.Impl.Fair.Routing

/-!
# Public flow grid for directed residual calls

The flow grid depends only on the input box grid and the prescribed
iteration count. Row-specific inverses, demand denominators and
weight growth have no effect on the output grid.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

def Routes (p : RouteCall ℚ n m) (k : ℕ) : Prop :=
  ∀ {D} b {u} c S η, BoxOn D u →
    RatPost (p b u c S η) (fun y => ∀ f, y = some (.inr f) → On (D * rounds k) f)

theorem routing (G : Digraph n m) (d : RowData n m L) (k : ℕ) :
    Routes (routingM G d k) k := by
  intro D b u c S η hu
  unfold routingM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  refine RatPost.next fun o => RatPost.next fun t => RatPost.next fun a => ?_
  refine RatPost.next fun _ => RatPost.next fun ρ => RatPost.next fun _ => ?_
  refine RatPost.next fun v => ?_
  let ext := d.extend G S
  refine (solve G ext ext.members hu b o ρ v k).bind fun y hy => ?_
  exact RatPost.pure (by simpa using hy)

end BlockFlow.Impl.Fair.Grid
