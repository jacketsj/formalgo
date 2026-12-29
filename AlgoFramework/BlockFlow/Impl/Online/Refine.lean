import BlockFlow.Impl.Online.Service
import BlockFlow.Impl.Runtime.Capped

/-!
# A single online refinement

The new service receives the split capacities immediately after
the numerical adjustment. Only that one service reply is consumed
by the guarded solver. The trim is executed once.
-/

namespace BlockFlow.Impl.Online

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime

variable {V : Type} [Inhabited V] {n m : ℕ}

variable (b : Context V n m m m) (f : Stage.Frame V n m m)

/-- Use the adjusted flows and slacks as the two split edge arrays. -/
def request (ell left : ℕ) : Request V :=
  ⟨n, m, ⟨b.base.tail, b.base.head⟩, Fin.addCases f.point.1 f.point.2.1, ell, left⟩

/-- Use the same guard as the tape-driven computation. -/
def afterTrim (hCost budget : ℕ) (u : Option (Ticket V)) :
    Method (OpRet V) (Option (IpmPoint V n m m)) :=
  match u with
  | none => pure none
  | some a => Method.budgeted (opFee hCost) budget none (dispatch b f a)

/-- Request the hierarchy and settings conditionally on the current trim. -/
def refineM (hCost budget ell left : ℕ) : Method (Reply V) (Option (IpmPoint V n m m)) := do
  let lam ← (trimLamM (trimInput b f) (75 * ell)).link scalar
  let g ← (adjust b f lam).link scalar
  let u ← Method.ask (R := Reply V) (.inr (request b g ell left))
  (afterTrim b g hCost budget u).link scalar

-- Sketch: Add one external service charge to the two scans and
-- the guarded dispatch fee. No certificate is needed for this sum.
theorem refineM_within (hCost budget ell left c : ℕ) :
    (refineM b f hCost budget ell left).Within (price hCost c)
      (20 * (m + 1) + 20 * (75 * ell + 2) * ∑ j, (((trimInput b f).members j).length + 1)
        + (1 + m * 4 + (c + budget))) := by
  unfold refineM
  refine (scalar_within c (trimLamM_within _ _ _)).bind fun lam => ?_
  refine (scalar_within c (adjust_within _ _ lam _)).bind fun g => ?_
  refine (Method.within_ask _ _).bind (m := budget) fun u => ?_
  apply scalar_within
  change Option (Ticket V) at u
  cases u with
  | none => exact Method.within_pure _ _
  | some a => exact Method.budgeted_within _ _ _ _

variable (d : Context ℝ n m m m) (x : Stage.Frame ℝ n m m)

/-- Explicit request produced by the deterministic prefix of the step. -/
noncomputable def current (ell left : ℕ) :=
  let lam := evalExact (trimLamM (trimInput d x) (75 * ell))
  request d (evalExact (adjust d x lam)) ell left

-- Sketch: The scalar prefix has a point-mass law. After the fresh
-- service draw, the suffix is the original deterministic dispatch.
theorem refineM_law (draw : Request ℝ → PMF (Option (Ticket ℝ))) (hCost budget ell left : ℕ) :
    (refineM d x hCost budget ell left).interpret (provide draw) =
      (draw (current d x ell left)).map fun t =>
        evalExact (limited d x hCost budget (75 * ell) t) := by
  have he (r : Request ℝ) :
      (Method.ask (R := Reply ℝ) (.inr r)).interpret (provide draw) = draw r :=
    Method.interpret_ask _ _
  simp only [refineM, Method.interpret_bind, scalar_law, he, limited, evalExact_bind]
  simp only [bind, PMF.pure_bind, PMF.map]
  rfl

end BlockFlow.Impl.Online
