import BlockFlow.Impl.Level.RationalDriverWidth
import BlockFlow.Impl.Level.RationalConstantsWidth
import BlockFlow.Impl.Level.RoundedPublicLevel

/-!
# Width transfer through public level setup

The integer plans determine the exact public constants and grid.
The numerical injections return those constants. A trace for its
actual packed node callback then proves the complete level trace.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Fair BlockFlow.Approx.Level

variable {n m L W : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

-- Sketch: The four scalar injections return their exact public
-- constant values and assemble a record with those fields.
theorem constantsM_ratValue (T D L : ℕ) :
    evalRat (constantsM (V := ℚ) T D L) = some (rationalConstants T D L) := by
  unfold constantsM
  simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure]

-- Sketch: The public constant computation is bounded, and its
-- exact result instantiates the checked packed callback.
theorem roundedPublicLevel_trace (x : Input ℚ G cuts L) (B r : ℕ)
    (hW : constantBits (levelCountsPlan n m B r).value.rounds
      (levelCountsPlan n m B r).value.depth L ≤ W)
    (hnode :
      let T := (levelCountsPlan n m B r).value.rounds
      let depth := (levelCountsPlan n m B r).value.depth
      let c := rationalConstants T depth L
      PreparedTrace x (roundedConcreteNode c.φ c.ε T
        (fun a => pure (gridFloorRat (cmgGrid B r T) a))
        (hierarchyProviders B r c.ε c.roundQ c.repairQ)) W) :
    WidthTrace W (roundedPublicLevelM (fun D a => pure (gridFloorRat D a)) x B r) := by
  unfold roundedPublicLevelM
  let counts := (levelCountsPlan n m B r).value
  let c := rationalConstants counts.rounds counts.depth L
  have hpost : RatPost (constantsM (V := ℚ) counts.rounds counts.depth L) (fun x => x = c) := by
    intro out ho
    rw [constantsM_ratValue] at ho
    exact (Option.some.inj ho).symm
  refine (WidthTrace.lift (ratWidthTrace_mono (constantsM_bound counts.rounds counts.depth L).1 hW)).bind
    (RationalPost.lift hpost) fun c' hc' => ?_
  subst c'
  rw [hierarchyProviderPlan_value]
  exact levelM_trace x _ hnode counts.depth

end BlockFlow.Impl.Level
