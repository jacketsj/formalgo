import BlockFlow.Impl.Finite.OuterPointPublic
import BlockFlow.Impl.Finite.OuterThreshold
import Engine.MethodPostprocess

/-! A reusable physical-width boundary for the outer refinement
service. Both the input check and the result check are charged
integer passes. A failed input check stops before any expensive
refinement arithmetic. A rejected output retains all prior work. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine

/-- Check the actual returned point, retaining the incurred work
on both accepting and rejecting branches. -/
def guardPointOutput {n m J : ℕ} (W : ℕ)
    (z : FiniteMeter (Option (PointData n m J))) :
    FiniteMeter (Option (PointData n m J)) :=
  match z.value with
  | none => z
  | some p =>
    let ck := pointGuardPlan p W
    ⟨if ck.value then some p else none,z.work+⟨0,0,ck.cost⟩⟩

/-- Every present output of the guard fits the specified width. -/
-- Sketch: Inspect the actual optional result and the successful check.
theorem guardPointOutput_fits {n m J : ℕ} (W : ℕ)
    (z : FiniteMeter (Option (PointData n m J))) (p : PointData n m J)
    (h : (guardPointOutput W z).value=some p) : p.WordFits W := by
  unfold guardPointOutput at h
  cases hz : z.value with
  | none => simp [hz] at h
  | some q =>
    simp only [hz] at h
    split at h
    · rename_i hq
      simp only [Option.some.injEq] at h
      subst p
      exact (pointGuardPlan_value q W).mp hq
    · simp at h

/-- A represented point that fits the public width is retained. -/
-- Sketch: Its exact finite guard evaluates to true.
theorem guardPointOutput_valid {n m J : ℕ} (W : ℕ)
    (z : FiniteMeter (Option (PointData n m J))) (p : PointData n m J)
    (h : z.value=some p) (hp : p.WordFits W) : (guardPointOutput W z).value=some p := by
  unfold guardPointOutput
  rw [h]
  change (if (pointGuardPlan p W).value then some p else none)=some p
  rw [if_pos ((pointGuardPlan_value p W).mpr hp)]

/-- A single scan's actual integer allowance. -/
def pointGuardFee (n m J W : ℕ) : FiniteWork := ⟨0,0,2*W+17*(n+m+J)+10⟩

/-- Checking a result adds at most one guard fee. -/
-- Sketch: A missing point needs no scan; otherwise use the exact
-- check cost, regardless of the Boolean reply.
theorem guardPointOutput_work {n m J : ℕ} (W : ℕ)
    (z : FiniteMeter (Option (PointData n m J))) :
    (guardPointOutput W z).work ≤ z.work+pointGuardFee n m J W := by
  unfold guardPointOutput
  cases hz : z.value with
  | none =>
    have h := FiniteWork.add_le_add (FiniteWork.le_refl z.work)
      (FiniteWork.zero_le (pointGuardFee n m J W))
    rw [FiniteWork.add_zero] at h
    exact h
  | some p =>
    change z.work+⟨0,0,(pointGuardPlan p W).cost⟩ ≤ z.work+pointGuardFee n m J W
    rw [pointGuardPlan_cost]
    exact FiniteWork.le_refl _

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Install the physical width checks around an arbitrary numerical
provider. This keeps the same external request type and ordering. -/
def widthProvider (a g : ℕ) (call : P.FiniteProvider R) : P.FiniteProvider R :=
  fun F b S c q =>
    let W := pointBits a b.ell g
    let ck := pointGuardPlan q W
    if ck.value then
      (fun z => (guardPointOutput W z).prepend ⟨0,0,ck.cost⟩) <$> call F b S c q
    else pure ⟨none,⟨0,0,ck.cost⟩⟩

/-- The wrapped provider's bill adds two full scans to its
existing uniform work allowance. -/
def widthProviderBill (ell a g : ℕ) (B : FiniteWork) : FiniteWork :=
  let G := pointGuardFee P.n P.redEdges P.redEdges (pointBits a ell g)
  G+(B+G)

/-- The physical width guard does not change the probability
of successful valid refinements. The same conditional risk
bound therefore applies in the original finite controller. -/
-- Sketch: A valid trim's input passes. A successful output of
-- the original provider is live, hence also passes its guard.
theorem widthProvider_correct (hcap : ∀ e, 0 < P.cap e) (a g : ℕ)
    (call : P.FiniteProvider R) (provide : ∀ j, PMF (R j)) {risk : ℝ≥0∞}
    (hc : FiniteProvider.Correct P hcap a g call provide risk) :
    FiniteProvider.Correct P hcap a g (P.widthProvider a g call) provide risk := by
  intro F hF b hb S hS hW c q r hl hs ht
  let W := pointBits a b.ell g
  have hS0 : 0<S := (sharpGrid_pos P.decisionScale).trans_le hS
  have hq := P.trimmed_pointFits F hF hcap a g S b hb c q hs ht hS0 hW
  have hck := (pointGuardPlan_value q W).mpr hq
  unfold widthProvider
  dsimp only
  rw [if_pos hck,Method.interpret_pmf_map]
  apply Almost.map
  apply (hc F hF b hb S hS hW c q r hl hs ht).monoOn
  intro z _ hz
  obtain ⟨p,hp,hlive⟩ := hz
  have hfit := P.live_pointFits F hF hcap a g S b hb (FiniteCursor.advance P c r p) hlive hS0 hW
  exact ⟨p,guardPointOutput_valid W z p hp hfit,hlive⟩

/-- Every present result of the width-guarded provider fits the
same physical point bound, even on an inaccurate family or tape. -/
-- Sketch: The input failure returns none; a present result is
-- filtered by the checked output projection.
theorem widthProvider_fits (a g : ℕ) (call : P.FiniteProvider R)
    (F : ℕ) (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) :
    (P.widthProvider a g call F b S c q).Ensures (fun z =>
      ∀ p, z.value=some p → p.WordFits (pointBits a b.ell g)) := by
  unfold widthProvider
  dsimp only
  split
  · rw [Method.ensures_map]
    apply Method.any_reply
    intro z p hp
    exact guardPointOutput_fits _ z p hp
  · exact (Method.ensures_pure _ _).mpr (by intro p hp; cases hp)

/-- The guarded provider retains the original random digit bill. -/
-- Sketch: Both additional passes are pure deterministic plans.
theorem widthProvider_within (a g : ℕ) (call : P.FiniteProvider R)
    (F : ℕ) (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (price : Q → ℕ) (B : ℕ)
    (hc : (call F b S c q).Within price B) :
    (P.widthProvider a g call F b S c q).Within price B := by
  unfold widthProvider
  dsimp only
  split
  · exact hc.map _
  · exact Method.within_pure _ _

/-- On every path the wrapper pays at most two full checks in
addition to the original callback work. -/
-- Sketch: Compose the exact input fee, original call bound and
-- per-output guard bound, retaining all work upon rejection.
theorem widthProvider_bounded (a g : ℕ) (call : P.FiniteProvider R) (B : FiniteWork)
    (hc : FiniteProvider.Bounded P g call B) :
    FiniteProvider.Bounded P g (P.widthProvider a g call)
      (P.widthProviderBill (scaleBits P.decisionScale) a g B) := by
  intro F hF b hb S hS c q
  let W := pointBits a b.ell g
  let G := pointGuardFee P.n P.redEdges P.redEdges W
  have hck : (⟨0,0,(pointGuardPlan q W).cost⟩ : FiniteWork)=G := by
    rw [pointGuardPlan_cost]
    rfl
  unfold widthProvider widthProviderBill
  dsimp only
  rw [←hb.bits]
  split
  · rw [Method.ensures_map]
    refine (hc F hF b hb S hS c q).weaken ?_
    intro z hz
    change (⟨0,0,(pointGuardPlan q W).cost⟩ : FiniteWork)+(guardPointOutput W z).work ≤ G+(B+G)
    rw [hck]
    exact FiniteWork.add_le_add (FiniteWork.le_refl G)
      (FiniteWork.le_trans (guardPointOutput_work W z)
        (FiniteWork.add_le_add hz (FiniteWork.le_refl G)))
  · apply (Method.ensures_pure _ _).mpr
    change (⟨0,0,(pointGuardPlan q W).cost⟩ : FiniteWork) ≤ G+(B+G)
    rw [hck]
    have h := FiniteWork.add_le_add (FiniteWork.le_refl G) (FiniteWork.zero_le (B+G))
    rw [FiniteWork.add_zero] at h
    exact h

end BlockFlow.MaxFlow.Input
