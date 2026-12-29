import BlockFlow.MaxFlow.Driver.BoundaryMeasure
import BlockFlow.MaxFlow.Driver.StaticIndexPlan
import BlockFlow.Impl.Online.RefineMeasured

/-!
# Measured live stage action

At a boundary, retain the actual grid and stage-change meter.
A live refinement constructs the static base and its charged index
tables once, then runs the measured trim, ticket service and capped
numerical solver. The static singleton index identities and sparse
volume bounds hold on arbitrary scalar replies.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.Runtime BlockFlow.Ipm.Driver
open BlockFlow.Impl.Services BlockFlow.Impl.Settings

variable (P : Input) {V : Type} [Inhabited V]

-- Sketch: All static numerical gathers retain the identity
-- group and block maps, independently of opaque replies.
theorem staticM_identity (b : P.Setup) :
    (P.staticM (V := V) b).Ensures (fun d => d.group = id ∧ d.block = id) := by
  unfold staticM
  simp only [Method.ensures_bind, Method.ensures_pure]
  repeat' (apply Method.any_reply; intro _)
  simp

-- Sketch: The charged context has precisely the actual indexed
-- layout with singleton groups and blocks. Apply its sparse theorem.
theorem staticContextPlan_sparse (d : Layout.Base V P.n P.redEdges P.redEdges P.redEdges)
    (hg : d.group = id) (hb : d.block = id) :
    (P.staticContextPlan d).value.Sparse := by
  rcases d with ⟨tail, head, group, block, coeff, w, demand, cap⟩
  change group = id at hg
  change block = id at hb
  subst group
  subst block
  rw [P.staticContextPlan_value]
  exact context_sparse _ Function.surjective_id

/-- Fixed local static scalar-array and control allowance. -/
def staticScanBill : ℕ := 32 * (P.n + P.redEdges + 1)

/-- Actual measured step inside a seeded threshold controller. -/
def onlineMeasuredStep (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (orig : Euler.Input P.n P.m) (F : ℕ) (b : P.Setup)
    (s : Cursor V P.n P.redEdges P.redEdges) :
    Method (Services.Reply V) (Charged (MoveOut V P.Answer P.n P.redEdges P.redEdges)) := do
  match s.left with
  | 0 => (P.boundaryMeasured orig b s.phase s.frame).link Services.scalar
  | r + 1 =>
    let d ← (P.staticM b).link Services.scalar
    let plan := P.staticContextPlan d
    let out ← Online.refineMeasured plan.value s.frame a limit t hCost
      (P.dispatchFee k b.ell) b.ell (r + 1)
    let bill := P.staticScanBill + plan.cost + out.cost + 4
    match out.value with
    | none => pure ⟨.inr none, bill⟩
    | some pt => pure ⟨.inl ⟨s.phase, r, {s.frame with point := pt}⟩, bill⟩

-- Sketch: At a boundary erase its actual grid meter and forward
-- scalar calls. At a live refinement erase the charged context and
-- measured numerical action, retaining exactly the same next frame.
theorem onlineMeasuredStep_value (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (orig : Euler.Input P.n P.m) (F : ℕ) (b : P.Setup)
    (s : Cursor V P.n P.redEdges P.redEdges) :
    Charged.value <$> P.onlineMeasuredStep a limit t hCost k orig F b s =
      ((P.onlineStep hCost k orig F b s).link (Sampling.lower a limit)).link
        ((withEagerHierarchy a (settingsM a)).restrict t).lower := by
  rcases s with ⟨phase, _ | r, f⟩
  · simp only [onlineMeasuredStep, onlineStep, Online.scalar_installed, Method.map_link]
    rw [P.boundaryMeasured_value orig b]
  · simp only [onlineMeasuredStep, onlineStep, onlineImprove, Method.link_bind,
      Online.scalar_installed, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => (P.staticM b).link Services.scalar >>= h)
    funext d
    rw [P.staticContextPlan_value]
    change _ = ((((Online.refineM (P.staticContext d) f hCost (P.dispatchFee k b.ell)
      b.ell (r + 1)).link (Sampling.lower a limit)).link
      ((withEagerHierarchy a (settingsM a)).restrict t).lower) >>= _)
    rw [← Online.refineMeasured_erase]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    apply congrArg (fun h => Online.refineMeasured (P.staticContext d) f a limit t hCost
      (P.dispatchFee k b.ell) b.ell (r + 1) >>= h)
    funext out
    cases hv : out.value <;> rfl

/-- Uniform structural allowance for one stage move, regardless
of the active refinement countdown or previous scalar outcomes. -/
def onlineMeasuredStepFee (a limit : ℕ) (t : Scope) (k ell : ℕ) : ℕ :=
  P.staticScanBill + (P.n + 44 * P.redEdges + 6) +
    Online.refineMeasuredFee a limit t P.n P.redEdges (P.dispatchFee k ell) ell + 4 +
    P.boundaryStructuralFee ell

-- Sketch: The static index identities certify the actual sparse
-- local context, so the measured numerical action fits the stated
-- allowance. A boundary fits the additional boundary allowance.
theorem onlineMeasuredStep_work (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (orig : Euler.Input P.n P.m) (F : ℕ) (b : P.Setup)
    (s : Cursor V P.n P.redEdges P.redEdges) (hc : 1 ≤ hCost)
    (he : 1 ≤ t.ell) (hm : 0 < t.m) :
    (P.onlineMeasuredStep a limit t hCost k orig F b s).Ensures (fun out =>
      out.cost ≤ P.onlineMeasuredStepFee a limit t k b.ell) := by
  rcases s with ⟨phase, _ | r, f⟩
  · simp only [onlineMeasuredStep]
    exact ((P.boundaryMeasured_work orig b phase f).link _).weaken
      (fun _ h => h.trans (Nat.le_add_left _ _))
  · simp only [onlineMeasuredStep, Method.ensures_bind]
    refine ((P.staticM_identity b).link Services.scalar).weaken ?_
    intro d hd
    let plan := P.staticContextPlan d
    have hs := P.staticContextPlan_sparse d hd.1 hd.2
    have hp := P.staticContextPlan_cost d
    refine (Online.refineMeasured_cost plan.value f a limit t hCost
      (P.dispatchFee k b.ell) b.ell (r + 1) hc hs he hm).weaken ?_
    intro out hout
    have h : P.staticScanBill + plan.cost + out.cost + 4 ≤
        P.onlineMeasuredStepFee a limit t k b.ell := by
      unfold onlineMeasuredStepFee
      change plan.cost ≤ _ at hp
      omega
    cases hv : out.value <;> exact h

end BlockFlow.MaxFlow.Input
