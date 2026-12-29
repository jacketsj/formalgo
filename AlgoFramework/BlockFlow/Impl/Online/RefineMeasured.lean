import BlockFlow.Impl.Online.Refine
import BlockFlow.Impl.Runtime.LimitedWork
import BlockFlow.Impl.Services.RuntimeReady
import BlockFlow.Impl.Services.TicketMeasureWork

/-!
# Fully measured live numerical refinement

Execute the actual typed sparse trim and adjustment before
requesting a fresh measured hierarchy/settings/tape ticket. The
same represented ticket then enters the capped measured runtime
dispatch. All service charges, including rejected ticket branches
and numerical aborts, are retained in the returned meter.
-/

namespace BlockFlow.Impl.Online

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime BlockFlow.Approx.Level
open BlockFlow.Impl.Services BlockFlow.Impl.Settings

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Structural allowance for a live refinement: trim, ticket,
paid-prefix numerical dispatch, and constant branch work. -/
def refineMeasuredFee (a limit : ℕ) (scope : Services.Scope)
    (n m budget ell : ℕ) : ℕ :=
  trimWorkFee m m (75*ell) + ticketStructuralFee a limit scope +
    dispatchWorkFee n m m m (levelCountBound (bound ell))
      (levelCountBound (bound ell)*(n+m)) ((a+15)*ell) budget + 4

/-- One actual measured online improvement on its trimmed capacities. -/
def refineMeasured (b : Context V n m m m) (f : Stage.Frame V n m m)
    (a limit : ℕ) (scope : Services.Scope) (hCost budget ell left : ℕ) :
    Method (Services.Reply V) (Charged (Option (IpmPoint V n m m))) := do
  let lam ← (trimLamWork (trimInput b f) (75*ell)).link Services.scalar
  let g ← (adjustWork b f lam.value).link Services.scalar
  let u ← ticketMeasuredM a limit scope (request b g.value ell left)
  match u.1 with
  | none => pure (Charged.pay (lam.cost+g.cost+u.2+3) none)
  | some t =>
    let z ← (dispatchWork b g.value hCost budget (levelCountBound (bound ell)) t).link Services.scalar
    pure ⟨z.value,lam.cost+g.cost+u.2+z.cost+4⟩

/-- Scalar forwarding through the installed sampling and service
reductions is the same direct scalar reduction. -/
-- Sketch: Compose the three reductions and inspect a scalar query.
theorem scalar_installed {A : Type} (p : Method (OpRet V) A)
    (a limit : ℕ) (scope : Services.Scope) :
    (((p.link Online.scalar).link (Sampling.lower a limit)).link
      ((withEagerHierarchy a (settingsM a)).restrict scope).lower) =
      p.link Services.scalar := by
  rw [Method.link_link, Method.link_link]
  congr 1

/-- Erasure preserves the existing installed online refinement
exactly, including the original request after the actual trim. -/
-- Sketch: Substitute the measured scalar prefix and request
-- service values, then the measured capped dispatch.
theorem refineMeasured_erase (b : Context V n m m m) (f : Stage.Frame V n m m)
    (a limit : ℕ) (scope : Services.Scope) (hCost budget ell left : ℕ) :
    Charged.value <$> refineMeasured b f a limit scope hCost budget ell left =
      ((refineM b f hCost budget ell left).link (Sampling.lower a limit)).link
        ((withEagerHierarchy a (settingsM a)).restrict scope).lower := by
  simp only [refineM, Method.link_bind, scalar_installed, Method.link_ask]
  rw [← trimLamWork_erase, ← Method.map_link]
  simp only [refineMeasured, ←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext lam
  rw [← adjustWork_erase, ← Method.map_link]
  simp only [←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext g
  change _ = (((Sampling.supply a limit (request b g.value ell left)).link
    ((withEagerHierarchy a (settingsM a)).restrict scope).lower) >>= _)
  rw [← ticketMeasuredM_value]
  simp only [←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext u
  cases hu : u.1 with
  | none => rfl
  | some t =>
    dsimp only [afterTrim]
    rw [← dispatchWork_erase b g.value hCost budget (levelCountBound (bound ell)) t,
      ← Method.map_link]
    simp only [←bind_pure_comp, bind_assoc, pure_bind]

/-- Bound all structural work of the actual live refinement on
arbitrary replies at the static positive-edge scope. -/
-- Sketch: Compose the static trim/adjustment allowance, ticket
-- service cost and Ready certificate, and measured dispatch.
theorem refineMeasured_cost (b : Context V n m m m) (f : Stage.Frame V n m m)
    (a limit : ℕ) (scope : Services.Scope) (hCost budget ell left : ℕ)
    (hc : 1 ≤ hCost) (hs : b.Sparse) (he : 1 ≤ scope.ell) (hm : 0 < scope.m) :
    (refineMeasured b f a limit scope hCost budget ell left).Ensures (fun z =>
      z.cost ≤ refineMeasuredFee a limit scope n m budget ell) := by
  unfold refineMeasured
  rw [Method.ensures_bind]
  refine ((trimLamWork_static_cost b f (75*ell) hs).link Services.scalar).weaken ?_
  intro lam hlam
  rw [Method.ensures_bind]
  refine ((adjustWork_cost b f lam.value).link Services.scalar).weaken ?_
  intro g hg
  rw [Method.ensures_bind]
  let r := request b g.value ell left
  have ht := ticketMeasuredM_work (V := V) a limit scope r he hm
  have hr := ticketMeasuredM_ready (V := V) a limit scope r
  refine (Method.ensures_both ht hr).weaken ?_
  intro u hu
  cases hval : u.1 with
  | none =>
    change lam.cost+g.cost+u.2+3 ≤ _
    unfold refineMeasuredFee trimWorkFee
    have h := hu.1
    omega
  | some t =>
    rw [Method.ensures_bind]
    have hfit := (hu.2 t hval).fits b hs
    have hd := dispatchWork_cost b g.value hCost budget
      (levelCountBound (bound ell)) (levelCountBound (bound ell)*(n+m)) ((a+15)*ell)
      t hc hs hfit
    refine (hd.link Services.scalar).weaken ?_
    intro z hz
    change lam.cost+g.cost+u.2+z.cost+4 ≤ _
    unfold refineMeasuredFee trimWorkFee
    have ht := hu.1
    omega

end BlockFlow.Impl.Online
