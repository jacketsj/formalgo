import BlockFlow.Impl.Runtime.GuardRefine
import BlockFlow.Impl.Runtime.LayoutVolume
import BlockFlow.Impl.Runtime.Capped

/-!
# Measured runtime ticket dispatch

The numerical ticket supplies represented cut rows and indexed
trial draws. Check its vertex dimension before constructing the frame.
On matching dimensions the all-path hierarchy volume certificate
pays for the actual sparse stages, while the scalar cap pays for
the measured guard and visited trial-prefix control work.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo
open BlockFlow.Impl.Hierarchy

variable {V : Type} [Inhabited V] {n m J K : ℕ}

/-- Actual ticket row count, weighted cut volume and generated retry
list length, regardless of numerical quality. An incompatible
vertex dimension is already rejected by dispatch. -/
def Ticket.Fits (a : Ticket V) (b : Context V n m J K) (depth rowsCap retries : ℕ) : Prop :=
  ∀ hv : a.vertices = n+m,
    a.count ≤ rowsCap ∧
    familyWeight b.cutWeight ⟨a.count,hv ▸ a.rows⟩ ≤ depth*(2*n+5*m) ∧
    a.draws.length ≤ retries

/-- The structural allowance uses only the public dimensions,
hierarchy depth, row count, retry count and prepaid scalar fee. -/
def dispatchWorkFee (n m J K depth rowsCap retries budget : ℕ) : ℕ :=
  buildReserve n m J K rowsCap depth + pointReserve n m J rowsCap depth +
    8*budget + 18*retries + 10

/-- Dispatch the actual capped measured refinement. -/
def dispatchWork (b : Context V n m J K) (f : Stage.Frame V n m J)
    (hCost budget depth : ℕ) (a : Ticket V) : Method (OpRet V) (Charged (Option (IpmPoint V n m J))) :=
  if hv : a.vertices = n+m then
    let rows : Vector (List (Fin (n+m))) a.count := hv ▸ a.rows
    let x := Layout.fill b.base b.index f.params f.point rows a.alpha a.h a.mu
    (fun z => ⟨z.value.1.getD none,z.cost+3⟩) <$>
      refineGuardWork x a.eta a.rate a.cutoff a.D a.up a.down a.bis hCost
        (buildReserve n m J K a.count depth) (pointReserve n m J a.count depth)
        a.draws budget
  else pure (Charged.pay 1 none)

/-- Value projection preserves the original capped runtime dispatch
on both dimension branches and every opaque reply. -/
-- Sketch: The matching branch uses the measured refinement's
-- fallback projection; the incompatible branch returns directly.
theorem dispatchWork_erase (b : Context V n m J K) (f : Stage.Frame V n m J)
    (hCost budget depth : ℕ) (a : Ticket V) :
    Charged.value <$> dispatchWork b f hCost budget depth a =
      Method.budgeted (opFee hCost) budget none (dispatch b f a) := by
  unfold dispatchWork dispatch
  split
  · rw [Functor.map_map]
    exact refineGuardWork_value ..
  · rfl

/-- The measured dispatch fits the public allowance even when
the family quality or numerical replies are invalid. -/
-- Sketch: Transfer the represented static and weighted family
-- volume bounds to both sparse reserves and the generated retry cap.
theorem dispatchWork_cost (b : Context V n m J K) (f : Stage.Frame V n m J)
    (hCost budget depth rowsCap retries : ℕ) (a : Ticket V)
    (hc : 1 ≤ hCost) (hs : b.Sparse) (ha : a.Fits b depth rowsCap retries) :
    (dispatchWork b f hCost budget depth a).Ensures (fun z =>
      z.cost ≤ dispatchWorkFee n m J K depth rowsCap retries budget) := by
  unfold dispatchWork
  split
  next hv =>
    obtain ⟨hrows,hweight,ht⟩ := ha hv
    let rows : Vector (List (Fin (n+m))) a.count := hv ▸ a.rows
    let x := Layout.fill b.base b.index f.params f.point rows a.alpha a.h a.mu
    have hb := buildReserve_valid b f rows a.alpha a.h a.mu depth hs hweight
    have hp := pointReserve_valid b f rows a.alpha a.h a.mu depth hweight
    rw [Method.ensures_map]
    refine (refineGuardWork_cost x a.eta a.rate a.cutoff a.D a.up a.down a.bis hCost
      (buildReserve n m J K a.count depth) (pointReserve n m J a.count depth) hc a.draws
      budget hb hp).weaken ?_
    intro z hz
    change z.cost+3 ≤ dispatchWorkFee n m J K depth rowsCap retries budget
    have hspent : budget-z.value.2 ≤ budget := Nat.sub_le _ _
    unfold dispatchWorkFee buildReserve pointReserve at hz ⊢
    omega
  next hv =>
    change 1 ≤ dispatchWorkFee n m J K depth rowsCap retries budget
    unfold dispatchWorkFee
    omega

end BlockFlow.Impl.Runtime
