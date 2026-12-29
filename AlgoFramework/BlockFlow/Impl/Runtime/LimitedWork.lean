import BlockFlow.Impl.Runtime.DispatchWork
import BlockFlow.Impl.Runtime.TrimWork

/-!
# Measured capped runtime improvement

Each improvement first executes the independent public-depth trim
using the static group lists, then changes the flow by one measured
gather. On a compatible ticket the measured dispatch keeps the
original scalar cap and numerical request tree. The structural
charge covers absent tickets and aborted prefixes as well.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {n m J K : ℕ}
variable (b : Context V n m J K) (f : Stage.Frame V n m J)

/-- Change the flow using the computed multipliers and a measured
indexed gather of constant-size edge callbacks. -/
def adjustWork (lam : Fin J → V) : Method (OpRet V) (Charged (Stage.Frame V n m J)) :=
  Method.bindWork (Method.localWork 1 (Method.ask (R := OpRet V) (.const 1))) fun one =>
  Method.bindWork (Method.gatherWork (fun i => Method.localWork 6 (shrink b f one lam i))
    default) fun x =>
    pure (Charged.pay 1 ⟨f.params,x,f.point.2⟩)

/-- The measured adjustment retains the numerical flow update. -/
-- Sketch: Project the constant and the measured edge gather.
theorem adjustWork_erase (lam : Fin J → V) :
    Charged.value <$> adjustWork b f lam = adjust b f lam := by
  simp only [adjustWork, Method.bindWork_erase, Method.localWork_erase,
    Method.gatherWork_default_erase, adjust]
  rfl

-- Sketch: Add the constant, edge gather and final frame record.
theorem adjustWork_cost (lam : Fin J → V) :
    (adjustWork b f lam).Ensures (fun z => z.cost ≤ 10*m+3) := by
  unfold adjustWork
  have h : 10*m+3 = 1+((4+6)*m+1+1) := by omega
  rw [h]
  exact Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun one =>
    Method.bindWork_cost _ _ ((4+6)*m+1) 1
      (Build.fixedGatherWork_cost (shrink b f one lam) default 6) (fun _ => le_rfl)

/-- Structural allowance for the independent trim and adjustment. -/
def trimWorkFee (m J depth : ℕ) : ℕ :=
  (4+8*depth)*m + (13+6*depth)*J + 1 + (10*m+3)

/-- The actual static member lists bound trim work at every frame
and every numerical reply. -/
-- Sketch: The total group membership is at most the static edge
-- count, and adjustment makes exactly one edge gather.
theorem trimLamWork_static_cost (depth : ℕ) (hs : b.Sparse) :
    (trimLamWork (trimInput b f) depth).Ensures (fun z =>
      z.cost ≤ (4+8*depth)*m+(13+6*depth)*J+1) := by
  have hm : Build.memberVolume (trimInput b f) ≤ m := hs.2
  exact (trimLamWork_cost (trimInput b f) depth).weaken fun _ h =>
    h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _) _)

/-- Trim, adjust, and dispatch one optional ticket with actual
local work and scalar guard charges. -/
def limitedWork (hCost budget trimDepth familyDepth : ℕ) (t : Option (Ticket V)) :
    Method (OpRet V) (Charged (Option (IpmPoint V n m J))) :=
  Method.bindWork (trimLamWork (trimInput b f) trimDepth) fun lam =>
  Method.bindWork (adjustWork b f lam) fun g =>
    match t with
    | none => pure (Charged.pay 1 none)
    | some a => Method.addWork 1 (dispatchWork b g hCost budget familyDepth a)

/-- Value erasure gives the existing scalar-capped improvement
on every reply path. -/
-- Sketch: Project the trim, adjustment and conditional dispatch.
theorem limitedWork_erase (hCost budget trimDepth familyDepth : ℕ) (t : Option (Ticket V)) :
    Charged.value <$> limitedWork b f hCost budget trimDepth familyDepth t =
      limited b f hCost budget trimDepth t := by
  simp only [limitedWork, Method.bindWork_erase, trimLamWork_erase, adjustWork_erase, limited]
  congr 1
  funext lam
  congr 1
  funext g
  cases t with
  | none => rfl
  | some a => rw [Method.addWork_erase, dispatchWork_erase]

/-- The complete local improvement charge is independent of
arithmetic quality and actual early-stop or abort outcomes. -/
-- Sketch: Compose the measured fixed trim/adjustment and the
-- represented ticket's paid-prefix dispatch allowance.
theorem limitedWork_cost (hCost budget trimDepth familyDepth rowsCap retries : ℕ)
    (t : Option (Ticket V)) (hc : 1 ≤ hCost) (hs : b.Sparse)
    (ht : ∀ a, t = some a → a.Fits b familyDepth rowsCap retries) :
    (limitedWork b f hCost budget trimDepth familyDepth t).Ensures (fun z =>
      z.cost ≤ trimWorkFee m J trimDepth +
        dispatchWorkFee n m J K familyDepth rowsCap retries budget + 1) := by
  unfold limitedWork trimWorkFee
  have he : (4+8*trimDepth)*m+(13+6*trimDepth)*J+1+(10*m+3)+
      dispatchWorkFee n m J K familyDepth rowsCap retries budget+1 =
      ((4+8*trimDepth)*m+(13+6*trimDepth)*J+1)+
      ((10*m+3)+(1+dispatchWorkFee n m J K familyDepth rowsCap retries budget)) := by omega
  rw [he]
  refine Method.bindWork_cost _ _ _ _ (trimLamWork_static_cost b f trimDepth hs) fun lam => ?_
  refine Method.bindWork_cost _ _ _ _ (adjustWork_cost b f lam) fun g => ?_
  cases t with
  | none => exact Nat.le_add_right _ _
  | some a =>
    exact Method.addWork_cost 1 _ _
      (dispatchWork_cost b g hCost budget familyDepth rowsCap retries a hc hs (ht a rfl))

end BlockFlow.Impl.Runtime
