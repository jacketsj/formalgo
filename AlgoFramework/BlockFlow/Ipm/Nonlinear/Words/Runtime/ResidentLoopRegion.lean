import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentLoopSource
import MachineKit.KernelRegion
import MachineKit.VerifiedWord
import MachineKit.WordOutputTime

/-! # Verified resident numerical trial loop
An iteration envelope bounds only the retained state after each
guarded abstract call. Temporary callback and scatter storage already
has a verified per-call envelope; repeated executions reuse it.
The loop charges the exact metered source path.

The machine envelope starts from every raw SizeOK input and covers
every guarded abstract transition, including malformed static
records and the terminal state produced by the last call. It bounds
unsigned stored words: both signed parts, cache and heap records,
array sizes and scalar controls. The independently verified body
already supplies its temporary-storage growth certificate.

Funded supplies a mathematical invariant on represented source
states and selected local prices. Its fee premises concern the old
live state and recognized branch. On an initialized tape the
horizon equals its actual length; the exact meter and machine
envelope also allow arbitrary raw horizons. The conditional funded
price in word_funded keeps the ordinary meter outside that domain. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident.Loop
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

set_option synthInstance.maxSize 16384

variable {f : Answer.Provider} (provider : VerifiedRegion (fun s : Selected => (s,f s)))

-- Expand a deterministic abstract call using its verified tick. The
-- guard restriction avoids any size premise for inactive transitions.
noncomputable def bodyRegion : KernelRegion (body provider) := by
  let a := activeRegion provider
  let b := (KernelRegion.ofMobile a.code).expand (Countdown.expand a.plan (fun x => (active_cost provider x).le))
  exact KernelRegion.ofMobile (b.code.during more)

/-- A sufficient, direct form of the iteration-envelope premise. More
precise reachable-state invariants can supply IterationBound itself. -/
def envelopeBound (e : Envelope)
    (h : ∀ m k x, more x → SizeOK (e.eval m k) x →
      SizeOK (e.eval m (k+1)) (activeStep f x)) : IterationBound (body provider) where
  cap := e
  inv m k x := SizeOK (e.eval m k) x
  start hx := hx.widen (e.covers _ _)
  step := by
    intro m k x y j hx hy
    obtain ⟨hm,rfl⟩ := body_eq provider hy
    exact h m k x hm hx
  fits _ hx := hx

instance : Growth remaining := by
  letI : Growth horizon := by unfold horizon; exact Growth.projectedNat _
  exact Growth.of_le (g:=horizon) (fun x=>Nat.sub_le _ _)

instance : Growth (activeWork provider) := by
  letI := (activeRegion provider).growth
  exact Growth.of_le (g:=(activeRegion provider).plan.cost) (fun x => (active_cost provider x).symm.le)

-- Bound the source meter for the original horizon using the single
-- live-state envelope and the actual independent region's Growth.
-- The guard premise in the induction follows from the resident rank.
theorem charge_bound (inv : IterationBound (body provider)) {C d : Nat}
    (fee : ∀ x, activeWork provider x≤C*(inputMetric x+2)^d)
    {M N : Nat} (hm : 1<M) {k i : Nat} (time : i+k≤N)
    {x : State} (hrem : remaining x=k) (hx : inv.inv M i x) :
    Countdown.charge status (activeStep f) (activeWork provider) k x≤
      k*(C*(Layout.width (A:=State)*inv.cap.eval M N+2)^d+2)+1 := by
  induction k generalizing i x with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge]
    by_cases hs : status x=0
    · rw [if_pos hs]
      have hg : more x := by refine ⟨hs,?_⟩; unfold remaining at hrem; omega
      have hnext := active_remaining (f:=f) x hg
      have hr : remaining (activeStep f x)=k := by omega
      have next := inv.step hx (body_run provider x hg)
      have rest := ih (show i+1+k≤N by omega) hr next
      have fit := (inv.fits hm hx).widen (inv.cap.mono le_rfl (show i≤N by omega))
      have cost := (fee x).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Layout.MetricBound.bound fit) 2) d))
      rw [Nat.succ_mul]
      omega
    · simp [hs]

theorem meter_growth (inv : IterationBound (body provider)) : Growth (meter provider) := by
  obtain ⟨C,d,fee⟩ := (show Growth (activeWork provider) from inferInstance).bound
  let cap := capacity (A:=State) (Loader.reserve (A:=State))
  letI : Growth cap := by unfold cap capacity; infer_instance
  let live (x : State) := inv.cap.eval (cap x) (remaining x)
  letI : Growth live := inv.cap.small (f:=cap) (g:=remaining) inferInstance inferInstance
  let bound (x : State) := C*(Layout.width (A:=State)*live x+2)^d+2
  letI : Growth bound := by unfold bound; infer_instance
  letI : Growth (fun x => remaining x*bound x) := Growth.mul
  have ht : Growth (fun x => remaining x*bound x+1) := Growth.add
  refine @Growth.of_le State _ _ _ ht ?_
  intro x
  exact charge_bound provider inv fee (show 1<cap x by unfold cap capacity; omega)
    (show 0+remaining x≤remaining x by simp) rfl (inv.start (Loader.sizeOK x))

/-- The guarded call invariant and the exact meter suffice to compose
all body executions. No quotation of the abstract answer callback is
required. -/
noncomputable def region (inv : IterationBound (body provider)) : VerifiedRegion (output f) :=
  (KernelRegion.loop Resident.probe (bodyRegion provider) inv).verified
    (meter provider) (meter_growth provider inv) (solves provider)

theorem region_cost (inv : IterationBound (body provider)) (x : State) :
    (region provider inv).plan.cost x=meter provider x := rfl

theorem word (inv : IterationBound (body provider)) : ∃ C : Nat,
    (tdWordRAM wordArithmetic).SolvableWithin ⟨fun (x : State) (y : State) => y=output f x⟩
      (fun x => C*total (meter provider) x) := (region provider inv).word

#print axioms word

-- Preserve the exact all-input machine contract. The reduced fee
-- applies on the represented domain, while other inputs keep their
-- original metered charge. No runtime predicate evaluation is added.
noncomputable def fundedMeter (Inv : State → Prop) (P B : Fixed → Nat) (x : State) : Nat := by
  classical
  exact if Inv x then allowance P B x else meter provider x

theorem meter_le_funded {Inv : State → Prop} {P B : Fixed → Nat} (h : Funded provider Inv P B) (x : State) :
    meter provider x≤ fundedMeter provider Inv P B x := by
  classical
  unfold fundedMeter
  split
  · exact meter_funded provider h x ‹_›
  · exact le_rfl

theorem word_funded (inv : IterationBound (body provider)) {Inv : State → Prop} {P B : Fixed → Nat}
    (h : Funded provider Inv P B) : ∃ C : Nat,
    (tdWordRAM wordArithmetic).SolvableWithin ⟨fun (x : State) (y : State) => y=output f x⟩
      (fun x => C*total (fundedMeter provider Inv P B) x) := by
  obtain ⟨C,PC,inst,width,prog,scale,hs,ht⟩ := word provider inv
  letI := inst
  refine ⟨C,PC,inst,width,prog,scale,hs,?_⟩
  intro x
  obtain ⟨s,hr⟩ := ht x
  refine ⟨s, TDAlgorithm.status_halted_mono
    (algorithm := ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩)
    (tdWordRAM wordArithmetic) hr ?_⟩
  apply Nat.mul_le_mul_left
  unfold total
  exact Nat.add_le_add_right (Nat.add_le_add_right (meter_le_funded provider h x) _) _

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident.Loop
