import Engine.Countdown
import MachineKit.MobileGrowth
import MachineKit.IterationBound

/-! # Countdown with a different price at each step

Account for the exact path up to the first stop or exhaustion.
A loop invariant controls all intermediate state sizes, so a
polynomial price per visit suffices for a polynomial total budget.
The polynomial estimate only determines the machine word size.
-/

namespace Engine.Countdown
open MachineKit.Control Formalgo.Lib.IR

variable {S : Type} (remaining flag : S → Nat) (step : S → S) (price : S → Nat)

def charge : Nat → S → Nat
  | 0, _ => 1
  | k+1, x => if flag x = 0 then price x + 2 + charge k (step x) else 1

def metered (x : S) := charge flag step price (remaining x) x

theorem solves_metered
    (hr : ∀ x, more remaining flag x → remaining (step x) = remaining x - 1) :
    (controller remaining flag step price).Solves
      (fun x y => y = output remaining flag step x) (metered remaining flag step price) := by
  suffices h : ∀ k x, remaining x = k →
      (controller remaining flag step price).Meets x
        (fun y => y = run flag step k x) (charge flag step price k x) from
    fun x => h _ x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨x,1,Kernel.Repeat.stop (by simp [more,hx]),rfl,le_rfl⟩
  | succ k ih =>
    intro x hx
    by_cases hf : flag x = 0
    · have hg : more remaining flag x := ⟨by omega,hf⟩
      obtain ⟨y,j,hj,hy,hb⟩ := ih (step x) (by rw [hr x hg,hx]; rfl)
      refine ⟨y,_,Kernel.Repeat.step hg (Kernel.call_run step price x) hj,?_,?_⟩
      · simpa only [run,if_pos hf] using hy
      · rw [charge,if_pos hf]
        omega
    · exact ⟨x,1,Kernel.Repeat.stop (fun h => hf h.2),by simp [run,hf],by simp [charge,hf]⟩

variable [Layout S] [Formalgo.Code S Nat] [Layout.MetricBound S]

-- Sketch: Every intermediate state fits the envelope at the original
-- iteration limit. Use that same cap to bound the charge on every visit.
theorem charge_bound (inv : IterationBound (Kernel.call step price))
    {C d : Nat} (fee : ∀ x, price x ≤ C * (inputMetric x + 2)^d)
    {M N : Nat} (hm : 1 < M) {k i : Nat} (time : i+k ≤ N)
    {x : S} (hx : inv.inv M i x) :
    charge flag step price k x ≤
      k * (C * (Layout.width (A := S) * inv.cap.eval M N + 2)^d + 2) + 1 := by
  induction k generalizing i x with
  | zero => simp [charge]
  | succ k ih =>
    rw [charge]
    split
    · have next := inv.step hx (Kernel.call_run step price x)
      have rest := ih (show i+1+k ≤ N by omega) next
      have fit := (inv.fits hm hx).widen (inv.cap.mono le_rfl (show i ≤ N by omega))
      have cost := (fee x).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Layout.MetricBound.bound fit) 2) d))
      rw [Nat.succ_mul]
      omega
    · omega

set_option synthInstance.maxSize 4096 in
theorem metered_growth [r : Loader S] [Growth remaining] [cost : Growth price]
    (inv : IterationBound (Kernel.call step price)) :
    Growth (metered remaining flag step price) := by
  obtain ⟨C,d,fee⟩ := cost.bound
  let cap := capacity (A := S) r.reserve
  letI : Growth cap := by unfold cap capacity; infer_instance
  let live (x : S) := inv.cap.eval (cap x) (remaining x)
  letI : Growth live := inv.cap.small (f := cap) (g := remaining) inferInstance inferInstance
  let bound (x : S) := C * (Layout.width (A := S) * live x + 2)^d + 2
  letI : Growth bound := by
    unfold bound
    exact Growth.add (f := fun x => C * (Layout.width (A := S) * live x + 2)^d)
      (g := fun _ => 2)
  letI : Growth (fun x => remaining x * bound x) := Growth.mul (f := remaining) (g := bound)
  have ht := Growth.add (f := fun x => remaining x * bound x) (g := fun _ => 1)
  refine @Growth.of_le S _ _ _ ht ?_
  intro x
  exact charge_bound flag step price inv fee (show 1 < cap x by unfold cap capacity; omega)
    (show 0 + remaining x ≤ remaining x by simp) (inv.start (Loader.sizeOK x))

end Engine.Countdown
