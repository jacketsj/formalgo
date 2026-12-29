import Engine.Call
import Engine.Algorithm

/-!
# Charged countdown with a terminal flag

The client supplies an existing state layout. No additional counter
or flag is allocated. The body may lower its own future price.
-/

namespace Engine.Countdown

variable {S : Type} (remaining flag : S → Nat) (step : S → S) (price : S → Nat)

def more (x : S) := 0 < remaining x ∧ flag x = 0

def run : Nat → S → S
  | 0, x => x
  | k+1, x => if flag x = 0 then run k (step x) else x

def output (x : S) := run flag step (remaining x) x

def controller := Kernel.loop (more remaining flag) (Kernel.call step price)

def work (x : S) := remaining x * (price x + 2) + 1

-- Sketch: One guard and one call overhead per successful iteration,
-- with one last guard at exhaustion or an early return.
theorem solves
    (hr : ∀ x, more remaining flag x → remaining (step x) = remaining x - 1)
    (hp : ∀ x, more remaining flag x → price (step x) ≤ price x) :
    (controller remaining flag step price).Solves
      (fun x y => y = output remaining flag step x) (work remaining price) := by
  suffices h : ∀ k x, remaining x = k →
      (controller remaining flag step price).Meets x
        (fun y => y = run flag step k x) (k * (price x + 2) + 1) from
    fun x => h _ x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨x,1,Kernel.Repeat.stop (by simp [more,hx]),rfl,by simp⟩
  | succ k ih =>
    intro x hx
    by_cases hf : flag x = 0
    · have hg : more remaining flag x := ⟨by omega,hf⟩
      obtain ⟨y,j,hj,hy,hb⟩ := ih (step x) (by rw [hr x hg,hx]; rfl)
      refine ⟨y,_,Kernel.Repeat.step hg (Kernel.call_run step price x) hj,?_,?_⟩
      · simpa only [run,if_pos hf] using hy
      · have h := Nat.mul_le_mul_left k (Nat.add_le_add_right (hp x hg) 2)
        rw [Nat.succ_mul]
        omega
    · exact ⟨x,1,Kernel.Repeat.stop (fun h => hf h.2),by simp [run,hf],by omega⟩

theorem expand {f : S → S} {cost : S → Nat} (a : Algorithm f) (h : ∀ x, a.cost x ≤ cost x) :
    Kernel.Expansion (Kernel.call f cost) a.kernel 1 where
  run := by
    intro x y k hr
    obtain ⟨rfl,rfl⟩ := hr
    obtain ⟨z,j,hj,rfl,hb⟩ := a.correct x
    exact ⟨j,hj,by have := h x; omega⟩

end Engine.Countdown
