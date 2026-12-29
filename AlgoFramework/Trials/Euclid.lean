import Staging.Kit
import Mathlib.Data.Nat.GCD.Basic

namespace Euclid
open CompilerLab

def active (s : ℕ × ℕ) : Bool := s.2 != 0
def step (s : ℕ × ℕ) : Job (ℕ × ℕ) := ⟨(s.2, s.1 % s.2), 1⟩
def run (a b : ℕ) : Job ℕ :=
  (Job.loop active step b (a,b)).observe Prod.fst

theorem run_spec (a b : ℕ) : (run a b).Meets (fun x => x = Nat.gcd a b) (2 * b + 1) := by
  have h := Job.loop_fixed active step (fun s => Nat.gcd s.1 s.2 = Nat.gcd a b)
    Prod.snd 1 (by
      intro s hs ha
      have hb : s.2 ≠ 0 := by simpa [active] using ha
      constructor
      · constructor
        · change Nat.gcd s.2 (s.1 % s.2) = Nat.gcd a b
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hs
        · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
      · simp [step]) (a,b) rfl
  apply h.observe Prod.fst
  intro s hs
  have hz : s.2 = 0 := by simpa [active] using hs.2
  simpa [hz] using hs.1

end Euclid
