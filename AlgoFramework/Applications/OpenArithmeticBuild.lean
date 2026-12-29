import Applications.OpenArithmetic
import Engine.MethodCompiler
import Engine.Phases

namespace OpenArithmetic
open Engine

def remainder (s : Pair) : Reply s := ⟨(s.2,s.1 % s.2),by
  intro more
  constructor
  · have := Nat.mod_lt s.1 (Nat.pos_of_ne_zero more)
    have := Nat.mod_le s.1 s.2
    simp only [rank]
    omega
  · change Nat.gcd s.2 (s.1 % s.2) = Nat.gcd s.1 s.2
    rw [Nat.gcd_comm, ← Nat.gcd_rec,Nat.gcd_comm]⟩

def subtract (s : Pair) : Reply s :=
  ⟨if s.1 < s.2 then (s.2,s.1) else (s.1 - s.2,s.2),by
    intro more
    split
    · exact ⟨by simp only [rank]; omega,Nat.gcd_comm _ _⟩
    · exact ⟨by simp only [rank]; omega,Nat.gcd_sub_self_left (by omega)⟩⟩

def direct : Provider Reply Unit := .stateless fun s => .event 1 (remainder s)
def elementary : Provider Reply Unit := .stateless fun s => .event 1 (subtract s)

compile_method euclidean from correct using direct
compile_method repeated from correct using elementary
compile_batch many from correct using direct

theorem quick : (algorithm.close direct).model.Duration (fun s => 2 * s.2.size) := by
  apply (algorithm.close direct).model.byHalving 2 Prod.snd
  · exact fun _ _ h => h.1
  · intro s t path
    simp only [Dynamics.steps_succ, Dynamics.steps_zero, Iteration.model] at path
    obtain ⟨_,⟨hb,rfl⟩,_,⟨hr,rfl⟩,rfl⟩ := path
    change s.1 % s.2 ≠ 0 at hr
    change 2 * (s.2 % (s.1 % s.2)) < s.2
    have h := Nat.mod_lt s.1 (Nat.pos_of_ne_zero (show s.2 ≠ 0 from hb))
    by_cases small : 2 * (s.1 % s.2) ≤ s.2
    · have := Nat.mod_lt s.2 (Nat.pos_of_ne_zero hr)
      omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_lt h)]
      have := Nat.mod_le (s.2 - s.1 % s.2) (s.1 % s.2)
      omega

compile_method logarithmic from sound using quick

end OpenArithmetic
