import AlgoFramework
import Applications.History
import Applications.OpenArithmetic

namespace AdaptiveComposition
open Engine

/-- Each answer arrives one request late. Use the first choice as the
upper bound for the next choice, then collect that answer. -/
def client (n : Nat) : Method (fun _ : Nat × Nat => Nat) Nat := do
  let _ ← Method.ask (0,n)
  let x ← Method.ask (0,0)
  let _ ← Method.ask (0,x)
  Method.ask (0,0)

def pipeline {S : Type} (p : Protocol (Nat × Nat) Nat S) (n : Nat) : SetM Nat := do
  let y ← p.observe (client n)
  OpenArithmetic.algorithm.model.results (n,y)

theorem replies (n : Nat) : Guarantees (History.delayed.observe (client n)) (fun y => y ≤ n) := by
  simp only [Protocol.observe,client,guarantees_map,Method.interact_bind,Method.interact_ask,
    guarantees_bind,Protocol.guarantees_handle,History.delayed]
  intros
  omega

theorem sound (n : Nat) : Guarantees (pipeline History.delayed n)
    (fun z => ∃ y ≤ n, z = Nat.gcd n y) := by
  exact (replies n).bind fun y hy =>
    (OpenArithmetic.sound.results (n,y)).weaken fun _ hz => ⟨y,hy,hz⟩

theorem transferred {S : Type} (p : Protocol (Nat × Nat) Nat S)
    (refines : p.Refines History.delayed) (n : Nat) :
    Guarantees (pipeline p n) (fun z => ∃ y ≤ n, z = Nat.gcd n y) :=
  (sound n).refine ((refines.observe (client n)).thenDo _)

theorem concrete (n : Nat) :
    Guarantees (pipeline History.delay.behavior n) (fun z => ∃ y ≤ n, z = Nat.gcd n y) :=
  transferred _ History.delay_ok n

/-- The concrete pipeline can in fact return. The arithmetic contract
admits the gcd itself as a terminal witness. -/
theorem possible (n : Nat) : Possible (pipeline History.delay.behavior n) := by
  have live : ∀ i s, ∃ o t, History.delay.behavior.step i s o t := by
    intro i s
    exact ⟨s,0,.call ⟨0,Nat.zero_le _⟩ (.done _)⟩
  apply (Protocol.possible live (client n)).bind
  intro y _
  apply OpenIteration.possible OpenArithmetic.duration
  intro s
  refine ⟨(OpenArithmetic.value s,0),?_⟩
  intro more
  have le := Nat.gcd_le_right s.1 (Nat.pos_of_ne_zero more)
  simp only [OpenArithmetic.value,OpenArithmetic.rank,Nat.gcd_zero_right]
  exact ⟨by omega,trivial⟩

end AdaptiveComposition
