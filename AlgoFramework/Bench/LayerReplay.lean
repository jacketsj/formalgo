import Applications.CompositeTables
import Applications.Itinerary
import Applications.Flux
import Applications.SparseColumns
import Engine.Decision

/-! Executable composition checks. No test imports generated code from Formalgo. -/
namespace Bench.LayerReplay
open Engine

def systems (w : Fin 2) : Pipeline.System (Fin 3) where
  starts := [(0,0)]
  operations k :=
    if k = 0 then
      [⟨1,0,1,0,false⟩, ⟨2,0,1,0,false⟩,
       ⟨1,1,1,if w = 0 then 1 else 2,true⟩,
       ⟨2,1,1,if w = 1 then 1 else 2,true⟩]
    else []

def destinations (c : Fin 2) : List (Fin 3) := [if c = 0 then 1 else 2]

def tests := CompositeTables.pipelineTable systems 1 destinations (fun _ => 2)
  (.fin 2) (.fin 2)

#guard tests.check 0 0 && tests.check 1 1 && !(tests.check 0 1) && !(tests.check 1 0)

def remaining (n : ℕ) :=
  GreedyPolicy.run (Obligations.process tests.check) id (fun xs => (xs.card : ℚ))
    [0,1] n Finset.univ

#guard (remaining 0).card == 2
#guard (remaining 1).card == 1
#guard (remaining 2).card == 0

/-- A changed bound affects only the qualifying plans, with no change to the proof. -/
theorem combined (law : Independent.Law (Fin 2)) {q : ℚ} (hq : 0 ≤ q ∧ q < 1)
    (miss : ∀ i, Tests.miss law (CompositeTables.Qualifies systems 1 destinations
      (fun _ => 2)) i ≤ q) (n : ℕ) :
    (Obligations.process tests.check).failureProbability law n Finset.univ ≤ 2 * q ^ n ∧
      (2 * q ^ n < 1 → (remaining n).card = 0) := by
  simpa [Obligations.process, remaining, Enumeration.fin, List.finRange_succ] using
    CompositeTables.guarantees tests (.fin 2) law hq miss n Finset.univ

private def countdown : Decision.Oracle (fun n m : ℕ => m + 1 = n) (fun n => n = 0)
  | 0 => .inr ⟨rfl⟩
  | n + 1 => .inl ⟨n, rfl⟩
#guard Decision.run countdown 5 40 == 35
#guard Decision.run countdown 100 40 == 0

end Bench.LayerReplay
