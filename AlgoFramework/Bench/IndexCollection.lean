import MachineKit.FunctionPlans
open Engine
/-! A typed collection with two dependent fields per item. The index
type can be empty before adding one to the bound. -/
namespace Bench.IndexCollection

abbrev X := Nat × List (Nat × Nat)

def clamp (n i : Nat) : Fin (n + 1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def pairs (x : X) : List (Fin (x.1 + 1) × Fin (x.1 + 1)) :=
  x.2.map (fun v => (clamp x.1 v.1, clamp x.1 v.2))

def work (x : X) := x.2.length + 1

theorem key (x : X) : (pairs x).length = x.2.length := List.length_map ..

build_all linked within work for pairs from key
#machine_check linked.word
#machine_check linked.integer
#machine_check linked.real

end Bench.IndexCollection
