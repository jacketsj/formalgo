import MachineKit.FunctionPlans
/-! Both reads depend on earlier writes. The source retains a length,
a nonzero fallback and another use of the first read after the last write.
The equal-index and out-of-bounds cases have no input preconditions. -/
open Engine
namespace SetRead
abbrev Args := List Nat × Nat × Nat × Nat

def pairOfWrites (x : Args) : List Nat × Nat × Nat × Nat :=
  let first := x.1.set x.2.1 x.2.2.2
  let read := (first[x.2.2.1]?).getD 0
  (first.set x.2.2.1 (read + 1),first.getD x.2.1 3,first.length,read)

theorem size (x : Args) : (pairOfWrites x).1.length = x.1.length := by simp [pairOfWrites]
build_all checked within (fun _ => 1) for pairOfWrites from size
#machine_check checked.word
#machine_check checked.integer
#machine_check checked.real
end SetRead
