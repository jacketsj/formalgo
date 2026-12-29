import MachineKit.FunctionPlans
open Engine

namespace GuardedRead
abbrev X := List Nat × Nat × Nat
def select (x : X) :=
  let i := if x.2.1 + x.2.2 = 0 then x.2.2 else x.2.1
  (x.1,(x.1[i]?).getD 0)

theorem correct (x : X) (h : 0 < x.2.2) :
    (select x).2 = (x.1[x.2.1]?).getD 0 := by
  have hn : x.2.1 + x.2.2 ≠ 0 := by omega
  simp only [select, if_neg hn]

build_all checked within (fun _ => 1) for select from correct
#machine_check checked.word
#machine_check checked.real
#machine_check checked.integer
end GuardedRead
