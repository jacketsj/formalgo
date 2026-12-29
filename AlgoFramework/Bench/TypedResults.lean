import Engine.BasicAnalysis
import MachineKit.FunctionPlans

/-! Typed outputs have the promised length as well as the stated
pointwise property. Empty dimensions are part of the input domain. -/
namespace Bench.TypedResults
open Engine

def offset (n : Nat) : Fin n → Nat := fun i => i.val + 1
def time (n : Nat) := n + 1

theorem bounded (n : Nat) (h : n ≤ 10) : ∀ i, offset n i ≤ 10 :=
  fun i => Nat.le_trans i.isLt h

build_all inferred within time for offset from bounded
#machine_check inferred.word

def asList (n : Nat) := (Domain.id (Fin n → Nat)).comp (Domain.coords n Nat)

build_all composed within time for offset using asList from bounded
#machine_check composed.real

def both (n : Nat) : (Fin n → Nat) × Nat := (offset n, n)
theorem paired (n : Nat) : ∀ i, (both n).1 i ≤ (both n).2 :=
  fun i => i.isLt

build_all joined within time for both from paired
#machine_check joined.integer

theorem publicMeaning (n : Nat) (out : List Nat × Nat) :
    ((Domain.coords n Nat).prod (Domain.id Nat)).reports
      (fun v => ∀ i, v.1 i ≤ v.2) out ↔
    out.1.length = n ∧ ∀ i, Coordinates.vector n out.1 i ≤ out.2 := by
  simp [Domain.reports]

end Bench.TypedResults
