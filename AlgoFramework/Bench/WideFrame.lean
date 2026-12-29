import MachineKit.FunctionPlans
/-! A mathematical state may grow by pairing components. Both the
intermediate state and the extra field used to stage a read can be
larger than the default instance search budget. -/
namespace Bench.WideFrame
open Engine

private abbrev A := Nat × Nat
private abbrev B := A × A
private abbrev C := B × B
private abbrev D := C × C
private abbrev E := D × D
private abbrev F := E × E

private def fill {α : Type} (a : α) := (a,a)
private def reserve (xs : List Nat) : List Nat × F :=
  (xs, fill (fill (fill (fill (fill (fill xs.length))))))

private def readBack (s : List Nat × F) :=
  (s.1, (s.1[s.2.1.1.1.1.1.1 - 1]?).getD 0)

private def inspect := (Kernel.act reserve).thenDo (Kernel.act readBack)

theorem read_ok :
    inspect.Solves (fun xs y => y = (xs, (xs[xs.length - 1]?).getD 0)) (fun _ => 2) := by
  intro xs
  exact ⟨_, 2, ⟨_, 1, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl, le_rfl⟩

build_all held from read_ok
#machine_check held.word
#machine_check held.integer
#machine_check held.real

theorem observed (x : List Nat × F) :
    readBack x = (x.1, (x.1[x.2.1.1.1.1.1.1 - 1]?).getD 0) := rfl

build_all checked for readBack from observed
#machine_check checked.integer
end Bench.WideFrame

