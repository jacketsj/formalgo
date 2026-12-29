import MachineKit.Derive
open MachineKit Formalgo
namespace Generate
def increase (i x old : ℕ) :=
  let score := i*x + x
  if old < score then old + score else old
derive_machine fast for spec increase
#machine_check fast
derive_machine simple for spec (fun _ x old => old + x)
derive_machine total for rows (fun i x => i * i + x * x)
derive_machine packed for CompilerLab.Sparse.spec (fun i x => i + x)
def norm {α : Type} [Mul α] [Add α] (x y : α) := x * x + y * y
derive_machine overZ for scalar (norm (α := ℤ))
derive_machine overR for scalar (norm (α := ℝ))
def estimate : IOSpec Input (List ℕ) := ⟨fun p y => y.length = (run increase p).length⟩
derive_machine estimated for estimate via fast using fun _ _ h => congrArg List.length h
end Generate
