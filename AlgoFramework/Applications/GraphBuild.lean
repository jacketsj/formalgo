import Applications.GraphInput
import Engine.OfflineCompiler

/-! The whole target-specific part of both graph scans. -/

namespace Applications.Scan
open Engine.Access Engine.Access.Linked

derive_machine dfs for Offline.spec depth
derive_machine bfs for Offline.spec breadth

end Applications.Scan

namespace Applications.DepthProof
open Engine.Access Engine.Access.Linked

derive_machine fast from correct

end Applications.DepthProof

namespace Applications.BreadthProof
open Engine.Access Engine.Access.Linked

derive_machine fast from correct

end Applications.BreadthProof

namespace Applications.GraphInput
open Engine.Access Engine.Access.Linked

variable {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n)

theorem size (x : ℕ) :
    MachineKit.length (image adj r x).encode ≤ 7*n + 4*(∑ v, (adj v).length) + 6 := by
  let d := image adj r x
  have entries : d.entries.length ≤ d.capacity := Offline.pack_length .. 
  have out : d.output.length = n := by simp [d, image, Offline.pack]
  have cap : d.capacity = 3*n+2 + 2*(∑ v, (adj v).length) := by
    change capacity adj = _
    rw [capacity, slots_length]
  change MachineKit.length d.encode ≤ _
  simp only [MachineKit.length, Offline.Image.encode, List.length_append, List.length_cons,
    List.length_map]
  omega

derive_machine tremaux from depth_correct
derive_machine shortestHops from breadth_correct

end Applications.GraphInput
