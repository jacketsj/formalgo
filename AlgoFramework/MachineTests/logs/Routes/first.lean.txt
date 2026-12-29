import MachineKit.Derive
import Formalgo.Algorithms.ShortestPaths.Statement

namespace Routes

open MachineKit Formalgo Formalgo.Algorithms.ShortestPaths

def contract : IOSpec (Input ℕ) (Σ n, Fin n → ℕ) where
  valid := fun ⟨n, G, weight, source⟩ output =>
    G.Connected → ∀ h : source < n, ∃ labels : Fin n → ℕ,
      output = ⟨n, labels⟩ ∧ labels ⟨source, h⟩ = 0 ∧
        ∀ v (walk : G.Walk ⟨source, h⟩ v), labels v ≤ walkWeight ℕ weight walk

theorem correct : Refines (singleSourceShortestPaths ℕ) contract := by
  rintro ⟨n, G, weight, source⟩ output valid connected h
  obtain ⟨labels, rfl, least⟩ := valid connected h
  refine ⟨labels, rfl, ?_, fun v walk => (least v).2 ⟨walk, rfl⟩⟩
  apply Nat.eq_zero_of_le_zero
  exact (least ⟨source, h⟩).2 ⟨SimpleGraph.Walk.nil, rfl⟩

derive_machine fast from correct
#machine_check fast

end Routes
