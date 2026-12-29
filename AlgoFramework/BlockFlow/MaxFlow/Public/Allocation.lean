import BlockFlow.MaxFlow.Public.Allowance
import BlockFlow.MaxFlow.Public.ExtraUniform

/-! # Install a uniform tape schedule before the input is known -/
namespace BlockFlow.MaxFlow.Public.Setup

-- Sketch: Fix the original program first. The two monomials for
-- the reserve and stride now price the entire public tape.
theorem allocation (a : ℕ) :
    ∃ (s : Setup) (A b : ℕ), s.a = a ∧ s.Covers A b := by
  obtain ⟨p,hp⟩ := Extra.sized_funded
  obtain ⟨A,b,R,r,D,j,h⟩ := hp a
  exact ⟨⟨p,a,R,r,D,j⟩,A,b,rfl,h⟩

end BlockFlow.MaxFlow.Public.Setup
