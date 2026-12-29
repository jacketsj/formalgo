import BlockFlow.Applications.Scaling.Search.Schedule
import BlockFlow.Applications.Scaling.Search.Contract
import Engine.Method

/-! # Cached bisection of clipped calls

The controller holds both endpoint candidates, so a later trial
does not need to reproduce any earlier reply. The monadic source
also applies to adaptive or randomized clipped solvers.
-/
namespace BlockFlow.Applications.Scaling.Search

variable {α ι : Type} [Fintype ι]

structure Bracket (α : Type) where
  a : ℝ
  rejected : α
  b : ℝ
  accepted : α

namespace Bracket

noncomputable def mid (s : Bracket α) : ℝ := Gen.Bisection.mid s.a s.b

noncomputable def record (base : α → ι → ℝ) (p : ℕ) (s : Bracket α) (x : α) :
    Bracket α :=
  if trial p s.mid (base x) ≤ 1 / 2 then ⟨s.a,s.rejected,s.mid,x⟩
  else ⟨s.mid,x,s.b,s.accepted⟩

theorem mid_mem (s : Bracket α) (h : s.a ≤ s.b) :
    s.a ≤ s.mid ∧ s.mid ≤ s.b := by
  unfold mid Gen.Bisection.mid
  constructor <;> linarith

-- Sketch: Any reply selects one of the equally wide halves,
-- even when its quality guarantee has failed.
theorem record_geometry (base : α → ι → ℝ) (p : ℕ)
    (s : Bracket α) (h : s.a ≤ s.b) (x : α) :
    let t := s.record base p x
    s.a ≤ t.a ∧ t.a ≤ t.b ∧ t.b - t.a = (s.b - s.a) / 2 := by
  have hm := s.mid_mem h
  simp only [record]
  split_ifs
  · refine ⟨le_rfl,hm.1,?_⟩
    unfold mid Gen.Bisection.mid
    ring
  · refine ⟨hm.1,hm.2,?_⟩
    unfold mid Gen.Bisection.mid
    ring

end Bracket

-- A call is made at the current midpoint, then its reply updates
-- exactly one endpoint. The horizon is a public natural number.
noncomputable def loop [Monad M] (base : α → ι → ℝ) (p : ℕ) (solve : ℝ → M α) :
    ℕ → Bracket α → M (Bracket α)
  | 0, s => pure s
  | n+1, s => do
    let x ← solve s.mid
    loop base p solve n (s.record base p x)

noncomputable def start [Monad M] (solve : ℝ → M α) (lower upper : ℝ) :
    M (Bracket α) := do
  let x ← solve (lower / 2)
  let y ← solve (4 * upper)
  pure ⟨lower / 2,x,4 * upper,y⟩

noncomputable def search [Monad M] (base : α → ι → ℝ) (p : ℕ) (solve : ℝ → M α)
    (lower upper : ℝ) : M α := do
  let s ← start solve lower upper
  let t ← loop base p solve (steps p lower upper) s
  pure t.accepted

/-- The raw client, before linking or pricing a particular solver. -/
noncomputable def method (base : α → ι → ℝ) (p : ℕ) (lower upper : ℝ) :
    Engine.Method (fun _ : ℝ => α) α :=
  search base p Engine.Method.ask lower upper

end BlockFlow.Applications.Scaling.Search
