import BlockFlow.Approx.Level.Request
import BlockFlow.Approx.Level.Provider
import BlockFlow.Approx.Level.AuxCapacity
import BlockFlow.Approx.Level.AuxQuality

/-!
# L10: validate the game and repair requests

LRW §5.1 and App. A with D22. The game needs only the exterior
routing invariant of the current parent. For the repair, use the
additional certificate accumulated by the completed game.
-/

namespace BlockFlow.Approx.Level

open Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    (p : Params G c) (s : Prefix n)

/-- The directed terminal weights of one cut-matching round. -/
noncomputable def roundQuery (A Ap Ar : Finset (Fin n)) : Request n :=
  let r := p.atPrefix s
  ⟨A, r.γ, r.roundSource A Ap Ar, r.roundSink A Ar, r.roundβ⟩

/-- The final repair query on an unbalanced output. -/
noncomputable def repairQuery (A R : Finset (Fin n)) : Request n :=
  let r := p.atPrefix s
  ⟨A, r.γ, Repair.source G c s.top A R r.ε r.φ, Repair.sink G c s.top A R r.φ, r.repairβ⟩

-- Sketch: Use the round capacity gap and the original Diamond
-- estimate for the boundary test on every lower-level cut.
theorem roundQuery_valid (hs : 0 < s.length) (A Ap Ar : Finset (Fin n))
    (hd : Diamond G c s.top A (2 * p.depth * p.K)) :
    (roundQuery p s A Ap Ar).Valid G c s := by
  let r := p.atPrefix s
  exact ⟨r.γ_pos, r.γ_le_one, r.roundβ_ge_one, r.roundSource_nonneg A Ap Ar,
    r.roundSink_nonneg A Ar, r.round_star_bound (P := s.labels) hs rfl A Ap Ar hd,
    r.roundCap_nonneg A Ap Ar, r.roundCap_gap A Ap Ar⟩

-- Sketch: The extra repair source is bounded by the boundary
-- certificate, so no lower-level call needs the unfinished partition.
theorem repairQuery_valid (hs : 0 < s.length) (A R : Finset (Fin n))
    (hd : Diamond G c s.top A (2 * p.depth * p.K))
    (hr : CMGDeterministic ((p.atPrefix s).game A) R) :
    (repairQuery p s A R).Valid G c s := by
  let r := p.atPrefix s
  exact ⟨r.γ_pos, r.γ_le_one, r.repairβ_ge_one,
    Repair.source_nonneg G c p.pos s.top A R r.ε_pos.le r.φ_pos.le,
    Repair.sink_nonneg G c p.pos s.top A R r.φ_pos.le,
    r.repair_star_bound (P := s.labels) hs rfl A R hd hr.cert,
    r.repairCap_nonneg A R, r.repairCap_gap A R⟩

end BlockFlow.Approx.Level
