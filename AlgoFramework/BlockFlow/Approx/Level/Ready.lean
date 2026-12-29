import BlockFlow.Approx.Level.Split
import BlockFlow.Approx.Routing
import BlockFlow.Approx.Repair.Prefix

/-!
# L10: preconditions of recursive clustering calls

LRW §5.4, assumption (⋄). The invariant proves the exterior-routing
precondition from the events already observed along the current path.
The subtree's eventual output does not occur in this argument.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Approx.Repair Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- A parent with k levels of recursion still available. -/
structure Ready (p : Params G c) (k : ℕ) (A : Finset (Fin n)) : Prop where
  depth : k ≤ p.depth
  volume : (p.game A).volume A ≤ p.budget (p.depth - k)
  exterior : ExteriorRouting G c p.top A
    (2 * ((p.depth - k : ℕ) : ℝ) * p.η) (2 * ((p.depth - k : ℕ) : ℝ) * p.K)

variable (p : Params G c) {k : ℕ} {A B : Finset (Fin n)} {s : Split n}

-- Sketch: At the root no exterior edges have been created.
theorem ready_root : Ready p p.depth univ where
  depth := le_rfl
  volume := by simpa using p.budget_root
  exterior := by simpa using exteriorRouting_initial G c p.top

-- Sketch: Even at maximum depth the cumulative sink factor is at most 1/2.
theorem prefix_rate (k : ℕ) : 2 * ((p.depth - k : ℕ) : ℝ) * p.η ≤ 1 := by
  have he := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le p.depth k)) p.η_pos.le
  linarith [p.depth_sink]

-- Sketch: Expose a uniform congestion budget to the fair-cut service.
theorem ready_diamond (h : Ready p k A) :
    Diamond G c p.top A (2 * p.depth * p.K) := by
  obtain ⟨t, ht, hf⟩ := exteriorRouting_diamond G c p.pos (prefix_rate p k) h.exterior
  refine ⟨t, ht, route_mono G c (fun e => (p.pos e).le) ?_ hf⟩
  have := p.K_pos
  gcongr
  exact Nat.sub_le _ _

-- Sketch: Each recursive edge charges the current split, then passes
-- the exterior routing and smaller volume budget to its child.
theorem ready_child (h : Ready p (k + 1) A) (hs : Split.Valid p A s)
    (hB : B = s.U ∨ B = A \ s.U)
    (hv : (p.game B).volume B ≤ (1 - p.loss) * (p.game A).volume A) :
    Ready p k B := by
  have hd := h.depth
  have he : p.depth - k = p.depth - (k + 1) + 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [he]
    exact p.budget_next h.volume hv
  · rw [he]
    exact exteriorRouting_child G c p.pos p.top hs.subset hB _ p.η_pos.le p.K_pos.le
      (prefix_rate p _) h.exterior hs.routing

end BlockFlow.Approx.Level
