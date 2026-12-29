import BlockFlow.Ipm.Nonlinear.Sparse.Disjoint
import Engine.Library.FiberPlan

/-! # Grouping sparse rows into price neighborhoods -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Rbcd Engine Cache

variable {N p q : ℕ} {V : Type}

def members (blk : Fin N → Fin q) (i : Fin q) : List (Fin N) :=
  Buckets.row (Fibers.rows blk) i

def neighbors (blk : Fin N → Fin q) (w : Fin N → Entries V (Fin p)) (i : Fin q) :=
  (members blk i).flatMap w

variable {S : SaddleSystem} {w : Fin S.N → Entries ℝ (Fin S.p)}

-- Sketch: Two occurrences of a price in one block must arise from
-- the same coordinate. Each coordinate row is already duplicate-free.
theorem neighbors_rep (hd : DisjointRows S)
    (hw : ∀ c, EntriesRep (w c) (fun j => |S.M c j|)) (i : Fin S.q) :
    EntriesRep (neighbors S.blk w i) (S.mBlock i) := by
  have key (c j) : j ∈ (w c).map Prod.fst ↔ S.M c j ≠ 0 := by
    rw [(hw c).keys, abs_ne_zero]
  constructor
  · unfold neighbors members
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c _ => (hw c).nodup, ?_⟩
    apply (Fibers.nodup S.blk i).imp_of_mem
    intro c c' hc hc' hne j hj hj'
    exact hne (hd c c' j (((Fibers.mem _ _ _).mp hc).trans ((Fibers.mem _ _ _).mp hc').symm)
      ((key c j).mp hj) ((key c' j).mp hj'))
  · intro j
    unfold neighbors members
    rw [List.map_flatMap, List.mem_flatMap]
    simp only [Fibers.mem, key]
    constructor
    · rintro ⟨c,hc,hj⟩
      rw [magnitude hd hc hj]
      exact abs_ne_zero.mpr hj
    · intro h
      by_contra! hn
      exact h (Finset.sum_eq_zero fun c hc => abs_eq_zero.mpr (hn c (Finset.mem_filter.mp hc).2))
  · intro e he
    obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp he
    have hn := (key c e.1).mp (List.mem_map_of_mem he)
    exact ((hw c).value e he).trans (magnitude hd ((Fibers.mem _ _ _).mp hc) hn).symm

end BlockFlow.Ipm.Nonlinear.Sparse
