import BlockFlow.Ipm.Nonlinear.Sparse.Aggregate

/-! # Recover coordinate arrays from the singleton builder

Only its nonzero rows and scalar data are consumed. Reindexing
does not change the order of entries within a row. The sparse
transpose constructs the new column order after regrouping.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Rbcd Impl Cache

variable {N p q n m k : ℕ} {V : Type}

def pull (d : SysData V n m k) (e : Fin N ≃ Fin n) (f : Fin p ≃ Fin m)
    (block : Fin N → Fin q) (single : Fin n → Fin k) : Input V N p q where
  blk := block
  rows c := List.ofFn fun t => (f.symm (d.rowCol (e c) t), d.rowVal (e c) t)
  weights c := List.ofFn fun t => (f.symm (d.rowCol (e c) t), d.rowAbs (e c) t)
  initial c := d.F0 (single (e c))
  g j := d.g (f j)
  lo c := d.lo (e c)
  mu := d.mu

-- Sketch: The inverse column equivalence preserves injectivity
-- and transports each nonzero key with its value.
theorem row_rep (f : Fin p ≃ Fin m) (key : Fin k → Fin m)
    (val : Fin k → ℝ) (g : Fin p → ℝ) (hi : Function.Injective key)
    (hs : ∀ j, g j ≠ 0 ↔ ∃ t, key t = f j) (hv : ∀ t, val t = g (f.symm (key t))) :
    EntriesRep (List.ofFn (fun t => (f.symm (key t), val t))) g := by
  constructor
  · rw [List.map_ofFn, List.nodup_ofFn]
    exact f.symm.injective.comp hi
  · intro j
    rw [List.map_ofFn, List.mem_ofFn, hs]
    simp only [Function.comp_apply, Equiv.symm_apply_eq]
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hv i

variable {S T : SaddleSystem}

/-- The fields which agree after splitting the blocks, freezing
the gradient at zero displacement and renumbering coordinates. -/
structure Agreement (S T : SaddleSystem) (e : Fin S.N ≃ Fin T.N)
    (f : Fin S.p ≃ Fin T.p) : Prop where
  M : ∀ c j, T.M (e c) (f j) = S.M c j
  g : ∀ j, T.g (f j) = S.g j
  initial : ∀ c, T.F 0 (e c) = S.F 0 c
  lo : ∀ c, T.lo (e c) = S.lo c
  mu : T.mu = S.mu

theorem pull_rep {d : SysData ℝ T.N T.p T.q} (hd : d.Rep T)
    {e : Fin S.N ≃ Fin T.N} {f : Fin S.p ≃ Fin T.p} (h : Agreement S T e f) :
    (pull d e f S.blk T.blk).Rep S := by
  obtain ⟨_, hinv, hi, hs, hv, _, _, _, hg, hF, hl, hm, _⟩ := hd
  refine ⟨rfl, ?_, ?_, ?_, fun j => (hg _).trans (h.g j),
    fun c => (hl _).trans (h.lo c), hm.trans h.mu⟩
  · intro c
    refine row_rep f _ _ _ (hi _) (fun j => ?_) (fun t => ?_)
    · rw [← h.M, hs]
    · rw [(hv _ t).1, ← h.M, Equiv.apply_symm_apply]
  · intro c
    refine row_rep f _ _ _ (hi _) (fun j => ?_) (fun t => ?_)
    · rw [abs_ne_zero, ← h.M, hs]
    · rw [(hv _ t).2, ← h.M, Equiv.apply_symm_apply]
  · intro c
    have hb : Function.Injective T.blk := Function.LeftInverse.injective (g := d.coord) hinv
    change d.F0 (T.blk (e c)) = _
    rw [hF, Finset.sum_eq_single (e c), h.initial]
    · intro b hmem hne
      exact (hne (hb (Finset.mem_filter.mp hmem).2)).elim
    · simp

end BlockFlow.Ipm.Nonlinear.Sparse
