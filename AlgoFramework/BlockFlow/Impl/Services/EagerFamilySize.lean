import BlockFlow.Impl.Services.EagerHierarchy
import BlockFlow.Impl.Hierarchy.WeightedVolume

/-!
# All-reply storage and weighted volume of eager graph replies

The graph service preserves the exact indexed row order and all
contents under erasure. The hierarchy's unconditional prefix
size and weighted-volume guarantees therefore apply to the actual
measured graph reply, including numerically invalid paths.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Ipm.PriceRep

variable {V : Type} [Inhabited V]

-- Sketch: A successful graph branch met the guarded dimensions.
-- Apply the all-reply size theorem to its scaled hierarchy.
theorem graphM_size (a : ℕ) (r : Online.Request V) :
    (graphM (builderM (V := V)) a r).Ensures (fun y =>
      ∀ f, y = some f →
      f.count ≤ levelCountBound (Online.bound r.ell) * (r.n + r.m) ∧
      Buckets.size f.rows ≤ levelCountBound (Online.bound r.ell) * (r.n + r.m) ∧
      r.n + r.m ≤ Online.bound r.ell) := by
  unfold graphM
  dsimp only
  split
  · rename_i h
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro w
    exact (builderM_size (splitGraph r.graph) w (Online.bound r.ell) (a + 1)
      h.1 h.2).weaken (fun _ hy f hf => ⟨(hy f hf).1, (hy f hf).2, h.1⟩)
  · exact (Method.ensures_pure _ _).mpr (by intro _ h; cases h)

-- Sketch: The same argument applies to arbitrary fixed
-- nonnegative vertex weights on the split graph.
theorem graphM_weight (a : ℕ) (r : Online.Request V) (w : Fin (r.n + r.m) → ℕ) :
    (graphM (builderM (V := V)) a r).Ensures (fun y =>
      ∀ f, y = some f →
      familyWeight w f ≤ levelCountBound (Online.bound r.ell) * ∑ u, w u) := by
  unfold graphM
  dsimp only
  split
  · rename_i h
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro c
    exact builderM_weight (splitGraph r.graph) c (Online.bound r.ell) (a + 1) h.1 h.2 w
  · exact (Method.ensures_pure _ _).mpr (by intro _ h; cases h)

-- Sketch: The measured graph erases to the original graph without
-- reordering rows or accessing their contents.
theorem fullMeasuredGraphM_size (a : ℕ) (r : Online.Request V) :
    (fullMeasuredGraphM a r).Ensures (fun y =>
      ∀ f, y.1 = some f →
      f.count ≤ levelCountBound (Online.bound r.ell) * (r.n + r.m) ∧
      Buckets.size f.rows ≤ levelCountBound (Online.bound r.ell) * (r.n + r.m) ∧
      r.n + r.m ≤ Online.bound r.ell) := by
  have h := graphM_size a r
  rw [← fullMeasuredGraphM_value, Method.ensures_map] at h
  exact h

-- Sketch: Exact output equality preserves all row members and
-- hence their weighted visit count.
theorem fullMeasuredGraphM_weight (a : ℕ) (r : Online.Request V)
    (w : Fin (r.n + r.m) → ℕ) :
    (fullMeasuredGraphM a r).Ensures (fun y =>
      ∀ f, y.1 = some f →
      familyWeight w f ≤ levelCountBound (Online.bound r.ell) * ∑ u, w u) := by
  have h := graphM_weight a r w
  rw [← fullMeasuredGraphM_value, Method.ensures_map] at h
  exact h

end BlockFlow.Impl.Services
