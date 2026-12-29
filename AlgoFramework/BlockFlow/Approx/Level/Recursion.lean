import BlockFlow.Approx.Level.Ready
import BlockFlow.Approx.Level.MixingRoot
import BlockFlow.Approx.Level.Routing
import Engine.BinaryLawContract

/-!
# L10: conditional law of the clustering recursion

LRW §5.4. Each successful split preserves the top-down precondition
on every recursive child. Output mixing and boundary routing are
combined bottom-up. A failure can invalidate the precondition, so the
split service is only required to succeed given the current Diamond.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Gen.CutCoords Finset
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The split provider's obligation, conditional on an eligible parent. -/
def SplitGuarantee (p : Params G c) (draw : Finset (Fin n) → PMF (Split n)) (δ : ℝ≥0∞) : Prop :=
  ∀ A, Diamond G c p.top A (2 * p.depth * p.K) →
    Almost (draw A) (Split.Valid p A) δ

/-- The left child is clipped to A even on failed draws. On valid
splits the clipping is an identity. This keeps the sizes of the
children under control on every path. -/
noncomputable def clustering (p : Params G c) (draw : Finset (Fin n) → PMF (Split n)) :
    BinaryLaw (Finset (Fin n)) (Split n) (Fin n → ℕ) where
  stop A := decide ((p.game A).volume A = 0)
  finish _ := fun _ => 0
  draw := draw
  left A s := .inl (A ∩ s.U)
  right A s := if s.recurRight then .inl (A \ s.U) else .inr (fun _ => 0)
  merge _ s := join s.U

/-- Bottom-up obligations on one completed subtree. -/
def Certified (p : Params G c) (k : ℕ) (A : Finset (Fin n)) (Q : Fin n → ℕ) : Prop :=
  MixesPartition p A k Q ∧ RoutesPartition p A k Q

variable (p : Params G c) {draw : Finset (Fin n) → PMF (Split n)} {δ : ℝ≥0∞}

-- Sketch: No edge is split at a leaf. Its single output cell has zero
-- weight and therefore mixes at any nonnegative congestion.
theorem certified_leaf {A : Finset (Fin n)} (k : ℕ) (hz : ∀ v, dW G c p.top A v = 0) :
    Certified p k A (fun _ => 0) := ⟨mixes_leaf p A k 0 hz, routes_leaf p A k 0⟩

-- Sketch: A nonnegative summand of a zero total vanishes. The game
-- weighting is already zero outside the current parent.
theorem zero_weight {A : Finset (Fin n)} (hz : (p.game A).volume A = 0) (v : Fin n) :
    dW G c p.top A v = 0 := by
  let C := p.game A
  by_cases hv : v ∈ A
  · exact le_antisymm ((single_le_sum (f := C.weight)
      (fun u _ => C.weight_nonneg u) hv).trans hz.le) (C.weight_nonneg v)
  · exact C.weight_outside hv

-- Sketch: The budget rules out positive weight at the depth limit.
-- The prefix routing supplies Diamond for the draw. Either both
-- children recurse or the split already certifies the right cell.
theorem clustering_contract (hd : SplitGuarantee p draw δ) :
    (clustering p draw).Contract (Ready p) (fun _ => Split.Valid p) (Certified p) δ where
  limit := by
    intro A h
    exact certified_leaf p 0 (p.terminal_weight (by simpa using h.volume))
  stopped := by
    intro k A _ hs
    exact certified_leaf p _ (zero_weight p (of_decide_eq_true hs))
  draw := by
    intro k A h _
    exact hd A (ready_diamond p h)
  children := by
    intro k A s h _ hs
    change Ready p k (A ∩ s.U) ∧
      BinaryLaw.ready (Ready p k)
        (if s.recurRight then Sum.inl (A \ s.U) else Sum.inr (fun _ : Fin n => (0 : ℕ)))
    rw [inter_eq_right.mpr hs.subset]
    refine ⟨ready_child p h hs (.inl rfl) hs.left, ?_⟩
    split
    next ht => exact ready_child p h hs (.inr rfl) (hs.right ht)
    next => exact True.intro
  merge := by
    intro k A s _ _ hs l r hl hr
    change Certified p k (A ∩ s.U) l at hl
    rw [inter_eq_right.mpr hs.subset] at hl
    change BinaryLaw.answer (Certified p k)
      (if s.recurRight then Sum.inl (A \ s.U) else Sum.inr (fun _ => 0)) r at hr
    change Certified p (k+1) A (join s.U l r)
    by_cases he : s.recurRight = true
    · rw [if_pos he] at hr
      change Certified p k (A \ s.U) r at hr
      exact ⟨mixes_join p hs k hl.1 (fun _ => hr.1) (by simp [he]),
        routes_join p hs k hl.2 hr.2⟩
    · rw [if_neg he] at hr
      change r = fun _ => 0 at hr
      subst r
      exact ⟨mixes_join p hs k hl.1 (fun h => (he h).elim) (fun _ => rfl),
        routes_join p hs k hl.2 (routes_leaf p _ k 0)⟩

end BlockFlow.Approx.Level
