import BlockFlow.Impl.Build.Scatter
import Engine.MethodGrowth

/-!
# Size of the sparse scatter under arbitrary replies

Count row and column payloads separately as two cells per insertion.
Each incidence may activate both directions, including on a loop.
No bound relies on the arithmetic values or on distinct keys.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

open Method

/-- Total payload before closing the two tables. -/
def cells (s : Entries V m J L K) := Buckets.size s.rows + Buckets.size s.cols

-- Sketch: Both indexed tables increase by one.
theorem cells_push (s : Entries V m J L K) (i j b) (v a : V) :
    cells (s.push i j b v a) = cells s + 2 := by
  obtain ⟨hr, hc⟩ := s.size_push i j b v a
  unfold cells
  rw [hr, hc]
  omega

-- Sketch: A skipped operation preserves the previous size.
theorem cond_growth {A : Type} {size : A → Nat} {d : ℕ} (b : Bool)
    (a : A) {p : Method (OpRet V) A} (h : Grows size (size a) d p) :
    Grows size (size a) d (l3a_cond b p a) := by
  cases b
  · exact Nat.le_add_right _ _
  · exact h

-- Sketch: The scalar payload does not affect the number of cells.
theorem flow_growth (k : Fin L) (denom : V) (s : Entries V m J L K) (e : Fin m) :
    Grows cells (cells s) 2 (crossFlow x k denom s e) := by
  unfold crossFlow
  apply Grows.any
  intro v
  apply Grows.any
  intro a
  exact (cells_push s _ _ _ v a).le

-- Sketch: The scalar payload does not affect the number of cells.
theorem slack_growth (k : Fin L) (denom : V) (s : Entries V m J L K) (e : Fin m) :
    Grows cells (cells s) 2 (crossSlack x k denom s e) := by
  unfold crossSlack
  apply Grows.any
  intro v
  apply Grows.any
  intro a
  exact (cells_push s _ _ _ v a).le

-- Sketch: Charge both conditional insertions for every incidence.
theorem inc_growth (k : Fin L) (mark : Fin (n + m) → Bool) (negW : V)
    (v : Fin n) (s : Entries V m J L K) (es : List (Fin m)) :
    Grows cells (cells s) (4 * es.length) (scatterInc x k mark negW v s es) := by
  induction es generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons e es ih =>
    rw [scatterInc, List.length_cons, show 4 * (es.length + 1) = 2 + (2 + 4 * es.length) by omega]
    refine (cond_growth _ s (flow_growth x k negW s e)).bind _ ?_
    intro a
    exact (cond_growth _ a (slack_growth x k negW a e)).bind _ ih

/-- The actual marked row volume, counting the supplied incidences. -/
def span (us : List (Fin (n + m))) :=
  (us.map fun u => (vinc x u).length + 2).sum

-- Sketch: An original vertex pays for its supplied incidence list.
-- A midpoint has at most one insertion per endpoint.
theorem scatter_growth (k : Fin L) (mark : Fin (n + m) → Bool) (W negW : V)
    (s : Entries V m J L K) (us : List (Fin (n + m))) :
    Grows cells (cells s) (4 * span x us) (scatter x k mark W negW s us) := by
  induction us generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons u us ih =>
    rw [scatter]
    cases h : finSumFinEquiv.symm u with
    | inl v =>
      have hu : u = l3a_origIdx (m := m) v := by
        simpa [l3a_origIdx] using congrArg finSumFinEquiv h
      refine ((inc_growth x k mark negW v s (x.inc v)).bind (4 * span x us) ih).mono ?_
      rw [hu]
      simp [span, vinc, l3a_origIdx]
      omega
    | inr e =>
      refine Grows.mono (d := 2 + (2 + 4 * span x us)) ?_ ?_
      · refine (cond_growth _ s (flow_growth x k W s e)).bind _ ?_
        intro a
        exact (cond_growth _ a (slack_growth x k W a e)).bind _ ih
      · simp only [span, List.map_cons, List.sum_cons]
        omega

end BlockFlow.Impl.Build
