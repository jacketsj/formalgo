import BlockFlow.Impl.Fair.GridFinalize
import BlockFlow.Impl.Fair.CMGProvider

/-!
# A deterministic output grid for the complete fair callback

The grid is common to every returned edge, independent of the
comparison outcomes and of the capacities' magnitudes. It uses the
input common denominator, accuracy and public iteration counts.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.ForestRouting BlockFlow.Impl.CMGGame

def outputGrid (D m : ℕ) (a : FairCounts) (ε : ℚ) :=
  finalGrid (D * factor a.residual ^ a.outer) a.correction m ε

theorem pair (x : Euler.Input n m) (d : RowData n m L) (a : FairCounts)
    {c : Fin m → ℚ} (hc : On D c) (s t : Fin n) (ε q : ℚ) :
    RatPost (pairFromCountsM x d a c s t ε q)
      (fun y => ∀ S f, y = some (S, f) → On (outputGrid D m a ε) f) := by
  unfold pairFromCountsM pairMWith
  refine RatPost.next fun z => ?_
  have hr := @routing n m L (storedGraph x) d a.residual
  refine (iteration (storedGraph x) hr s t z.1 z.2 a.outer hc).bind fun y hy => ?_
  cases y with
  | none => exact RatPost.pure (by simp)
  | some u =>
    refine RatPost.next fun tree => ?_
    have hc' := hc.mono (dvd_mul_right _ (factor a.residual ^ a.outer))
    refine (finalize x tree.value hc' (routing (storedGraph x) d a.correction) s t ε q
      (hy u rfl)).bind fun r h => ?_
    cases r with
    | none => exact RatPost.pure (by simp)
    | some f => exact RatPost.pure (by simpa [outputGrid] using h f rfl)

variable {k l : ℕ}

theorem reply (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (B r : ℕ) (ε q : ℚ) {c : Fin (l + (k + (k + k))) → ℚ} (hc : On D c) :
    RatPost (hierarchyFairCall x d B r ε q c)
      (fun y => ∀ z, y = some z →
        On (outputGrid D (l + (k + (k + k))) (publicCounts B r) ε) z.f) := by
  unfold hierarchyFairCall fairReplyM hierarchyPairM
  refine (pair x d (publicCounts B r) hc _ _ ε q).bind fun y hy => ?_
  rcases y with _ | ⟨S, f⟩
  · exact RatPost.pure (by simp)
  · refine RatPost.pure ?_
    intro z hz
    cases Option.some.inj hz
    rw [(fairDataPlan_value S f).2]
    exact hy S f rfl

end BlockFlow.Impl.Fair.Grid
