import BlockFlow.Impl.Fair.GridCorrection
import BlockFlow.Impl.Fair.Finalize

/-!
# Final correction and scaling grid

The common denominator gains the scale ε/24 once, followed by
one factor per correction stage and one final reciprocal.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.ForestRouting

theorem target (s t : Fin n) {a : ℚ} (ha : Denom D a) :
    RatPost (targetM s t a) (On D) := by
  unfold targetM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  refine (sub (Denom.zero D) ha).bind fun b hb => RatPost.pure ?_
  intro i
  dsimp only
  split_ifs <;> first | exact Denom.zero D | exact ha | exact hb

def shrink (ε : ℚ) : ℚ := 1 / (1 + ε / 8)

theorem rescale (ε : ℚ) {f r : Fin m → ℚ} (hf : On D f) (hr : On D r) :
    RatPost (rescaleM ε f r) (On (D * (shrink ε).den)) := by
  unfold rescaleM
  refine RatPost.atValue (1 : ℚ) rfl ?_
  refine RatPost.atValue (8 : ℚ) rfl ?_
  refine RatPost.atValue (ε / 8) rfl ?_
  refine RatPost.atValue (1 + ε / 8) rfl ?_
  refine RatPost.atValue (shrink ε) rfl ?_
  rw [Nat.mul_comm]
  refine gather fun i => (add (hf i) (hr i)).bind fun a ha => ?_
  exact mul (show Denom (shrink ε).den (shrink ε) from dvd_refl _) ha

def finalGrid (D k m : ℕ) (ε : ℚ) :=
  D * (ε.den * 24) * factor k ^ Nat.clog 2 m * (shrink ε).den

theorem finalize (x : Euler.Input n m) (tree : Postorder n m) {c : Fin m → ℚ}
    (hc : On D c) {p : RouteCall ℚ n m} {k : ℕ} (hp : Routes p k) (s t : Fin n)
    (ε q : ℚ) {a : IterationData ℚ n m} (ha : IterOn D a) :
    RatPost (finalizeM x tree c p s t ε q a)
      (fun y => ∀ f, y = some f → On (finalGrid D k m ε) f) := by
  unfold finalizeM
  refine (target s t ha.2).bind fun w hw => ?_
  refine (remainder (storedGraph x) ha.1 hw).bind fun b hb => ?_
  refine RatPost.atValue (24 : ℚ) rfl ?_
  refine RatPost.atValue (ε / 24) rfl ?_
  have hk : Denom (ε.den * 24) (ε / 24) := by
    simpa using (show Denom ε.den ε from dvd_refl _).div_nat 24
  have hs : Scaled (D * (ε.den * 24)) c (ε / 24) := by
    intro e
    rw [mul_comm (ε / 24)]
    exact (hc e).mul hk
  have hd := dvd_mul_right D (ε.den * 24)
  refine (correct hp x tree q (Nat.clog 2 m) hs (hb.mono hd)).bind fun y hy => ?_
  cases y with
  | none => exact RatPost.pure (by simp)
  | some r =>
    have hf := ha.1.mono (hd.trans (dvd_mul_right _ (factor k ^ Nat.clog 2 m)))
    refine (rescale ε hf (hy r rfl)).bind fun f h => ?_
    exact RatPost.pure (by simpa [finalGrid] using h)

end BlockFlow.Impl.Fair.Grid
