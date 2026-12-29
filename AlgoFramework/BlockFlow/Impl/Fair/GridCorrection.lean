import BlockFlow.Impl.Fair.GridForest
import BlockFlow.Impl.Fair.GridIteration
import BlockFlow.Impl.Fair.CorrectFlow

/-!
# Denominator growth of the correction loop

Track the products of the current scale and the original capacities.
Each recursion halves that scale and introduces one directed mean.
The residual and the scaled capacities share one grid throughout.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.ForestRouting

variable {c : Fin m → ℚ} {κ : ℚ}

def Scaled (D : ℕ) (c : Fin m → ℚ) (κ : ℚ) := ∀ e, Denom D (κ * c e)

theorem Scaled.halve (h : Scaled D c κ) (k : ℕ) :
    Scaled (D * factor k) c (κ / 2) := by
  intro e
  rw [div_mul_eq_mul_div, factor, ← Nat.mul_assoc]
  apply Denom.mono _ (dvd_mul_right _ _)
  simpa using (h e).div_nat 2

theorem scale (h : Scaled D c κ) : RatPost (scaleCapsM κ c) (On D) := by
  refine gather fun e => ?_
  intro v hv
  change some (κ * c e) = some v at hv
  exact Option.some.inj hv ▸ h e

variable {p : RouteCall ℚ n m} {k : ℕ} (hp : Routes p k)
include hp

theorem contract (h : Scaled D c κ) (η : ℚ) (b : Fin n → ℚ) :
    RatPost (contractM p c κ η b) (fun y => ∀ f, y = some f → On (D * factor k) f) := by
  unfold contractM
  refine (scale h).bind fun u hu => ?_
  refine (hp b (u := ⟨u, u⟩) u (Vector.replicate n false) η ⟨hu, hu⟩).bind fun r hr => ?_
  rcases r with _ | (S | f)
  · exact RatPost.pure (by simp)
  · exact RatPost.pure (by simp)
  · have he : D * rounds k ∣ D * factor k := by
      rw [factor, Nat.mul_comm 2, ← Nat.mul_assoc]
      exact dvd_mul_right _ _
    exact RatPost.pure (by simpa using (hr f rfl).mono he)

variable (x : Euler.Input n m) (tree : Postorder n m)

theorem correctLoop (η : ℚ) (j : ℕ) (hc : Scaled D c κ) {b : Fin n → ℚ} (hb : On D b) :
    RatPost (correctLoopM x tree c p 2 η j κ b)
      (fun y => ∀ f, y = some f → On (D * factor k ^ j) f) := by
  induction j generalizing D κ b with
  | zero =>
    rw [correctLoopM, pow_zero, Nat.mul_one]
    refine (route x tree hb).bind fun z hz => ?_
    exact RatPost.pure (by simpa using (show On D (vectorFn z.value) from hz))
  | succ j ih =>
    rw [correctLoopM, pow_succ', ← Nat.mul_assoc]
    refine (contract hp hc η b).bind fun y hy => ?_
    cases y with
    | none => exact RatPost.pure (by simp)
    | some f =>
      have hf := hy f rfl
      refine (remainder (storedGraph x) hf (hb.mono (dvd_mul_right _ _))).bind fun d hd => ?_
      refine RatPost.atValue (κ / 2) rfl ?_
      refine (ih (hc.halve k) hd).bind fun r hr => ?_
      cases r with
      | none => exact RatPost.pure (by simp)
      | some g =>
        have hf' := hf.mono (dvd_mul_right _ (factor k ^ j))
        refine (gather fun e => add (hf' e) (hr g rfl e)).bind fun z hz => ?_
        exact RatPost.pure (by simpa using hz)

theorem correct (q : ℚ) (j : ℕ) (hc : Scaled D c κ) {b : Fin n → ℚ} (hb : On D b) :
    RatPost (correctFlowM x tree c p q κ j b)
      (fun y => ∀ f, y = some f → On (D * factor k ^ j) f) := by
  unfold correctFlowM
  refine RatPost.atValue (2 : ℚ) rfl ?_
  refine RatPost.next fun _ => RatPost.next fun _ => RatPost.next fun η => ?_
  exact correctLoop hp x tree η j hc hb

end BlockFlow.Impl.Fair.Grid
