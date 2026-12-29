import BlockFlow.Gen.BregGrid.LocalPrice
import BlockFlow.Gen.BregGrid.PriceCorrection

/-! The actual finite price and response - data machine theorems with the
quantitative real - law predicates. Numerical output equations are
retained for composition with the sparse source implementation. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Price Formalgo MachineKit

def CachedValid (x : CachedInput) (y : Parts) : Prop :=
  y = cachedPredict x ∧ ∀ (p : PriceParams) (q ed ew M D : ℝ),
    p.Approx (cachedPrepare x) q ed ew M D → PriceParams.exponentError q ed ew M D ≤ 1 / 4 →
    2 * (1 + |p.prediction|) ≤ (x.1 : ℝ) →
      |value x.2.1.1 y - p.prediction| ≤
        2 * (1 + |p.prediction|) * PriceParams.exponentError q ed ew M D

def ResponseValid (x : LocalInput) (y : Parts × Parts) : Prop :=
  y = responseData x ∧ ∀ (p : PriceParams) (q ed ew M D : ℝ),
    p.Approx (prepare x) q ed ew M D →
      |value x.2.1 y.1 - p.rate| ≤ q + PriceParams.rateError q ew ∧
      |value x.2.1 y.2 - p.rhs| ≤ PriceParams.exponentError q ed ew M D

def CorrectionValid (x : CorrectionInput) (y : Parts) : Prop :=
  y = correctPrice x ∧ ∀ (p : CorrectionParams) (q M : ℝ), p.Approx x q M →
    CorrectionParams.exponentError q M ≤ 1 / 4 → 2 * (1 + |p.result|) ≤ (x.2.1 : ℝ) →
      |value x.1 y - p.result| ≤ 2 * (1 + |p.result|) * CorrectionParams.exponentError q M

theorem cached_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin
      (⟨CachedValid⟩ : IOSpec CachedInput Parts)
      (fun x => C * Control.total cachedWork x) := by
  obtain ⟨C,PC,hPC,alg,hs,ht⟩ := cachedCompiled
  refine ⟨C,PC,hPC,alg,?_,ht⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x
  refine ⟨y,hy,?_⟩
  change y = cachedPredict x at he
  rw [he]
  exact ⟨rfl,fun _ _ _ _ _ _ h hE hc => PriceParams.cached_predict_approx h hE hc⟩

theorem response_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin
      (⟨ResponseValid⟩ : IOSpec LocalInput (Parts × Parts))
      (fun x => C * Control.total
        (fun i : LocalInput => i.1.length + hWork i.2.1 i.2.2.1 + 8) x) := by
  obtain ⟨C,PC,hPC,alg,hs,ht⟩ := responseCompiled
  refine ⟨C,PC,hPC,alg,?_,ht⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x
  refine ⟨y,hy,?_⟩
  change y = responseData x at he
  rw [he]
  exact ⟨rfl,fun _ _ _ _ _ _ h => ⟨h.rate_grid_error,h.rhs_error⟩⟩

theorem correction_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin
      (⟨CorrectionValid⟩ : IOSpec CorrectionInput Parts)
      (fun x => C * Control.total correctionWork x) := by
  obtain ⟨C,PC,hPC,alg,hs,ht⟩ := correctionCompiled
  refine ⟨C,PC,hPC,alg,?_,ht⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x
  refine ⟨y,hy,?_⟩
  change y = correctPrice x at he
  rw [he]
  exact ⟨rfl,fun _ _ _ h hE hc => CorrectionParams.correct_price_approx h hE hc⟩

end BlockFlow.Gen.BregGrid
