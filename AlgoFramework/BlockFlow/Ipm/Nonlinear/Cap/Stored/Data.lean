import BlockFlow.Ipm.Nonlinear.Cap.Stored.Count
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Price
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Charge
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Acceptance
import BlockFlow.Ipm.Nonlinear.Cap.Projected

/-! # The data shared by one capped numerical trial

The solution and exact responses appear only in the analysis. The
transition uses the rounded selector and the supplied local responses.
The two scalar error bounds cover input magnitudes and price writes. -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

/-- The nonlinear call plan supplies the trial budget and the local
regularity estimates. The approximation may use exact arithmetic. -/
structure Trial (S : SaddleSystem) (D K : ℕ) where
  rs : Fin S.N → ℝ
  vs : Fin S.p → ℝ
  U : ℝ
  s : ℝ
  k : ℝ
  Lc : ℕ
  radius : ℝ
  LF : ℝ
  η : ℝ
  ζ : ℝ
  ε : ℝ
  resp : Response S
  approx : Response S
  solution : S.IsSolution rs vs
  initial : Initial S rs vs U
  rows : ∀ c, ∑ j, |S.M c j| ≤ s
  hs : 1 ≤ s
  dim : ∀ i, (S.blockDim i : ℝ) ≤ k
  hk : 1 ≤ k
  support : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc
  exact_response : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i)
  region : Region S rs resp approx (cutoff U) (priceBound U) ε LF radius
  budget : TrialBudget S U s k (priceBound U) radius LF η ζ ε Lc D K

/-- The cap and sampling error are separate from the response tolerance.
A sparse correction needs only a one-norm bound on the modified prices. -/
structure Precision (t : Trial S D K) where
  mag : SamplingMagnitudes S
  B : ℝ
  M : ℝ
  e : ℝ
  p : ℝ
  cap_lower : rate t.U (t.s*t.k) ≤ B
  cap_error : B - rate t.U (t.s*t.k) ≤ e
  accurate : mag.Accurate e
  cover : cutoff t.U ≤ M
  count : (S.q : ℝ) ≤ M
  sample : (1024*M^4*e + e) * ((S.p+S.q : ℝ) * (2*(2048*t.U)^2)) ≤ allowance t.ζ K
  nonneg : 0 ≤ p
  guard : p ≤ 1
  price : 4*(priceBound t.U+1)*p ≤ allowance t.ζ K

abbrev Draw (D : ℕ) := Fin D × Fin D
abbrev Prices (S : SaddleSystem) := Fin (S.p+S.q) → Fin S.p → ℝ

variable {t : Trial S D K} (q : Precision t)

noncomputable def Precision.select (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :=
  q.mag.system.sel2 q.B D r v

noncomputable def Precision.step (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (rounded : Prices S) :=
  Driver.gridStep S (q.select r v) (t.approx r v) rounded r v

def Precision.Close (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (rounded : Prices S) : Prop :=
  ∀ l, ∑ j, |rounded l j - (S.optStep (t.approx r v) r v l).2 j| ≤ q.p

end BlockFlow.Ipm.Nonlinear.Cap.Stored
