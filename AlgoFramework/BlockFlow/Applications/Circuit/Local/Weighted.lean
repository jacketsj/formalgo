import BlockFlow.Applications.Circuit.Local.Saddle
import BlockFlow.Applications.Circuit.Curvature
import BlockFlow.Applications.Circuit.Precision.Physical.Width.Service
import BlockFlow.Ipm.Nonlinear.Cache.Live.Response

/-! # Weighted error of the compiled circuit service -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.FloatWords

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

-- Sketch: allocate enough bits for both value and gradient accuracy
-- on the actual prepared circuit. The derivative estimate is measured
-- against cost divided by the positive input coordinate.
noncomputable def precisionBits (Q : ℕ) (η : ℝ) : Nat :=
  max 1 (scaleBits (512*(Q:ℝ)^4/min 1 η))

theorem precisionBits_enough {Q : ℕ} {η : ℝ} (hη : 0<η) :
    1 ≤ precisionBits Q η ∧ 512*(Q:ℝ)^4 ≤ min 1 η*(scale (precisionBits Q η):ℝ) := by
  refine ⟨le_max_left _ _,?_⟩
  have ht : 0 < min 1 η := by positivity
  have hd := le_dyadicScale (512*(Q:ℝ)^4/min 1 η)
  have hs : dyadicScale (512*(Q:ℝ)^4/min 1 η) ≤ (scale (precisionBits Q η):ℝ) := by
    unfold dyadicScale precisionBits scale
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have h := (div_le_iff₀ ht).mp (hd.trans hs)
  simpa [mul_comm] using h

-- Sketch: combine the finite service error with the explicit
-- precision budget, then multiply by the positive load.
theorem weighted_finite {J : ℕ} (c : Circuit J) (hs : c.SafeAtZero)
    (z : Fin J→ℝ) (hz : z ∈ posOrthant) (Q : ℕ) (hQ : 1≤Q)
    (hsz : c.size ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    {η : ℝ} (_hη : 0<η) (b : ℕ) (hb : 1≤b)
    (hbits : 512*(Q:ℝ)^4 ≤ min 1 η*(scale b:ℝ))
    (literal : ℝ→Words) (input : Fin J→Words) (hrep : LeafRep b literal input z) :
    ∀ j, |signedReal b (finiteService b c literal input).gradient[j.val]-costGrad c.cost z j| * z j ≤
      η*c.cost z := by
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hbudget := error_budget (R:=(Q:ℝ)) (n:=(c.size:ℝ)) (d:=(c.formalDegree:ℝ))
    (S:=(scale b:ℝ)) (ε:=min 1 η) (by exact_mod_cast hQ) (by exact_mod_cast hsz)
    (Nat.cast_nonneg _) (by exact_mod_cast hdegree c.out) (Nat.cast_nonneg _) hS (min_le_left _ _) hbits
  obtain ⟨hsmall,_,hg⟩ := hbudget
  have he := finite_service_error b hb c literal input z hrep hs hz Q hQ hdegree hsmall
  intro j
  have hne := hz j
  have hnon := c.nonneg hs (fun j => (hz j).le)
  have h := (le_div_iff₀ hne).mp (he.2 j)
  exact h.trans (mul_le_mul_of_nonneg_right (hg.trans (min_le_right _ _)) hnon)

open Precision.Physical Precision.Physical.Width MachineKit.Control Formalgo Formalgo.Lib.IR

-- Sketch: the compiled region returns precisely the finite service
-- gradient list. Read the same local index and apply weighted_finite.
-- Both arithmetic and the region's actual storage/control work are retained.
theorem physical_weighted :
    ∃ A : ℕ, ∀ {J : ℕ} (c : Circuit J) (hs : c.SafeAtZero)
      (z : Fin J→ℝ) (hz : z ∈ posOrthant) (Q : ℕ) (hQ : 1≤Q)
      (hsz : c.size≤Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val]≤Q)
      (η : ℝ) (hη : 0<η) (b E : ℕ) (hb : 1≤b)
      (hbits : 512*(Q:ℝ)^4 ≤ min 1 η*(scale b:ℝ))
      (literal : ℝ→Words) (input : Fin J→Words) (hrep : LeafRep b literal input z),
      LiteralWidths b E literal c.dag → (∀ j, LeafWidth b E (input j)) →
      let W := b + 2*Nat.clog 2 Q+3
      let C := cap b W E c.size Q
      let p := sourceStatic b C c literal input
      let out := verifiedEvaluator.run p
      C ≤ 2^(capBits b W E c.size Q) ∧
        total verifiedEvaluator.region.plan.cost p ≤ A*(c.size+J+1)*(b+W+1) ∧
        ∀ j : Fin J, |signedReal b (out.2.getD j.val default)-costGrad c.cost z j| * z j ≤
          η*c.cost z := by
  obtain ⟨A,hA⟩ := Width.service
  refine ⟨A,?_⟩
  intro J c hs z hz Q hQ hsz hdegree η hη b E hb hbits literal input hrep hL hI
  obtain ⟨hC,he,hwork⟩ := hA b E hb c literal input z hrep hs hz hL hI Q hQ hsz hdegree
  refine ⟨hC,hwork,?_⟩
  intro j
  try dsimp only at he
  rw [he]
  have hj : j.val < (finiteService b c literal input).gradient.toList.length := by simpa using j.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,Vector.getElem_toList]
  exact weighted_finite c hs z hz Q hQ hsz hdegree hη b hb hbits literal input hrep j

end BlockFlow.Applications.Circuit.Local
