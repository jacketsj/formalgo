import BlockFlow.Impl.Finite.OuterStageWidth

/-! The actual finite seed has bounded unreduced stage fractions.
The doubled half-integral starting flow and slack are each at most
twice the input scale, as is the doubled starting objective. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings

variable (P : Input)
variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
include hF hcap

-- Sketch: The exact data scale dominates capacity and starting
-- objective; the retained seed has the doubled original values.
theorem finiteFirst_physicalStage (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (H : ℕ) (b : P.Setup) (hb : Setup.Rep P F b) :
    P.PhysicalStage b.ell (P.finiteFirstPlan orig cap F H b).value := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let f := (P.startPlan orig cap F).value
  let C2 := (P.startCost f).value
  have hB : d.R ≤ (2:ℝ)^b.ell := by rw [hb.bits]; exact le_dyadicScale d.R
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos d.data.two_le
  have hf (e : Fin P.redEdges) : ((f[e.val]:ℤ):ℝ)=2*P.start F e := P.startPlan_entry orig cap ho hc F e
  have hU (e : Fin P.redEdges) : ((b.data.upper[e.val]:ℤ):ℝ)=I.upper e := by
    have h := congrFun hb.grid.upper e
    change b.data.upper[e.val]=_ at h
    rw [h,P.reduced_upper_int F hcap]
  have hUle (e : Fin P.redEdges) : I.upper e ≤ d.R := by
    have h := d.data.cap_le e
    change I.upper e-0 ≤ _ at h
    rwa [sub_zero] at h
  have hpow : (2:ℝ)^(b.ell+1)=2*(2:ℝ)^b.ell := by rw [pow_succ,mul_comm]
  have hfit (z : ℤ) (hz : (z:ℝ) ≤ 2*d.R) : NatFits z.toNat (b.ell+1) := by
    unfold NatFits
    by_cases h : 0 ≤ z
    · have hcast : (z.toNat:ℝ)=(z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      have hh : (z.toNat:ℝ) ≤ (2:ℝ)^(b.ell+1) := by rw [hcast,hpow]; linarith
      exact_mod_cast hh
    · rw [Int.toNat_eq_zero.mpr (by omega)]
      exact Nat.zero_le _
  have hff (e : Fin P.redEdges) : NatFits f[e.val].toNat (b.ell+1) := by
    apply hfit
    rw [hf]
    linarith [(P.start_strict F hcap).1 e |>.2,hUle e]
  have hsl (e : Fin P.redEdges) : NatFits (2*b.data.upper[e.val]-f[e.val]).toNat (b.ell+1) := by
    apply hfit
    push_cast
    rw [hU,hf]
    have hp := (P.start_strict F hcap).1 e |>.1
    change 0 < P.start F e at hp
    linarith [hUle e]
  have hcost : NatFits C2.toNat (b.ell+1) := by
    apply hfit
    rw [show (C2:ℝ)=2*I.totalCost (P.start F) from P.startCost_eq F hcap f hf]
    have h := d.data.cost_le
    change I.totalCost (I.load (P.start F)) ≤ d.R at h
    rw [P.reduced_load F hcap] at h
    linarith
  have hinit := StageData.initial_width f b.data.upper C2.toNat (b.ell+1) (by omega) hff hsl hcost
  refine ⟨le_rfl,?_,Nat.zero_le _⟩
  exact hinit.mono (by change b.ell+1+5 ≤ 8*b.ell+0; omega)

end BlockFlow.MaxFlow.Input
