import BlockFlow.Ipm.Driver.TrimWork
import BlockFlow.Impl.Layout.Represented

/-! # Reuse the verified trim for arbitrary cost blocks

The trimming program reads edge groups, coefficients and the point.
It never queries a cost. Give its layout one index per group while
leaving the optimization instance and its costs unchanged.
-/
namespace BlockFlow.Ipm.Nonlinear

open Driver Loop Gen Gen.Curvature Impl Spec Engine
variable {I : BlockInstance}

/-- A view used only to establish the input layout of the trim method. -/
def groupView (I : BlockInstance) : BlockInstance where
  n := I.n
  m := I.m
  J := I.J
  K := I.J
  G := I.G
  lower := I.lower
  upper := I.upper
  demand := I.demand
  coeff := I.coeff
  group := I.group
  block := id
  cost _ _ := 0
  lower_lt_upper := I.lower_lt_upper
  coeff_pos := I.coeff_pos
  group_nonempty := I.group_nonempty
  cost_local _ _ _ _ := rfl
  cost_nonneg _ _ _ := le_rfl
  cost_convex _ := convexOn_const 0 (Center.convex_nonneg I.J)
  cost_continuous _ := continuousOn_const

def trimFrame (s : IpmState I) : IpmIn ℝ I.n I.m I.J 0 I.J :=
  Layout.frame (I := groupView I) Function.bijective_id s.X s.y ⟨s.st.tau,s.st.c⟩
    (fun _ => s.st.tau) (Vector.replicate 0 []) s.st.tau s.st.tau s.st.tau

theorem trimFrame_rep (s : IpmState I) :
    (trimFrame s).Rep (groupView I) s.X s.y ⟨s.st.tau,s.st.c⟩ (fun _ => s.st.tau) []
      s.st.tau s.st.tau s.st.tau :=
  Layout.frame_rep (I := groupView I) Function.bijective_id s.X s.y ⟨s.st.tau,s.st.c⟩
    (fun _ => s.st.tau) (cs := []) (rows := Vector.replicate 0 []) (fun i => Fin.elim0 i)
    s.st.tau s.st.tau s.st.tau

noncomputable def multipliers (R : ℝ) (s : IpmState I) :=
  evalExact (trimLamM (trimFrame s) (75 * scaleBits R))

-- Sketch: The uniform schedule depth dominates the depth needed by every
-- group. The trim contract uses only fields shared by I and its group view.
theorem multipliers_ok {f₀ : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf : I.StrictlyFeasible f₀) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f₀ L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f₀ L R) (costGrad I.totalCost) ε p r s) :
    TrimOK s (multipliers R s) := by
  apply evalExact_of_link (trimLamM_spec (groupView I) s.X hs.ipm.2.1 s.y
    ⟨s.st.tau,s.st.c⟩ (fun _ => s.st.tau) [] _ (trimFrame_rep s) (75 * scaleBits R) ?_)
  intro j
  have hp : 0 < I.loadOf s.X j := hs.ipm.2.1 (.inr (.inr j))
  have hd := active_trimDepth_le hf hc hm h hs
  have hnb := trimDepth_spec hs.ipm.2.1 j
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)).trans hnb

-- Sketch: Reuse the member scan count and bound J by the number of
-- edges. The same 3120 m log R allowance covers the fixed public depth.
theorem trim_within (s : IpmState I) {R : ℝ} (hR : 2 ≤ R) (hm : 1 ≤ (I.m : ℝ))
    (hCost : ℕ) :
    (trimLamM (trimFrame s) (75 * scaleBits R)).Within (opFee hCost)
      (3120 * I.m * scaleBits R) := by
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hm1 : 1 ≤ I.m := by exact_mod_cast hm
  have hbits : 1 ≤ scaleBits R := scaleBits_pos hR
  refine (trimLamM_within (trimFrame s) (75 * scaleBits R) hCost).mono ?_
  have hscan : (∑ j : Fin I.J, (((trimFrame s).members j).length + 1)) = I.m + I.J :=
    represented_member_scan (trimFrame_rep s)
  rw [hscan]
  calc
    20 * (I.J + 1) + 20 * (75 * scaleBits R + 2) * (I.m + I.J) ≤
        40 * I.m + 20 * (75 * scaleBits R + 2) * (2 * I.m) := by
      have hJ1 : I.J + 1 ≤ 2 * I.m := by omega
      have hJ2 : I.m + I.J ≤ 2 * I.m := by omega
      have ha : 20 * (I.J + 1) ≤ 40 * I.m := by
        rw [show 40 * I.m = 20 * (2 * I.m) by ring]
        exact Nat.mul_le_mul_left 20 hJ1
      have hb : 20 * (75 * scaleBits R + 2) * (I.m + I.J) ≤
          20 * (75 * scaleBits R + 2) * (2 * I.m) := by gcongr
      exact Nat.add_le_add ha hb
    _ ≤ 3120 * I.m * scaleBits R := by
      have h1 : 40 * I.m ≤ 40 * I.m * scaleBits R := by
        simpa using Nat.mul_le_mul_left (40 * I.m) hbits
      have hd : 75 * scaleBits R + 2 ≤ 77 * scaleBits R := by omega
      have h2 : 20 * (75 * scaleBits R + 2) * (2 * I.m) ≤
          20 * (77 * scaleBits R) * (2 * I.m) := by gcongr
      calc
        _ ≤ 40 * I.m * scaleBits R + 20 * (77 * scaleBits R) * (2 * I.m) :=
          Nat.add_le_add h1 h2
        _ = _ := by ring

end BlockFlow.Ipm.Nonlinear
