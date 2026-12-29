import BlockFlow.Ipm.StageChange
import BlockFlow.Ipm.Transfer
import BlockFlow.Ipm.Center

/-!
# A3d: stage changes keep J bounded for the new center (task A3d; part of C-A3)

Linear costs (`gC ≡ w`, the max-flow case), where `J` does not depend on the stage
(`Transfer.J_linear`). If `X` is within `J ≤ ξ²` (`ξ ≤ 1/20`) of the old center `U`, then for the
new center `V`: `J(V, X) ≤ (1 + 8ξ) J(V, U) + 16ξν` (`ratio_close` + `transfer_J`), and the jump
`J(V, U)` of each stage change (P10c) is at most `ν` (double τ) resp. `2ν + 1` (drop / halve c)
given the center-cost bound `G(V) ≤ 2ν + 1` (paper §6 "Center costs").

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow

variable {I : BlockInstance}

-- Sketch: `Transfer.ratio_close` at stage `st` gives |X/U − 1| ≤ 2ξ ≤ 1/10; `Transfer.transfer_J`
-- at stage `st'` with δ = 2ξ; J does not depend on the stage (`J_linear`).
theorem stage_transfer (w : Fin I.J → ℝ) (st st' : I.Stage) {U V X : I.Coord → ℝ}
    (hU : I.Pos U) (hV : I.Pos V) (hX : I.Pos X) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (hJ : I.Jmeas (fun _ => w) st U X ≤ ξ ^ 2) :
    I.Jmeas (fun _ => w) st' V X ≤ (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U + 16 * ξ * I.nu := by
  have hξ10 : ξ ≤ 1 / 10 := by linarith
  have hclose : ∀ i, |X i / U i - 1| ≤ 2 * ξ :=
    Transfer.ratio_close w st hU hX hξ0 hξ10 hJ
  have hδ0 : 0 ≤ 2 * ξ := by linarith
  have hδ : 2 * ξ ≤ 1 / 2 := by linarith
  have h := Transfer.transfer_J w st' hU hV hX hδ0 hδ hclose
  calc
    I.Jmeas (fun _ => w) st' V X
        ≤ (1 + 4 * (2 * ξ)) * I.Jmeas (fun _ => w) st' V U + 8 * (2 * ξ) * I.nu := h
    _ = (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U + 16 * ξ * I.nu := by ring

-- Sketch: `StageChange.double_tau`: J(V,U) = Σ k_i (1 − V_i/U_i) ≤ Σ k_i = ν (V, U > 0).
theorem jump_double_tau (w : Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, st.c i = 0)
    {U V : I.Coord → ℝ} {y yV : I.Row → ℝ} (hU : I.OnSlice U) (hUpos : I.Pos U)
    (hV : I.OnSlice V) (hVpos : I.Pos V) (hres : ∀ i, I.residual (fun _ => w) st U y i = 0)
    (hresV : ∀ i, I.residual (fun _ => w) ⟨2 * st.tau, fun _ => 0⟩ V yV i = 0) :
    I.Jmeas (fun _ => w) ⟨2 * st.tau, fun _ => 0⟩ V U ≤ I.nu := by
  have h := (StageChange.double_tau (fun _ => w) st hc hU hUpos hV (y := y) (yV := yV) hres hresV).2.1
  calc
    I.Jmeas (fun _ => w) ⟨2 * st.tau, fun _ => 0⟩ V U
        = ∑ i, I.mult i * (1 - V i / U i) := h
    _ ≤ ∑ i, I.mult i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hr : 0 < V i / U i := div_pos (hVpos i) (hUpos i)
          have hk := le_of_lt (I.mult_pos i)
          nlinarith
    _ = I.nu := I.sum_mult

-- Sketch: `StageChange.drop_c`: J(V,U) = Σ c_i (V_i − U_i) ≤ Σ c_i V_i ≤ G_st(V) (τ C ≥ 0:
-- costs are nonnegative, `cost_nonneg`; and G_st(V) = G_{st'}(V) + Σ c V … use the stated
-- hypothesis on G at the new stage plus Σ c_i V_i ≤ … ) — the hypothesis `hGV` bounds Σ c_i V_i.
theorem jump_drop_c (w : Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, 0 ≤ st.c i)
    {U V : I.Coord → ℝ} {y yV : I.Row → ℝ} (hU : I.OnSlice U) (hUpos : I.Pos U)
    (hV : I.OnSlice V) (hVpos : I.Pos V) (hres : ∀ i, I.residual (fun _ => w) st U y i = 0)
    (hresV : ∀ i, I.residual (fun _ => w) ⟨st.tau, fun _ => 0⟩ V yV i = 0)
    (hcV : ∑ i, st.c i * V i ≤ 2 * I.nu + 1) :
    I.Jmeas (fun _ => w) ⟨st.tau, fun _ => 0⟩ V U ≤ 2 * I.nu + 1 := by
  have h := (StageChange.drop_c (fun _ => w) st hc hU hUpos hV (y := y) (yV := yV) hres hresV).2
  calc
    I.Jmeas (fun _ => w) ⟨st.tau, fun _ => 0⟩ V U
        = ∑ i, st.c i * (V i - U i) := h
    _ ≤ ∑ i, st.c i * V i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci := hc i
          have hUi := le_of_lt (hUpos i)
          nlinarith
    _ ≤ 2 * I.nu + 1 := hcV

-- Sketch: `StageChange.halve_c`: J(V,U) = Σ c_i/2 (V_i − U_i) ≤ Σ c_i V_i / 2.
theorem jump_halve_c (w : Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, 0 ≤ st.c i)
    {U V : I.Coord → ℝ} {y yV : I.Row → ℝ} (hU : I.OnSlice U) (hUpos : I.Pos U)
    (hV : I.OnSlice V) (hVpos : I.Pos V) (hres : ∀ i, I.residual (fun _ => w) st U y i = 0)
    (hresV : ∀ i, I.residual (fun _ => w) ⟨st.tau, fun i => st.c i / 2⟩ V yV i = 0)
    (hcV : ∑ i, st.c i * V i ≤ 2 * I.nu + 1) :
    I.Jmeas (fun _ => w) ⟨st.tau, fun i => st.c i / 2⟩ V U ≤ 2 * I.nu + 1 := by
  have h := (StageChange.halve_c (fun _ => w) st hc hU hUpos hV (y := y) (yV := yV) hres hresV).2
  calc
    I.Jmeas (fun _ => w) ⟨st.tau, fun i => st.c i / 2⟩ V U
        = ∑ i, st.c i / 2 * (V i - U i) := h
    _ ≤ ∑ i, st.c i * V i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci := hc i
          have hUi := hUpos i
          have hVi := hVpos i
          have h1 : st.c i / 2 * (V i - U i) ≤ st.c i / 2 * V i := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith
          have h2 : st.c i / 2 * V i ≤ st.c i * V i := by
            have hcv : 0 ≤ st.c i * V i := mul_nonneg hci (le_of_lt hVi)
            nlinarith
          linarith
    _ ≤ 2 * I.nu + 1 := hcV

end BlockFlow.Ipm.Loop
