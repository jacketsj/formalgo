import BlockFlow.Ipm.NewPoint
import BlockFlow.Ipm.MoveSize
import BlockFlow.Rbcd.ProgressBounds

/-!
# Paper Lemma 2.2 in explicit form (one refinement step), task P8

For any parameters `h, α > 0`, `µ ∈ (0, 1]` and any approximate solution `(r, v)` of the
refinement system (P8c) with all residual coordinates `≤ η`, `2η ≤ µ`, and `r` in the domain,
the new point `X' = X ∘ (1 + h r)`, `y' = y + αh Q v` satisfies explicit bounds. The paper's
parameter choice turns them into `J ≤ Γ/2`, `‖W'e'‖₁ ≤ √m Γ/2`, `G ≤ 200m/ε` (task P8d).

Composition of P5 (move sizes), P7 (price representation), P8b2 (moves to the center, J
pairing), P8b3 (progress bounds), P8b4 (new-point bounds).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow BlockFlow.Ipm.PriceRep Finset

variable {I : BlockInstance}

/-- Bound on the primal move `Br = (Γ + √(νΓ))/h`. -/
noncomputable def moveBr (I : BlockInstance) (Γ h : ℝ) : ℝ := (Γ + Real.sqrt (I.nu * Γ)) / h

/-- Bound on the price move `Bv = (4 + 4q)/(αh) · ((Γ + √(νΓ)) + wres + 12L(√(G Γ) + Γ))`. -/
noncomputable def moveBv (I : BlockInstance) (Γ h α q L wres G : ℝ) : ℝ :=
  (4 + 4 * q) / (α * h) * ((Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ))

-- Sketch: Let S := system … and obtain r₀, v₀ from `center_moves` (P8b2). Their norms:
-- Σ|r₀| = (Σ|Xs − X|/X)/h ≤ moveBr by `MoveSize.rel_move_le` (P5); Σ|v₀| ≤ moveBv by
-- `center_moves`' bound and `MoveSize.price_move_le` (P5) (wres := weightedResidual X y).
-- (1) `pairing_eq_J` turns the pairing into J(X')/(αh²); `progress_bounds` (P8b3) with Br, Bv
-- gives J(X')/(αh²) ≤ µ psi0 + η(N + p + Br + Bv) and the Φ bound; multiply by αh² > 0.
-- (2) is the Φ part of `progress_bounds` directly.
-- (3) Sum `primal_bound` (P8b4) over coordinates (reindex `Fin N` ↔ `Coord`), with
-- |H t| ≤ log₂(1 + |t|) + 1 (`BlockFlow.abs_H_le_log`).
/-- **Paper Lemma 2.2, explicit form.** -/
theorem refine_explicit {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu q η Γ : ℝ}
    (hyp : Hyp I X 𝒞 (Gen.Curvature.costGrad I.totalCost) h α mu)
    (hG : I.G.Connected) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ 𝒞)
    (h𝒞 : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I X) 𝒞 q)
    {Xs : I.Coord → ℝ} {ys : I.Row → ℝ} (hXs : I.Pos Xs) (hslice : I.OnSlice Xs)
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    (hΓ : 0 ≤ Γ) (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (hr : ∀ c, -1 / h < r c) (hη : 0 ≤ η) (hημ : 2 * η ≤ mu)
    (hres_p : ∀ j, |(system X y st _ 𝒞 hyp hτ.le).priceResidual r v j| ≤ η)
    (hres_d : ∀ c, |(system X y st _ 𝒞 hyp hτ.le).primalResidual r v c| ≤ η) :
    let X' := moved I X h (fun d => r (Fintype.equivFin I.Coord d))
    let y' := movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))
    let Br := moveBr I Γ h
    let Bv := moveBv I Γ h α q L
      (I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y) (I.Gval st X)
    let Np : ℝ := (Fintype.card I.Coord : ℝ) + (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)
    I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X' ≤
        α * h ^ 2 * (mu * Rbcd.SaddleSystem.psi0 Br Bv + η * (Np + Br + Bv)) ∧
      Phi r + Phi v ≤ 2 * Rbcd.SaddleSystem.psi0 Br Bv + 2 * η / mu * (Np + Br + Bv) ∧
      I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X' y' ≤
        ∑ c, (1 + h * |r c|) * (α * h) * (η + mu * (Real.logb 2 (1 + |r c|) + 1)) := by
  classical
  let gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost
  let S := system X y st gC 𝒞 hyp hτ.le
  have hhpos : 0 < h := hyp.h_pos
  have hαpos : 0 < α := hyp.α_pos
  obtain ⟨r₀, v₀, hr₀dom, h0p, h0d, hmoved, hnormr₀, hnormv₀⟩ :=
    center_moves X y st 𝒞 gC hyp hτ.le hG hq hcover h𝒞 hXs hslice hcenter
  have hrel := MoveSize.rel_move_le (I := I) hcurv st hτ hXs hyp.pos hJ
  have hprice := MoveSize.price_move_le (I := I) (y := y) hcurv st hτ hc hXs hyp.pos hcenter hΓ hJ
  have hBr : (∑ c, |r₀ c|) ≤ moveBr I Γ h := by
    rw [hnormr₀]
    unfold moveBr
    rw [div_le_div_iff₀ hhpos hhpos]
    nlinarith [hrel]
  have hBv : (∑ k, |v₀ k|) ≤
      moveBv I Γ h α q L (I.weightedResidual gC st X y) (I.Gval st X) := by
    calc
      (∑ k, |v₀ k|)
          ≤ (4 + 4 * q) / (α * h) * ∑ i, |X i * (I.AT ys i - I.AT y i)| := hnormv₀
      _ ≤ (4 + 4 * q) / (α * h) *
            ((Γ + Real.sqrt (I.nu * Γ)) +
              I.weightedResidual gC st X y +
              12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ)) := by
            apply mul_le_mul_of_nonneg_left hprice
            apply div_nonneg
            · nlinarith
            · positivity
      _ = moveBv I Γ h α q L (I.weightedResidual gC st X y) (I.Gval st X) := by
            unfold moveBv
            ring
  have hrDom : S.Dom r := fun c => by
    change S.lo c < r c
    simpa [S, system, systemWith] using hr c
  have hres_p' : ∀ j : Fin S.p, |S.priceResidual r v j| ≤ η := by
    intro j
    simpa [S] using hres_p j
  have hres_d' : ∀ c : Fin S.N, |S.primalResidual r v c| ≤ η := by
    intro c
    simpa [S] using hres_d c
  have hprog := Rbcd.SaddleSystem.progress_bounds S hrDom hr₀dom h0p h0d hBr hBv
    hη hημ hres_p' hres_d'
  have hpair := pairing_eq_J X y st 𝒞 gC hyp hτ.le r r₀ hr hr₀dom hmoved
  have hαh2 : 0 < α * h ^ 2 := by positivity
  let Br := moveBr I Γ h
  let Bv := moveBv I Γ h α q L (I.weightedResidual gC st X y) (I.Gval st X)
  let NpR : ℝ := (Fintype.card I.Coord : ℝ) + (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)
  have hN : (S.N : ℝ) = (Fintype.card I.Coord : ℝ) := rfl
  have hPp : (S.p : ℝ) = (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ) := rfl
  have hmu : S.mu = mu := rfl
  have hscalar : η * ((S.N : ℝ) + (S.p : ℝ) + Br + Bv) = η * (NpR + Br + Bv) := by
    rw [hN, hPp]
  have hJ : I.Jmeas gC st Xs (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) ≤
      α * h ^ 2 * (mu * Rbcd.SaddleSystem.psi0 Br Bv + η * (NpR + Br + Bv)) := by
    have hEq : (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) =
        I.Jmeas gC st Xs
          (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) / (α * h ^ 2) :=
      hpair
    have hJeq : I.Jmeas gC st Xs
        (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) =
        (α * h ^ 2) *
          (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) := by
      rw [hEq]
      have hne : α * h ^ 2 ≠ 0 := ne_of_gt hαh2
      field_simp [hne]
    have h1 := hprog.1
    have hmuMul : S.mu * Rbcd.SaddleSystem.psi0 Br Bv =
        mu * Rbcd.SaddleSystem.psi0 Br Bv := by rw [hmu]
    have h2' : ∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c) ≤
        mu * Rbcd.SaddleSystem.psi0 Br Bv + η * (NpR + Br + Bv) := by
      linarith [h1, hmuMul, hscalar]
    rw [hJeq]
    exact mul_le_mul_of_nonneg_left h2' hαh2.le
  have hPhi : Phi r + Phi v ≤
      2 * Rbcd.SaddleSystem.psi0 Br Bv + 2 * η / mu * (NpR + Br + Bv) := by
    have hBrEq : Br = moveBr I Γ h := rfl
    have hBvEq : Bv = moveBv I Γ h α q L (I.weightedResidual gC st X y) (I.Gval st X) := rfl
    have h2 := hprog.2
    rw [hmu] at h2
    have hscalar2 : 2 * η / mu * ((S.N : ℝ) + (S.p : ℝ) +
          moveBr I Γ h +
          moveBv I Γ h α q L (I.weightedResidual gC st X y) (I.Gval st X)) =
        2 * η / mu * (NpR + moveBr I Γ h +
          moveBv I Γ h α q L (I.weightedResidual gC st X y) (I.Gval st X)) := by
      rw [hN, hPp]
    rw [hscalar2] at h2
    rw [hBrEq, hBvEq]
    exact h2
  have hRes : I.weightedResidual gC st
      (moved I X h (fun d => r (Fintype.equivFin I.Coord d)))
      (movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))) ≤
      ∑ c, (1 + h * |r c|) * (α * h) *
        (η + mu * (Real.logb 2 (1 + |r c|) + 1)) := by
    let E := Fintype.equivFin I.Coord
    have hre : I.weightedResidual gC st
        (moved I X h (fun d => r (E d)))
        (movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))) =
        ∑ c : Fin (Fintype.card I.Coord),
          |moved I X h (fun d => r (E d)) (E.symm c) *
            (I.gradPsi gC st (moved I X h (fun d => r (E d))) (E.symm c) -
              I.AT (movedPrices I X 𝒞 y α h
                (fun k => v (Fintype.equivFin _ k))) (E.symm c))| := by
      unfold BlockInstance.weightedResidual
      rw [(Equiv.sum_comp E.symm
        (fun i : I.Coord => |moved I X h (fun d => r (E d)) i *
          I.residual gC st (moved I X h (fun d => r (E d)))
            (movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))) i|)).symm]
      rfl
    rw [hre]
    apply Finset.sum_le_sum
    intro c _
    have hpb := primal_bound X y st 𝒞 gC hyp hτ.le r v hr hres_d (E.symm c)
    rw [show E (E.symm c) = c from Equiv.apply_symm_apply E c] at hpb
    have hH := abs_H_le_log (r c)
    have hHle : η + mu * |H (r c)| ≤
        η + mu * (Real.logb 2 (1 + |r c|) + 1) := by
      have : mu * |H (r c)| ≤ mu * (Real.logb 2 (1 + |r c|) + 1) :=
        mul_le_mul_of_nonneg_left hH (le_of_lt hyp.mu_pos)
      linarith
    have hcoef : 0 ≤ (1 + h * |r c|) * (α * h) := by
      apply mul_nonneg
      · nlinarith [abs_nonneg (r c), hhpos]
      · exact (mul_pos hαpos hhpos).le
    calc
      |moved I X h (fun d => r (E d)) (E.symm c) *
          (I.gradPsi gC st (moved I X h (fun d => r (E d))) (E.symm c) -
            I.AT (movedPrices I X 𝒞 y α h
              (fun k => v (Fintype.equivFin _ k))) (E.symm c))|
          ≤ (1 + h * |r c|) * (α * h) * (η + mu * |H (r c)|) := hpb
      _ ≤ (1 + h * |r c|) * (α * h) *
              (η + mu * (Real.logb 2 (1 + |r c|) + 1)) :=
            mul_le_mul_of_nonneg_left hHle hcoef
  refine ⟨?_, ?_, ?_⟩
  · simpa only [gC, Br, Bv, NpR] using hJ
  · simpa only [gC, Br, Bv, NpR] using hPhi
  · simpa only [gC] using hRes

end BlockFlow.Ipm.Saddle
