import BlockFlow.Ipm.GBound
import BlockFlow.Ipm.Saddle
import BlockFlow.Ipm.PriceRep

/-!
# A3h: pairing of center prices with the new point's infeasibility (task A3h; part of C-A3)

Paper §4, "Cost of an unbalanced point": represent `y*` by Eq. (4) (`price_rep`) and pair with
the price-column infeasibility (A3f): since `A X' − b' = A (X' − X*)` (`X*` on the slice),
`|⟨y*, A X' − b'⟩| ≤ (4 + 4q) ‖W Aᵀ y*‖₁ · max_k |⟨colQ_k, A X' − b'⟩|`.
And the G bound with a general pairing bound `Pf` (A3g needed `Pf ≤ Γ`, too strong when Γ is
small; the paper uses `Pf ≤ m/ε`).

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep

variable {I : BlockInstance}

private lemma a3h_priceOf_add (P Q : Fin (I.n + I.m) → ℝ) :
    priceOf I (fun u => P u + Q u) = fun r => priceOf I P r + priceOf I Q r := by
  funext r
  rcases r with v | e | j <;> simp [priceOf] <;> ring

private lemma a3h_priceOf_smul (a : ℝ) (P : Fin (I.n + I.m) → ℝ) :
    priceOf I (fun u => a * P u) = fun r => a * priceOf I P r := by
  funext r
  rcases r with v | e | j <;> simp [priceOf] <;> ring

private lemma a3h_priceOf_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (P : ι → Fin (I.n + I.m) → ℝ) :
    priceOf I (fun u => ∑ k ∈ s, a k * P k u) =
      fun r => ∑ k ∈ s, a k * priceOf I (P k) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      funext r
      rcases r with v | e | j <;> simp [priceOf]
  | insert a0 s ha ih =>
      have hfun : (fun u => ∑ k ∈ insert a0 s, a k * P k u) =
          fun u => a a0 * P a0 u + ∑ k ∈ s, a k * P k u := by
        funext u
        rw [Finset.sum_insert ha]
      rw [hfun, a3h_priceOf_add, a3h_priceOf_smul, ih]
      funext r
      rw [Finset.sum_insert ha]

private lemma a3h_Qmap_eq (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (yc : Fin 𝒞.length → ℝ) (yl : Fin I.J → ℝ) :
    Qmap I X 𝒞 yc yl =
      fun r => (∑ k, yc k * colQ I X 𝒞 (.inl k) r) +
        (∑ j, yl j * colQ I X 𝒞 (.inr j) r) := by
  let W : Fin 𝒞.length → ℝ := fun k =>
    (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)
  have hcut : priceOf I (fun u => ∑ k, yc k / W k * ind I (𝒞.get k) u) =
      fun r => ∑ k, yc k * colQ I X 𝒞 (.inl k) r := by
    have h1 := a3h_priceOf_sum (I := I) Finset.univ
      (fun k : Fin 𝒞.length => yc k / W k)
      (fun k u => ind I (𝒞.get k) u)
    rw [show (fun u => ∑ k, yc k / W k * ind I (𝒞.get k) u) =
        (fun u => ∑ k ∈ Finset.univ, yc k / W k * ind I (𝒞.get k) u) by simp] at h1
    rw [h1]
    funext r
    apply Finset.sum_congr rfl
    intro k _
    simp only [colQ, W]
    have hfun : (fun u => ind I (𝒞.get k) u /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)) =
        fun u => (1 / (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k)) *
          ind I (𝒞.get k) u := by
      funext u
      ring
    rw [hfun, a3h_priceOf_smul]
    ring
  have hload : loadPrice I (fun j => yl j / (4 * I.loadOf X j)) =
      fun r => ∑ j, yl j * colQ I X 𝒞 (.inr j) r := by
    funext r
    rcases r with v | e | j
    · simp [loadPrice, colQ]
    · simp [loadPrice, colQ]
    · simp only [loadPrice, colQ]
      rw [Finset.sum_eq_single j]
      · simp only [if_true]
        ring
      · intro b _ hbj
        have hjb : j ≠ b := fun h => hbj h.symm
        simp [hjb]
      · intro h
        exact absurd (Finset.mem_univ j) h
  funext r
  change priceOf I (fun u => ∑ k, yc k / W k * ind I (𝒞.get k) u) r +
      loadPrice I (fun j => yl j / (4 * I.loadOf X j)) r = _
  rw [congrFun hcut r, congrFun hload r]

-- Sketch: ⟨y, AX' − rhs⟩ = ⟨y, A(X' − Xs)⟩ = ⟨Aᵀy, X' − Xs⟩ (`hslice`; the pairing identity
-- Σ_row y row · A Z row = Σ_i AT y i · Z i, by unfolding `A`, `AT`); by `price_rep` replace Aᵀy by
-- Aᵀ(Qmap yc yl) and go back: = ⟨Qmap yc yl, AX' − rhs⟩; Qmap yc yl = Σ_k yc_k colQ(inl k) +
-- Σ_j yl_j colQ(inr j) (unfold; `priceOf` and `loadPrice` are linear); triangle inequality.
theorem pairing_bound (hG : I.G.Connected) {X : I.Coord → ℝ} (hX : I.Pos X)
    (hPz : ∀ j, I.P (I.flowOf X) j ≤ 3 * I.loadOf X j)
    {𝒞 : List (Finset (Fin (I.n + I.m)))} {q : ℝ} (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ 𝒞)
    (h𝒞 : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I X) 𝒞 q)
    {Xs : I.Coord → ℝ} (hslice : I.OnSlice Xs) (X' : I.Coord → ℝ) {B : ℝ}
    (hB : ∀ k, |∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row)| ≤ B) (y : I.Row → ℝ) :
    |∑ row, y row * (I.A X' row - I.rhs row)| ≤ (4 + 4 * q) * wnorm I X y * B := by
  let Z : I.Coord → ℝ := X' - Xs
  have hAsub : I.A Z = fun row => I.A X' row - I.rhs row := by
    funext row
    have h := congrFun ((BlockFlow.Ipm.Center.ALinear I).map_sub X' Xs) row
    simpa [BlockFlow.Ipm.Center.ALinear, Z, Pi.sub_apply, hslice row] using h
  obtain ⟨yc, yl, hAT, hcost⟩ :=
    price_rep (I := I) hG hX hPz hq hcover h𝒞 y
  let Q : I.Row → ℝ := Qmap I X 𝒞 yc yl
  have hATQ : I.AT Q = I.AT y := hAT
  have hkey : (∑ row, y row * (I.A X' row - I.rhs row)) =
      (∑ k : Fin 𝒞.length, yc k * (∑ row, colQ I X 𝒞 (.inl k) row *
        (I.A X' row - I.rhs row))) +
      (∑ j : Fin I.J, yl j * (∑ row, colQ I X 𝒞 (.inr j) row *
        (I.A X' row - I.rhs row))) := by
    calc
      (∑ row, y row * (I.A X' row - I.rhs row))
          = ∑ i, I.AT y i * Z i := by
            calc
              (∑ row, y row * (I.A X' row - I.rhs row))
                  = ∑ row, y row * I.A Z row := by
                    apply Finset.sum_congr rfl
                    intro row _
                    rw [show I.A Z row = I.A X' row - I.rhs row by rw [hAsub]]
              _ = ∑ i, I.AT y i * Z i := (I.pairing_AT Z y).symm
      _ = ∑ i, I.AT Q i * Z i := by rw [hATQ]
      _ = ∑ row, Q row * (I.A X' row - I.rhs row) := by
            rw [I.pairing_AT Z Q]
            apply Finset.sum_congr rfl
            intro row _
            rw [show I.A Z row = I.A X' row - I.rhs row by rw [hAsub]]
      _ = (∑ k : Fin 𝒞.length, yc k * (∑ row, colQ I X 𝒞 (.inl k) row *
            (I.A X' row - I.rhs row))) +
          (∑ j : Fin I.J, yl j * (∑ row, colQ I X 𝒞 (.inr j) row *
            (I.A X' row - I.rhs row))) := by
            show (∑ row, Qmap I X 𝒞 yc yl row * (I.A X' row - I.rhs row)) = _
            rw [a3h_Qmap_eq]
            dsimp only
            simp_rw [add_mul, Finset.sum_mul]
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro k _
              simp_rw [mul_assoc]
              rw [Finset.mul_sum]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              simp_rw [mul_assoc]
              rw [Finset.mul_sum]
  have htri : |∑ row, y row * (I.A X' row - I.rhs row)| ≤
      (∑ k, |yc k| * B) + (∑ j, |yl j| * B) := by
    rw [hkey]
    calc
      |(∑ k : Fin 𝒞.length, yc k * (∑ row, colQ I X 𝒞 (.inl k) row *
            (I.A X' row - I.rhs row))) +
          (∑ j : Fin I.J, yl j * (∑ row, colQ I X 𝒞 (.inr j) row *
            (I.A X' row - I.rhs row)))|
          ≤ |∑ k : Fin 𝒞.length, yc k * (∑ row, colQ I X 𝒞 (.inl k) row *
              (I.A X' row - I.rhs row))| +
            |∑ j : Fin I.J, yl j * (∑ row, colQ I X 𝒞 (.inr j) row *
              (I.A X' row - I.rhs row))| := abs_add_le _ _
      _ ≤ (∑ k, |yc k * (∑ row, colQ I X 𝒞 (.inl k) row *
              (I.A X' row - I.rhs row))|) +
            (∑ j, |yl j * (∑ row, colQ I X 𝒞 (.inr j) row *
              (I.A X' row - I.rhs row))|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ k, |yc k| * B) + (∑ j, |yl j| * B) := by
            apply add_le_add
            · apply Finset.sum_le_sum
              intro k _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hB (.inl k)) (abs_nonneg _)
            · apply Finset.sum_le_sum
              intro j _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hB (.inr j)) (abs_nonneg _)
  by_cases hne : Nonempty (Fin 𝒞.length ⊕ Fin I.J)
  · obtain ⟨k0⟩ := hne
    have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB k0)
    have hfac : (∑ k, |yc k| * B) + (∑ j, |yl j| * B) =
        (∑ k, |yc k| + ∑ j, |yl j|) * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul]
    calc
      |∑ row, y row * (I.A X' row - I.rhs row)|
          ≤ (∑ k, |yc k| * B) + (∑ j, |yl j| * B) := htri
      _ = (∑ k, |yc k| + ∑ j, |yl j|) * B := hfac
      _ ≤ ((4 + 4 * q) * wnorm I X y) * B :=
            mul_le_mul_of_nonneg_right hcost hBnn
      _ = (4 + 4 * q) * wnorm I X y * B := by ring
  · haveI hEmptySum : IsEmpty (Fin 𝒞.length ⊕ Fin I.J) := not_nonempty_iff.mp hne
    have hlen0 : 𝒞.length = 0 := by
      by_contra hlen
      have hpos : 0 < 𝒞.length := Nat.pos_of_ne_zero hlen
      exact isEmptyElim (Sum.inl (⟨0, hpos⟩ : Fin 𝒞.length) : Fin 𝒞.length ⊕ Fin I.J)
    have hJ0 : I.J = 0 := by
      by_contra hJ
      have hpos : 0 < I.J := Nat.pos_of_ne_zero hJ
      exact isEmptyElim (Sum.inr (⟨0, hpos⟩ : Fin I.J) : Fin 𝒞.length ⊕ Fin I.J)
    have hCnil : 𝒞 = [] := List.eq_nil_of_length_eq_zero hlen0
    have hvert0 : I.n + I.m = 0 := by
      by_contra hnm
      have hpos : 0 < I.n + I.m := Nat.pos_of_ne_zero hnm
      have hu : Fin (I.n + I.m) := ⟨0, hpos⟩
      have hmem := hcover hu
      rw [hCnil] at hmem
      simp at hmem
    have hnm := Nat.add_eq_zero_iff.mp hvert0
    have hn0 : I.n = 0 := hnm.1
    have hm0 : I.m = 0 := hnm.2
    haveI : IsEmpty (Fin I.n) := by rw [hn0]; infer_instance
    haveI : IsEmpty (Fin I.m) := by rw [hm0]; infer_instance
    haveI : IsEmpty (Fin I.J) := by rw [hJ0]; infer_instance
    haveI : IsEmpty I.Row := by
      dsimp [BlockInstance.Row]
      infer_instance
    haveI : IsEmpty I.Coord := by
      dsimp [BlockInstance.Coord]
      infer_instance
    have hlhs0 : (∑ row : I.Row, y row * (I.A X' row - I.rhs row)) = 0 := by
      apply Finset.sum_eq_zero
      intro row _
      exact isEmptyElim row
    have hwn0 : wnorm I X y = 0 := by
      unfold wnorm
      apply Finset.sum_eq_zero
      intro i _
      exact isEmptyElim i
    rw [hlhs0, hwn0]
    simp

private lemma a3h_barrierPart_le_J {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    Progress.barrierPart I Xs X ≤
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X := by
  rw [Progress.J_eq (Gen.Curvature.costGrad I.totalCost) st hXs hX]
  have hb1 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf X) (I.loadOf Xs) :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf X) (I.loadOf Xs)
      (fun j => hX (.inr (.inr j))) (fun j => hXs (.inr (.inr j)))
  have hb2 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf Xs) (I.loadOf X) :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf Xs) (I.loadOf X)
      (fun j => hXs (.inr (.inr j))) (fun j => hX (.inr (.inr j)))
  have hτle : 0 ≤ st.tau := le_of_lt hτ
  nlinarith [mul_nonneg hτle (add_nonneg hb1 hb2)]

private lemma a3h_linear_le_barrier {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    (∑ i, I.mult i * (X i / Xs i - 1)) ≤
      Progress.barrierPart I Xs X + I.nu := by
  have hpoint : ∀ i, I.mult i * (X i / Xs i - 1) ≤
      I.mult i * Gen.Barrier.j (X i / Xs i) + I.mult i := by
    intro i
    have ht : 0 < X i / Xs i := div_pos (hX i) (hXs i)
    have hk : 0 ≤ I.mult i := le_of_lt (I.mult_pos i)
    have hscalar : X i / Xs i - 1 ≤ Gen.Barrier.j (X i / Xs i) + 1 := by
      unfold Gen.Barrier.j
      have hpos : 0 < (X i / Xs i)⁻¹ := inv_pos.mpr ht
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hscalar hk]
  calc
    (∑ i, I.mult i * (X i / Xs i - 1))
        ≤ ∑ i, (I.mult i * Gen.Barrier.j (X i / Xs i) + I.mult i) :=
          Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (∑ i, I.mult i * Gen.Barrier.j (X i / Xs i)) + ∑ i, I.mult i := by
          rw [Finset.sum_add_distrib]
    _ = Progress.barrierPart I Xs X + I.nu := by
          rw [I.sum_mult]
          rfl

-- Sketch: the proof of `G_le_of_J` (A3g) with `hfeas` bounded by `Pf` instead of `Γ`.
theorem G_le_of_J_pf {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {Xs X : I.Coord → ℝ} {ys : I.Row → ℝ}
    (hXs : I.Pos Xs) (hslice : I.OnSlice Xs) (hX : I.Pos X)
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    (hGs : I.Gval st Xs ≤ 2 * I.nu + 1) {Γ Pf : ℝ}
    (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ)
    (hfeas : |∑ row, ys row * (I.A X row - I.rhs row)| ≤ Pf) :
    I.Gval st X ≤ 3 * I.nu + 1 + 2 * Γ + Pf := by
  have hexp := BlockFlow.Ipm.Saddle.G_expand (I := I) hcurv st hτ hXs hslice hX hcenter
  have hbar : Progress.barrierPart I Xs X ≤ Γ :=
    le_trans (a3h_barrierPart_le_J hcurv st hτ hXs hX) hJ
  have hlin : (∑ i, I.mult i * (X i / Xs i - 1)) ≤ I.nu + Γ := by
    have h := a3h_linear_le_barrier hXs hX
    linarith
  have hpair : (∑ row, ys row * (I.A X row - I.rhs row)) ≤ Pf :=
    (abs_le.mp hfeas).2
  linarith

end BlockFlow.Ipm.Loop
