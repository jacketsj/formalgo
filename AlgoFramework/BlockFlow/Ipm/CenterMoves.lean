import BlockFlow.Ipm.Saddle
import BlockFlow.Ipm.Center

/-!
# The moves to the center and the `J` pairing (paper §4, proof of Lemma 2.2), task P8b2

For the refinement system of P8c, with `X*, y*` the center and its prices:
* `center_moves`: `r₀ = W⁻¹(X* − X)/h` and `v₀` (a P7 representation of `(y* − y)/(αh)`)
  solve `g + Mᵀ r₀ = 0` and `F(r₀) = M v₀`, with
  `Σ |r₀| = (Σ |X*_i − X_i|/X_i)/h` and `Σ |v₀| ≤ (4 + 4q)/(αh) · Σ |X_i (Aᵀ(y* − y))_i|`;
* `pairing_eq_J`: for `r` in the domain, `⟨F r − F r₀, r − r₀⟩ = J(X ∘ (1 + h r))/(αh²)`.
The constants are then assembled with P5, P7 and P8b1 in P8b3.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow BlockFlow.Ipm.PriceRep Finset

variable {I : BlockInstance}

private lemma cm_AT_add (I : BlockInstance) (u v : I.Row → ℝ) :
    I.AT (fun row => u row + v row) = fun i => I.AT u i + I.AT v i := by
  funext i
  rcases i with e | e | j
  · simp only [BlockInstance.AT]; ring
  · simp only [BlockInstance.AT]
  · simp only [BlockInstance.AT]

private lemma cm_AT_smul (I : BlockInstance) (a : ℝ) (u : I.Row → ℝ) :
    I.AT (fun row => a * u row) = fun i => a * I.AT u i := by
  funext i
  rcases i with e | e | j
  · simp only [BlockInstance.AT]; ring
  · simp only [BlockInstance.AT]
  · simp only [BlockInstance.AT]

private lemma cm_AT_sum {ι : Type*} (I : BlockInstance) (s : Finset ι) (c : ι → ℝ)
    (u : ι → I.Row → ℝ) :
    I.AT (fun row => ∑ k ∈ s, c k * u k row) =
      fun i => ∑ k ∈ s, c k * I.AT (u k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      funext i
      rcases i with e | e | j <;> simp [BlockInstance.AT]
  | insert a s ha ih =>
      have hfun : (fun row => ∑ k ∈ insert a s, c k * u k row)
          = fun row => c a * u a row + ∑ k ∈ s, c k * u k row := by
        funext row; rw [Finset.sum_insert ha]
      rw [hfun, cm_AT_add, cm_AT_smul, ih]
      funext i
      rw [Finset.sum_insert ha]

private lemma cm_moved_eq_of_pos {I : BlockInstance} {X : I.Coord → ℝ} {h : ℝ}
    {r : I.Coord → ℝ} (hr : ∀ d, -1 / h < r d) (hpos : 0 < h) (d : I.Coord) :
    moved I X h r d = X d * (1 + h * r d) := by
  unfold moved
  have hfac : 0 < 1 + h * r d := by
    have h1 := mul_lt_mul_of_pos_left (hr d) hpos
    have hmul : h * (-1 / h) = -1 := by field_simp
    linarith
  rw [if_pos hfac]

-- Sketch: r₀ c := (Xs c − X c)/(h X c) (on `Fin N` via `Fintype.equivFin`). It is in the domain
-- since Xs > 0 means 1 + h r₀ c = Xs c / X c > 0, and `moved X h r₀ = Xs`. Price rows: by
-- `priceResidual_eq`-style algebra, g_k + (Mᵀ r₀)_k = ⟨colQ_k, A Xs − b'⟩/h = 0 (Xs on the slice).
-- Primal rows: F(r₀)_c = X_c/(αh)·(gradPsi Xs − AT y)_c = X_c/(αh)·(AT ys − AT y)_c (zero residual
-- at the center). Apply `price_rep` (P7) to the prices (ys − y)/(αh): it gives yc, yl with
-- AT(Qmap yc yl) = AT((ys − y)/(αh)) and Σ|yc| + Σ|yl| ≤ (4+4q)·wnorm X ((ys−y)/(αh)). Set
-- v₀ := (yc, yl) reindexed (cuts: `colQ` coefficient = yc k; loads: `Qmap` uses yl j/(4 z_j)
-- against colQ's 1/(4 z_j) — so v₀ (inr j) = yl j). Then M v₀ = W·AT(Q v₀) = W·AT(ys − y)/(αh)
-- = F(r₀). Norm of r₀: Σ |Xs − X|/(h X). wnorm is homogeneous: wnorm X (y/(αh)) = wnorm X y/(αh).
/-- Paper §4: the exact moves to the center solve the two equations, with the stated norms. -/
theorem center_moves (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu q : ℝ}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (hG : I.G.Connected) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ 𝒞)
    (h𝒞 : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I X) 𝒞 q)
    {Xs : I.Coord → ℝ} {ys : I.Row → ℝ} (hXs : I.Pos Xs) (hslice : I.OnSlice Xs)
    (hcenter : ∀ i, I.residual gC st Xs ys i = 0) :
    let S := system X y st gC 𝒞 hyp hτ
    ∃ (r₀ : Fin S.N → ℝ) (v₀ : Fin S.p → ℝ),
      S.Dom r₀ ∧ (∀ k, S.g k + S.MT r₀ k = 0) ∧ (∀ c, S.F r₀ c - S.Mv v₀ c = 0) ∧
      moved I X h (fun d => r₀ (Fintype.equivFin I.Coord d)) = Xs ∧
      ∑ c, |r₀ c| = (∑ i, |Xs i - X i| / X i) / h ∧
      ∑ k, |v₀ k| ≤ (4 + 4 * q) / (α * h) * ∑ i, |X i * (I.AT ys i - I.AT y i)| := by
  dsimp only
  classical
  let E := Fintype.equivFin I.Coord
  let Ep := Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)
  let r₀ : Fin (Fintype.card I.Coord) → ℝ := fun c =>
    let d := E.symm c
    (Xs d - X d) / (h * X d)
  have hr₀ : ∀ c : Fin (Fintype.card I.Coord), -1 / h < r₀ c := by
    intro c
    let d := E.symm c
    have hXpos : 0 < X d := hyp.pos d
    have hXspos : 0 < Xs d := hXs d
    have hfac : 1 + h * r₀ c = Xs d / X d := by
      have hXne : X d ≠ 0 := hXpos.ne'
      have hhne : h ≠ 0 := hyp.h_pos.ne'
      change 1 + h * ((Xs d - X d) / (h * X d)) = Xs d / X d
      field_simp [hXne, hhne]
      ring
    have hfacpos : 0 < 1 + h * r₀ c := by rw [hfac]; positivity
    have h1 : -1 < h * r₀ c := by linarith
    rw [div_lt_iff₀ hyp.h_pos]
    rw [mul_comm (r₀ c) h]
    exact h1
  have hmoved : moved I X h (fun d => r₀ (E d)) = Xs := by
    funext d
    have hXpos : 0 < X d := hyp.pos d
    have hrd : r₀ (E d) = (Xs d - X d) / (h * X d) := by simp [r₀, E]
    rw [cm_moved_eq_of_pos (fun e => hr₀ (E e)) hyp.h_pos d, hrd]
    field_simp [hyp.h_pos.ne', hXpos.ne']
    ring
  let w : I.Row → ℝ := fun row => (ys row - y row) / (α * h)
  obtain ⟨yc, yl, hAT_rep, hbound_rep⟩ :=
    price_rep (I := I) (X := X) (𝒞 := 𝒞) (q := q)
      hG hyp.pos hyp.trimmed hq hcover h𝒞 w
  let coeff : Fin 𝒞.length ⊕ Fin I.J → ℝ :=
    fun k => match k with | .inl a => yc a | .inr b => yl b
  let v₀ : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ :=
    fun k => coeff (Ep.symm k)
  have hcol_sum :
      (fun row => ∑ k : Fin 𝒞.length ⊕ Fin I.J, coeff k * colQ I X 𝒞 k row)
        = Qmap I X 𝒞 yc yl := by
    funext row
    rcases row with v | e | j
    · simp only [Qmap, colQ, priceOf, loadPrice, coeff, Fintype.sum_sum_type,
        Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro a _
      ring
    · simp only [Qmap, colQ, priceOf, loadPrice, coeff, Fintype.sum_sum_type,
        Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
    · simp only [Qmap, colQ, priceOf, loadPrice, coeff, Fintype.sum_sum_type,
        Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · have hz : I.loadOf X j ≠ 0 := (hyp.pos (.inr (.inr j))).ne'
        simp only [if_true]
        field_simp [hz] <;> ring
      · intro b _ hbj
        rw [if_neg (Ne.symm hbj)]
        simp
      · intro h
        exact absurd (Finset.mem_univ j) h
  have hAT_Q : I.AT (Qmap I X 𝒞 yc yl) =
      fun i => ∑ k : Fin 𝒞.length ⊕ Fin I.J,
        coeff k * I.AT (colQ I X 𝒞 k) i := by
    rw [← hcol_sum]
    have h := cm_AT_sum I (Finset.univ) coeff (fun k => colQ I X 𝒞 k)
    simpa using h
  have hAT_w : I.AT w = fun i => (I.AT ys i - I.AT y i) / (α * h) := by
    funext i
    rcases i with e | e | j <;> simp [w, BlockInstance.AT] <;> ring
  have hAT_w_eq : I.AT w =
      fun i => ∑ k : Fin 𝒞.length ⊕ Fin I.J,
        coeff k * I.AT (colQ I X 𝒞 k) i := hAT_rep.symm.trans hAT_Q
  have hnorm_r₀ :
      (∑ c : Fin (Fintype.card I.Coord), |r₀ c|) =
        (∑ i, |Xs i - X i| / X i) / h := by
    have hre : (∑ c : Fin (Fintype.card I.Coord), |r₀ c|) =
        ∑ d : I.Coord, |r₀ (E d)| :=
      (Equiv.sum_comp E (fun c : Fin (Fintype.card I.Coord) => |r₀ c|)).symm
    rw [hre]
    have hterm : ∀ d : I.Coord, |r₀ (E d)| = |Xs d - X d| / X d / h := by
      intro d
      have hXpos : 0 < X d := hyp.pos d
      have hhpos : 0 < h := hyp.h_pos
      have hrd : r₀ (E d) = (Xs d - X d) / (h * X d) := by simp [r₀, E]
      rw [hrd, abs_div, abs_mul, abs_of_pos hhpos, abs_of_pos hXpos]
      field_simp [hhpos.ne', hXpos.ne']
    rw [Finset.sum_congr rfl (fun d _ => hterm d)]
    rw [Finset.sum_div]
  have hwnorm_w : wnorm I X w =
      (∑ i, |X i * (I.AT ys i - I.AT y i)|) / (α * h) := by
    unfold wnorm
    have hterm : ∀ i : I.Coord, |X i * I.AT w i| =
        |X i * (I.AT ys i - I.AT y i)| / (α * h) := by
      intro i
      rw [congrFun hAT_w i]
      have hαh : 0 < α * h := mul_pos hyp.α_pos hyp.h_pos
      rw [show X i * ((I.AT ys i - I.AT y i) / (α * h)) =
          (X i * (I.AT ys i - I.AT y i)) / (α * h) by ring]
      rw [abs_div, abs_of_pos hαh]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_div]
  have hsum_v : (∑ k : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)), |v₀ k|) =
      ∑ a, |yc a| + ∑ b, |yl b| := by
    have hre : (∑ k : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)), |v₀ k|) =
        ∑ k' : Fin 𝒞.length ⊕ Fin I.J, |coeff k'| :=
      Equiv.sum_comp Ep.symm (fun k' : Fin 𝒞.length ⊕ Fin I.J => |coeff k'|)
    rw [hre, Fintype.sum_sum_type]
  have hbound_v : (∑ k : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)), |v₀ k|) ≤
      (4 + 4 * q) / (α * h) * ∑ i, |X i * (I.AT ys i - I.AT y i)| := by
    rw [hsum_v]
    calc
      ∑ a, |yc a| + ∑ b, |yl b|
          ≤ (4 + 4 * q) * wnorm I X w := hbound_rep
      _ = (4 + 4 * q) * ((∑ i, |X i * (I.AT ys i - I.AT y i)|) / (α * h)) := by
            rw [hwnorm_w]
      _ = (4 + 4 * q) / (α * h) * ∑ i, |X i * (I.AT ys i - I.AT y i)| := by ring
  have hprice : ∀ k : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
      (system X y st gC 𝒞 hyp hτ).g k +
        (system X y st gC 𝒞 hyp hτ).MT r₀ k = 0 := by
    intro k
    let k' : Fin 𝒞.length ⊕ Fin I.J := Ep.symm k
    have hk : Ep k' = k := by simp [k']
    have hpr := priceResidual_eq (I := I) X y st gC 𝒞 hyp hτ r₀ v₀ k'
      (fun c => hr₀ c)
    have hsum_zero : (∑ row, colQ I X 𝒞 k' row *
        (I.A (moved I X h (fun d => r₀ (Fintype.equivFin I.Coord d))) row -
          I.rhs row)) = 0 := by
      apply Finset.sum_eq_zero
      intro row _
      rw [show (moved I X h (fun d => r₀ (Fintype.equivFin I.Coord d))) = Xs from hmoved]
      rw [hslice row, sub_self, mul_zero]
    have hpr' : (system X y st gC 𝒞 hyp hτ).priceResidual r₀ v₀ k =
        (∑ row, colQ I X 𝒞 k' row *
          (I.A (moved I X h (fun d => r₀ (Fintype.equivFin I.Coord d))) row -
            I.rhs row)) / h + mu * H (v₀ k) := by
      simpa [Ep, k'] using hpr
    have hpr0 : (system X y st gC 𝒞 hyp hτ).priceResidual r₀ v₀ k =
        mu * H (v₀ k) := by
      rw [hpr', hsum_zero]
      ring
    rw [Rbcd.SaddleSystem.priceResidual] at hpr0
    have hpr1 : (system X y st gC 𝒞 hyp hτ).g k +
        (system X y st gC 𝒞 hyp hτ).MT r₀ k + mu * H (v₀ k) =
        mu * H (v₀ k) := by
      simpa [system, systemWith] using hpr0
    linarith
  have hprimal : ∀ c : Fin (Fintype.card I.Coord),
      (system X y st gC 𝒞 hyp hτ).F r₀ c -
        (system X y st gC 𝒞 hyp hτ).Mv v₀ c = 0 := by
    intro c
    let d := E.symm c
    have hgrad : I.gradPsi gC st Xs d = I.AT ys d := by
      have h := hcenter d
      simp only [BlockInstance.residual] at h
      linarith
    have hF : (system X y st gC 𝒞 hyp hτ).F r₀ c =
        X d / (α * h) * (I.gradPsi gC st Xs d - I.AT y d) := by
      simp only [system, systemWith, d, E, hmoved]
    have hF2 : (system X y st gC 𝒞 hyp hτ).F r₀ c = X d * I.AT w d := by
      rw [hF, hgrad]
      rw [congrFun hAT_w d]
      have hαh : α * h ≠ 0 := (mul_pos hyp.α_pos hyp.h_pos).ne'
      field_simp [hαh]
    have hMv : (system X y st gC 𝒞 hyp hτ).Mv v₀ c =
        X d * ∑ k' : Fin 𝒞.length ⊕ Fin I.J,
          coeff k' * I.AT (colQ I X 𝒞 k') d := by
      rw [Rbcd.SaddleSystem.Mv]
      simp only [system, systemWith, Equiv.symm_apply_apply]
      change (∑ x : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
          X d * I.AT (colQ I X 𝒞 (Ep.symm x)) d * v₀ x) =
        X d * ∑ k' : Fin 𝒞.length ⊕ Fin I.J,
          coeff k' * I.AT (colQ I X 𝒞 k') d
      have hsum :
          (∑ x : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
            X d * I.AT (colQ I X 𝒞 (Ep.symm x)) d * v₀ x) =
          ∑ k' : Fin 𝒞.length ⊕ Fin I.J,
            X d * I.AT (colQ I X 𝒞 k') d * coeff k' := by
        calc
          (∑ x : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
              X d * I.AT (colQ I X 𝒞 (Ep.symm x)) d * v₀ x)
              = ∑ x : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
                  (fun k' : Fin 𝒞.length ⊕ Fin I.J =>
                    X d * I.AT (colQ I X 𝒞 k') d * coeff k') (Ep.symm x) := by
                    apply Finset.sum_congr rfl
                    intro x _
                    simp [v₀]
          _ = ∑ k' : Fin 𝒞.length ⊕ Fin I.J,
                  X d * I.AT (colQ I X 𝒞 k') d * coeff k' :=
                Equiv.sum_comp Ep.symm
                  (fun k' : Fin 𝒞.length ⊕ Fin I.J =>
                    X d * I.AT (colQ I X 𝒞 k') d * coeff k')
      rw [hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k' _
      ring
    have hMv2 : (system X y st gC 𝒞 hyp hτ).Mv v₀ c = X d * I.AT w d := by
      rw [hMv, congrFun hAT_w_eq d]
    rw [hF2, hMv2]
    ring
  refine ⟨r₀, v₀, ?_, hprice, hprimal, ?_, hnorm_r₀, hbound_v⟩
  · intro c
    show -1 / h < r₀ c
    exact hr₀ c
  · simpa [E] using hmoved

-- Sketch: with a := moved r, b := moved r₀ = Xs (both unclamped on the domain):
-- a − b = h X (r − r₀) coordinatewise and F r − F r₀ = X/(αh)·(gradPsi a − gradPsi b) (the AT y
-- terms cancel). So Σ_c (F r − F r₀)_c (r − r₀)_c = (1/(αh²)) Σ_c (gradPsi a − gradPsi b)_c (a − b)_c
-- = Jmeas gC st Xs a / (αh²) (unfold `Jmeas`; reindex the `Fin N` sum to `Coord` with
-- `Fintype.sum_equiv`).
/-- Paper §4: the pairing of the progress inequality is `J(X')/(αh²)`. -/
theorem pairing_eq_J (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    {Xs : I.Coord → ℝ}
    (r r₀ : Fin (Fintype.card I.Coord) → ℝ)
    (hr : ∀ c, -1 / h < r c) (hr₀ : ∀ c, -1 / h < r₀ c)
    (hmoved : moved I X h (fun d => r₀ (Fintype.equivFin I.Coord d)) = Xs) :
    ∑ c, ((system X y st gC 𝒞 hyp hτ).F r c - (system X y st gC 𝒞 hyp hτ).F r₀ c) *
        (r c - r₀ c) =
      I.Jmeas gC st Xs (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) / (α * h ^ 2) := by
  let E := Fintype.equivFin I.Coord
  let rC : I.Coord → ℝ := fun d => r (E d)
  let r₀C : I.Coord → ℝ := fun d => r₀ (E d)
  let a : I.Coord → ℝ := moved I X h rC
  let b : I.Coord → ℝ := moved I X h r₀C
  have hb : b = Xs := hmoved
  have hcoord : ∀ c : Fin (Fintype.card I.Coord),
      ((system X y st gC 𝒞 hyp hτ).F r c - (system X y st gC 𝒞 hyp hτ).F r₀ c) *
          (r c - r₀ c) =
        (1 / (α * h ^ 2)) *
          ((I.gradPsi gC st a (E.symm c) - I.gradPsi gC st b (E.symm c)) *
            (a (E.symm c) - b (E.symm c))) := by
    intro c
    let d := E.symm c
    have hEc : E d = c := by simp [d]
    have hrc : rC d = r c := by simp [rC, hEc]
    have hr0c : r₀C d = r₀ c := by simp [r₀C, hEc]
    have ha : a d = X d * (1 + h * rC d) :=
      cm_moved_eq_of_pos (fun e => hr (E e)) hyp.h_pos d
    have hb' : b d = X d * (1 + h * r₀C d) :=
      cm_moved_eq_of_pos (fun e => hr₀ (E e)) hyp.h_pos d
    have hSf : (system X y st gC 𝒞 hyp hτ).F r c =
        X d / (α * h) * (I.gradPsi gC st a d - I.AT y d) := by
      simp only [system, systemWith, d, E, a, rC]
    have hSf0 : (system X y st gC 𝒞 hyp hτ).F r₀ c =
        X d / (α * h) * (I.gradPsi gC st b d - I.AT y d) := by
      simp only [system, systemWith, d, E, b, r₀C]
    have hXne : X d ≠ 0 := (hyp.pos d).ne'
    have hh : h ≠ 0 := hyp.h_pos.ne'
    have hα : α ≠ 0 := hyp.α_pos.ne'
    have hdiff : r c - r₀ c = (a d - b d) / (h * X d) := by
      rw [ha, hb', ← hrc, ← hr0c]
      field_simp [hh, hXne]
      ring
    rw [hSf, hSf0, hdiff]
    field_simp [hh, hXne, hα]
    ring
  have hL : (∑ c : Fin (Fintype.card I.Coord),
      ((system X y st gC 𝒞 hyp hτ).F r c - (system X y st gC 𝒞 hyp hτ).F r₀ c) *
        (r c - r₀ c)) =
      ∑ c : Fin (Fintype.card I.Coord), (1 / (α * h ^ 2)) *
        ((I.gradPsi gC st a (E.symm c) - I.gradPsi gC st b (E.symm c)) *
          (a (E.symm c) - b (E.symm c))) := by
    apply Finset.sum_congr rfl
    intro c _
    exact hcoord c
  refine hL.trans ?_
  rw [← Finset.mul_sum]
  have hre : (∑ c : Fin (Fintype.card I.Coord),
      (I.gradPsi gC st a (E.symm c) - I.gradPsi gC st b (E.symm c)) *
        (a (E.symm c) - b (E.symm c))) =
      ∑ d : I.Coord, (I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d) :=
    Equiv.sum_comp E.symm
      (fun d : I.Coord => (I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d))
  rw [hre]
  rw [← hb]
  unfold BlockInstance.Jmeas
  change 1 / (α * h ^ 2) *
      (∑ d : I.Coord,
        (I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d)) =
    (∑ d : I.Coord,
        (I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d)) / (α * h ^ 2)
  ring

end BlockFlow.Ipm.Saddle
