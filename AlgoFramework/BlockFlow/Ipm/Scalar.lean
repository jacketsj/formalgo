import BlockFlow.Ipm.FClosed
import BlockFlow.Rbcd.Scalar.Reindex
import BlockFlow.Impl.BuildData

/-!
# P12b: scalar barrier data of the linear-cost IPM system

Paper §§4–5.2. For a constant cost gradient, each entry of `F` depends only
on the corresponding coordinate. Its rational barrier coefficient is
`mult/(αh)`. Subtracting the value at zero cancels the term involving the
absolute prices. The same bounds hold after the explicit renumbering used
by `refineStepM`.
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow BlockFlow.Rbcd BlockFlow.Impl Finset

variable {I : BlockInstance}

private theorem coord_F_constant (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (c : Fin (Fintype.card I.Coord)) :
    (system X y st (fun _ => w) 𝒞 hyp hτ).F r c =
      (system X y st (fun _ => w) 𝒞 hyp hτ).F (fun _ => r c) c := by
  let c' := (Fintype.equivFin I.Coord).symm c
  let Z := moved I X h (fun d => r (Fintype.equivFin I.Coord d))
  let T := moved I X h (fun _ => r c)
  have hc : Z c' = T c' := by simp [Z, T, moved, c']
  have hg : I.gradPsi (fun _ => w) st Z c' = I.gradPsi (fun _ => w) st T c' := by
    rcases c' with e | e | j
    · simp only [BlockInstance.gradPsi, hc]
    · simp only [BlockInstance.gradPsi, hc]
    · simp only [BlockInstance.gradPsi, hc]
  change X c' / (α * h) * (I.gradPsi (fun _ => w) st Z c' - I.AT y c') =
    X c' / (α * h) * (I.gradPsi (fun _ => w) st T c' - I.AT y c')
  rw [hg]

private theorem coefAK (X : I.Coord → ℝ) (α h : ℝ) (hX : I.Pos X)
    (hαh : α * h ≠ 0) (c : I.Coord) :
    coefA X α h c * coefK X c = I.mult c / (α * h) := by
  have hx := (hX c).ne'
  rcases c with e | e | j
  all_goals
    simp only [coefA, coefK, BlockInstance.mult]
    field_simp [hx, hαh]

/-- The scalar representation of the original linear-cost saddle system. -/
noncomputable def scalarData (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) :
    ScalarData (system X y st (fun _ => w) 𝒞 hyp hτ) where
  h := h
  B c := I.mult ((Fintype.equivFin I.Coord).symm c) / (α * h)
  h_pos := hyp.h_pos
  B_pos c := div_pos (I.mult_pos _) (mul_pos hyp.α_pos hyp.h_pos)
  lo_eq _ := rfl
  F_eq := by
    intro r hr c
    have hc : -1 / h < r c := hr c
    have hd : 0 < 1 + h * r c := by
      have hm := (div_lt_iff₀ hyp.h_pos).mp hc
      linarith [mul_comm h (r c)]
    let c' := (Fintype.equivFin I.Coord).symm c
    have hzero := F_closed X y st w 𝒞 hyp hτ c 0
    change (system X y st (fun _ => w) 𝒞 hyp hτ).F 0 c = _ at hzero
    rw [coord_F_constant X y st w 𝒞 hyp hτ r c, F_closed X y st w 𝒞 hyp hτ c (r c), hzero]
    rw [show fac h (r c) = 1 + h * r c by simp [fac, hd],
      show fac h 0 = 1 by simp [fac]]
    let A := coefA X α h c'
    let K := coefK X c'
    let G := coefB y st w c'
    have hAK : A * K = I.mult c' / (α * h) :=
      coefAK X α h hyp.pos (mul_pos hyp.α_pos hyp.h_pos).ne' c'
    change A * (G - K / (1 + h * r c)) =
      A * (G - K / 1) + I.mult c' / (α * h) - (I.mult c' / (α * h)) / (1 + h * r c)
    calc _ = A * (G - K) + A * K - (A * K) / (1 + h * r c) := by ring
      _ = _ := by rw [hAK, div_one]

/-- Multiplicities lie between one and `m+1`, including the vacuous
coordinate space of an empty instance. -/
theorem mult_bounds (c : I.Coord) : 1 ≤ I.mult c ∧ I.mult c ≤ (I.m : ℝ) + 1 := by
  rcases c with e | e | j
  · simp [BlockInstance.mult]
  · simp [BlockInstance.mult]
  · have hpos := I.mult_pos (.inr (.inr j))
    change 0 < (I.groupSize j : ℝ) at hpos
    have hnat : 0 < I.groupSize j := by exact_mod_cast hpos
    have hle : I.groupSize j ≤ I.m := by
      unfold BlockInstance.groupSize
      simpa using card_le_univ (s := univ.filter (fun e : Fin I.m => I.group e = j))
    change 1 ≤ (I.groupSize j : ℝ) ∧ (I.groupSize j : ℝ) ≤ (I.m : ℝ) + 1
    have h1 : (1 : ℝ) ≤ I.groupSize j := by exact_mod_cast (Nat.succ_le_of_lt hnat)
    have h2 : (I.groupSize j : ℝ) ≤ I.m := by exact_mod_cast hle
    exact ⟨h1, by linarith⟩

/-- Barrier interval obtained from dimensions and public step parameters. -/
theorem scalarData_bounds (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) :
    (scalarData X y st w 𝒞 hyp hτ).Bounds (1 / (α * h)) ((I.m + 1) / (α * h)) := by
  have hh := mul_pos hyp.α_pos hyp.h_pos
  refine ⟨div_pos one_pos hh, div_nonneg (by positivity) hh.le, ?_, ?_⟩
  · intro c
    exact div_le_div_of_nonneg_right (mult_bounds ((Fintype.equivFin I.Coord).symm c)).1 hh.le
  · intro c
    exact div_le_div_of_nonneg_right (mult_bounds ((Fintype.equivFin I.Coord).symm c)).2 hh.le

/-- Use precisely the system indices in `Algo.Refine.refineStepM_spec`. -/
noncomputable def scalarData_num (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) :
    ScalarData ((system X y st (fun _ => w) 𝒞 hyp hτ).reindexE
      ((Fintype.equivFin I.Coord).symm.trans (numC I))
      ((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length))
      ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))) :=
  (scalarData X y st w 𝒞 hyp hτ).reindexE _ _ _

theorem scalarData_num_bounds (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) :
    (scalarData_num X y st w 𝒞 hyp hτ).Bounds (1 / (α * h)) ((I.m + 1) / (α * h)) :=
  ScalarData.Bounds.reindexE (scalarData X y st w 𝒞 hyp hτ)
    (scalarData_bounds X y st w 𝒞 hyp hτ) _ _ _

end BlockFlow.Ipm.Saddle
