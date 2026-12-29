import BlockFlow.Ipm.PriceRep
import BlockFlow.Rbcd.System
import BlockFlow.Rbcd.ReindexE
import BlockFlow.Gen.Curvature

/-!
# The saddle system of a refinement step (paper §4), task P8c

From the current point `X > 0` with prices `y`, a cut family `𝒞` on the split graph, and
parameters `h, α > 0`, `mu ∈ (0,1]`, build the abstract saddle system of R1:
* primal coordinates: `I.Coord` (via `Fintype.equivFin`). Blocks: each flow and each slack
  alone, and the loads of one cost block together;
* price coordinates: cuts ⊕ loads, with columns `colQ k` from P7;
* `M c k = X_c (Aᵀ colQ_k)_c`, `g_k = ⟨colQ_k, A X − b'⟩ / h`,
  `F(r)_c = X_c/(αh) · (∇ψ(X ∘ (1 + h r)) − Aᵀ y)_c`, `lo = −1/h`.
The residual identities show that solving Eq. (5) is paper §4's statement about
`X' = X ∘ (1 + h r)` and `y' = y + αh Q v`.

The cost gradient `gC` must be block-local (`GradLocal`) and monotone (`GradMono`); both
hold for the true gradient under the curvature bound (`gradLocal_costGrad`,
`gradMono_costGrad`).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow BlockFlow.Ipm.PriceRep Finset

variable (I : BlockInstance)

/-- A numbering of the primal coordinates. -/
abbrev CoordNum (I : BlockInstance) := I.Coord ≃ Fin (Fintype.card I.Coord)

/-- A numbering of `l` cut columns followed by the load columns. -/
abbrev CutNum (I : BlockInstance) (l : ℕ) :=
  (Fin l ⊕ Fin I.J) ≃ Fin (Fintype.card (Fin l ⊕ Fin I.J))

/-- A numbering of the blocks. -/
abbrev BlockNum (I : BlockInstance) :=
  (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) ≃ Fin (Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K))

/-- On positive load vectors, `gC z j` reads only the coordinates of `z` in the cost block
of `j`. -/
def GradLocal (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) : Prop :=
  ∀ z z' : Fin I.J → ℝ, (∀ j, 0 < z j) → (∀ j, 0 < z' j) →
    ∀ j, (∀ j', I.block j' = I.block j → z j' = z' j') → gC z j = gC z' j

/-- `gC` is monotone on the positive orthant. -/
def GradMono (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) : Prop :=
  ∀ z z' : Fin I.J → ℝ, (∀ j, 0 < z j) → (∀ j, 0 < z' j) →
    0 ≤ ∑ j, (gC z j - gC z' j) * (z j - z' j)

/-- Block of a primal coordinate: flows and slacks alone, loads by cost block. -/
def blkOf : I.Coord → Fin I.m ⊕ Fin I.m ⊕ Fin I.K
  | .inl e => .inl e
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr j) => .inr (.inr (I.block j))

/-- Price columns: cut `k` gives `priceOf (1_{C_k}/W_k)`, load `j` gives
`loadPrice (e_j / (4 z_j))`. -/
noncomputable def colQ (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) :
    Fin 𝒞.length ⊕ Fin I.J → I.Row → ℝ
  | .inl k => priceOf I (fun u => ind I (𝒞.get k) u /
      (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k))
  | .inr j => loadPrice I (fun j' => if j' = j then 1 / (4 * I.loadOf X j) else 0)

/-- The point `X ∘ (1 + h r)`. Off the domain (`1 + h r_c ≤ 0`) the factor is replaced by
`1`, so the moved point is always positive; on the domain it is exactly `X ∘ (1 + h r)`. -/
noncomputable def moved (X : I.Coord → ℝ) (h : ℝ) (r : I.Coord → ℝ) : I.Coord → ℝ :=
  fun c => X c * (if 0 < 1 + h * r c then 1 + h * r c else 1)

/-- The prices `y + αh Σ_k v_k colQ_k`. -/
noncomputable def movedPrices (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (y : I.Row → ℝ) (α h : ℝ) (v : Fin 𝒞.length ⊕ Fin I.J → ℝ) : I.Row → ℝ :=
  fun r => y r + α * h * ∑ k, v k * colQ I X 𝒞 k r

/-- Hypotheses of the construction. -/
structure Hyp (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (h α mu : ℝ) : Prop where
  pos : I.Pos X
  trimmed : ∀ j, I.P (I.flowOf X) j ≤ 3 * I.loadOf X j
  h_pos : 0 < h
  α_pos : 0 < α
  mu_pos : 0 < mu
  mu_le : mu ≤ 1
  hlocal : GradLocal I gC
  mono : GradMono I gC

variable {I}

private lemma AT_add' (I : BlockInstance) (u v : I.Row → ℝ) :
    I.AT (fun row => u row + v row) = fun i => I.AT u i + I.AT v i := by
  funext i
  rcases i with e | e | j
  · simp only [BlockInstance.AT]; ring
  · simp only [BlockInstance.AT]
  · simp only [BlockInstance.AT]

private lemma AT_smul' (I : BlockInstance) (a : ℝ) (u : I.Row → ℝ) :
    I.AT (fun row => a * u row) = fun i => a * I.AT u i := by
  funext i
  rcases i with e | e | j
  · simp only [BlockInstance.AT]; ring
  · simp only [BlockInstance.AT]
  · simp only [BlockInstance.AT]

private lemma AT_sum' {ι : Type*} (I : BlockInstance) (s : Finset ι) (c : ι → ℝ)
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
      rw [hfun, AT_add', AT_smul', ih]
      funext i
      rw [Finset.sum_insert ha]

private lemma P_add' (I : BlockInstance) (f g : Fin I.m → ℝ) (j : Fin I.J) :
    I.P (f + g) j = I.P f j + I.P g j := by
  simp only [BlockInstance.P, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma P_smul' (I : BlockInstance) (a : ℝ) (f : Fin I.m → ℝ) (j : Fin I.J) :
    I.P (a • f) j = a * I.P f j := by
  simp only [BlockInstance.P, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

private lemma A_add' (I : BlockInstance) (X Y : I.Coord → ℝ) :
    I.A (fun i => X i + Y i) = fun row => I.A X row + I.A Y row := by
  funext row
  rcases row with v | e | j
  · simp only [BlockInstance.A, BlockInstance.flowOf]
    exact I.G.inflow_add (fun e => X (.inl e)) (fun e => Y (.inl e)) v
  · simp only [BlockInstance.A, BlockInstance.flowOf, BlockInstance.slackOf]
    ring
  · simp only [BlockInstance.A, BlockInstance.loadOf]
    change X (.inr (.inr j)) + Y (.inr (.inr j)) -
        I.P ((fun e => X (.inl e)) + (fun e => Y (.inl e))) j =
      X (.inr (.inr j)) - I.P (fun e => X (.inl e)) j +
        (Y (.inr (.inr j)) - I.P (fun e => Y (.inl e)) j)
    rw [P_add']
    ring

private lemma A_smul' (I : BlockInstance) (a : ℝ) (X : I.Coord → ℝ) :
    I.A (fun i => a * X i) = fun row => a * I.A X row := by
  funext row
  rcases row with v | e | j
  · simp only [BlockInstance.A]
    change I.G.inflow (fun e : Fin I.m => a * X (.inl e)) v =
      a * I.G.inflow (fun e : Fin I.m => X (.inl e)) v
    have hfun : (fun e : Fin I.m => a * X (.inl e)) = a • (fun e => X (.inl e)) := by
      funext e; simp
    rw [hfun]
    exact I.G.inflow_smul a (fun e => X (.inl e)) v
  · simp only [BlockInstance.A, BlockInstance.flowOf, BlockInstance.slackOf]; ring
  · simp only [BlockInstance.A, BlockInstance.loadOf]
    change a * X (.inr (.inr j)) - I.P (fun e : Fin I.m => a * X (.inl e)) j =
      a * (X (.inr (.inr j)) - I.P (fun e : Fin I.m => X (.inl e)) j)
    have hfun : (fun e : Fin I.m => a * X (.inl e)) = a • (fun e => X (.inl e)) := by
      funext e; simp
    rw [hfun, P_smul']
    ring

private lemma moved_pos {I : BlockInstance} {X : I.Coord → ℝ} {h : ℝ} {r : I.Coord → ℝ}
    (hX : ∀ i, 0 < X i) (d : I.Coord) : 0 < moved I X h r d := by
  unfold moved
  apply mul_pos (hX d)
  split_ifs with hf
  · exact hf
  · norm_num

private lemma moved_eq_of_pos {I : BlockInstance} {X : I.Coord → ℝ} {h : ℝ} {r : I.Coord → ℝ}
    (hr : ∀ d, -1 / h < r d) (hpos : 0 < h) (d : I.Coord) :
    moved I X h r d = X d * (1 + h * r d) := by
  unfold moved
  have hfac : 0 < 1 + h * r d := by
    have h1 := mul_lt_mul_of_pos_left (hr d) hpos
    have hmul : h * (-1 / h) = -1 := by field_simp
    linarith
  rw [if_pos hfac]

private lemma moved_congr_coord {I : BlockInstance} (X : I.Coord → ℝ) (h : ℝ)
    {r r' : I.Coord → ℝ} {d : I.Coord} (hd : r d = r' d) :
    moved I X h r d = moved I X h r' d := by
  simp only [moved, hd]

private lemma barrier_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ ((-1 / a) - (-1 / b)) * (a - b) := by
  have h : ((-1 / a) - (-1 / b)) * (a - b) = (a - b) ^ 2 / (a * b) := by
    field_simp
    ring
  rw [h]
  positivity

private lemma grad_barrier_nonneg (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ ((c - 1 / a) - (c - 1 / b)) * (a - b) := by
  have h := barrier_term_nonneg ha hb
  convert h using 1
  ring

-- Sketch: each column sum is `wnorm` of a column (unfold M; `Fintype.sum_equiv` to move from
-- `Fin N` back to `Coord`), bounded by `col_cut` / `col_load` (P7) using `Hyp.pos` and
-- `Hyp.trimmed`.
/-- Column sums of `M` are at most one (paper §4, from Lemma 4.1). -/
theorem colsum_le (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu)
    (k : Fin 𝒞.length ⊕ Fin I.J) :
    ∑ c, |X c * I.AT (colQ I X 𝒞 k) c| ≤ 1 := by
  rcases k with j | j
  · change wnorm I X (colQ I X 𝒞 (.inl j)) ≤ 1
    simp only [colQ]
    exact col_cut X hyp.pos (𝒞.get j)
  · change wnorm I X (colQ I X 𝒞 (.inr j)) ≤ 1
    simp only [colQ]
    exact col_load hyp.pos hyp.trimmed j

-- Sketch: F(r)_c for flow/slack c depends only on r c (gradPsi on flows/slacks reads only its
-- coordinate); for a load coordinate j it depends on `loadOf (moved X h r)` only through the
-- loads of `I.block j` (Hyp.hlocal; `moved` is always positive since X > 0 and the factor is
-- positive by construction) and on r at j. On the domain `moved` is X(1 + h r). Monotonicity: with a = moved X h r,
-- b = moved X h r', `Σ_c (F r − F r')_c (r − r')_c = (1/(αh²)) Σ_c (gradPsi a − gradPsi b)_c
-- (a − b)_c` (a − b = h X (r − r')), and the latter is ≥ 0: flow/slack/load barrier terms
-- `(−k/a + k/b)(a − b) ≥ 0`, linear term cancels, load cost term `τ Σ (gC − gC')(z − z') ≥ 0`
-- (Hyp.mono; loads positive in the domain r > −1/h).
/-- The constructed system (an `Rbcd.SaddleSystem`), for any numbering of the
coordinates, price columns and blocks. -/
noncomputable def systemWith (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (eC : CoordNum I) (eP : CutNum I 𝒞.length) (eB : BlockNum I)
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau) : Rbcd.SaddleSystem where
  N := Fintype.card I.Coord
  p := Fintype.card (Fin 𝒞.length ⊕ Fin I.J)
  q := Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)
  blk := fun c => eB (blkOf I (eC.symm c))
  M := fun c k => X ((eC).symm c) *
    I.AT (colQ I X 𝒞 ((eP).symm k)) ((eC).symm c)
  g := fun k => (∑ r, colQ I X 𝒞 ((eP).symm k) r * (I.A X r - I.rhs r)) / h
  mu := mu
  F := fun r c =>
    let c' := (eC).symm c
    let r' : I.Coord → ℝ := fun d => r (eC d)
    X c' / (α * h) * (I.gradPsi gC st (moved I X h r') c' - I.AT y c')
  lo := fun _ => -1 / h
  mu_pos := hyp.mu_pos
  mu_le_one := hyp.mu_le
  col_sum := by
    intro k
    let k' : Fin 𝒞.length ⊕ Fin I.J :=
      (eP).symm k
    have hre : (∑ c : Fin (Fintype.card I.Coord),
        |X ((eC).symm c) *
          I.AT (colQ I X 𝒞 ((eP).symm k))
            ((eC).symm c)|)
        = ∑ c' : I.Coord, |X c' * I.AT (colQ I X 𝒞 k') c'| := by
      exact Equiv.sum_comp (eC).symm
        (fun c' : I.Coord => |X c' * I.AT (colQ I X 𝒞 k') c'|)
    change (∑ c : Fin (Fintype.card I.Coord),
        |X ((eC).symm c) *
          I.AT (colQ I X 𝒞 ((eP).symm k))
            ((eC).symm c)|) ≤ 1
    rw [hre]
    exact colsum_le X 𝒞 gC hyp k'
  lo_neg := by
    intro c
    show -1 / h < 0
    have hpos : 0 < 1 / h := div_pos zero_lt_one hyp.h_pos
    have heq : -1 / h = -(1 / h) := by ring
    linarith
  F_local := by
    intro r r' c hrr
    let c' : I.Coord := (eC).symm c
    let rC : I.Coord → ℝ := fun d => r (eC d)
    let rC' : I.Coord → ℝ := fun d => r' (eC d)
    have hrr_coord : ∀ d : I.Coord, blkOf I d = blkOf I c' →
        r (eC d) = r' (eC d) := by
      intro d hd
      apply hrr (eC d)
      have hps : (eC).symm (eC d) = d :=
        Equiv.symm_apply_apply _ d
      simp only [hps]
      show eB (blkOf I d) =
        eB
          (blkOf I ((eC).symm c))
      change eB (blkOf I d) =
        eB (blkOf I c')
      rw [hd]
    change X c' / (α * h) *
        (I.gradPsi gC st (moved I X h rC) c' - I.AT y c') =
      X c' / (α * h) *
        (I.gradPsi gC st (moved I X h rC') c' - I.AT y c')
    rcases c' with e | e | j
    · have hrm := hrr_coord (.inl e) rfl
      have hm : moved I X h rC (.inl e) = moved I X h rC' (.inl e) :=
        moved_congr_coord X h hrm
      simp only [BlockInstance.gradPsi, hm]
    · have hrm := hrr_coord (.inr (.inl e)) rfl
      have hm : moved I X h rC (.inr (.inl e)) =
          moved I X h rC' (.inr (.inl e)) := moved_congr_coord X h hrm
      simp only [BlockInstance.gradPsi, hm]
    · let z : Fin I.J → ℝ := I.loadOf (moved I X h rC)
      let z' : Fin I.J → ℝ := I.loadOf (moved I X h rC')
      have hzpos : ∀ j', 0 < z j' := fun j' => moved_pos hyp.pos (.inr (.inr j'))
      have hz'pos : ∀ j', 0 < z' j' := fun j' => moved_pos hyp.pos (.inr (.inr j'))
      have hz_eq : ∀ j', I.block j' = I.block j → z j' = z' j' := by
        intro j' hj
        have hbl : blkOf I (.inr (.inr j')) = blkOf I (.inr (.inr j)) := by
          simp only [blkOf, hj]
        have hrm := hrr_coord (.inr (.inr j')) hbl
        exact moved_congr_coord X h hrm
      have hg := hyp.hlocal z z' hzpos hz'pos j hz_eq
      have hmj : moved I X h rC (.inr (.inr j)) =
          moved I X h rC' (.inr (.inr j)) :=
        moved_congr_coord X h (hrr_coord (.inr (.inr j)) rfl)
      simp only [BlockInstance.gradPsi]
      change X (.inr (.inr j)) / (α * h) *
          (st.tau * gC z j + st.c (.inr (.inr j)) -
            (I.groupSize j : ℝ) / moved I X h rC (.inr (.inr j)) -
            I.AT y (.inr (.inr j))) =
        X (.inr (.inr j)) / (α * h) *
          (st.tau * gC z' j + st.c (.inr (.inr j)) -
            (I.groupSize j : ℝ) / moved I X h rC' (.inr (.inr j)) -
            I.AT y (.inr (.inr j)))
      rw [hg, hmj]
  F_mono := by
    intro r r' hr hr'
    let rC : I.Coord → ℝ := fun d => r (eC d)
    let rC' : I.Coord → ℝ := fun d => r' (eC d)
    let a : I.Coord → ℝ := moved I X h rC
    let b : I.Coord → ℝ := moved I X h rC'
    let term : Fin (Fintype.card I.Coord) → ℝ := fun c =>
      let c' := (eC).symm c
      (X c' / (α * h) * (I.gradPsi gC st (moved I X h rC) c' - I.AT y c') -
        X c' / (α * h) * (I.gradPsi gC st (moved I X h rC') c' - I.AT y c')) *
          (r c - r' c)
    change 0 ≤ ∑ c, term c
    let Fexpr : I.Coord → ℝ := fun d =>
      (X d / (α * h) * (I.gradPsi gC st a d - I.AT y d) -
        X d / (α * h) * (I.gradPsi gC st b d - I.AT y d)) * (rC d - rC' d)
    have hre : (∑ c, term c) = ∑ d : I.Coord, Fexpr d := by
      rw [← Equiv.sum_comp (eC) (fun c : Fin (Fintype.card I.Coord) => term c)]
      apply Finset.sum_congr rfl
      intro d _
      simp only [term, Fexpr, rC, rC', a, b]
      rw [Equiv.symm_apply_apply]
    have hterm : ∀ d : I.Coord, Fexpr d =
        (1 / (α * h ^ 2)) *
          ((I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d)) := by
      intro d
      have ha : a d = X d * (1 + h * rC d) :=
        moved_eq_of_pos (fun e => hr (eC e)) hyp.h_pos d
      have hb : b d = X d * (1 + h * rC' d) :=
        moved_eq_of_pos (fun e => hr' (eC e)) hyp.h_pos d
      simp only [Fexpr, a, b] at ha hb ⊢
      rw [ha, hb]
      have hα : α ≠ 0 := hyp.α_pos.ne'
      have hh : h ≠ 0 := hyp.h_pos.ne'
      field_simp
      ring
    let z : Fin I.J → ℝ := I.loadOf a
    let z' : Fin I.J → ℝ := I.loadOf b
    have hz : ∀ j, 0 < z j := fun j => moved_pos hyp.pos (.inr (.inr j))
    have hz' : ∀ j, 0 < z' j := fun j => moved_pos hyp.pos (.inr (.inr j))
    have hflow : 0 ≤ ∑ e : Fin I.m,
        (I.gradPsi gC st a (.inl e) - I.gradPsi gC st b (.inl e)) *
          (a (.inl e) - b (.inl e)) := by
      apply Finset.sum_nonneg
      intro e _
      simp only [BlockInstance.gradPsi]
      exact grad_barrier_nonneg (st.c (.inl e))
        (by simpa [a] using moved_pos (I := I) (X := X) (h := h) (r := rC) hyp.pos (.inl e))
        (by simpa [b] using moved_pos (I := I) (X := X) (h := h) (r := rC') hyp.pos (.inl e))
    have hslack : 0 ≤ ∑ e : Fin I.m,
        (I.gradPsi gC st a (.inr (.inl e)) - I.gradPsi gC st b (.inr (.inl e))) *
          (a (.inr (.inl e)) - b (.inr (.inl e))) := by
      apply Finset.sum_nonneg
      intro e _
      simp only [BlockInstance.gradPsi]
      exact grad_barrier_nonneg (st.c (.inr (.inl e)))
        (by simpa [a] using moved_pos (I := I) (X := X) (h := h) (r := rC) hyp.pos (.inr (.inl e)))
        (by simpa [b] using moved_pos (I := I) (X := X) (h := h) (r := rC') hyp.pos (.inr (.inl e)))
    have hload : 0 ≤ ∑ j : Fin I.J,
        (I.gradPsi gC st a (.inr (.inr j)) - I.gradPsi gC st b (.inr (.inr j))) *
          (a (.inr (.inr j)) - b (.inr (.inr j))) := by
      have hsplit : (∑ j : Fin I.J,
          (I.gradPsi gC st a (.inr (.inr j)) - I.gradPsi gC st b (.inr (.inr j))) *
            (a (.inr (.inr j)) - b (.inr (.inr j)))) =
          st.tau * (∑ j, (gC z j - gC z' j) * (z j - z' j)) +
          ∑ j, I.groupSize j *
            (((-1 / a (.inr (.inr j))) - (-1 / b (.inr (.inr j)))) *
              (a (.inr (.inr j)) - b (.inr (.inr j)))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [BlockInstance.gradPsi, z, z', BlockInstance.loadOf]
        ring
      rw [hsplit]
      apply add_nonneg
      · exact mul_nonneg hτ (hyp.mono z z' hz hz')
      · apply Finset.sum_nonneg
        intro j _
        apply mul_nonneg
        · exact le_of_lt (I.mult_pos (.inr (.inr j)))
        · exact barrier_term_nonneg (moved_pos hyp.pos (.inr (.inr j)))
            (moved_pos hyp.pos (.inr (.inr j)))
    have hinner : 0 ≤ ∑ d : I.Coord,
        (I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      linarith [hflow, hslack, hload]
    have hsum_eq : (∑ d : I.Coord, Fexpr d) =
        (1 / (α * h ^ 2)) *
          (∑ d : I.Coord,
            (I.gradPsi gC st a d - I.gradPsi gC st b d) * (a d - b d)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact hterm d
    rw [hre, hsum_eq]
    have hαh2 : 0 < α * h ^ 2 :=
      mul_pos hyp.α_pos (sq_pos_of_ne_zero hyp.h_pos.ne')
    exact mul_nonneg (le_of_lt (one_div_pos.mpr hαh2)) hinner

/-- The saddle system in an arbitrary (noncomputable) numbering. -/
noncomputable def system (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau) : Rbcd.SaddleSystem :=
  systemWith X y st gC 𝒞 (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _) hyp hτ

/-- Any numbering is a renaming of the arbitrary one. -/
theorem systemWith_eq_reindexE (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (eC : CoordNum I) (eP : CutNum I 𝒞.length) (eB : BlockNum I)
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau) :
    systemWith X y st gC 𝒞 eC eP eB hyp hτ =
      (system X y st gC 𝒞 hyp hτ).reindexE ((Fintype.equivFin _).symm.trans eC)
        ((Fintype.equivFin _).symm.trans eP) ((Fintype.equivFin _).symm.trans eB) := by
  unfold system systemWith Rbcd.SaddleSystem.reindexE
  congr 1
  · funext c
    simp
  · funext c k
    simp
  · funext k
    simp
  · funext r c
    simp

-- Sketch: unfold `system`, `Rbcd.SaddleSystem.primalResidual`, `Mv`; reindex the price sum by
-- `Fintype.equivFin` (`Equiv.sum_comp`); `AT` is linear in the prices (prove `AT_add`,
-- `AT_smul`, `AT_sum` by unfolding), so `AT (movedPrices v) = AT y + αh Σ_k v_k AT colQ_k`;
-- then `(X/(αh)) · (AT y' − AT y) = Σ_k M c k v_k` and the identity is algebra (α, h ≠ 0).
/-- Paper §4: the primal rows of Eq. (5) are `W(∇ψ(X') − Aᵀy')/(αh) + mu H(r)`. -/
theorem primalResidual_eq_with (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (eC : CoordNum I) (eP : CutNum I 𝒞.length) (eB : BlockNum I)
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (c : I.Coord) :
    (systemWith X y st gC 𝒞 eC eP eB hyp hτ).primalResidual r v (eC c) =
      X c / (α * h) *
          (I.gradPsi gC st (moved I X h (fun d => r (eC d))) c -
            I.AT (movedPrices I X 𝒞 y α h (fun k => v (eP k))) c) +
        mu * H (r (eC c)) := by
  rw [Rbcd.SaddleSystem.primalResidual, Rbcd.SaddleSystem.Mv]
  simp only [systemWith, Equiv.symm_apply_apply]
  change X c / (α * h) *
        (I.gradPsi gC st (moved I X h (fun d => r (eC d))) c -
          I.AT y c) -
      (∑ x : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
        X c * I.AT (colQ I X 𝒞
          ((eP).symm x)) c * v x) +
      mu * H (r (eC c)) = _
  let w : Fin 𝒞.length ⊕ Fin I.J → ℝ :=
    fun k => v (eP k)
  have hMv_sum : (∑ j : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)),
      X c * I.AT (colQ I X 𝒞
        ((eP).symm j)) c * v j) =
      ∑ k : Fin 𝒞.length ⊕ Fin I.J,
        X c * I.AT (colQ I X 𝒞 k) c * w k := by
    rw [← Equiv.sum_comp (eP)
      (fun j : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) =>
        X c * I.AT (colQ I X 𝒞
          ((eP).symm j)) c * v j)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [w, Equiv.symm_apply_apply]
  have hMv_eq : (∑ k : Fin 𝒞.length ⊕ Fin I.J,
        X c * I.AT (colQ I X 𝒞 k) c * w k) =
      X c * ∑ k : Fin 𝒞.length ⊕ Fin I.J,
        w k * I.AT (colQ I X 𝒞 k) c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hATmp : I.AT (movedPrices I X 𝒞 y α h
      (fun k => v (eP k))) =
      fun i => I.AT y i + α * h * ∑ k : Fin 𝒞.length ⊕ Fin I.J,
        w k * I.AT (colQ I X 𝒞 k) i := by
    unfold movedPrices
    have h1 : I.AT (fun row => y row + α * h * ∑ k, w k * colQ I X 𝒞 k row) =
        fun i => I.AT y i +
          I.AT (fun row => α * h * ∑ k, w k * colQ I X 𝒞 k row) i :=
      AT_add' I y (fun row => α * h * ∑ k, w k * colQ I X 𝒞 k row)
    rw [h1]
    have h2 : I.AT (fun row => α * h * ∑ k, w k * colQ I X 𝒞 k row) =
        fun i => (α * h) *
          I.AT (fun row => ∑ k, w k * colQ I X 𝒞 k row) i :=
      AT_smul' I (α * h) (fun row => ∑ k, w k * colQ I X 𝒞 k row)
    rw [h2]
    have h3 : I.AT (fun row => ∑ k, w k * colQ I X 𝒞 k row) =
        fun i => ∑ k, w k * I.AT (colQ I X 𝒞 k) i := by
      have := AT_sum' I (Finset.univ) w (fun k => colQ I X 𝒞 k)
      simpa using this
    rw [h3]
  have hATc := congrFun hATmp c
  rw [hMv_sum, hMv_eq, hATc]
  have hα : α ≠ 0 := hyp.α_pos.ne'
  have hh : h ≠ 0 := hyp.h_pos.ne'
  field_simp
  ring

/-- Paper §4: the primal rows of Eq. (5) are `W(∇ψ(X') − Aᵀy')/(αh) + mu H(r)`. -/
theorem primalResidual_eq (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (c : I.Coord) :
    (system X y st gC 𝒞 hyp hτ).primalResidual r v (Fintype.equivFin I.Coord c) =
      X c / (α * h) *
          (I.gradPsi gC st (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) c -
            I.AT (movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))) c) +
        mu * H (r (Fintype.equivFin I.Coord c)) :=
  primalResidual_eq_with X y st gC 𝒞 (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _) hyp hτ r v c

-- Sketch: `(Mᵀ r)_k = Σ_c X_c (AT colQ_k)_c r_c = Σ_rows colQ_k(row) · A(X ∘ r)(row)`
-- (`I.pairing_AT` with the vector `fun c => X c * r c`), and `A (moved X h r) = A X + h ·
-- A (X ∘ r)` (A is linear: prove `A_add`, `A_smul` by unfolding `A`, `inflow_add`,
-- `inflow_smul`, P linear). So `g_k + (Mᵀ r)_k = ⟨colQ_k, A X' − b'⟩ / h`.
/-- Paper §4: the price rows of Eq. (5) are `Qᵀ(A X' − b')/h + mu H(v)`. -/
theorem priceResidual_eq_with (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (eC : CoordNum I) (eP : CutNum I 𝒞.length) (eB : BlockNum I)
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (k : Fin 𝒞.length ⊕ Fin I.J) (hr : ∀ c, -1 / h < r c) :
    (systemWith X y st gC 𝒞 eC eP eB hyp hτ).priceResidual r v (eP k) =
      (∑ row, colQ I X 𝒞 k row *
          (I.A (moved I X h (fun d => r (eC d))) row - I.rhs row)) / h +
        mu * H (v (eP k)) := by
  rw [Rbcd.SaddleSystem.priceResidual, Rbcd.SaddleSystem.MT]
  simp only [systemWith, Equiv.symm_apply_apply]
  change (∑ x : I.Row,
        colQ I X 𝒞 k x * (I.A X x - I.rhs x)) / h +
      (∑ x : Fin (Fintype.card I.Coord),
        X ((eC).symm x) *
          I.AT (colQ I X 𝒞 k) ((eC).symm x) * r x) +
      mu * H (v (eP k)) = _
  let rC : I.Coord → ℝ := fun d => r (eC d)
  let xr : I.Coord → ℝ := fun d => X d * rC d
  have hMT_re : (∑ c : Fin (Fintype.card I.Coord),
      X ((eC).symm c) *
        I.AT (colQ I X 𝒞 k) ((eC).symm c) * r c) =
      ∑ d : I.Coord, I.AT (colQ I X 𝒞 k) d * xr d := by
    rw [← Equiv.sum_comp (eC)
      (fun c : Fin (Fintype.card I.Coord) =>
        X ((eC).symm c) *
          I.AT (colQ I X 𝒞 k) ((eC).symm c) * r c)]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Equiv.symm_apply_apply, xr, rC]
    ring
  let cross : ℝ := ∑ row, colQ I X 𝒞 k row * I.A xr row
  have hMT_cross : (∑ c : Fin (Fintype.card I.Coord),
      X ((eC).symm c) *
        I.AT (colQ I X 𝒞 k) ((eC).symm c) * r c) = cross := by
    rw [hMT_re]
    exact I.pairing_AT xr (colQ I X 𝒞 k)
  have hmoved_eq : moved I X h rC = fun d => X d + h * xr d := by
    funext d
    rw [moved_eq_of_pos (fun d => hr (eC d)) hyp.h_pos d]
    simp only [xr, rC]
    ring
  have hA_moved : I.A (moved I X h rC) = fun row => I.A X row + h * I.A xr row := by
    rw [hmoved_eq]
    have h1 : I.A (fun d => X d + (fun d => h * xr d) d) =
        fun row => I.A X row + I.A (fun d => h * xr d) row :=
      A_add' I X (fun d => h * xr d)
    rw [h1]
    rw [A_smul' I h xr]
  let base : ℝ := ∑ row, colQ I X 𝒞 k row * (I.A X row - I.rhs row)
  have hnum : (∑ row, colQ I X 𝒞 k row *
      (I.A (moved I X h rC) row - I.rhs row)) = base + h * cross := by
    rw [hA_moved]
    have hsplit : ∀ row, colQ I X 𝒞 k row *
        (I.A X row + h * I.A xr row - I.rhs row) =
        colQ I X 𝒞 k row * (I.A X row - I.rhs row) +
          h * (colQ I X 𝒞 k row * I.A xr row) := by
      intro row; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hMT_cross, hnum]
  dsimp only [base, cross]
  have hh : h ≠ 0 := hyp.h_pos.ne'
  field_simp

/-- Paper §4: the price rows of Eq. (5) are `Qᵀ(A X' − b')/h + mu H(v)`. -/
theorem priceResidual_eq (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    {h α mu : ℝ} (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (k : Fin 𝒞.length ⊕ Fin I.J) (hr : ∀ c, -1 / h < r c) :
    (system X y st gC 𝒞 hyp hτ).priceResidual r v (Fintype.equivFin _ k) =
      (∑ row, colQ I X 𝒞 k row *
          (I.A (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) row - I.rhs row)) / h +
        mu * H (v (Fintype.equivFin _ k)) :=
  priceResidual_eq_with X y st gC 𝒞 (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _) hyp hτ r v k hr

-- Sketch: `costGrad` of `totalCost = Σ_B cost B`: the partial derivative in direction j of
-- `cost B` vanishes unless `block j = B` (cost_local: `cost B` is constant along e_j then, so
-- its derivative along e_j is 0 — `HasDerivAt` of a constant function, combined with
-- differentiability from the curvature bound). Cleaner route: at positive z, totalCost is
-- differentiable (ContDiffOn on the open orthant), so `costGrad totalCost z j` is the derivative
-- of `t ↦ totalCost (z + t e_j)` at 0 (`HasFDerivAt.comp` with the line). Along e_j only the
-- block `block j` changes (`cost_local`: other blocks do not read coordinate j), so this
-- one-variable function equals `t ↦ cost (block j) (z + t e_j) + const`, and
-- `cost (block j) (z + t e_j) = cost (block j) (z' + t e_j)` when z, z' agree on the block
-- (`cost_local`). Equal functions near 0 up to a constant have equal derivatives
-- (`HasDerivAt.unique`).
/-- The true gradient is block-local. -/
theorem gradLocal_costGrad {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost) :
    GradLocal I (Gen.Curvature.costGrad I.totalCost) := by
  intro z z' hz hz' j hzz'
  let C : (Fin I.J → ℝ) → ℝ := I.totalCost
  let e : Fin I.J → ℝ := Pi.single j (1 : ℝ)
  have hzO : z ∈ Gen.Curvature.posOrthant := hz
  have hz'O : z' ∈ Gen.Curvature.posOrthant := hz'
  have hzC : ContDiffAt ℝ 1 C z := Gen.Curvature.contDiffAt_of_mem_posOrthant hcurv hzO
  have hz'C : ContDiffAt ℝ 1 C z' := Gen.Curvature.contDiffAt_of_mem_posOrthant hcurv hz'O
  have hF : HasDerivAt (fun t : ℝ => C (z + t • e))
      (Gen.Curvature.costGrad C z j) 0 := by
    have h := Gen.Curvature.hasDerivAt_line_c1 C z e 0 (by simpa using hzC)
    simpa [C, Gen.Curvature.costGrad, e] using h
  have hG : HasDerivAt (fun t : ℝ => C (z' + t • e))
      (Gen.Curvature.costGrad C z' j) 0 := by
    have h := Gen.Curvature.hasDerivAt_line_c1 C z' e 0 (by simpa using hz'C)
    simpa [C, Gen.Curvature.costGrad, e] using h
  have hline_diff : ∀ t : ℝ, C (z + t • e) = C (z' + t • e) + (C z - C z') := by
    intro t
    have hblock : ∀ B : Fin I.K,
        I.cost B (z + t • e) =
          I.cost B (z' + t • e) + (I.cost B z - I.cost B z') := by
      intro B
      by_cases hB : B = I.block j
      · subst B
        have h1 : I.cost (I.block j) (z + t • e) = I.cost (I.block j) (z' + t • e) := by
          apply I.cost_local (I.block j)
          intro l hl
          have hzl := hzz' l hl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzl]
        have h2 : I.cost (I.block j) z = I.cost (I.block j) z' :=
          I.cost_local (I.block j) z z' hzz'
        rw [h1, h2]
        ring
      · have hzline : I.cost B (z + t • e) = I.cost B z := by
          apply I.cost_local B
          intro l hl
          have hlj : l ≠ j := by
            intro hlj
            subst l
            exact hB hl.symm
          simp [e, hlj]
        have hz'line : I.cost B (z' + t • e) = I.cost B z' := by
          apply I.cost_local B
          intro l hl
          have hlj : l ≠ j := by
            intro hlj
            subst l
            exact hB hl.symm
          simp [e, hlj]
        rw [hzline, hz'line]
        ring
    have hsum := Finset.sum_congr rfl (fun B (_ : B ∈ Finset.univ) => hblock B)
    dsimp only [C, BlockInstance.totalCost]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hF' : HasDerivAt (fun t : ℝ => C (z + t • e))
      (Gen.Curvature.costGrad C z' j) 0 := by
    have hfun : (fun t : ℝ => C (z + t • e)) =
        fun t : ℝ => C (z' + t • e) + (C z - C z') := funext hline_diff
    rw [hfun]
    exact hG.add_const _
  exact hF.unique hF'

-- Sketch: convexity of totalCost on the open positive orthant (curvature bound) plus
-- differentiability: `ConvexOn` gives `D_C(z, z') ≥ 0` and `D_C(z', z) ≥ 0`
-- (`Gen.Curvature.bregman_nonneg`); their sum is Σ (gC z − gC z')(z − z').
/-- The true gradient is monotone. -/
theorem gradMono_costGrad {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost) :
    GradMono I (Gen.Curvature.costGrad I.totalCost) := by
  intro z z' hz hz'
  have hzO : z ∈ Gen.Curvature.posOrthant := hz
  have hz'O : z' ∈ Gen.Curvature.posOrthant := hz'
  have h1 := Gen.Curvature.bregman_nonneg hcurv z z' hzO hz'O
  have h2 := Gen.Curvature.bregman_nonneg hcurv z' z hz'O hzO
  have hsum : Gen.Curvature.bregman I.totalCost z z' +
      Gen.Curvature.bregman I.totalCost z' z =
      ∑ j, (Gen.Curvature.costGrad I.totalCost z j -
        Gen.Curvature.costGrad I.totalCost z' j) * (z j - z' j) := by
    unfold Gen.Curvature.bregman
    have hneg : I.totalCost z - I.totalCost z' -
          ∑ j, Gen.Curvature.costGrad I.totalCost z' j * (z j - z' j) +
        (I.totalCost z' - I.totalCost z -
          ∑ j, Gen.Curvature.costGrad I.totalCost z j * (z' j - z j)) =
        -((∑ j, Gen.Curvature.costGrad I.totalCost z' j * (z j - z' j)) +
          ∑ j, Gen.Curvature.costGrad I.totalCost z j * (z' j - z j)) := by
      ring
    rw [hneg, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hsum]
  exact add_nonneg h1 h2

end BlockFlow.Ipm.Saddle
