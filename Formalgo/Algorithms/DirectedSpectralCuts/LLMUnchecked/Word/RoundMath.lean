import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCertMath
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SweepMath

set_option linter.all false

/-!
# Directed Spectral Cuts: Rounding Reduction Mathematics (`RoundMath.lean`)

Pure-mathematics and functional specification layer for compiled Theorem 8.4 (`ROUND`),
bridging `DualCertMath` (`DualCertData`), `SweepMath` (`thresholdSweep`), and
`Formalgo.Algorithms.DirectedSpectralCuts.Math.Rounding` (`round_trial_success_prob`):

1. **`RoundCoreData` / `RoundCoreFlat`**:
   reusable in-memory rounding interface parameterized by `(d, k, embedDen, embedPos, embedNeg,
   kapNum, kapDen, deltaNum, deltaDen)` so both `TSpectralRound` (Theorem 8.4) and
   `TDirectedSpectralCut` (Theorem 2) call the same compiled rounding core.
2. **Exact integer square-root normalization (`qNum = ⌊√(1024 · normDen)⌋`,
   `qDen = ⌊√(1024 · normNum)⌋ + 1`)**:
   achieves `3/4 ≤ ‖f̃‖_π² ≤ 1` with zero factor loss in `κ` or `embedCost`.
3. **Exact integer arithmetic for `g_ξ`, `ℓ_ξ`, `DualCertData`, and shifted scores `φ ± g_ξ`**:
   single common denominator `D_g = piTotal · qDen² · embedDen²`, padded `(deltaNum, deltaDen)`
   guaranteeing `R_pad ≤ I_dc.R`, exact affine score shifts for `thresholdSweep`, and exact
   cross-multiplication best-cut tracking across trials.
4. **Fubini + independent disjoint-slice probability amplification**:
   each trial succeeds with probability `≥ 1/4096 - 1/16384 ≥ 1/8192`; across
   `T = 8192 · (a + 1) · (⌈log₂ R_pad⌉ + 1)` disjoint slices, total failure probability is
   `≤ (8191 / 8192)^T ≤ 1 / R_pad^a`.
5. **Closed-form flat stream parser for `SpectralRoundData.sections`**.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Applications.Direct

/-! ## 1. Reusable Core Input/Output Structures (`RoundCoreData`, `RoundCoreFlat`) -/

/-- Flat RAM metadata for the rounding core:
`((n, m, U, k, embedDen), (kapNum, kapDen, deltaNum, deltaDen))`. -/
abbrev RoundCoreMeta := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)

/-- Flat RAM arrays for the rounding core:
`(tail, head, piNum, cVNum, cENum, embedPosFlat, embedNegFlat)` where the embedding matrices
are stored row-major at `v * k + j`. -/
abbrev RoundCoreArrays :=
  List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Flat RAM input to `roundCoreRegion`. -/
abbrev RoundCoreFlat := RoundCoreMeta × RoundCoreArrays

/-- Reusable mathematical input for Theorem 8.4 (`ROUND`). -/
structure RoundCoreData where
  d : DirectedCutData
  k : ℕ
  embedDen : ℕ
  embedPos : Fin d.n → Fin k → ℕ
  embedNeg : Fin d.n → Fin k → ℕ
  kapNum : ℕ
  kapDen : ℕ
  deltaNum : ℕ
  deltaDen : ℕ

namespace RoundCoreData

variable (I : RoundCoreData)

/-- Real rational embedding `f v j = (embedPos v j - embedNeg v j) / embedDen`. -/
noncomputable def toEmbedding : Fin I.d.n → Fin I.k → ℝ :=
  fun v j => ((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ)) / (I.embedDen : ℝ)

/-- Effective balance parameter `κ' = kapNum / kapDen`. -/
noncomputable def kappaReal : ℝ := (I.kapNum : ℝ) / (I.kapDen : ℝ)

/-- Additive accuracy `δ' = deltaNum / deltaDen`. -/
noncomputable def deltaReal : ℝ := (I.deltaNum : ℝ) / (I.deltaDen : ℝ)

/-- Maximum entry magnitude across `embedPos` and `embedNeg`. -/
def embedMax : ℕ :=
  Finset.univ.sup fun v : Fin I.d.n =>
    Finset.univ.sup fun j : Fin I.k => max (I.embedPos v j) (I.embedNeg v j)

/-- Public polynomial scale `R ≥ 128`. -/
def R : ℕ :=
  128 + I.d.R + 2 * I.k + I.embedDen + I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + I.embedMax

/-- Row-major flat `embedPos` list of length `n * k`. -/
def embedPosFlat : List ℕ :=
  (List.range (I.d.n * I.k)).map fun idx =>
    if h : idx / I.k < I.d.n ∧ idx % I.k < I.k then
      I.embedPos ⟨idx / I.k, h.1⟩ ⟨idx % I.k, h.2⟩
    else 0

/-- Row-major flat `embedNeg` list of length `n * k`. -/
def embedNegFlat : List ℕ :=
  (List.range (I.d.n * I.k)).map fun idx =>
    if h : idx / I.k < I.d.n ∧ idx % I.k < I.k then
      I.embedNeg ⟨idx / I.k, h.1⟩ ⟨idx % I.k, h.2⟩
    else 0

/-- Flat RAM representation of `I`. -/
def toFlat : RoundCoreFlat :=
  (((I.d.n, I.d.m, I.d.U, I.k, I.embedDen),
    (I.kapNum, I.kapDen, I.deltaNum, I.deltaDen)),
   (List.ofFn (fun e => (I.d.tail e).val),
    List.ofFn (fun e => (I.d.head e).val),
    List.ofFn I.d.piNum,
    List.ofFn I.d.cVNum,
    List.ofFn I.d.cENum,
    I.embedPosFlat,
    I.embedNegFlat))

/-- Validity predicate for `RoundCoreData`. -/
structure Valid : Prop where
  d_valid : I.d.Valid
  k_pos : 1 ≤ I.k
  embedDen_pos : 1 ≤ I.embedDen
  kapDen_pos : 1 ≤ I.kapDen
  kapDen_le_kapNum : I.kapDen ≤ I.kapNum
  deltaNum_pos : 1 ≤ I.deltaNum
  deltaDen_pos : 1 ≤ I.deltaDen
  centred_int : ∀ j : Fin I.k,
    ∑ v : Fin I.d.n, (I.d.piNum v : ℤ) * ((I.embedPos v j : ℤ) - (I.embedNeg v j : ℤ)) = 0
  nonzero : 0 < normSq (I.d.toMeasure d_valid) I.toEmbedding
  balanced : ∀ v : Fin I.d.n,
    vecNormSq (I.toEmbedding v) / normSq (I.d.toMeasure d_valid) I.toEmbedding ≤ I.kappaReal

/-- Acceptance predicate on a cut indicator `cutInd : List (ℕ × ℕ)`. -/
def AcceptsCut (hI : I.Valid) (cutInd : List (ℕ × ℕ)) : Prop :=
  let G := I.d.toDigraph
  let π := I.d.toMeasure hI.d_valid
  let c := I.d.toCapacities hI.d_valid
  let f := normalizeEmbed π I.toEmbedding
  let S : Finset (Fin I.d.n) := Finset.univ.filter fun v => cutInd.getD v.val (0, 0) = (1, 0)
  cutInd.length = I.d.n ∧
    1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    expansion G π c S ≤
      896 * Real.sqrt (embedCost G c f * capRatioMax G π c *
        ballEntropyProfile π (shadowGraph G c)) + 64 * I.deltaReal

theorem Valid.R_ge_128 (_h : I.Valid) : 128 ≤ I.R := by unfold R; omega

theorem Valid.kappaReal_ge_one (h : I.Valid) : 1 ≤ I.kappaReal := by
  unfold kappaReal
  have h1 : (0 : ℝ) < (I.kapDen : ℝ) := by exact_mod_cast h.kapDen_pos
  have h2 : (I.kapDen : ℝ) ≤ (I.kapNum : ℝ) := by exact_mod_cast h.kapDen_le_kapNum
  exact (one_le_div h1).mpr h2

theorem Valid.deltaReal_pos (h : I.Valid) : 0 < I.deltaReal :=
  div_pos (by exact_mod_cast h.deltaNum_pos) (by exact_mod_cast h.deltaDen_pos)

theorem Valid.isCentred (h : I.Valid) :
    IsCentred (I.d.toMeasure h.d_valid) I.toEmbedding := by
  intro j
  have hcast : (∑ v : Fin I.d.n, (I.d.piNum v : ℝ) *
      ((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ))) = 0 := by
    have hz := congrArg (Int.cast (R := ℝ)) (h.centred_int j)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub] using hz
  have hsum : ∑ v : Fin I.d.n, (I.d.toMeasure h.d_valid) v * I.toEmbedding v j =
      (∑ v : Fin I.d.n, (I.d.piNum v : ℝ) * ((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ))) /
        ((I.d.piTotal : ℝ) * I.embedDen) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ((I.d.piNum v : ℝ) / (I.d.piTotal : ℝ)) *
      (((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ)) / (I.embedDen : ℝ)) = _
    ring
  rw [hsum, hcast, zero_div]

theorem embedPos_le_embedMax (v : Fin I.d.n) (j : Fin I.k) : I.embedPos v j ≤ I.embedMax :=
  (le_max_left _ _).trans
    ((Finset.le_sup (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun u : Fin I.d.n =>
        Finset.univ.sup fun j' : Fin I.k => max (I.embedPos u j') (I.embedNeg u j'))
        (Finset.mem_univ v)))

theorem embedNeg_le_embedMax (v : Fin I.d.n) (j : Fin I.k) : I.embedNeg v j ≤ I.embedMax :=
  (le_max_right _ _).trans
    ((Finset.le_sup (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun u : Fin I.d.n =>
        Finset.univ.sup fun j' : Fin I.k => max (I.embedPos u j') (I.embedNeg u j'))
        (Finset.mem_univ v)))

theorem embedPosFlat_getD (hI : I.Valid) (v : Fin I.d.n) (j : Fin I.k) :
    I.embedPosFlat.getD (v.val * I.k + j.val) 0 = I.embedPos v j := by
  have hk : 0 < I.k := hI.k_pos
  have hlt : v.val * I.k + j.val < I.d.n * I.k := by
    calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
      _ = (v.val + 1) * I.k := by ring
      _ ≤ I.d.n * I.k := Nat.mul_le_mul_right _ v.isLt
  have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * I.k + j.val) % I.k = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  unfold embedPosFlat
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  simp only [hdiv, hmod, v.isLt, j.isLt, and_self, ↓reduceDIte]

theorem embedNegFlat_getD (hI : I.Valid) (v : Fin I.d.n) (j : Fin I.k) :
    I.embedNegFlat.getD (v.val * I.k + j.val) 0 = I.embedNeg v j := by
  have hk : 0 < I.k := hI.k_pos
  have hlt : v.val * I.k + j.val < I.d.n * I.k := by
    calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
      _ = (v.val + 1) * I.k := by ring
      _ ≤ I.d.n * I.k := Nat.mul_le_mul_right _ v.isLt
  have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * I.k + j.val) % I.k = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  unfold embedNegFlat
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  simp only [hdiv, hmod, v.isLt, j.isLt, and_self, ↓reduceDIte]

/-- Lift a `SpectralRoundData` directly into `RoundCoreData`. -/
def fromSpectralRound (d : SpectralRoundData) : RoundCoreData where
  d := d.toDirectedCutData
  k := d.k
  embedDen := d.embedDen
  embedPos := d.embedPos
  embedNeg := d.embedNeg
  kapNum := if d.kappaNum = 0 then d.toDirectedCutData.piTotal else d.kappaNum
  kapDen := if d.kappaNum = 0 then 1 else d.kappaDen
  deltaNum := d.delta
  deltaDen := d.U

theorem fromSpectralRound_valid (d : SpectralRoundData) (h : d.Valid) :
    (fromSpectralRound d).Valid := by
  have hkap : (fromSpectralRound d).kappaReal = d.toDirectedCutData.effKappa := by
    unfold kappaReal fromSpectralRound DirectedCutData.effKappa DirectedCutData.κ
    dsimp only; split_ifs <;> simp
  refine
    { d_valid := h.base
      k_pos := h.k_pos
      embedDen_pos := h.embedDen_pos
      kapDen_pos := by dsimp only [fromSpectralRound]; split_ifs; exact le_rfl; exact h.base.kappaDen_pos
      kapDen_le_kapNum := by
        dsimp only [fromSpectralRound]
        split_ifs with h0
        · exact h.base.piTotal_pos
        · exact h.base.kappa_ge_one h0
      deltaNum_pos := h.base.delta_pos
      deltaDen_pos := h.base.U_pos
      centred_int := h.centred_int
      nonzero := h.nonzero
      balanced := fun v => by rw [hkap]; exact h.balanced v }

theorem fromSpectralRound_R_ge (d : SpectralRoundData) :
    d.R ≤ (fromSpectralRound d).R := by
  unfold SpectralRoundData.R RoundCoreData.R fromSpectralRound DirectedCutData.R
  dsimp only; omega

theorem fromSpectralRound_R_le (d : SpectralRoundData) (h : d.Valid) :
    (fromSpectralRound d).R ≤ 50 * d.R ^ 3 := by
  have hR4 : 4 ≤ d.R := by unfold SpectralRoundData.R; have := h.base.n_ge_two; omega
  have hn : d.n ≤ d.R := by unfold SpectralRoundData.R; omega
  have hm : d.m ≤ d.R := by unfold SpectralRoundData.R; omega
  have hk : d.k ≤ d.R := by unfold SpectralRoundData.R; omega
  have hU : d.U ≤ d.R := by unfold SpectralRoundData.R; omega
  have hdR : d.toDirectedCutData.R ≤ 3 * d.R := by
    unfold DirectedCutData.R SpectralRoundData.R; omega
  have hpi : d.toDirectedCutData.piTotal ≤ d.R ^ 3 := by
    unfold DirectedCutData.piTotal
    calc ∑ v : Fin d.n, d.piNum v
        ≤ ∑ _v : Fin d.n, d.U ^ 2 := Finset.sum_le_sum fun v _ => h.base.pi_le v
      _ = d.n * d.U ^ 2 := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hU 2)
      _ = d.R ^ 3 := by ring
  have hkapN : (fromSpectralRound d).kapNum ≤ d.R ^ 3 := by
    dsimp only [fromSpectralRound]; split_ifs
    · exact hpi
    · calc d.kappaNum ≤ d.U ^ 2 := h.base.kappaNum_le
        _ ≤ d.R ^ 2 := Nat.pow_le_pow_left hU 2
        _ ≤ d.R ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hkapD : (fromSpectralRound d).kapDen ≤ d.R := by
    dsimp only [fromSpectralRound]
    split_ifs
    · omega
    · exact h.base.kappaDen_le.trans hU
  have hemb : (fromSpectralRound d).embedMax ≤ d.R ^ 2 := by
    unfold embedMax fromSpectralRound; dsimp only
    refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
    have h1 := (h.embedPos_le v j).trans (Nat.pow_le_pow_left hU 2)
    have h2 := (h.embedNeg_le v j).trans (Nat.pow_le_pow_left hU 2)
    exact max_le h1 h2
  have hR1 : d.R ≤ d.R ^ 3 := by
    calc d.R = d.R ^ 1 := (pow_one _).symm
      _ ≤ d.R ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hR2 : d.R ^ 2 ≤ d.R ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h13 : 1 ≤ d.R ^ 3 := Nat.one_le_pow 3 d.R (by omega)
  have h64 : 64 ≤ d.R ^ 3 := by
    have : (4 : ℕ) ^ 3 ≤ d.R ^ 3 := Nat.pow_le_pow_left hR4 3; omega
  have hdel := h.base.delta_le
  have hden := h.embedDen_le
  unfold RoundCoreData.R; dsimp only [fromSpectralRound] at hkapN hkapD hemb ⊢
  omega

theorem fromSpectralRound_accepts_iff (d : SpectralRoundData) (h : d.Valid) (y : Output) :
    (fromSpectralRound d).AcceptsCut (fromSpectralRound_valid d h) y.2.2.1 ↔
      SpectralRoundInput.accepts ⟨d, h⟩ y := by
  have hkap : (fromSpectralRound d).kappaReal = d.toDirectedCutData.effKappa := by
    unfold kappaReal fromSpectralRound DirectedCutData.effKappa DirectedCutData.κ
    dsimp only; split_ifs <;> simp
  have hdel : (fromSpectralRound d).deltaReal = d.toDirectedCutData.δ := rfl
  unfold AcceptsCut SpectralRoundInput.accepts Output.cutSet
  rw [hkap, hdel]
  rfl

end RoundCoreData

/-! ## 2. Exact Integer Square-Root Normalization (`3 / 4 ≤ normSq π f̃ ≤ 1`) -/

/-- Absolute difference `|a - b|` in `ℕ`. -/
def roundNatAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

theorem roundNatAbsDiff_cast (a b : ℕ) :
    (roundNatAbsDiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold roundNatAbsDiff
  split_ifs with h
  · have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have h' : b ≤ a := by omega
    have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h'
    rw [Nat.cast_sub h', abs_of_nonneg (by linarith)]

theorem roundNatAbsDiff_sq_cast (a b : ℕ) :
    ((roundNatAbsDiff a b * roundNatAbsDiff a b : ℕ) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rw [Nat.cast_mul, roundNatAbsDiff_cast, ← sq, sq_abs]

/-- Precomputed normalization parameters for `RoundCoreFlat`:
`((piTotal, normNum, normDen, qNum, qDen, D_g, gMaxCap, embedMax), vSqNum)`. -/
abbrev RoundNormMeta := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev RoundNormData := RoundNormMeta × List ℕ

/-- Pure functional computation of `RoundNormData` from `RoundCoreFlat`. -/
def roundComputeNorm (x : RoundCoreFlat) : RoundNormData :=
  let n := x.1.1.1
  let k := x.1.1.2.2.2.1
  let embedDen := x.1.1.2.2.2.2
  let piNum := x.2.2.2.1
  let ePos := x.2.2.2.2.2.2.1
  let eNeg := x.2.2.2.2.2.2.2
  let piTotal := (List.range n).foldl (fun acc v => acc + piNum.getD v 0) 0
  let vSqNum := (List.range n).map fun v =>
    (List.range k).foldl (fun acc j =>
      let d := roundNatAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
      acc + d * d) 0
  let normNum := (List.range n).foldl (fun acc v =>
    acc + piNum.getD v 0 * vSqNum.getD v 0) 0
  let normDen := piTotal * (embedDen * embedDen)
  let qNum := Nat.sqrt (1024 * normDen)
  let qDen := Nat.sqrt (1024 * normNum) + 1
  let D_g := piTotal * (qDen * qDen) * (embedDen * embedDen)
  let eMax := (List.range (n * k)).foldl (fun acc idx =>
    max acc (max (ePos.getD idx 0) (eNeg.getD idx 0))) 0
  let vSqMax := (List.range n).foldl (fun acc v => max acc (vSqNum.getD v 0)) 0
  let gMaxCap := piTotal * qNum * qDen * embedDen * (k * eMax) +
    piTotal * (qNum * qNum) * vSqMax + (qNum * qNum) * normNum + 1
  ((piTotal, normNum, normDen, qNum, qDen, D_g, gMaxCap, eMax), vSqNum)

/-- Exact real scaled embedding `f̃ v j = (qNum / qDen) * I.toEmbedding v j`. -/
noncomputable def roundScaledEmbed (I : RoundCoreData) : Fin I.d.n → Fin I.k → ℝ :=
  let norm := roundComputeNorm I.toFlat
  let qNum := norm.1.2.2.2.1
  let qDen := norm.1.2.2.2.2.1
  fun v j => ((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding v j

private theorem foldl_range_sum_fin {n : ℕ} (f : Fin n → ℕ) :
    (List.range n).foldl (fun acc i => acc + if h : i < n then f ⟨i, h⟩ else 0) 0 =
      ∑ i : Fin n, f i := by
  have hfold : ∀ m : ℕ, m ≤ n →
      (List.range m).foldl (fun acc i => acc + if h : i < n then f ⟨i, h⟩ else 0) 0 =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m), f i := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        dif_pos (by omega : m < n)]
      have hf : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m + 1) =
          insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hf, Finset.sum_insert (by simp), Nat.add_comm]
  simpa using hfold n le_rfl

private theorem foldl_range_nat_sum_eq (m : ℕ) (f : ℕ → ℕ) :
    (List.range m).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin m, f i.val := by
  have h1 := foldl_range_sum_fin (fun i : Fin m => f i.val)
  rw [← h1]
  have hcongr : ∀ k : ℕ, k ≤ m →
      (List.range k).foldl (fun acc i => acc + f i) 0 =
        (List.range k).foldl (fun acc i => acc + if h : i < m then f i else 0) 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), dif_pos (by omega)]
  exact hcongr m le_rfl

/-- Exact algebraic specification of `roundComputeNorm` and `roundScaledEmbed`. -/
theorem roundComputeNorm_spec (I : RoundCoreData) (hI : I.Valid) :
    let norm := roundComputeNorm I.toFlat
    let piTotal := norm.1.1
    let normNum := norm.1.2.1
    let normDen := norm.1.2.2.1
    let qNum := norm.1.2.2.2.1
    let qDen := norm.1.2.2.2.2.1
    let D_g := norm.1.2.2.2.2.2.1
    let fTilde := roundScaledEmbed I
    piTotal = I.d.piTotal ∧
    1 ≤ normNum ∧
    1 ≤ normDen ∧
    32 ≤ qNum ∧
    33 ≤ qDen ∧
    1 ≤ D_g ∧
    (∀ v : Fin I.d.n,
      (norm.2.getD v.val 0 : ℝ) / ((I.embedDen : ℝ) ^ 2) = vecNormSq (I.toEmbedding v)) ∧
    (normNum : ℝ) / (normDen : ℝ) = normSq (I.d.toMeasure hI.d_valid) I.toEmbedding ∧
    IsCentred (I.d.toMeasure hI.d_valid) fTilde ∧
    (3 / 4 : ℝ) ≤ normSq (I.d.toMeasure hI.d_valid) fTilde ∧
    normSq (I.d.toMeasure hI.d_valid) fTilde ≤ 1 ∧
    (∀ v : Fin I.d.n, vecNormSq (fTilde v) ≤ I.kappaReal) ∧
    embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) fTilde ≤
      embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) := by
  intro norm piTotal normNum normDen qNum qDen D_g fTilde
  have hpi_eq : piTotal = I.d.piTotal := by
    dsimp only [piTotal, norm, roundComputeNorm, RoundCoreData.toFlat]
    rw [foldl_range_nat_sum_eq]
    unfold DirectedCutData.piTotal
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hvSq_nat : ∀ v : Fin I.d.n,
      norm.2.getD v.val 0 =
        ∑ j : Fin I.k, roundNatAbsDiff (I.embedPos v j) (I.embedNeg v j) *
          roundNatAbsDiff (I.embedPos v j) (I.embedNeg v j) := by
    intro v
    dsimp only [norm, roundComputeNorm, RoundCoreData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    rw [foldl_range_nat_sum_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j]
  have hvSq_real : ∀ v : Fin I.d.n,
      (norm.2.getD v.val 0 : ℝ) / ((I.embedDen : ℝ) ^ 2) = vecNormSq (I.toEmbedding v) := by
    intro v
    rw [hvSq_nat v, Nat.cast_sum, Finset.sum_div]
    unfold vecNormSq RoundCoreData.toEmbedding
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [roundNatAbsDiff_sq_cast, div_pow]
  have hnormDen_eq : normDen = I.d.piTotal * (I.embedDen * I.embedDen) := by
    dsimp only [normDen, norm, roundComputeNorm, RoundCoreData.toFlat]
    rw [← show piTotal = I.d.piTotal from hpi_eq]
    rfl
  have hnormDen_pos : 1 ≤ normDen := by
    rw [hnormDen_eq]
    exact Nat.mul_pos hI.d_valid.piTotal_pos (Nat.mul_pos hI.embedDen_pos hI.embedDen_pos)
  have hnormNum_real : (normNum : ℝ) / (normDen : ℝ) =
      normSq (I.d.toMeasure hI.d_valid) I.toEmbedding := by
    have hnn_eq : normNum = ∑ v : Fin I.d.n, I.d.piNum v * norm.2.getD v.val 0 := by
      dsimp only [normNum, norm, roundComputeNorm, RoundCoreData.toFlat]
      rw [foldl_range_nat_sum_eq]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
    rw [hnn_eq, hnormDen_eq, Nat.cast_sum, Finset.sum_div]
    unfold normSq
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hvSq_real v]
    push_cast
    change ((I.d.piNum v : ℝ) * (norm.2.getD v.val 0 : ℝ)) /
        ((I.d.piTotal : ℝ) * ((I.embedDen : ℝ) * (I.embedDen : ℝ))) =
      ((I.d.piNum v : ℝ) / (I.d.piTotal : ℝ)) *
        ((norm.2.getD v.val 0 : ℝ) / ((I.embedDen : ℝ) ^ 2))
    ring
  have hnormNum_pos : 1 ≤ normNum := by
    have hpos : (0 : ℝ) < (normNum : ℝ) / (normDen : ℝ) := by
      rw [hnormNum_real]; exact hI.nonzero
    have hdpos : (0 : ℝ) < (normDen : ℝ) := by exact_mod_cast hnormDen_pos
    have h1 : (0 : ℝ) < (normNum : ℝ) := (div_pos_iff_of_pos_right hdpos).mp hpos
    exact_mod_cast h1
  have hqNum_ge32 : 32 ≤ qNum := by
    change 32 ≤ Nat.sqrt (1024 * normDen)
    exact Nat.le_sqrt.mpr (by omega)
  have hqDen_ge33 : 33 ≤ qDen := by
    change 33 ≤ Nat.sqrt (1024 * normNum) + 1
    have : 32 ≤ Nat.sqrt (1024 * normNum) := Nat.le_sqrt.mpr (by omega)
    omega
  have hDg_pos : 1 ≤ D_g := by
    change 1 ≤ piTotal * (qDen * qDen) * (I.embedDen * I.embedDen)
    have h1 : 1 ≤ piTotal := hpi_eq ▸ hI.d_valid.piTotal_pos
    have h2 : 1 ≤ qDen * qDen := by nlinarith
    have h3 : 1 ≤ I.embedDen * I.embedDen := Nat.mul_pos hI.embedDen_pos hI.embedDen_pos
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  -- Exact ratio bounds: `3 / 4 ≤ (qNum / qDen)^2 * (normNum / normDen) ≤ 1`.
  have hqNum_sq_le : (qNum : ℝ) ^ 2 ≤ 1024 * (normDen : ℝ) := by
    have h : qNum * qNum ≤ 1024 * normDen := Nat.sqrt_le (1024 * normDen)
    have h' : ((qNum * qNum : ℕ) : ℝ) ≤ ((1024 * normDen : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; linarith
  have hqDen_sq_gt : 1024 * (normNum : ℝ) < (qDen : ℝ) ^ 2 := by
    have h : 1024 * normNum < qDen * qDen := Nat.lt_succ_sqrt (1024 * normNum)
    have h' : ((1024 * normNum : ℕ) : ℝ) < ((qDen * qDen : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; linarith
  have hqNum_sq_ge : (1024 / 1089 : ℝ) * (1024 * (normDen : ℝ)) ≤ (qNum : ℝ) ^ 2 := by
    have hlt : 1024 * normDen < (qNum + 1) * (qNum + 1) := Nat.lt_succ_sqrt (1024 * normDen)
    have hltR : 1024 * (normDen : ℝ) < ((qNum : ℝ) + 1) ^ 2 := by
      have : ((1024 * normDen : ℕ) : ℝ) < (((qNum + 1) * (qNum + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; linarith
    have h32 : (32 : ℝ) ≤ (qNum : ℝ) := by exact_mod_cast hqNum_ge32
    have h33 : ((qNum : ℝ) + 1) ≤ (33 / 32 : ℝ) * (qNum : ℝ) := by linarith
    have hsq : ((qNum : ℝ) + 1) ^ 2 ≤ ((33 / 32 : ℝ) * (qNum : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h33 2
    nlinarith
  have hqDen_sq_le : (qDen : ℝ) ^ 2 ≤ (1089 / 1024 : ℝ) * (1024 * (normNum : ℝ)) := by
    set s := Nat.sqrt (1024 * normNum)
    have hs_ge32 : (32 : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 32 ≤ s)
    have hs_sq : (s : ℝ) ^ 2 ≤ 1024 * (normNum : ℝ) := by
      have h : s * s ≤ 1024 * normNum := Nat.sqrt_le (1024 * normNum)
      have h' : ((s * s : ℕ) : ℝ) ≤ ((1024 * normNum : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'; linarith
    have hqeq : (qDen : ℝ) = (s : ℝ) + 1 := by exact_mod_cast rfl
    rw [hqeq]
    have h33 : (s : ℝ) + 1 ≤ (33 / 32 : ℝ) * (s : ℝ) := by linarith
    have hsq : ((s : ℝ) + 1) ^ 2 ≤ ((33 / 32 : ℝ) * (s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h33 2
    nlinarith
  set α : ℝ := (qNum : ℝ) / (qDen : ℝ)
  have hα_pos : 0 < α := by
    have h1 : (0 : ℝ) < (qNum : ℝ) := by exact_mod_cast (by omega : 0 < qNum)
    have h2 : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast (by omega : 0 < qDen)
    exact div_pos h1 h2
  have hscale_sq_le : α ^ 2 * normSq (I.d.toMeasure hI.d_valid) I.toEmbedding ≤ 1 := by
    rw [← hnormNum_real]
    have hden_pos : 0 < (qDen : ℝ) ^ 2 * (normDen : ℝ) := by
      have h1 : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast (by omega : 0 < qDen)
      have h2 : (0 : ℝ) < (normDen : ℝ) := by exact_mod_cast hnormDen_pos
      positivity
    dsimp only [α]
    rw [div_pow, div_mul_div_comm, div_le_one hden_pos]
    nlinarith
  have hscale_sq_ge : (3 / 4 : ℝ) ≤ α ^ 2 * normSq (I.d.toMeasure hI.d_valid) I.toEmbedding := by
    rw [← hnormNum_real]
    have hden_pos : 0 < (qDen : ℝ) ^ 2 * (normDen : ℝ) := by
      have h1 : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast (by omega : 0 < qDen)
      have h2 : (0 : ℝ) < (normDen : ℝ) := by exact_mod_cast hnormDen_pos
      positivity
    dsimp only [α]
    rw [div_pow, div_mul_div_comm, le_div_iff₀ hden_pos]
    have hnn1 : (0 : ℝ) ≤ (normNum : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (normDen : ℝ) := Nat.cast_nonneg _
    have hprod1 : (1024 / 1089 : ℝ) * (1024 * (normDen : ℝ)) * (normNum : ℝ) ≤
        (qNum : ℝ) ^ 2 * (normNum : ℝ) := mul_le_mul_of_nonneg_right hqNum_sq_ge hnn1
    have hprod2 : (qDen : ℝ) ^ 2 * (normDen : ℝ) ≤
        (1089 / 1024 : ℝ) * (1024 * (normNum : ℝ)) * (normDen : ℝ) :=
      mul_le_mul_of_nonneg_right hqDen_sq_le hnn2
    nlinarith
  have hfT_cent : IsCentred (I.d.toMeasure hI.d_valid) fTilde := by
    intro j
    have h1 : ∑ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v * fTilde v j =
        α * ∑ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v * I.toEmbedding v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [fTilde, roundScaledEmbed, α, qNum, qDen, norm]
      ring
    rw [h1, RoundCoreData.Valid.isCentred I hI j, mul_zero]
  have hfT_vec : ∀ v : Fin I.d.n, vecNormSq (fTilde v) = α ^ 2 * vecNormSq (I.toEmbedding v) := by
    intro v
    unfold vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [fTilde, roundScaledEmbed, α, qNum, qDen, norm]
    ring
  have hfT_norm : normSq (I.d.toMeasure hI.d_valid) fTilde =
      α ^ 2 * normSq (I.d.toMeasure hI.d_valid) I.toEmbedding := by
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hfT_vec v]; ring
  have hfT_bal : ∀ v : Fin I.d.n, vecNormSq (fTilde v) ≤ I.kappaReal := by
    intro v
    rw [hfT_vec v]
    have hle : α ^ 2 ≤ 1 / normSq (I.d.toMeasure hI.d_valid) I.toEmbedding :=
      (le_div_iff₀ hI.nonzero).mpr hscale_sq_le
    have hvn : 0 ≤ vecNormSq (I.toEmbedding v) := vecNormSq_nonneg _
    calc α ^ 2 * vecNormSq (I.toEmbedding v)
        ≤ (1 / normSq (I.d.toMeasure hI.d_valid) I.toEmbedding) * vecNormSq (I.toEmbedding v) :=
          mul_le_mul_of_nonneg_right hle hvn
      _ = vecNormSq (I.toEmbedding v) / normSq (I.d.toMeasure hI.d_valid) I.toEmbedding := by ring
      _ ≤ I.kappaReal := hI.balanced v
  have hfT_cost : embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) fTilde ≤
      embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) := by
    rw [embedCost_normalizeEmbed _ _ _ hI.nonzero]
    apply embedCost_le
    intro x hx
    have hsq : ∀ u v : Fin I.d.n, sqDist fTilde u v = α ^ 2 * sqDist I.toEmbedding u v := by
      intro u v; unfold sqDist; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [fTilde, roundScaledEmbed, α, qNum, qDen, norm]
      ring
    have hsum : ∑ e : Fin I.d.m, x e * sqDist fTilde (I.d.toDigraph.tail e) (I.d.toDigraph.head e) =
        α ^ 2 * ∑ e : Fin I.d.m, x e * sqDist I.toEmbedding (I.d.toDigraph.tail e) (I.d.toDigraph.head e) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_; rw [hsq]; ring
    rw [hsum]
    have hle1 : ∑ e : Fin I.d.m, x e * sqDist I.toEmbedding (I.d.toDigraph.tail e) (I.d.toDigraph.head e) ≤
        embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.toEmbedding :=
      le_embedCost _ _ _ hx
    have hle2 : α ^ 2 ≤ 1 / normSq (I.d.toMeasure hI.d_valid) I.toEmbedding :=
      (le_div_iff₀ hI.nonzero).mpr hscale_sq_le
    have hec_nn : 0 ≤ embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.toEmbedding :=
      embedCost_nonneg _ _ _
    calc α ^ 2 * ∑ e : Fin I.d.m, x e * sqDist I.toEmbedding (I.d.toDigraph.tail e) (I.d.toDigraph.head e)
        ≤ α ^ 2 * embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.toEmbedding :=
          mul_le_mul_of_nonneg_left hle1 (sq_nonneg α)
      _ ≤ (1 / normSq (I.d.toMeasure hI.d_valid) I.toEmbedding) *
            embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.toEmbedding :=
          mul_le_mul_of_nonneg_right hle2 hec_nn
      _ = embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.toEmbedding /
            normSq (I.d.toMeasure hI.d_valid) I.toEmbedding := by ring
  exact ⟨hpi_eq, hnormNum_pos, hnormDen_pos, hqNum_ge32, hqDen_ge33, hDg_pos, hvSq_real,
    hnormNum_real, hfT_cent, hfT_norm ▸ hscale_sq_ge, hfT_norm ▸ hscale_sq_le, hfT_bal, hfT_cost⟩

/-- Polynomial upper bounds on all scalar outputs of `roundComputeNorm`. -/
theorem roundComputeNorm_poly (I : RoundCoreData) (hI : I.Valid) :
    let norm := roundComputeNorm I.toFlat
    let piTotal := norm.1.1
    let normNum := norm.1.2.1
    let normDen := norm.1.2.2.1
    let qNum := norm.1.2.2.2.1
    let qDen := norm.1.2.2.2.2.1
    let D_g := norm.1.2.2.2.2.2.1
    let gMaxCap := norm.1.2.2.2.2.2.2.1
    let eMax := norm.1.2.2.2.2.2.2.2
    piTotal ≤ I.R ^ 3 ∧
    normDen ≤ I.R ^ 5 ∧
    normNum ≤ I.R ^ 6 ∧
    qNum ≤ 32 * I.R ^ 3 ∧
    qDen ≤ 33 * I.R ^ 3 ∧
    D_g ≤ 1100 * I.R ^ 11 ∧
    eMax ≤ I.embedMax ∧
    gMaxCap ≤ 200000 * I.R ^ 13 := by
  intro norm piTotal normNum normDen qNum qDen D_g gMaxCap eMax
  have hspec := roundComputeNorm_spec I hI
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hnR : I.d.n ≤ I.R := by unfold RoundCoreData.R DirectedCutData.R; omega
  have hUR : I.d.U ≤ I.R := by unfold RoundCoreData.R DirectedCutData.R; omega
  have hkR : I.k ≤ I.R := by unfold RoundCoreData.R; omega
  have hdenR : I.embedDen ≤ I.R := by unfold RoundCoreData.R; omega
  have hembR : I.embedMax ≤ I.R := by unfold RoundCoreData.R; omega
  have hpi : piTotal ≤ I.R ^ 3 := by
    dsimp only [piTotal, norm]
    rw [hspec.1]; unfold DirectedCutData.piTotal
    calc ∑ v : Fin I.d.n, I.d.piNum v
        ≤ ∑ _v : Fin I.d.n, I.d.U ^ 2 := Finset.sum_le_sum fun v _ => hI.d_valid.pi_le v
      _ = I.d.n * I.d.U ^ 2 := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ I.R * I.R ^ 2 := Nat.mul_le_mul hnR (Nat.pow_le_pow_left hUR 2)
      _ = I.R ^ 3 := by ring
  have hnormDen_le : normDen ≤ I.R ^ 5 := by
    change piTotal * (I.embedDen * I.embedDen) ≤ I.R ^ 5
    calc piTotal * (I.embedDen * I.embedDen)
        ≤ I.R ^ 3 * (I.R * I.R) := Nat.mul_le_mul hpi (Nat.mul_le_mul hdenR hdenR)
      _ = I.R ^ 5 := by ring
  have hvSq_le : ∀ v : Fin I.d.n, norm.2.getD v.val 0 ≤ I.R ^ 3 := by
    intro v
    have h1 : (norm.2.getD v.val 0 : ℝ) / ((I.embedDen : ℝ) ^ 2) = vecNormSq (I.toEmbedding v) :=
      hspec.2.2.2.2.2.2.1 v
    have h2 : (norm.2.getD v.val 0 : ℝ) =
        ∑ j : Fin I.k, ((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ)) ^ 2 := by
      have hne : (I.embedDen : ℝ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < (I.embedDen : ℝ) := by exact_mod_cast hI.embedDen_pos
        positivity
      have := (div_eq_iff hne).mp h1
      rw [this]; unfold vecNormSq RoundCoreData.toEmbedding
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, div_mul_cancel₀ _ hne]
    have h3 : (norm.2.getD v.val 0 : ℝ) ≤ (I.k : ℝ) * (I.embedMax : ℝ) ^ 2 := by
      rw [h2]
      calc ∑ j : Fin I.k, ((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ)) ^ 2
          ≤ ∑ _j : Fin I.k, (I.embedMax : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hp : (I.embedPos v j : ℝ) ≤ I.embedMax := by exact_mod_cast I.embedPos_le_embedMax v j
            have hn : (I.embedNeg v j : ℝ) ≤ I.embedMax := by exact_mod_cast I.embedNeg_le_embedMax v j
            have hp0 : (0 : ℝ) ≤ I.embedPos v j := Nat.cast_nonneg _
            have hn0 : (0 : ℝ) ≤ I.embedNeg v j := Nat.cast_nonneg _
            nlinarith
        _ = (I.k : ℝ) * (I.embedMax : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have h4 : norm.2.getD v.val 0 ≤ I.k * I.embedMax ^ 2 := by exact_mod_cast h3
    calc norm.2.getD v.val 0 ≤ I.k * I.embedMax ^ 2 := h4
      _ ≤ I.R * I.R ^ 2 := Nat.mul_le_mul hkR (Nat.pow_le_pow_left hembR 2)
      _ = I.R ^ 3 := by ring
  have hnormNum_le : normNum ≤ I.R ^ 6 := by
    have hnn_eq : normNum = ∑ v : Fin I.d.n, I.d.piNum v * norm.2.getD v.val 0 := by
      dsimp only [normNum, norm, roundComputeNorm, RoundCoreData.toFlat]
      rw [foldl_range_nat_sum_eq]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
    rw [hnn_eq]
    calc ∑ v : Fin I.d.n, I.d.piNum v * norm.2.getD v.val 0
        ≤ ∑ v : Fin I.d.n, I.d.piNum v * I.R ^ 3 :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hvSq_le v)
      _ = I.d.piTotal * I.R ^ 3 := by rw [← Finset.sum_mul]; rfl
      _ ≤ I.R ^ 3 * I.R ^ 3 := Nat.mul_le_mul (hspec.1 ▸ hpi) le_rfl
      _ = I.R ^ 6 := by ring
  have hqNum_le : qNum ≤ 32 * I.R ^ 3 := by
    change Nat.sqrt (1024 * normDen) ≤ 32 * I.R ^ 3
    have h56 : I.R ^ 5 ≤ I.R ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 1024 * normDen ≤ (32 * I.R ^ 3) * (32 * I.R ^ 3) := by
      calc 1024 * normDen ≤ 1024 * I.R ^ 5 := Nat.mul_le_mul_left _ hnormDen_le
        _ ≤ 1024 * I.R ^ 6 := Nat.mul_le_mul_left _ h56
        _ = (32 * I.R ^ 3) * (32 * I.R ^ 3) := by ring
    exact (Nat.sqrt_le_sqrt hsq).trans (by rw [Nat.sqrt_eq])
  have hqDen_le : qDen ≤ 33 * I.R ^ 3 := by
    change Nat.sqrt (1024 * normNum) + 1 ≤ 33 * I.R ^ 3
    have hs : Nat.sqrt (1024 * normNum) ≤ 32 * I.R ^ 3 := by
      have hsq : 1024 * normNum ≤ (32 * I.R ^ 3) * (32 * I.R ^ 3) := by
        calc 1024 * normNum ≤ 1024 * I.R ^ 6 := Nat.mul_le_mul_left _ hnormNum_le
          _ = (32 * I.R ^ 3) * (32 * I.R ^ 3) := by ring
      exact (Nat.sqrt_le_sqrt hsq).trans (by rw [Nat.sqrt_eq])
    have h1 : 1 ≤ I.R ^ 3 := Nat.one_le_pow 3 I.R (by omega)
    omega
  have hDg_le : D_g ≤ 1100 * I.R ^ 11 := by
    change piTotal * (qDen * qDen) * (I.embedDen * I.embedDen) ≤ 1100 * I.R ^ 11
    calc piTotal * (qDen * qDen) * (I.embedDen * I.embedDen)
        ≤ I.R ^ 3 * ((33 * I.R ^ 3) * (33 * I.R ^ 3)) * (I.R * I.R) :=
          Nat.mul_le_mul (Nat.mul_le_mul hpi (Nat.mul_le_mul hqDen_le hqDen_le))
            (Nat.mul_le_mul hdenR hdenR)
      _ = 1089 * I.R ^ 11 := by ring
      _ ≤ 1100 * I.R ^ 11 := by omega
  have heMax_le : eMax ≤ I.embedMax := by
    have hfold : ∀ m0 : ℕ, m0 ≤ I.d.n * I.k →
        (List.range m0).foldl (fun acc idx =>
          max acc (max (I.embedPosFlat.getD idx 0) (I.embedNegFlat.getD idx 0))) 0 ≤ I.embedMax := by
      intro m0 hm0
      induction m0 with
      | zero => simp
      | succ m0 ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine max_le (ih (by omega)) (max_le ?_ ?_)
        · unfold RoundCoreData.embedPosFlat
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
          split_ifs with h
          · exact I.embedPos_le_embedMax ⟨m0 / I.k, h.1⟩ ⟨m0 % I.k, h.2⟩
          · exact Nat.zero_le _
        · unfold RoundCoreData.embedNegFlat
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
          split_ifs with h
          · exact I.embedNeg_le_embedMax ⟨m0 / I.k, h.1⟩ ⟨m0 % I.k, h.2⟩
          · exact Nat.zero_le _
    exact hfold (I.d.n * I.k) le_rfl
  have hvSqMax_le : (List.range I.d.n).foldl (fun acc v => max acc (norm.2.getD v 0)) 0 ≤ I.R ^ 3 := by
    have hfold : ∀ m0 : ℕ, m0 ≤ I.d.n →
        (List.range m0).foldl (fun acc v => max acc (norm.2.getD v 0)) 0 ≤ I.R ^ 3 := by
      intro m0 hm0
      induction m0 with
      | zero => simp
      | succ m0 ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact max_le (ih (by omega)) (hvSq_le ⟨m0, by omega⟩)
    exact hfold I.d.n le_rfl
  have hgMax_le : gMaxCap ≤ 200000 * I.R ^ 13 := by
    change piTotal * qNum * qDen * I.embedDen * (I.k * eMax) +
      piTotal * (qNum * qNum) *
        ((List.range I.d.n).foldl (fun acc v => max acc (norm.2.getD v 0)) 0) +
      (qNum * qNum) * normNum + 1 ≤ _
    have ht1 : piTotal * qNum * qDen * I.embedDen * (I.k * eMax) ≤ 1056 * I.R ^ 12 := by
      calc piTotal * qNum * qDen * I.embedDen * (I.k * eMax)
          ≤ I.R ^ 3 * (32 * I.R ^ 3) * (33 * I.R ^ 3) * I.R * (I.R * I.R) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpi hqNum_le) hqDen_le)
              hdenR) (Nat.mul_le_mul hkR (heMax_le.trans hembR))
        _ = 1056 * I.R ^ 12 := by ring
    have ht2 : piTotal * (qNum * qNum) *
        ((List.range I.d.n).foldl (fun acc v => max acc (norm.2.getD v 0)) 0) ≤ 1024 * I.R ^ 12 := by
      calc _ ≤ I.R ^ 3 * ((32 * I.R ^ 3) * (32 * I.R ^ 3)) * I.R ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul hpi (Nat.mul_le_mul hqNum_le hqNum_le)) hvSqMax_le
        _ = 1024 * I.R ^ 12 := by ring
    have ht3 : (qNum * qNum) * normNum ≤ 1024 * I.R ^ 12 := by
      calc _ ≤ ((32 * I.R ^ 3) * (32 * I.R ^ 3)) * I.R ^ 6 :=
            Nat.mul_le_mul (Nat.mul_le_mul hqNum_le hqNum_le) hnormNum_le
        _ = 1024 * I.R ^ 12 := by ring
    have h12_13 : I.R ^ 12 ≤ I.R ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1_13 : 1 ≤ I.R ^ 13 := Nat.one_le_pow 13 I.R (by omega)
    omega
  exact ⟨hpi, hnormDen_le, hnormNum_le, hqNum_le, hqDen_le, hDg_le, heMax_le, hgMax_le⟩

/-! ## 3. Exact Single-Trial Projection, Dual-Cert Construction, Score Shift, & Best-Cut Update -/

/-- Build exact integer `(gPos, gNeg)` over `D_g` for Rademacher sign slice `xiBits` (`0` = `-1`,
`≠ 0` = `+1`). -/
def roundBuildG (x : RoundCoreFlat) (norm : RoundNormData) (xiBits : List ℕ) :
    List ℕ × List ℕ :=
  let n := x.1.1.1
  let k := x.1.1.2.2.2.1
  let embedDen := x.1.1.2.2.2.2
  let ePos := x.2.2.2.2.2.2.1
  let eNeg := x.2.2.2.2.2.2.2
  let piTotal := norm.1.1
  let normNum := norm.1.2.1
  let qNum := norm.1.2.2.2.1
  let qDen := norm.1.2.2.2.2.1
  let vSqNum := norm.2
  let linScale := piTotal * qNum * qDen * embedDen
  let quadScale := piTotal * (qNum * qNum)
  let constNeg := (qNum * qNum) * normNum
  let gPos := (List.range n).map fun v =>
    let lPos := (List.range k).foldl (fun acc j =>
      acc + if xiBits.getD j 0 = 0 then eNeg.getD (v * k + j) 0 else ePos.getD (v * k + j) 0) 0
    linScale * lPos + quadScale * vSqNum.getD v 0
  let gNeg := (List.range n).map fun v =>
    let lNeg := (List.range k).foldl (fun acc j =>
      acc + if xiBits.getD j 0 = 0 then ePos.getD (v * k + j) 0 else eNeg.getD (v * k + j) 0) 0
    linScale * lNeg + constNeg
  (gPos, gNeg)

/-- Build exact arc-length numerators `ellNum[e] = |g(tail e) - g(head e)| * D_g`. -/
def roundBuildEll (x : RoundCoreFlat) (gPos gNeg : List ℕ) : List ℕ :=
  let m := x.1.1.2.1
  let tail := x.2.1
  let head := x.2.2.1
  (List.range m).map fun e =>
    let u := tail.getD e 0
    let v := head.getD e 0
    roundNatAbsDiff (gPos.getD u 0 + gNeg.getD v 0) (gNeg.getD u 0 + gPos.getD v 0)

/-- Build the padded `DualCertData` for a single trial with padding `pad ≥ 1`. -/
def roundMakeDualCertData (I : RoundCoreData) (norm : RoundNormData) (xiBits : List ℕ)
    (pad : ℕ) : DualCertData :=
  let g := roundBuildG I.toFlat norm xiBits
  let ell := roundBuildEll I.toFlat g.1 g.2
  { d := I.d
    D_ell := norm.1.2.2.2.2.2.1
    ellNum := fun e => ell.getD e.val 0
    deltaNum := I.deltaNum * pad
    deltaDen := I.deltaDen * pad }

/-- Corresponding flat RAM `DualCertFlat` for `roundMakeDualCertData`. -/
def roundMakeDualCertFlat (x : RoundCoreFlat) (norm : RoundNormData) (ellNum : List ℕ)
    (pad : ℕ) : DualCertFlat :=
  ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, norm.1.2.2.2.2.2.1,
    x.1.2.2.2.1 * pad, x.1.2.2.2.2 * pad),
   (x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, ellNum))

theorem roundMakeDualCertFlat_eq (I : RoundCoreData) (norm : RoundNormData) (xiBits : List ℕ)
    (pad : ℕ) :
    let g := roundBuildG I.toFlat norm xiBits
    let ell := roundBuildEll I.toFlat g.1 g.2
    roundMakeDualCertFlat I.toFlat norm ell pad =
      (roundMakeDualCertData I norm xiBits pad).toFlat := by
  intro g ell
  unfold roundMakeDualCertFlat roundMakeDualCertData DualCertData.toFlat RoundCoreData.toFlat
  dsimp only
  congr 1; congr 1; congr 1; congr 1; congr 1
  apply List.ext_getElem
  · simp [ell, roundBuildEll, RoundCoreData.toFlat]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    exact (List.getD_eq_getElem ell 0 hi1).symm

theorem roundMakeDualCertData_valid (I : RoundCoreData) (hI : I.Valid) (xiBits : List ℕ)
    {pad : ℕ} (hpad : 1 ≤ pad) :
    (roundMakeDualCertData I (roundComputeNorm I.toFlat) xiBits pad).Valid where
  d_valid := hI.d_valid
  D_ell_pos := (roundComputeNorm_spec I hI).2.2.2.2.2.1
  deltaNum_pos := Nat.mul_pos hI.deltaNum_pos hpad
  deltaDen_pos := Nat.mul_pos hI.deltaDen_pos hpad

theorem roundMakeDualCertData_deltaReal (I : RoundCoreData) (norm : RoundNormData)
    (xiBits : List ℕ) {pad : ℕ} (hpad : 1 ≤ pad) :
    (roundMakeDualCertData I norm xiBits pad).deltaReal = I.deltaReal := by
  unfold DualCertData.deltaReal RoundCoreData.deltaReal roundMakeDualCertData
  dsimp only
  have hp : (pad : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpad
  push_cast; field_simp [hp]

theorem roundBuildG_eq (I : RoundCoreData) (hI : I.Valid) (ξ : Fin I.k → Bool) :
    let norm := roundComputeNorm I.toFlat
    let xiBits := (List.ofFn ξ).map fun b => if b then 1 else 0
    let g := roundBuildG I.toFlat norm xiBits
    let D_g := norm.1.2.2.2.2.2.1
    (∀ v : Fin I.d.n,
      ((g.1.getD v.val 0 : ℝ) - (g.2.getD v.val 0 : ℝ)) / (D_g : ℝ) =
        gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v) ∧
    (∀ v : Fin I.d.n, g.1.getD v.val 0 ≤ norm.1.2.2.2.2.2.2.1 ∧
      g.2.getD v.val 0 ≤ norm.1.2.2.2.2.2.2.1) := by
  intro norm xiBits g D_g
  have hspec := roundComputeNorm_spec I hI
  set piTotal := norm.1.1
  set normNum := norm.1.2.1
  set normDen := norm.1.2.2.1
  set qNum := norm.1.2.2.2.1
  set qDen := norm.1.2.2.2.2.1
  have hpi_ne : (piTotal : ℝ) ≠ 0 := by
    have hpos : 0 < piTotal := by
      dsimp only [piTotal, norm]; rw [hspec.1]; exact hI.d_valid.piTotal_pos
    exact_mod_cast Nat.ne_of_gt hpos
  have hqDen_ne : (qDen : ℝ) ≠ 0 := by
    have hq : 33 ≤ qDen := hspec.2.2.2.2.1
    exact_mod_cast (by omega : qDen ≠ 0)
  have hden_ne : (I.embedDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI.embedDen_pos
  have hDg_cast : (D_g : ℝ) = (piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2 := by
    change ((piTotal * (qDen * qDen) * (I.embedDen * I.embedDen) : ℕ) : ℝ) = _
    push_cast; ring
  have hxi_get : ∀ j : Fin I.k, xiBits.getD j.val 0 = if ξ j then 1 else 0 := fun j => by
    dsimp only [xiBits]
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_ofFn]
  constructor
  · intro v
    have hg1 : g.1.getD v.val 0 =
        (piTotal * qNum * qDen * I.embedDen) *
          (∑ j : Fin I.k, if ξ j then I.embedPos v j else I.embedNeg v j) +
        (piTotal * (qNum * qNum)) * norm.2.getD v.val 0 := by
      dsimp only [g, roundBuildG, RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      congr 1; congr 1
      rw [foldl_range_nat_sum_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxi_get j, I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j]
      cases ξ j <;> simp
    have hg2 : g.2.getD v.val 0 =
        (piTotal * qNum * qDen * I.embedDen) *
          (∑ j : Fin I.k, if ξ j then I.embedNeg v j else I.embedPos v j) +
        (qNum * qNum) * normNum := by
      dsimp only [g, roundBuildG, RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      congr 1; congr 1
      rw [foldl_range_nat_sum_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxi_get j, I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j]
      cases ξ j <;> simp
    rw [hg1, hg2, hDg_cast]
    unfold gRad roundRadDot roundScaledEmbed
    have hdot :
        (((piTotal * qNum * qDen * I.embedDen : ℕ) : ℝ) *
            ((∑ j : Fin I.k, (if ξ j then (I.embedPos v j : ℝ) else (I.embedNeg v j : ℝ))) -
             (∑ j : Fin I.k, (if ξ j then (I.embedNeg v j : ℝ) else (I.embedPos v j : ℝ))))) /
          ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) =
        ∑ j : Fin I.k, roundRadSign (ξ j) * (((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding v j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold roundRadSign RoundCoreData.toEmbedding
      cases ξ j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
        field_simp [hpi_ne, hqDen_ne, hden_ne] <;> ring
    have hquad :
        (((piTotal * (qNum * qNum) : ℕ) : ℝ) * (norm.2.getD v.val 0 : ℝ)) /
          ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) =
        vecNormSq (fun j => ((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding v j) := by
      have hv := hspec.2.2.2.2.2.2.1 v
      have hvn : vecNormSq (fun j => ((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding v j) =
          ((qNum : ℝ) / (qDen : ℝ)) ^ 2 * vecNormSq (I.toEmbedding v) := by
        unfold vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvn, ← hv]
      push_cast; field_simp [hpi_ne, hqDen_ne, hden_ne]; rfl
    have hconst :
        (((qNum * qNum : ℕ) : ℝ) * (normNum : ℝ)) /
          ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) =
        normSq (I.d.toMeasure hI.d_valid)
          (fun u j => ((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding u j) := by
      have hns : normSq (I.d.toMeasure hI.d_valid)
          (fun u j => ((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding u j) =
          ((qNum : ℝ) / (qDen : ℝ)) ^ 2 * normSq (I.d.toMeasure hI.d_valid) I.toEmbedding := by
        unfold normSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : vecNormSq (fun j => ((qNum : ℝ) / (qDen : ℝ)) * I.toEmbedding u j) =
            ((qNum : ℝ) / (qDen : ℝ)) ^ 2 * vecNormSq (I.toEmbedding u) := by
          unfold vecNormSq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      rw [hns, ← hspec.2.2.2.2.2.2.2.1]
      change _ = ((qNum : ℝ) / (qDen : ℝ)) ^ 2 *
        ((normNum : ℝ) / ((piTotal * (I.embedDen * I.embedDen) : ℕ) : ℝ))
      push_cast; field_simp [hpi_ne, hqDen_ne, hden_ne]
    push_cast
    have hsplit :
        (((piTotal : ℝ) * (qNum : ℝ) * (qDen : ℝ) * (I.embedDen : ℝ) *
            ∑ j : Fin I.k, (if ξ j then (I.embedPos v j : ℝ) else (I.embedNeg v j : ℝ)) +
          (piTotal : ℝ) * ((qNum : ℝ) * (qNum : ℝ)) * (norm.2.getD v.val 0 : ℝ)) -
         ((piTotal : ℝ) * (qNum : ℝ) * (qDen : ℝ) * (I.embedDen : ℝ) *
            ∑ j : Fin I.k, (if ξ j then (I.embedNeg v j : ℝ) else (I.embedPos v j : ℝ)) +
          (qNum : ℝ) * (qNum : ℝ) * (normNum : ℝ))) /
        ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) =
        (((piTotal * qNum * qDen * I.embedDen : ℕ) : ℝ) *
            ((∑ j : Fin I.k, (if ξ j then (I.embedPos v j : ℝ) else (I.embedNeg v j : ℝ))) -
             (∑ j : Fin I.k, (if ξ j then (I.embedNeg v j : ℝ) else (I.embedPos v j : ℝ))))) /
          ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) +
        (((piTotal * (qNum * qNum) : ℕ) : ℝ) * (norm.2.getD v.val 0 : ℝ)) /
          ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) -
        (((qNum * qNum : ℕ) : ℝ) * (normNum : ℝ)) /
          ((piTotal : ℝ) * (qDen : ℝ) ^ 2 * (I.embedDen : ℝ) ^ 2) := by
      push_cast; ring
    rw [hsplit, hdot, hquad, hconst]
  · -- Upper bound by `gMaxCap`
    intro v
    have heMax_ge : ∀ j : Fin I.k,
        I.embedPos v j ≤ norm.1.2.2.2.2.2.2.2 ∧ I.embedNeg v j ≤ norm.1.2.2.2.2.2.2.2 := by
      intro j
      have hfold : ∀ m0 : ℕ, m0 ≤ I.d.n * I.k →
          ∀ idx < m0, max (I.embedPosFlat.getD idx 0) (I.embedNegFlat.getD idx 0) ≤
            (List.range m0).foldl (fun acc i =>
              max acc (max (I.embedPosFlat.getD i 0) (I.embedNegFlat.getD i 0))) 0 := by
        intro m0 hm0
        induction m0 with
        | zero => intro idx h; omega
        | succ m0 ih =>
          intro idx hidx
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
          · exact (ih (by omega) idx hlt).trans (le_max_left _ _)
          · exact le_max_right _ _
      have hlt : v.val * I.k + j.val < I.d.n * I.k := by
        calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
          _ = (v.val + 1) * I.k := by ring
          _ ≤ I.d.n * I.k := Nat.mul_le_mul_right _ v.isLt
      have h := hfold (I.d.n * I.k) le_rfl (v.val * I.k + j.val) hlt
      rw [I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j] at h
      exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    have hvSqMax_ge : norm.2.getD v.val 0 ≤
        (List.range I.d.n).foldl (fun acc u => max acc (norm.2.getD u 0)) 0 := by
      have hfold : ∀ m0 : ℕ, m0 ≤ I.d.n → ∀ u < m0, norm.2.getD u 0 ≤
          (List.range m0).foldl (fun acc w => max acc (norm.2.getD w 0)) 0 := by
        intro m0 hm0
        induction m0 with
        | zero => intro u hu; omega
        | succ m0 ih =>
          intro u hu
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
          · exact (ih (by omega) u hlt).trans (le_max_left _ _)
          · exact le_max_right _ _
      exact hfold I.d.n le_rfl v.val v.isLt
    have hsum_le : ∀ (f : Fin I.k → ℕ), (∀ j, f j ≤ norm.1.2.2.2.2.2.2.2) →
        ∑ j : Fin I.k, f j ≤ I.k * norm.1.2.2.2.2.2.2.2 := fun f hf => by
      calc ∑ j : Fin I.k, f j ≤ ∑ _j : Fin I.k, norm.1.2.2.2.2.2.2.2 := Finset.sum_le_sum fun j _ => hf j
        _ = I.k * norm.1.2.2.2.2.2.2.2 := by simp [Finset.sum_const, smul_eq_mul]
    constructor
    · dsimp only [g, roundBuildG, RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      rw [foldl_range_nat_sum_eq]
      have h1 : (∑ j : Fin I.k, if xiBits.getD j.val 0 = 0 then I.embedNegFlat.getD (v.val * I.k + j.val) 0
            else I.embedPosFlat.getD (v.val * I.k + j.val) 0) ≤ I.k * norm.1.2.2.2.2.2.2.2 :=
        hsum_le _ fun j => by
          rw [I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j]
          split_ifs; exact (heMax_ge j).2; exact (heMax_ge j).1
      have ha := Nat.mul_le_mul_left (piTotal * qNum * qDen * I.embedDen) h1
      have hb := Nat.mul_le_mul_left (piTotal * (qNum * qNum)) hvSqMax_ge
      change piTotal * qNum * qDen * I.embedDen * _ + piTotal * (qNum * qNum) * norm.2.getD v.val 0 ≤
        piTotal * qNum * qDen * I.embedDen * (I.k * norm.1.2.2.2.2.2.2.2) +
        piTotal * (qNum * qNum) * ((List.range I.d.n).foldl (fun acc u => max acc (norm.2.getD u 0)) 0) +
        (qNum * qNum) * normNum + 1
      omega
    · dsimp only [g, roundBuildG, RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      rw [foldl_range_nat_sum_eq]
      have h1 : (∑ j : Fin I.k, if xiBits.getD j.val 0 = 0 then I.embedPosFlat.getD (v.val * I.k + j.val) 0
            else I.embedNegFlat.getD (v.val * I.k + j.val) 0) ≤ I.k * norm.1.2.2.2.2.2.2.2 :=
        hsum_le _ fun j => by
          rw [I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j]
          split_ifs; exact (heMax_ge j).1; exact (heMax_ge j).2
      have ha := Nat.mul_le_mul_left (piTotal * qNum * qDen * I.embedDen) h1
      change piTotal * qNum * qDen * I.embedDen * _ + (qNum * qNum) * normNum ≤
        piTotal * qNum * qDen * I.embedDen * (I.k * norm.1.2.2.2.2.2.2.2) +
        piTotal * (qNum * qNum) * ((List.range I.d.n).foldl (fun acc u => max acc (norm.2.getD u 0)) 0) +
        (qNum * qNum) * normNum + 1
      omega

theorem roundBuildEll_eq (I : RoundCoreData) (hI : I.Valid) (ξ : Fin I.k → Bool) (pad : ℕ) :
    let norm := roundComputeNorm I.toFlat
    let xiBits := (List.ofFn ξ).map fun b => if b then 1 else 0
    let I_dc := roundMakeDualCertData I norm xiBits pad
    (∀ e : Fin I.d.m,
      I_dc.ellReal e =
        |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
         gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|) ∧
    I_dc.ellMax ≤ 2 * norm.1.2.2.2.2.2.2.1 := by
  intro norm xiBits I_dc
  have hg := roundBuildG_eq I hI ξ
  have hDg_pos : (0 : ℝ) < (norm.1.2.2.2.2.2.1 : ℝ) := by
    exact_mod_cast (roundComputeNorm_spec I hI).2.2.2.2.2.1
  set g := roundBuildG I.toFlat norm xiBits
  have hell_get : ∀ e : Fin I.d.m,
      I_dc.ellNum e =
        roundNatAbsDiff (g.1.getD (I.d.tail e).val 0 + g.2.getD (I.d.head e).val 0)
          (g.2.getD (I.d.tail e).val 0 + g.1.getD (I.d.head e).val 0) := by
    intro e
    unfold I_dc roundMakeDualCertData roundBuildEll RoundCoreData.toFlat
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_map, List.getElem_range]
    have htail : (List.ofFn fun e' : Fin I.d.m => (I.d.tail e').val).getD e.val 0 =
        (I.d.tail e).val := by
      rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
    have hhead : (List.ofFn fun e' : Fin I.d.m => (I.d.head e').val).getD e.val 0 =
        (I.d.head e).val := by
      rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
    rw [htail, hhead]
    rfl
  constructor
  · intro e
    unfold DualCertData.ellReal
    change (I_dc.ellNum e : ℝ) / (norm.1.2.2.2.2.2.1 : ℝ) =
      |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.tail e) -
       gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.head e)|
    rw [hell_get e, roundNatAbsDiff_cast, ← hg.1 (I.d.tail e), ← hg.1 (I.d.head e)]
    have habs_div :
        |((g.1.getD (I.d.tail e).val 0 + g.2.getD (I.d.head e).val 0 : ℕ) : ℝ) -
          ((g.2.getD (I.d.tail e).val 0 + g.1.getD (I.d.head e).val 0 : ℕ) : ℝ)| /
          (norm.1.2.2.2.2.2.1 : ℝ) =
        |(((g.1.getD (I.d.tail e).val 0 + g.2.getD (I.d.head e).val 0 : ℕ) : ℝ) -
          ((g.2.getD (I.d.tail e).val 0 + g.1.getD (I.d.head e).val 0 : ℕ) : ℝ)) /
          (norm.1.2.2.2.2.2.1 : ℝ)| := by
      rw [abs_div, abs_of_pos hDg_pos]
    rw [habs_div]
    congr 1
    dsimp only [g, norm, xiBits]
    push_cast; field_simp [ne_of_gt hDg_pos]; ring
  · unfold DualCertData.ellMax
    refine Finset.sup_le fun e _ => ?_
    rw [hell_get e]
    have ht := hg.2 (I.d.tail e)
    have hh := hg.2 (I.d.head e)
    dsimp only [g, norm, xiBits] at ht hh ⊢
    unfold roundNatAbsDiff; split_ifs <;> omega

/-- Uniform upper bound on `I_dc.R` independent of `ξ`. -/
def roundDcRCap (x : RoundCoreFlat) (norm : RoundNormData) (pad : ℕ) : ℕ :=
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1
  let dR := 2 * (n + m + 2) + 4 * U
  4 + dR + norm.1.2.2.2.2.2.1 + 2 * norm.1.2.2.2.2.2.2.1 +
    x.1.2.2.2.1 * pad + x.1.2.2.2.2 * pad

theorem roundMakeDualCertData_R_bounds (I : RoundCoreData) (hI : I.Valid) (ξ : Fin I.k → Bool)
    {pad : ℕ} (hpad : 1 ≤ pad) :
    let norm := roundComputeNorm I.toFlat
    let xiBits := (List.ofFn ξ).map fun b => if b then 1 else 0
    let I_dc := roundMakeDualCertData I norm xiBits pad
    pad ≤ I_dc.R ∧ I_dc.R ≤ roundDcRCap I.toFlat norm pad := by
  intro norm xiBits I_dc
  have hell := (roundBuildEll_eq I hI ξ pad).2
  constructor
  · dsimp only [I_dc, DualCertData.R, roundMakeDualCertData]
    have : pad ≤ I.deltaNum * pad := Nat.le_mul_of_pos_left pad hI.deltaNum_pos
    omega
  · dsimp only [I_dc, DualCertData.R, roundDcRCap, DirectedCutData.R,
      roundMakeDualCertData, RoundCoreData.toFlat, norm, xiBits] at hell ⊢
    omega

/-- Build exact shifted nonnegative integer score arrays `(SmaxPlus, scorePlus)` and
`(SmaxMinus, scoreMinus)` for `φ + g_ξ` and `φ - g_ξ`. -/
def roundBuildScores (n D_g : ℕ) (gPos gNeg : List ℕ) (dcOut : DualCertOut) :
    (ℕ × List ℕ) × (ℕ × List ℕ) :=
  let D_phi := dcOut.1.2
  let phiPos := dcOut.2.1
  let phiNeg := dcOut.2.2
  let negMaxPlus := (List.range n).foldl (fun acc v =>
    max acc (phiNeg.getD v 0 * D_g + gNeg.getD v 0 * D_phi)) 0
  let negMaxMinus := (List.range n).foldl (fun acc v =>
    max acc (phiNeg.getD v 0 * D_g + gPos.getD v 0 * D_phi)) 0
  let scorePlus := (List.range n).map fun v =>
    (phiPos.getD v 0 * D_g + gPos.getD v 0 * D_phi + negMaxPlus) -
      (phiNeg.getD v 0 * D_g + gNeg.getD v 0 * D_phi)
  let scoreMinus := (List.range n).map fun v =>
    (phiPos.getD v 0 * D_g + gNeg.getD v 0 * D_phi + negMaxMinus) -
      (phiNeg.getD v 0 * D_g + gPos.getD v 0 * D_phi)
  let sMaxPlus := (List.range n).foldl (fun acc v => max acc (scorePlus.getD v 0)) 0
  let sMaxMinus := (List.range n).foldl (fun acc v => max acc (scoreMinus.getD v 0)) 0
  ((sMaxPlus, scorePlus), (sMaxMinus, scoreMinus))

theorem roundBuildScores_spec {n : ℕ} (D_g : ℕ) (hDg : 1 ≤ D_g)
    (gPos gNeg : List ℕ) (dcOut : DualCertOut) (hDphi : 1 ≤ dcOut.1.2) :
    let sc := roundBuildScores n D_g gPos gNeg dcOut
    let gReal : Fin n → ℝ := fun v =>
      ((gPos.getD v.val 0 : ℝ) - (gNeg.getD v.val 0 : ℝ)) / (D_g : ℝ)
    (∀ v : Fin n, sc.1.2.getD v.val 0 ≤ sc.1.1) ∧
    (∀ v : Fin n, sc.2.2.getD v.val 0 ≤ sc.2.1) ∧
    (∀ t : ℝ, ∃ t' : ℝ,
      Finset.univ.filter (fun v : Fin n => dcOut.phi v + gReal v ≤ t) =
        Finset.univ.filter (fun v : Fin n => (sc.1.2.getD v.val 0 : ℝ) ≤ t')) ∧
    (∀ t : ℝ, ∃ t' : ℝ,
      Finset.univ.filter (fun v : Fin n => dcOut.phi v - gReal v ≤ t) =
        Finset.univ.filter (fun v : Fin n => (sc.2.2.getD v.val 0 : ℝ) ≤ t')) := by
  intro sc gReal
  set D_phi := dcOut.1.2
  set negMaxPlus := (List.range n).foldl (fun acc v =>
    max acc (dcOut.2.2.getD v 0 * D_g + gNeg.getD v 0 * D_phi)) 0
  set negMaxMinus := (List.range n).foldl (fun acc v =>
    max acc (dcOut.2.2.getD v 0 * D_g + gPos.getD v 0 * D_phi)) 0
  have hfold_max : ∀ (f : ℕ → ℕ) (v : Fin n),
      f v.val ≤ (List.range n).foldl (fun acc u => max acc (f u)) 0 := by
    intro f v
    have aux : ∀ m0 : ℕ, m0 ≤ n → ∀ u < m0, f u ≤ (List.range m0).foldl (fun acc w => max acc (f w)) 0 := by
      intro m0 hm0
      induction m0 with
      | zero => intro u hu; omega
      | succ m0 ih =>
        intro u hu
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · exact (ih (by omega) u hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    exact aux n le_rfl v.val v.isLt
  have hD_pos : (0 : ℝ) < (D_phi : ℝ) * (D_g : ℝ) := by
    have h1 : (0 : ℝ) < D_phi := by exact_mod_cast hDphi
    have h2 : (0 : ℝ) < D_g := by exact_mod_cast hDg
    positivity
  refine ⟨fun v => hfold_max (fun u => sc.1.2.getD u 0) v,
    fun v => hfold_max (fun u => sc.2.2.getD u 0) v, ?_, ?_⟩
  · intro t
    refine ⟨(D_phi : ℝ) * (D_g : ℝ) * t + (negMaxPlus : ℝ), ?_⟩
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hge : dcOut.2.2.getD v.val 0 * D_g + gNeg.getD v.val 0 * D_phi ≤ negMaxPlus :=
      hfold_max (fun u => dcOut.2.2.getD u 0 * D_g + gNeg.getD u 0 * D_phi) v
    have hval : (sc.1.2.getD v.val 0 : ℝ) =
        (D_phi : ℝ) * (D_g : ℝ) * (dcOut.phi v + gReal v) + (negMaxPlus : ℝ) := by
      dsimp only [sc, roundBuildScores]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      dsimp only [D_phi, negMaxPlus] at hge ⊢
      rw [Nat.cast_sub (by omega : dcOut.2.2.getD v.val 0 * D_g + gNeg.getD v.val 0 * dcOut.1.2 ≤ _)]
      unfold DualCertOut.phi gReal
      have h1 : (dcOut.1.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDphi
      have h2 : (D_g : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDg
      push_cast; field_simp [h1, h2]; ring
    rw [hval]
    constructor
    · intro hle; have := mul_le_mul_of_nonneg_left hle (le_of_lt hD_pos); linarith
    · intro hle; nlinarith
  · intro t
    refine ⟨(D_phi : ℝ) * (D_g : ℝ) * t + (negMaxMinus : ℝ), ?_⟩
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hge : dcOut.2.2.getD v.val 0 * D_g + gPos.getD v.val 0 * D_phi ≤ negMaxMinus :=
      hfold_max (fun u => dcOut.2.2.getD u 0 * D_g + gPos.getD u 0 * D_phi) v
    have hval : (sc.2.2.getD v.val 0 : ℝ) =
        (D_phi : ℝ) * (D_g : ℝ) * (dcOut.phi v - gReal v) + (negMaxMinus : ℝ) := by
      dsimp only [sc, roundBuildScores]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      dsimp only [D_phi, negMaxMinus] at hge ⊢
      rw [Nat.cast_sub (by omega : dcOut.2.2.getD v.val 0 * D_g + gPos.getD v.val 0 * dcOut.1.2 ≤ _)]
      unfold DualCertOut.phi gReal
      have h1 : (dcOut.1.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDphi
      have h2 : (D_g : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDg
      push_cast; field_simp [h1, h2]; ring
    rw [hval]
    constructor
    · intro hle; have := mul_le_mul_of_nonneg_left hle (le_of_lt hD_pos); linarith
    · intro hle; nlinarith

/-- Best-cut state tracked across trials: `(found, bestCut, bestBal, bestInd)`. -/
abbrev BestCutState := (ℕ × ℕ × ℕ) × List (ℕ × ℕ)

/-- Exact cross-multiplication best-cut update: replaces `cur` with `cand` iff `cand` is valid
(`candFound = 1`) and either `cur` is empty (`curFound = 0`) or `cand` has strictly smaller
expansion (`candCut * curBal < curCut * candBal`). -/
def bestCutUpdate (cur cand : BestCutState) : BestCutState :=
  if cand.1.1 = 1 then
    if cur.1.1 = 0 then cand
    else if cand.1.2.1 * cur.1.2.2 < cur.1.2.1 * cand.1.2.2 then cand
    else cur
  else cur

/-- Exact invariant of a `BestCutState`: if `found = 1`, it encodes a balanced cut with exact
integer numerators `(bestCut, bestBal)` matching `d.U * min(cutCost)` and `d.piTotal * min(π)`. -/
def BestCutInv (I : RoundCoreData) (hI : I.Valid) (st : BestCutState) : Prop :=
  (st.1.1 = 0 ∨ st.1.1 = 1) ∧
  st.2.length = I.d.n ∧
  (st.1.1 = 1 →
    let G := I.d.toDigraph
    let π := I.d.toMeasure hI.d_valid
    let c := I.d.toCapacities hI.d_valid
    let S : Finset (Fin I.d.n) := Finset.univ.filter fun v => st.2.getD v.val (0, 0) = (1, 0)
    1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    (st.1.2.1 : ℝ) = (I.d.U : ℝ) * min (cutCost G c S) (cutCost G c Sᶜ) ∧
    (st.1.2.2 : ℝ) = (I.d.piTotal : ℝ) * min (π.measure S) (π.measure Sᶜ))

theorem bestCutUpdate_spec (I : RoundCoreData) (hI : I.Valid) {cur cand : BestCutState}
    (hcur : BestCutInv I hI cur) (hcand : BestCutInv I hI cand) :
    let res := bestCutUpdate cur cand
    BestCutInv I hI res ∧
    (cur.1.1 = 1 → res.1.1 = 1 ∧
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v => res.2.getD v.val (0, 0) = (1, 0)) ≤
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
    (cand.1.1 = 1 → res.1.1 = 1 ∧
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v => res.2.getD v.val (0, 0) = (1, 0)) ≤
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v => cand.2.getD v.val (0, 0) = (1, 0))) := by
  intro res
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  have hU_pos : (0 : ℝ) < (I.d.U : ℝ) := hI.d_valid.U_pos_real
  have hpi_pos : (0 : ℝ) < (I.d.piTotal : ℝ) := by exact_mod_cast hI.d_valid.piTotal_pos
  have hexp_eq : ∀ st : BestCutState, BestCutInv I hI st → st.1.1 = 1 →
      let S : Finset (Fin I.d.n) := Finset.univ.filter fun v => st.2.getD v.val (0, 0) = (1, 0)
      0 < min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S = ((st.1.2.1 : ℝ) / (st.1.2.2 : ℝ)) * ((I.d.piTotal : ℝ) / (I.d.U : ℝ)) := by
    intro st hst hf1 S
    obtain ⟨hbal, hcut, hmeas⟩ := hst.2.2 hf1
    have hκ_pos : 0 < I.kappaReal := lt_of_lt_of_le zero_lt_one hI.kappaReal_ge_one
    have hpos : 0 < min (π.measure S) (π.measure Sᶜ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (65536 * I.kappaReal)) hbal
    refine ⟨hpos, ?_⟩
    unfold expansion
    dsimp only [G, π, c, S] at hpos ⊢
    rw [hcut, hmeas]
    field_simp [ne_of_gt hU_pos, ne_of_gt hpi_pos, ne_of_gt hpos]
  dsimp only [res, bestCutUpdate]
  split_ifs with hc1 h0 hlt
  · exact ⟨hcand, fun h1 => absurd h1 (by omega), fun _ => ⟨hc1, le_rfl⟩⟩
  · refine ⟨hcand, ?_, fun _ => ⟨hc1, le_rfl⟩⟩
    intro hcur1
    refine ⟨hc1, ?_⟩
    obtain ⟨hm_cur, he_cur⟩ := hexp_eq cur hcur hcur1
    obtain ⟨hm_cand, he_cand⟩ := hexp_eq cand hcand hc1
    rw [he_cand, he_cur]
    have h1 : (cand.1.2.1 : ℝ) * (cur.1.2.2 : ℝ) ≤ (cur.1.2.1 : ℝ) * (cand.1.2.2 : ℝ) := by
      exact_mod_cast le_of_lt hlt
    have hb_cur : (0 : ℝ) < (cur.1.2.2 : ℝ) := by
      rw [(hcur.2.2 hcur1).2.2]; exact mul_pos hpi_pos hm_cur
    have hb_cand : (0 : ℝ) < (cand.1.2.2 : ℝ) := by
      rw [(hcand.2.2 hc1).2.2]; exact mul_pos hpi_pos hm_cand
    have hdiv : (cand.1.2.1 : ℝ) / (cand.1.2.2 : ℝ) ≤ (cur.1.2.1 : ℝ) / (cur.1.2.2 : ℝ) :=
      (div_le_div_iff₀ hb_cand hb_cur).mpr h1
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  · have hcur1 : cur.1.1 = 1 := by rcases hcur.1 with h | h; exact absurd h h0; exact h
    refine ⟨hcur, fun h1 => ⟨h1, le_rfl⟩, fun _ => ⟨hcur1, ?_⟩⟩
    obtain ⟨hm_cur, he_cur⟩ := hexp_eq cur hcur hcur1
    obtain ⟨hm_cand, he_cand⟩ := hexp_eq cand hcand hc1
    rw [he_cur, he_cand]
    have h1 : (cur.1.2.1 : ℝ) * (cand.1.2.2 : ℝ) ≤ (cand.1.2.1 : ℝ) * (cur.1.2.2 : ℝ) := by
      exact_mod_cast (by omega : cur.1.2.1 * cand.1.2.2 ≤ cand.1.2.1 * cur.1.2.2)
    have hb_cur : (0 : ℝ) < (cur.1.2.2 : ℝ) := by
      rw [(hcur.2.2 hcur1).2.2]; exact mul_pos hpi_pos hm_cur
    have hb_cand : (0 : ℝ) < (cand.1.2.2 : ℝ) := by
      rw [(hcand.2.2 hc1).2.2]; exact mul_pos hpi_pos hm_cand
    have hdiv : (cur.1.2.1 : ℝ) / (cur.1.2.2 : ℝ) ≤ (cand.1.2.1 : ℝ) / (cand.1.2.2 : ℝ) :=
      (div_le_div_iff₀ hb_cur hb_cand).mpr h1
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  · exact ⟨hcur, fun h1 => ⟨h1, le_rfl⟩, fun h1 => absurd h1 hc1⟩

/-! ## 4. Fubini Single-Trial Probability & Independent Disjoint-Slice Amplification -/

private theorem card_fin2_eq_card_bool (M : ℕ) (P : List Bool → Prop)
    [DecidablePred fun bits : Fin M → Fin 2 => P (List.map finTwoEquiv (List.ofFn bits))]
    [DecidablePred fun f : Fin M → Bool => P (List.ofFn f)] :
    (Finset.univ.filter fun bits : Fin M → Fin 2 =>
      P (List.map finTwoEquiv (List.ofFn bits))).card =
    (Finset.univ.filter fun f : Fin M → Bool => P (List.ofFn f)).card := by
  let e : (Fin M → Fin 2) ≃ (Fin M → Bool) := Equiv.piCongrRight fun _ => finTwoEquiv
  have hmap : ∀ bits : Fin M → Fin 2,
      List.map finTwoEquiv (List.ofFn bits) = List.ofFn (e bits) := by
    intro bits; rw [List.map_ofFn]; rfl
  refine Finset.card_bij (fun bits _ => e bits) ?_ ?_ ?_
  · intro bits hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rwa [← hmap bits]
  · intro b1 _ b2 _ h; exact e.injective h
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmap, e.apply_symm_apply]
    exact hf

private theorem tapeFraction_eq_bool_card (M : ℕ) (P : List Bool → Prop)
    [DecidablePred fun f : Fin M → Bool => P (List.ofFn f)] :
    (tapeFraction M P : ℝ) =
      ((Finset.univ.filter fun f : Fin M → Bool => P (List.ofFn f)).card : ℝ) / (2 : ℝ) ^ M := by
  classical
  unfold tapeFraction
  push_cast
  congr 2
  convert card_fin2_eq_card_bool M P

/-- Exact product formula for independent events on `T` disjoint equal-length slices of length `S`
inside a uniform random bit tape of length `N ≥ T * S`. -/
theorem tapeFraction_indep_all_fail (T S N : ℕ) (hN : T * S ≤ N) (fail : List Bool → Prop) :
    (tapeFraction N (fun bs => ∀ r < T, fail ((bs.drop (r * S)).take S)) : ℝ) =
      (tapeFraction S fail : ℝ) ^ T := by
  classical
  have hcard : ∀ t : ℕ, t * S ≤ N →
      (Finset.univ.filter fun f : Fin N → Bool =>
        ∀ r < t, fail (((List.ofFn f).drop (r * S)).take S)).card =
      ((Finset.univ.filter fun g : Fin S → Bool => fail (List.ofFn g)).card) ^ t *
        2 ^ (N - t * S) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [Fintype.card_bool, Fintype.card_fin]
    | succ t ih =>
      intro hts
      have ht1 : (t + 1) * S = t * S + S := by ring
      have ht_le : t * S ≤ N := by omega
      let e : (Fin N → Bool) ≃ (Fin (t * S) → Bool) × (Fin S → Bool) × (Fin (N - (t + 1) * S) → Bool) :=
        { toFun := fun f =>
            (fun i => f ⟨i.val, by omega⟩,
             fun j => f ⟨t * S + j.val, by have := j.isLt; omega⟩,
             fun k => f ⟨(t + 1) * S + k.val, by have := k.isLt; omega⟩)
          invFun := fun p idx =>
            if h1 : idx.val < t * S then p.1 ⟨idx.val, h1⟩
            else if h2 : idx.val < (t + 1) * S then p.2.1 ⟨idx.val - t * S, by omega⟩
            else p.2.2 ⟨idx.val - (t + 1) * S, by have := idx.isLt; omega⟩
          left_inv := fun f => by
            funext idx; dsimp only; split_ifs with h1 h2
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun p => by
            ext i
            · dsimp only; rw [dif_pos i.isLt]
            · dsimp only
              rw [dif_neg (by omega : ¬ t * S + i.val < t * S),
                dif_pos (by have := i.isLt; omega)]
              exact congrArg p.2.1 (Fin.ext (by dsimp only; omega))
            · dsimp only
              rw [dif_neg (by omega : ¬ (t + 1) * S + i.val < t * S),
                dif_neg (by omega : ¬ (t + 1) * S + i.val < (t + 1) * S)]
              exact congrArg p.2.2 (Fin.ext (by dsimp only; omega)) }
      have hslice_lt : ∀ (f : Fin N → Bool) (r : ℕ), r < t →
          ((List.ofFn f).drop (r * S)).take S =
            ((List.ofFn (e f).1).drop (r * S)).take S := by
        intro f r hr
        have hr1 : (r + 1) * S = r * S + S := by ring
        have hrle : (r + 1) * S ≤ t * S := Nat.mul_le_mul_right S hr
        have hlen1 : (((List.ofFn f).drop (r * S)).take S).length = S := by
          simp; omega
        have hlen2 : (((List.ofFn (e f).1).drop (r * S)).take S).length = S := by
          simp; omega
        apply List.ext_getElem (by rw [hlen1, hlen2])
        intro i hi1 hi2
        simp [e, List.getElem_take, List.getElem_drop]
      have hslice_eq : ∀ f : Fin N → Bool,
          ((List.ofFn f).drop (t * S)).take S = List.ofFn (e f).2.1 := by
        intro f
        have hlen1 : (((List.ofFn f).drop (t * S)).take S).length = S := by simp; omega
        apply List.ext_getElem (by rw [hlen1]; simp)
        intro i hi1 hi2
        simp [e, List.getElem_take, List.getElem_drop]
      let A := Finset.univ.filter fun a : Fin (t * S) → Bool =>
        ∀ r < t, fail (((List.ofFn a).drop (r * S)).take S)
      let B := Finset.univ.filter fun b : Fin S → Bool => fail (List.ofFn b)
      let C : Finset (Fin (N - (t + 1) * S) → Bool) := Finset.univ
      have hbij : (Finset.univ.filter fun f : Fin N → Bool =>
          ∀ r < t + 1, fail (((List.ofFn f).drop (r * S)).take S)).card =
          (A ×ˢ (B ×ˢ C)).card := by
        refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          simp only [Finset.mem_product, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true]
          refine ⟨fun r hr => ?_, ?_⟩
          · rw [← hslice_lt f r hr]; exact hf r (Nat.lt_succ_of_lt hr)
          · rw [← hslice_eq f]; exact hf t (Nat.lt_succ_self t)
        · intro f1 _ f2 _ h; exact e.injective h
        · intro p hp
          simp only [Finset.mem_product, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · rw [hslice_lt (e.symm p) r hlt, e.apply_symm_apply]; exact hp.1 r hlt
          · rw [hslice_eq (e.symm p), e.apply_symm_apply]; exact hp.2
      -- Relate `A.card` to the IH via splitting `N = t * S + (N - t * S)`.
      have hA_card : A.card * 2 ^ (N - t * S) =
          (Finset.univ.filter fun f : Fin N → Bool =>
            ∀ r < t, fail (((List.ofFn f).drop (r * S)).take S)).card := by
        let e0 : (Fin N → Bool) ≃ (Fin (t * S) → Bool) × (Fin (N - t * S) → Bool) :=
          { toFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun k => f ⟨t * S + k.val, by omega⟩)
            invFun := fun p idx =>
              if h1 : idx.val < t * S then p.1 ⟨idx.val, h1⟩ else p.2 ⟨idx.val - t * S, by omega⟩
            left_inv := fun f => by
              funext idx; dsimp only; split_ifs with h1; rfl; congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun p => by
              ext i
              · dsimp only; rw [dif_pos i.isLt]
              · dsimp only; rw [dif_neg (by omega)]
                exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
        have hsl0 : ∀ (f : Fin N → Bool) (r : ℕ), r < t →
            ((List.ofFn f).drop (r * S)).take S = ((List.ofFn (e0 f).1).drop (r * S)).take S := by
          intro f r hr
          have hr1 : (r + 1) * S = r * S + S := by ring
          have hrle : (r + 1) * S ≤ t * S := Nat.mul_le_mul_right S hr
          have h1 : (((List.ofFn f).drop (r * S)).take S).length = S := by simp; omega
          have h2 : (((List.ofFn (e0 f).1).drop (r * S)).take S).length = S := by simp; omega
          apply List.ext_getElem (by rw [h1, h2])
          intro i hi1 hi2; simp [e0, List.getElem_take, List.getElem_drop]
        have hb0 : (Finset.univ.filter fun f : Fin N → Bool =>
            ∀ r < t, fail (((List.ofFn f).drop (r * S)).take S)).card =
            (A ×ˢ (Finset.univ : Finset (Fin (N - t * S) → Bool))).card := by
          refine Finset.card_bij (fun f _ => e0 f) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            intro r hr; rw [← hsl0 f r hr]; exact hf r hr
          · intro f1 _ f2 _ h; exact e0.injective h
          · intro p hp
            simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
            refine ⟨e0.symm p, ?_, e0.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro r hr; rw [hsl0 (e0.symm p) r hr, e0.apply_symm_apply]; exact hp r hr
        rw [hb0, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      have hA_eq : A.card = B.card ^ t := by
        have h1 := ih ht_le
        rw [← hA_card] at h1
        exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (N - t * S)) h1
      rw [hbij, Finset.card_product, Finset.card_product, hA_eq]
      simp only [C, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [pow_succ]; ring
  rw [tapeFraction_eq_bool_card N (fun bs => ∀ r < T, fail ((bs.drop (r * S)).take S)),
    tapeFraction_eq_bool_card S fail, hcard T hN]
  have h2N : (2 : ℕ) ^ N = (2 ^ S) ^ T * 2 ^ (N - T * S) := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.add_sub_of_le hN]
  have h2N_R : (2 : ℝ) ^ N = ((2 : ℝ) ^ S) ^ T * (2 : ℝ) ^ (N - T * S) := by exact_mod_cast h2N
  rw [h2N_R]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - T * S) := by positivity
  push_cast
  rw [div_pow, mul_div_mul_right _ _ (ne_of_gt hpos)]

/-- Elementary exponential decay: for `R ≥ 128` and `T = 8192 * (a + 1) * (Nat.clog 2 R + 1)`,
`(8191 / 8192) ^ T ≤ 1 / R ^ a`. -/
theorem pow_8191_div_8192_le (a R : ℕ) (hR : 128 ≤ R) :
    ((8191 : ℝ) / 8192) ^ (8192 * (a + 1) * (Nat.clog 2 R + 1)) ≤ 1 / (R : ℝ) ^ a := by
  have hbase : ((8191 : ℝ) / 8192) ^ 8192 ≤ (1 / 2 : ℝ) := by
    have h1 : (8191 : ℝ) / 8192 ≤ Real.exp (-(1 / 8192 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 8192 : ℝ))
      linarith
    have h2 : ((8191 : ℝ) / 8192) ^ 8192 ≤ (Real.exp (-(1 / 8192 : ℝ))) ^ 8192 :=
      pow_le_pow_left₀ (by norm_num) h1 8192
    have h3 : (Real.exp (-(1 / 8192 : ℝ))) ^ 8192 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h4 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))
    exact h2.trans (h3.le.trans h4)
  have hpow : ((8191 : ℝ) / 8192) ^ (8192 * (a + 1) * (Nat.clog 2 R + 1)) ≤
      ((1 / 2 : ℝ)) ^ ((a + 1) * (Nat.clog 2 R + 1)) := by
    rw [mul_assoc, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hR_le : (R : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 R + 1) := by
    have h1 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
    have h2 : (2 : ℕ) ^ Nat.clog 2 R ≤ 2 ^ (Nat.clog 2 R + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact_mod_cast h1.trans h2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hhalf : ((1 / 2 : ℝ)) ^ ((a + 1) * (Nat.clog 2 R + 1)) ≤ 1 / (R : ℝ) ^ (a + 1) := by
    rw [mul_comm, pow_mul, one_div_pow]
    have hinv : 1 / (2 : ℝ) ^ (Nat.clog 2 R + 1) ≤ 1 / (R : ℝ) :=
      one_div_le_one_div_of_le hR_pos hR_le
    calc (1 / (2 : ℝ) ^ (Nat.clog 2 R + 1)) ^ (a + 1)
        ≤ (1 / (R : ℝ)) ^ (a + 1) := pow_le_pow_left₀ (by positivity) hinv _
      _ = 1 / (R : ℝ) ^ (a + 1) := one_div_pow _ _
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hmono : 1 / (R : ℝ) ^ (a + 1) ≤ 1 / (R : ℝ) ^ a := by
    apply one_div_le_one_div_of_le (pow_pos hR_pos a)
    rw [pow_succ]; nlinarith [pow_pos hR_pos a]
  exact hpow.trans (hhalf.trans hmono)

/-- **Fubini single-trial probability bound**:
given `k` Rademacher bits `ξ` and `L_dc` dual-cert bits `w` (total `S = k + L_dc`), if
- for every `ξ : Fin k → Bool`, the DC failure fraction over `w` is `≤ 1 / 16384`, and
- whenever `goodDC ξ w` holds, `(yV ξ w, yE ξ w, φ ξ w)` is a valid `(2 M_ξ + δ)`-dual
  certificate and any balanced threshold cut of `φ ξ w ± g_ξ` with expansion `≤ B_exp` implies
  `goodTrial (bs_ξ ++ bs_w)`,
then the single-trial failure fraction is `≤ 8191 / 8192`. -/
theorem round_single_trial_fail_le (I : RoundCoreData) (hI : I.Valid) (L_dc : ℕ)
    (goodDC : (Fin I.k → Bool) → List Bool → Prop)
    (yV : (Fin I.k → Bool) → List Bool → Fin I.d.n → ℝ)
    (yE : (Fin I.k → Bool) → List Bool → Fin I.d.m → ℝ)
    (φ : (Fin I.k → Bool) → List Bool → Fin I.d.n → ℝ)
    (hDC_risk : ∀ ξ : Fin I.k → Bool,
      (tapeFraction L_dc (fun w => ¬ goodDC ξ w) : ℝ) ≤ 1 / 16384)
    (hDC_cert : ∀ (ξ : Fin I.k → Bool) (w : List Bool), w.length = L_dc → goodDC ξ w →
      IsDualCert I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (fun e => |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
          gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|)
        (yV ξ w) (yE ξ w) (φ ξ w) ∧
      dualObj I.d.toDigraph (I.d.toCapacities hI.d_valid) (yV ξ w) (yE ξ w) ≤
        2 * circCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
          (fun e => |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
            gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|) +
          I.deltaReal)
    (goodTrial : List Bool → Prop)
    (hGood_imp : ∀ (ξ : Fin I.k → Bool) (w : List Bool), w.length = L_dc → goodDC ξ w →
      (∃ (sgn : Bool) (t : ℝ),
        let S := Finset.univ.filter fun v : Fin I.d.n =>
          (if sgn then φ ξ w v + gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v
           else φ ξ w v - gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v) ≤ t
        1 / (65536 * I.kappaReal) ≤ min ((I.d.toMeasure hI.d_valid).measure S)
          ((I.d.toMeasure hI.d_valid).measure Sᶜ) ∧
        expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid) S ≤
          896 * Real.sqrt (embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
            (roundScaledEmbed I) *
            capRatioMax I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid) *
            ballEntropyProfile (I.d.toMeasure hI.d_valid)
              (shadowGraph I.d.toDigraph (I.d.toCapacities hI.d_valid))) + 64 * I.deltaReal) →
      goodTrial (List.ofFn ξ ++ w)) :
    (tapeFraction (I.k + L_dc) (fun bs => ¬ goodTrial bs) : ℝ) ≤ 8191 / 8192 := by
  classical
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  set fT := roundScaledEmbed I
  have hnorm := roundComputeNorm_spec I hI
  set B_exp := 896 * Real.sqrt (embedCost G c fT * capRatioMax G π c *
    ballEntropyProfile π (shadowGraph G c)) + 64 * I.deltaReal
  -- Split `Fin (k + L_dc) → Bool` into `(Fin k → Bool) × (Fin L_dc → Bool)`.
  let split : (Fin (I.k + L_dc) → Bool) ≃ (Fin I.k → Bool) × (Fin L_dc → Bool) :=
    { toFun := fun f => (fun j => f ⟨j.val, by omega⟩, fun i => f ⟨I.k + i.val, by omega⟩)
      invFun := fun p idx =>
        if h : idx.val < I.k then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - I.k, by omega⟩
      left_inv := fun f => by
        funext idx; dsimp only; split_ifs with h; rfl; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        ext i
        · dsimp only; rw [dif_pos i.isLt]
        · dsimp only; rw [dif_neg (by omega)]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have hofFn_app : ∀ f : Fin (I.k + L_dc) → Bool,
      List.ofFn f = List.ofFn (split f).1 ++ List.ofFn (split f).2 := by
    intro f
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hk : i < I.k
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1; apply Fin.ext; simp; omega
  -- For each fixed `w : Fin L_dc → Bool`, count good `ξ` via `round_trial_success_prob`.
  have hper_w : ∀ w : Fin L_dc → Bool,
      ((2 : ℝ) ^ I.k) / 4096 ≤
        ((Finset.univ.filter fun ξ : Fin I.k → Bool => goodTrial (List.ofFn ξ ++ List.ofFn w)).card : ℝ) +
        ((Finset.univ.filter fun ξ : Fin I.k → Bool => ¬ goodDC ξ (List.ofFn w)).card : ℝ) := by
    intro w
    -- Complete `(yV, yE, φ)` on `¬ goodDC ξ (List.ofFn w)` using `exists_dualCert_near_opt`.
    have hex : ∀ ξ : Fin I.k → Bool,
        ∃ yV' yE' φ',
          IsDualCert G c (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|) yV' yE' φ' ∧
          dualObj G c yV' yE' ≤
            2 * circCost G c (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|) +
              I.deltaReal := fun ξ => by
      obtain ⟨yV', yE', φ', hc, ho⟩ := exists_dualCert_near_opt G c
        (fun e => abs_nonneg _) hI.deltaReal_pos
      have hnn := circCost_nonneg G c (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|)
      exact ⟨yV', yE', φ', hc, by linarith⟩
    let yV_tot : (Fin I.k → Bool) → Fin I.d.n → ℝ := fun ξ =>
      if goodDC ξ (List.ofFn w) then yV ξ (List.ofFn w) else Classical.choose (hex ξ)
    let yE_tot : (Fin I.k → Bool) → Fin I.d.m → ℝ := fun ξ =>
      if goodDC ξ (List.ofFn w) then yE ξ (List.ofFn w)
      else Classical.choose (Classical.choose_spec (hex ξ))
    let φ_tot : (Fin I.k → Bool) → Fin I.d.n → ℝ := fun ξ =>
      if goodDC ξ (List.ofFn w) then φ ξ (List.ofFn w)
      else Classical.choose (Classical.choose_spec (Classical.choose_spec (hex ξ)))
    have hcert_tot : ∀ ξ, IsDualCert G c
        (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|)
        (yV_tot ξ) (yE_tot ξ) (φ_tot ξ) := fun ξ => by
      dsimp only [yV_tot, yE_tot, φ_tot]; split_ifs with h
      · exact (hDC_cert ξ (List.ofFn w) (by simp) h).1
      · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex ξ)))).1
    have hcost_tot : ∀ ξ, dualObj G c (yV_tot ξ) (yE_tot ξ) ≤
        2 * circCost G c (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|) +
          I.deltaReal := fun ξ => by
      dsimp only [yV_tot, yE_tot]; split_ifs with h
      · exact (hDC_cert ξ (List.ofFn w) (by simp) h).2
      · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex ξ)))).2
    have hprob := round_trial_success_prob G π c hI.kappaReal_ge_one (le_of_lt hI.deltaReal_pos)
      hnorm.2.2.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.2.2.1
      (hnorm.2.2.2.2.2.2.2.2.2.2.1.trans (by norm_num : (1 : ℝ) ≤ 5 / 4))
      hnorm.2.2.2.2.2.2.2.2.2.2.2.1 yV_tot yE_tot φ_tot hcert_tot hcost_tot
    set GoodCut := Finset.univ.filter (fun ξ : Fin I.k → Bool =>
      ∃ (sgn : Bool) (t : ℝ),
        let S := Finset.univ.filter
          (fun v => (if sgn then φ_tot ξ v + gRad π fT ξ v else φ_tot ξ v - gRad π fT ξ v) ≤ t)
        1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
        expansion G π c S ≤ B_exp)
    have hsub : GoodCut ⊆
        (Finset.univ.filter fun ξ : Fin I.k → Bool => goodTrial (List.ofFn ξ ++ List.ofFn w)) ∪
        (Finset.univ.filter fun ξ : Fin I.k → Bool => ¬ goodDC ξ (List.ofFn w)) := by
      intro ξ hξ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hgd : goodDC ξ (List.ofFn w)
      · left
        have hcut := (Finset.mem_filter.mp hξ).2
        simp only [φ_tot, if_pos hgd] at hcut
        exact hGood_imp ξ (List.ofFn w) (by simp) hgd hcut
      · exact Or.inr hgd
    have hcard_le : GoodCut.card ≤
        (Finset.univ.filter fun ξ : Fin I.k → Bool => goodTrial (List.ofFn ξ ++ List.ofFn w)).card +
        (Finset.univ.filter fun ξ : Fin I.k → Bool => ¬ goodDC ξ (List.ofFn w)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ I.k := by positivity
    have hgood_lb : ((2 : ℝ) ^ I.k) / 4096 ≤ (GoodCut.card : ℝ) := by
      have := (le_div_iff₀ h2k_pos).mp hprob; linarith
    have hcast : (GoodCut.card : ℝ) ≤
        ((Finset.univ.filter fun ξ : Fin I.k → Bool => goodTrial (List.ofFn ξ ++ List.ofFn w)).card : ℝ) +
        ((Finset.univ.filter fun ξ : Fin I.k → Bool => ¬ goodDC ξ (List.ofFn w)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  -- Sum over all `w : Fin L_dc → Bool` and swap sums for the DC failure count.
  have hsum_good :
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card : ℝ) =
      ∑ w : Fin L_dc → Bool,
        ((Finset.univ.filter fun ξ : Fin I.k → Bool => goodTrial (List.ofFn ξ ++ List.ofFn w)).card : ℝ) := by
    have hnat : (Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card =
        ∑ w : Fin L_dc → Bool,
          (Finset.univ.filter fun ξ : Fin I.k → Bool => goodTrial (List.ofFn ξ ++ List.ofFn w)).card := by
      have hbij : (Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card =
          ((Finset.univ : Finset (Fin L_dc → Bool)).sigma
            (fun w => Finset.univ.filter fun ξ : Fin I.k → Bool =>
              goodTrial (List.ofFn ξ ++ List.ofFn w))).card := by
        refine Finset.card_bij (fun f _ => ⟨(split f).2, (split f).1⟩) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hofFn_app f] at hf
          simp [hf]
        · intro f1 _ f2 _ h
          have h1 : (split f1).2 = (split f2).2 := congrArg Sigma.fst h
          have h2 : (split f1).1 = (split f2).1 := by
            have := congrArg Sigma.snd h; simpa using this
          exact split.injective (Prod.ext h2 h1)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
          refine ⟨split.symm (p.2, p.1), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hofFn_app, split.apply_symm_apply]
            exact hp
          · simp [split.apply_symm_apply]
      rw [hbij, Finset.card_sigma]
    exact_mod_cast hnat
  have hsum_dc :
      ∑ w : Fin L_dc → Bool,
        ((Finset.univ.filter fun ξ : Fin I.k → Bool => ¬ goodDC ξ (List.ofFn w)).card : ℝ) =
      ∑ ξ : Fin I.k → Bool,
        ((Finset.univ.filter fun w : Fin L_dc → Bool => ¬ goodDC ξ (List.ofFn w)).card : ℝ) := by
    have hnat :
        ∑ w : Fin L_dc → Bool,
          (Finset.univ.filter fun ξ : Fin I.k → Bool => ¬ goodDC ξ (List.ofFn w)).card =
        ∑ ξ : Fin I.k → Bool,
          (Finset.univ.filter fun w : Fin L_dc → Bool => ¬ goodDC ξ (List.ofFn w)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_sum] using hcast
  have hdc_ub :
      ∑ ξ : Fin I.k → Bool,
        ((Finset.univ.filter fun w : Fin L_dc → Bool => ¬ goodDC ξ (List.ofFn w)).card : ℝ) ≤
      ((2 : ℝ) ^ I.k) * (((2 : ℝ) ^ L_dc) / 16384) := by
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L_dc := by positivity
    calc _ ≤ ∑ _ξ : Fin I.k → Bool, ((2 : ℝ) ^ L_dc) / 16384 := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          have h := hDC_risk ξ
          rw [tapeFraction_eq_bool_card L_dc (fun w => ¬ goodDC ξ w)] at h
          have := (div_le_iff₀ h2L_pos).mp h
          linarith
      _ = ((2 : ℝ) ^ I.k) * (((2 : ℝ) ^ L_dc) / 16384) := by
          simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  have hsum_lb :
      ((2 : ℝ) ^ L_dc) * (((2 : ℝ) ^ I.k) / 4096) ≤
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card : ℝ) +
      ((2 : ℝ) ^ I.k) * (((2 : ℝ) ^ L_dc) / 16384) := by
    have h1 := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Fin L_dc → Bool))) => hper_w w
    rw [Finset.sum_add_distrib, ← hsum_good, hsum_dc] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    linarith
  have hcompl :
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => ¬ goodTrial (List.ofFn bs)).card : ℝ) +
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card : ℝ) =
      (2 : ℝ) ^ (I.k + L_dc) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (I.k + L_dc) → Bool)))
      (p := fun bs => goodTrial (List.ofFn bs))
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hnat
    have hcast : ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card : ℝ) +
        ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => ¬ goodTrial (List.ofFn bs)).card : ℝ) =
        (2 : ℝ) ^ (I.k + L_dc) := by exact_mod_cast hnat
    linarith
  rw [tapeFraction_eq_bool_card (I.k + L_dc) (fun bs => ¬ goodTrial bs)]
  have h2tot : (2 : ℝ) ^ (I.k + L_dc) = (2 : ℝ) ^ I.k * (2 : ℝ) ^ L_dc := by rw [pow_add]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (I.k + L_dc) := by positivity
  rw [div_le_iff₀ h2pos]
  linarith

/-! ## 5. Flat Stream Parser & Encoding Bounds for `SpectralRoundData` -/

/-- Closed-form parser converting `raw = Code.encode (SpectralRoundData.sections d)` directly
into `RoundCoreFlat` in `O((n + m + 1) · (k + 1))` operations. -/
def parseSpectralRound (raw : List ℕ) : RoundCoreFlat :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let delta := raw.getD 6 0
  let kappaNum := raw.getD 7 0
  let kappaDen := raw.getD 8 0
  let off2 := 10 + 4 * m
  let off3 := off2 + 1 + 3 * n
  let k := raw.getD (off3 + 2) 0
  let embedDen := raw.getD (off3 + 3) 0
  let off4 := off3 + 4
  let off5 := off4 + 1 + n * (k + 1)
  let tail := (List.range m).map fun e => raw.getD (10 + 4 * e + 1) 0
  let head := (List.range m).map fun e => raw.getD (10 + 4 * e + 2) 0
  let cENum := (List.range m).map fun e => raw.getD (10 + 4 * e + 3) 0
  let piNum := (List.range n).map fun v => raw.getD (off2 + 1 + 3 * v + 1) 0
  let cVNum := (List.range n).map fun v => raw.getD (off2 + 1 + 3 * v + 2) 0
  let piTotal := (List.range n).foldl (fun acc v => acc + piNum.getD v 0) 0
  let kapNum := if kappaNum = 0 then piTotal else kappaNum
  let kapDen := if kappaNum = 0 then 1 else kappaDen
  let ePos := (List.range (n * k)).map fun idx =>
    raw.getD (off4 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0
  let eNeg := (List.range (n * k)).map fun idx =>
    raw.getD (off5 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0
  (((n, m, U, k, embedDen), (kapNum, kapDen, delta, U)),
   (tail, head, piNum, cVNum, cENum, ePos, eNeg))

private theorem flatMap_ofFn_uniform_getD_sr {k w : ℕ} (f : Fin k → List ℕ)
    (hw : ∀ i, (f i).length = w) (i : Fin k) (r : ℕ) (hr : r < w) :
    ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (i.val * (w + 1) + 1 + r) 0 =
      (f i).getD r 0 :=
  flatMap_ofFn_uniform_getD f hw i r hr

/-- Exact equality `parseSpectralRound (Code.encode d.sections) = (fromSpectralRound d).toFlat`. -/
theorem parseSpectralRound_eq (d : SpectralRoundData) (h : d.Valid) :
    parseSpectralRound (Formalgo.Code.encode (Value := ℕ) d.sections) =
      (RoundCoreData.fromSpectralRound d).toFlat := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  let sArc := (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]).flatMap
    (fun r => r.length :: r)
  let sVert := (List.ofFn fun v : Fin d.n => [d.piNum v, d.cVNum v]).flatMap
    (fun r => r.length :: r)
  let sPos := (List.ofFn fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j).flatMap
    (fun r => r.length :: r)
  let sNeg := (List.ofFn fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j).flatMap
    (fun r => r.length :: r)
  have hlenA : sArc.length = 4 * d.m := by
    have h1 : sArc.length = d.m * (3 + 1) := flatMap_ofFn_uniform_length (w := 3)
      (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
    omega
  have hlenV : sVert.length = 3 * d.n := by
    have h1 : sVert.length = d.n * (2 + 1) := flatMap_ofFn_uniform_length (w := 2)
      (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
    omega
  have hlenP : sPos.length = d.n * (d.k + 1) :=
    flatMap_ofFn_uniform_length (w := d.k)
      (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j) (fun _ => by simp)
  have hlenN : sNeg.length = d.n * (d.k + 1) :=
    flatMap_ofFn_uniform_length (w := d.k)
      (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j) (fun _ => by simp)
  have hflat : raw =
      [6, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
      sArc ++ [d.n] ++ sVert ++ [1, 2, d.k, d.embedDen, d.n] ++ sPos ++ [d.n] ++ sNeg := by
    dsimp only [raw]
    rw [code_encode_sections]
    unfold SpectralRoundData.sections DirectedCutData.sections encodeSec
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hget_l : ∀ (A B : List ℕ) (i : ℕ), i < A.length → (A ++ B).getD i 0 = A.getD i 0 := by
    intro A B i hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
      List.getD_eq_getElem _ _ hi]
  have hget_r : ∀ (A B : List ℕ) (i : ℕ), A.length ≤ i →
      (A ++ B).getD i 0 = B.getD (i - A.length) 0 := by
    intro A B i hi
    by_cases hlt : i < (A ++ B).length
    · rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hi,
        List.getD_eq_getElem _ _ (by simp at hlt; omega)]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp at hlt; omega)]
  -- Header fields at indices 3..8.
  have hhdr : raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.U ∧
      raw.getD 6 0 = d.delta ∧ raw.getD 7 0 = d.kappaNum ∧ raw.getD 8 0 = d.kappaDen := by
    rw [hflat]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, and_self]
  -- `k` and `embedDen` at `off3 + 2` and `off3 + 3`.
  set off2 := 10 + 4 * d.m
  set off3 := off2 + 1 + 3 * d.n
  set off4 := off3 + 4
  set off5 := off4 + 1 + d.n * (d.k + 1)
  have hkd : raw.getD (off3 + 2) 0 = d.k ∧ raw.getD (off3 + 3) 0 = d.embedDen := by
    rw [hflat]
    have hpre : ([6, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
        sArc ++ [d.n] ++ sVert).length = off3 := by
      simp [hlenA, hlenV, off3, off2]; omega
    constructor
    · rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP, off3, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP, off3, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, off3, off2]; omega)]
      rw [hget_r _ _ _ (by rw [hpre]; omega), hpre, show off3 + 2 - off3 = 2 by omega]; rfl
    · rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP, off3, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP, off3, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, off3, off2]; omega)]
      rw [hget_r _ _ _ (by rw [hpre]; omega), hpre, show off3 + 3 - off3 = 3 by omega]; rfl
  have harc : ∀ e : Fin d.m,
      raw.getD (10 + 4 * e.val + 1) 0 = (d.tail e).val ∧
      raw.getD (10 + 4 * e.val + 2) 0 = (d.head e).val ∧
      raw.getD (10 + 4 * e.val + 3) 0 = d.cENum e := by
    intro e
    have hstep : ∀ r : ℕ, r < 3 →
        raw.getD (10 + 4 * e.val + 1 + r) 0 = sArc.getD (e.val * 4 + 1 + r) 0 := by
      intro r hr
      rw [hflat]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA]; omega)]
      rw [hget_r _ _ _ (by simp; omega)]
      congr 1; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · have := hstep 0 (by decide)
      have h1 := flatMap_ofFn_uniform_getD_sr (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 0 (by decide)
      simpa using this.trans h1
    · have := hstep 1 (by decide)
      have h1 := flatMap_ofFn_uniform_getD_sr (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 1 (by decide)
      simpa [show 10 + 4 * e.val + 1 + 1 = 10 + 4 * e.val + 2 by omega] using this.trans h1
    · have := hstep 2 (by decide)
      have h1 := flatMap_ofFn_uniform_getD_sr (w := 3)
        (fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cENum e'])
        (fun _ => rfl) e 2 (by decide)
      simpa [show 10 + 4 * e.val + 1 + 2 = 10 + 4 * e.val + 3 by omega] using this.trans h1
  have hvert : ∀ v : Fin d.n,
      raw.getD (off2 + 1 + 3 * v.val + 1) 0 = d.piNum v ∧
      raw.getD (off2 + 1 + 3 * v.val + 2) 0 = d.cVNum v := by
    intro v
    have hpre : ([6, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
        sArc ++ [d.n]).length = off2 + 1 := by simp [hlenA, off2]; omega
    have hstep : ∀ r : ℕ, r < 2 →
        raw.getD (off2 + 1 + 3 * v.val + 1 + r) 0 = sVert.getD (v.val * 3 + 1 + r) 0 := by
      intro r hr
      rw [hflat]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, hlenP, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, off2]; omega)]
      rw [hget_l _ _ _ (by simp [hlenA, hlenV, off2]; omega)]
      rw [hget_r _ _ _ (by rw [hpre]; omega), hpre]
      congr 1; omega
    refine ⟨?_, ?_⟩
    · have := hstep 0 (by decide)
      have h1 := flatMap_ofFn_uniform_getD_sr (w := 2)
        (fun v' : Fin d.n => [d.piNum v', d.cVNum v']) (fun _ => rfl) v 0 (by decide)
      simpa using this.trans h1
    · have := hstep 1 (by decide)
      have h1 := flatMap_ofFn_uniform_getD_sr (w := 2)
        (fun v' : Fin d.n => [d.piNum v', d.cVNum v']) (fun _ => rfl) v 1 (by decide)
      simpa [show off2 + 1 + 3 * v.val + 1 + 1 = off2 + 1 + 3 * v.val + 2 by omega] using
        this.trans h1
  have hpos_get : ∀ idx < d.n * d.k,
      raw.getD (off4 + 1 + (idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0 =
        (RoundCoreData.fromSpectralRound d).embedPosFlat.getD idx 0 := by
    intro idx hidx
    have hk : 0 < d.k := h.k_pos
    have hv : idx / d.k < d.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % d.k < d.k := Nat.mod_lt _ hk
    have hpre : ([6, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
        sArc ++ [d.n] ++ sVert ++ [1, 2, d.k, d.embedDen, d.n]).length = off4 + 1 := by
      simp [hlenA, hlenV, off4, off3, off2]; omega
    have hlt_P : (idx / d.k) * (d.k + 1) + 1 + idx % d.k < sPos.length := by
      rw [hlenP]
      calc (idx / d.k) * (d.k + 1) + 1 + idx % d.k
          < (idx / d.k) * (d.k + 1) + (d.k + 1) := by omega
        _ = (idx / d.k + 1) * (d.k + 1) := by ring
        _ ≤ d.n * (d.k + 1) := Nat.mul_le_mul_right _ hv
    have hlhs : raw.getD (off4 + 1 + (idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0 =
        sPos.getD ((idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0 := by
      rw [hflat]
      rw [hget_l _ _ _ (by rw [List.length_append, List.length_append, hpre]; omega)]
      rw [hget_l _ _ _ (by rw [List.length_append, hpre]; omega)]
      rw [hget_r _ _ _ (by rw [hpre]; omega), hpre]
      congr 1; omega
    rw [hlhs]
    have h1 := flatMap_ofFn_uniform_getD_sr (w := d.k)
      (fun v' : Fin d.n => List.ofFn fun j' : Fin d.k => d.embedPos v' j')
      (fun _ => by simp) ⟨idx / d.k, hv⟩ (idx % d.k) hj
    rw [h1, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
    unfold RoundCoreData.embedPosFlat RoundCoreData.fromSpectralRound
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    simp [hv, hj]
  have hneg_get : ∀ idx < d.n * d.k,
      raw.getD (off5 + 1 + (idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0 =
        (RoundCoreData.fromSpectralRound d).embedNegFlat.getD idx 0 := by
    intro idx hidx
    have hk : 0 < d.k := h.k_pos
    have hv : idx / d.k < d.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % d.k < d.k := Nat.mod_lt _ hk
    have hpre : ([6, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
        sArc ++ [d.n] ++ sVert ++ [1, 2, d.k, d.embedDen, d.n] ++ sPos ++ [d.n]).length =
        off5 + 1 := by
      simp [hlenA, hlenV, hlenP, off5, off4, off3, off2]; omega
    have hlhs : raw.getD (off5 + 1 + (idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0 =
        sNeg.getD ((idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0 := by
      rw [hflat, hget_r _ _ _ (by rw [hpre]; omega), hpre]
      congr 1; omega
    rw [hlhs]
    have h1 := flatMap_ofFn_uniform_getD_sr (w := d.k)
      (fun v' : Fin d.n => List.ofFn fun j' : Fin d.k => d.embedNeg v' j')
      (fun _ => by simp) ⟨idx / d.k, hv⟩ (idx % d.k) hj
    rw [h1, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
    unfold RoundCoreData.embedNegFlat RoundCoreData.fromSpectralRound
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    simp [hv, hj]
  have hpiL : (List.range d.n).map (fun v => raw.getD (off2 + 1 + 3 * v + 1) 0) =
      List.ofFn d.piNum := by
    apply List.ext_getElem (by simp)
    intro v hv _
    have hlt : v < d.n := by simpa using hv
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (hvert ⟨v, hlt⟩).1
  have hpiTot : (List.range d.n).foldl
      (fun acc v => acc +
        ((List.range d.n).map fun v' => raw.getD (off2 + 1 + 3 * v' + 1) 0).getD v 0) 0 =
      d.toDirectedCutData.piTotal := by
    rw [hpiL, foldl_range_nat_sum_eq]
    unfold DirectedCutData.piTotal
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  unfold parseSpectralRound RoundCoreData.toFlat RoundCoreData.fromSpectralRound
  dsimp only
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2]
  change (((d.n, d.m, d.U, raw.getD (off3 + 2) 0, raw.getD (off3 + 3) 0), _), _) = _
  rw [hkd.1, hkd.2, hpiTot]
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext hpiL (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · apply List.ext_getElem (by simp)
    intro e he _; have hlt : e < d.m := by simpa using he
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; exact (harc ⟨e, hlt⟩).1
  · apply List.ext_getElem (by simp)
    intro e he _; have hlt : e < d.m := by simpa using he
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; exact (harc ⟨e, hlt⟩).2.1
  · apply List.ext_getElem (by simp)
    intro v hv _; have hlt : v < d.n := by simpa using hv
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; exact (hvert ⟨v, hlt⟩).2
  · apply List.ext_getElem (by simp)
    intro e he _; have hlt : e < d.m := by simpa using he
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; exact (harc ⟨e, hlt⟩).2.2
  · apply List.ext_getElem (by simp [RoundCoreData.embedPosFlat])
    intro idx h1 h2
    have hlt : idx < d.n * d.k := by simpa using h1
    rw [List.getElem_map, List.getElem_range]
    have h := hpos_get idx hlt
    rw [List.getD_eq_getElem (RoundCoreData.fromSpectralRound d).embedPosFlat 0
      (by simp [RoundCoreData.embedPosFlat, RoundCoreData.fromSpectralRound, hlt])] at h
    exact h
  · apply List.ext_getElem (by simp [RoundCoreData.embedNegFlat])
    intro idx h1 h2
    have hlt : idx < d.n * d.k := by simpa using h1
    rw [List.getElem_map, List.getElem_range]
    have h := hneg_get idx hlt
    rw [List.getD_eq_getElem (RoundCoreData.fromSpectralRound d).embedNegFlat 0
      (by simp [RoundCoreData.embedNegFlat, RoundCoreData.fromSpectralRound, hlt])] at h
    exact h

/-- Flat stream length bound for `SpectralRoundInput`. -/
theorem spectralRound_encode_len_le (x : SpectralRoundInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      20 * (PublicInput.size x + 1) := by
  set d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤
    20 * ((d.n + d.m + 1) * (d.k + 1) + 1)
  rw [code_encode_sections]
  unfold SpectralRoundData.sections DirectedCutData.sections encodeSec
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append]
  have h1 := flatMap_ofFn_uniform_length (w := 3)
    (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
  have h2 := flatMap_ofFn_uniform_length (w := 2)
    (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
  have h3 := flatMap_ofFn_uniform_length (w := d.k)
    (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j) (fun _ => by simp)
  have h4 := flatMap_ofFn_uniform_length (w := d.k)
    (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j) (fun _ => by simp)
  nlinarith

private theorem round_inputMetric_le_of_code_bounds {α : Type*} [Formalgo.Code α ℕ]
    (x : α) (M : ℕ) (hlen : (Formalgo.Code.encode (Value := ℕ) x).length ≤ M)
    (hval : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) x, w ≤ M) :
    inputMetric x ≤ M := by
  unfold inputMetric
  have hfold : ∀ (L : List ℕ) (acc : ℕ), acc ≤ M → (∀ w ∈ L, w ≤ M) → L.foldr max acc ≤ M := by
    intro L
    induction L with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc hall
      simp only [List.foldr_cons]
      exact max_le (hall a (List.mem_cons_self ..))
        (ih acc hacc (fun w hw => hall w (List.mem_cons_of_mem _ hw)))
  exact hfold _ _ hlen hval

/-- Encoding `inputMetric` bound for `SpectralRoundInput`. -/
theorem spectralRound_encode_metric_le (x : SpectralRoundInput) :
    inputMetric (PublicInput.encode x) ≤
      30 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  let d := x.1
  have h := x.2
  have hlen : (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤
      20 * (PublicInput.size x + 1) := spectralRound_encode_len_le x
  have hU : d.U ≤ PublicInput.R x := by change d.U ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
  have hval : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) d.sections,
      w ≤ (PublicInput.R x + 2) ^ 2 := by
    intro w hw
    rw [code_encode_sections] at hw
    unfold SpectralRoundData.sections DirectedCutData.sections encodeSec at hw
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_ofFn] at hw
    have hR2 : 4 ≤ PublicInput.R x := by change 4 ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
    have h36 : 36 ≤ (PublicInput.R x + 2) ^ 2 := by nlinarith
    have hRle : PublicInput.R x ≤ (PublicInput.R x + 2) ^ 2 := by nlinarith
    have hn : d.n ≤ PublicInput.R x := by change d.n ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
    have hm : d.m ≤ PublicInput.R x := by change d.m ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
    have hk : d.k ≤ PublicInput.R x := by change d.k ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
    have hU2 : d.U ^ 2 ≤ (PublicInput.R x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdel : d.delta ≤ d.U := h.base.delta_le
    have hkN : d.kappaNum ≤ d.U ^ 2 := h.base.kappaNum_le
    have hkD : d.kappaDen ≤ d.U := h.base.kappaDen_le
    have hden : d.embedDen ≤ d.U := h.embedDen_le
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨_, ⟨e, rfl⟩, he⟩ | rfl | ⟨_, ⟨v, rfl⟩, hv⟩ | rfl | rfl | rfl | rfl | rfl |
      ⟨_, ⟨v, rfl⟩, hp⟩ | rfl | ⟨_, ⟨v, rfl⟩, hn'⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · omega
      · have := (d.tail e).isLt; omega
      · have := (d.head e).isLt; omega
      · exact (h.base.cE_le e).trans hU2
    · omega
    · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl
      · omega
      · exact (h.base.pi_le v).trans hU2
      · exact (h.base.cV_le v).trans hU2
    · omega
    · omega
    · omega
    · omega
    · omega
    · simp only [List.length_ofFn, List.mem_ofFn] at hp
      rcases hp with rfl | ⟨j, rfl⟩
      · omega
      · exact (h.embedPos_le v j).trans hU2
    · omega
    · simp only [List.length_ofFn, List.mem_ofFn] at hn'
      rcases hn' with rfl | ⟨j, rfl⟩
      · omega
      · exact (h.embedNeg_le v j).trans hU2
  have hsz1 : PublicInput.size x + 1 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
    nlinarith
  have hR2 : (PublicInput.R x + 2) ^ 2 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  exact round_inputMetric_le_of_code_bounds (PublicInput.encode x)
    (30 * (PublicInput.R x + PublicInput.size x + 2) ^ 2)
    (by change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ _; omega)
    (fun w hw => by
      have hw' := hval w hw
      omega)

/-- Exact equality `eMax = I.embedMax` in `roundComputeNorm`. -/
theorem roundComputeNorm_eMax_eq (I : RoundCoreData) (hI : I.Valid) :
    (roundComputeNorm I.toFlat).1.2.2.2.2.2.2.2 = I.embedMax := by
  apply le_antisymm (roundComputeNorm_poly I hI).2.2.2.2.2.2.1
  unfold RoundCoreData.embedMax
  refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
  have hfold : ∀ m0 : ℕ, m0 ≤ I.d.n * I.k →
      ∀ idx < m0, max (I.embedPosFlat.getD idx 0) (I.embedNegFlat.getD idx 0) ≤
        (List.range m0).foldl (fun acc i =>
          max acc (max (I.embedPosFlat.getD i 0) (I.embedNegFlat.getD i 0))) 0 := by
    intro m0 hm0
    induction m0 with
    | zero => intro idx h; omega
    | succ m0 ih =>
      intro idx hidx
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · exact (ih (by omega) idx hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hlt : v.val * I.k + j.val < I.d.n * I.k := by
    calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
      _ = (v.val + 1) * I.k := by ring
      _ ≤ I.d.n * I.k := Nat.mul_le_mul_right _ v.isLt
  have h := hfold (I.d.n * I.k) le_rfl (v.val * I.k + j.val) hlt
  rw [I.embedPosFlat_getD hI v j, I.embedNegFlat_getD hI v j] at h
  exact h

/-- Upper bounds on `bestCut` and `bestBal` returned by `thresholdSweep` when `found = 1`. -/
theorem thresholdSweep_cut_bal_lt (d : DirectedCutData) (h : d.Valid)
    {Smax balNum balDen : ℕ} (hbalDen : 1 ≤ balDen)
    (score : List ℕ) (hscore : ∀ v : Fin d.n, score.getD v.val 0 ≤ Smax) :
    let out := thresholdSweep (mkThresholdSweepInput d Smax balNum balDen score)
    out.1.1 = 1 →
      out.1.2.2.1 < (∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) + 2 ∧
      out.1.2.2.2 < d.piTotal + 2 := by
  intro out hf1
  have hsp := thresholdSweep_spec d h (balNum := balNum) hbalDen score hscore
  obtain ⟨_, hcut_eq, hbal_eq⟩ := hsp.2.1 hf1
  set G := d.toDigraph
  set π := d.toMeasure h
  set c := d.toCapacities h
  set S_out : Finset (Fin d.n) := Finset.univ.filter fun v => out.2.getD v.val (0, 0) = (1, 0)
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := h.U_pos_real
  have hcut_le : cutCost G c S_out ≤
      (((∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) : ℕ) : ℝ) / (d.U : ℝ) := by
    unfold cutCost
    have hterm : ∀ v : Fin d.n,
        (Cap.min (c.cV v) (Cap.sum (G.arcsTo S_out v) c.cE)).toReal ≤
          ((d.cVNum v : ℝ) + ∑ e ∈ G.inArcs v, (d.cENum e : ℝ)) / (d.U : ℝ) := by
      intro v
      cases hv : c.cV v with
      | some r =>
        have h1 : (Cap.min (some r) (Cap.sum (G.arcsTo S_out v) c.cE)).toReal ≤ r := by
          cases hs : Cap.sum (G.arcsTo S_out v) c.cE with
          | none => simp [Cap.min, Cap.toReal]
          | some s => simp [Cap.min, Cap.toReal]
        have hr : r = (d.cVNum v : ℝ) / (d.U : ℝ) := by
          unfold c DirectedCutData.toCapacities DirectedSpectralData.toCapacities at hv
          dsimp only [DirectedCutData.toSpectralData] at hv
          split_ifs at hv with h0
          cases hv; rfl
        have hsum_nn : (0 : ℝ) ≤ ∑ e ∈ G.inArcs v, (d.cENum e : ℝ) :=
          Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
        rw [add_div, ← hr]
        linarith [div_nonneg hsum_nn (le_of_lt hU_pos)]
      | none =>
        have hall_fin : ∀ e ∈ G.arcsTo S_out v, (c.cE e).isSome = true := by
          intro e he
          have hhd : G.head e = v := (Finset.mem_filter.mp he).2.2
          rcases c.arc_finite e with hce | hcv
          · exact hce
          · rw [hhd, hv] at hcv; simp at hcv
        rw [Cap.sum_eq_some hall_fin]
        have hmin : (Cap.min none (some (∑ e ∈ G.arcsTo S_out v, (c.cE e).toReal))).toReal =
            ∑ e ∈ G.arcsTo S_out v, (c.cE e).toReal := by simp [Cap.min, Cap.toReal]
        rw [hmin]
        have hsub : G.arcsTo S_out v ⊆ G.inArcs v := by
          intro e he
          simp only [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.arcsTo,
            Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs,
            Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact he.2
        have h1 : ∑ e ∈ G.arcsTo S_out v, (c.cE e).toReal ≤
            ∑ e ∈ G.inArcs v, (d.cENum e : ℝ) / (d.U : ℝ) := by
          calc ∑ e ∈ G.arcsTo S_out v, (c.cE e).toReal
              ≤ ∑ e ∈ G.inArcs v, (c.cE e).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun e _ _ => Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e)))
            _ ≤ ∑ e ∈ G.inArcs v, (d.cENum e : ℝ) / (d.U : ℝ) := by
                refine Finset.sum_le_sum fun e _ => ?_
                unfold c DirectedCutData.toCapacities DirectedSpectralData.toCapacities
                dsimp only [DirectedCutData.toSpectralData]
                by_cases h0 : d.cENum e = 0
                · simp [h0]
                · simp [h0]
        rw [← Finset.sum_div] at h1
        have hv0 : (0 : ℝ) ≤ (d.cVNum v : ℝ) / (d.U : ℝ) := by positivity
        rw [add_div]; linarith
    have hsum_v : ∑ v ∈ S_outᶜ, (Cap.min (c.cV v) (Cap.sum (G.arcsTo S_out v) c.cE)).toReal ≤
        ∑ v : Fin d.n, ((d.cVNum v : ℝ) + ∑ e ∈ G.inArcs v, (d.cENum e : ℝ)) / (d.U : ℝ) := by
      calc ∑ v ∈ S_outᶜ, (Cap.min (c.cV v) (Cap.sum (G.arcsTo S_out v) c.cE)).toReal
          ≤ ∑ v ∈ S_outᶜ, ((d.cVNum v : ℝ) + ∑ e ∈ G.inArcs v, (d.cENum e : ℝ)) / (d.U : ℝ) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ ≤ ∑ v : Fin d.n, ((d.cVNum v : ℝ) + ∑ e ∈ G.inArcs v, (d.cENum e : ℝ)) / (d.U : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => div_nonneg (add_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (le_of_lt hU_pos))
    have hpart : ∑ v : Fin d.n, ∑ e ∈ G.inArcs v, (d.cENum e : ℝ) =
        ∑ e : Fin d.m, (d.cENum e : ℝ) := by
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    rw [← Finset.sum_div, Finset.sum_add_distrib, hpart] at hsum_v
    push_cast; exact hsum_v
  have hcut_nat : out.1.2.2.1 ≤ (∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) := by
    have h1 : (out.1.2.2.1 : ℝ) ≤
        (((∑ v : Fin d.n, d.cVNum v) + (∑ e : Fin d.m, d.cENum e) : ℕ) : ℝ) := by
      rw [hcut_eq]
      have hmin : min (cutCost G c S_out) (cutCost G c S_outᶜ) ≤ cutCost G c S_out := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_left (hmin.trans hcut_le) (le_of_lt hU_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hU_pos)] at hmul
    exact_mod_cast h1
  have hbal_nat : out.1.2.2.2 ≤ d.piTotal := by
    have h1 : (out.1.2.2.2 : ℝ) ≤ (d.piTotal : ℝ) := by
      rw [hbal_eq]
      have hle : min (π.measure S_out) (π.measure S_outᶜ) ≤ 1 :=
        (min_le_left _ _).trans (ProbMeasure.measure_le_one π S_out)
      have hpi_nn : (0 : ℝ) ≤ (d.piTotal : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h1
  omega

end BlockFlow.Word.DirectedSpectral
