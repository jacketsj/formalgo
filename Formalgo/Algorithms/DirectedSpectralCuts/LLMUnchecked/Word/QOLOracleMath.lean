import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.QOLReduction
import BlockFlow.Word.Applications.Direct.DualExports

set_option linter.all false

/-!
# Path-Subdivided QOL Oracle: Exact Mathematics & Two-Outcome Decoding (`QOLOracleMath.lean`)

Pure-mathematics and integer-grid foundation for the compiled Word-RAM **Two-Outcome QOL Oracle**
(THEORY.md §4.2, Lemmas 6.1–6.2 of `balanced_directed_spectral.pdf`) connecting
`QOLReduction.qol_two_outcome_decoding` and `DualExports.sqOverLinDual_qol_supply_form`
(`SqOverLinInput.acceptsDual`):

1. **`QOLOracleData` / `QOLOracleData.Valid`**:
   Flat rational QOL oracle query consisting of a mixed-capacity digraph `(G, π, c)`, scale guess
   `σ = σNum / σDen > 0`, accuracy `ε₀ = ε₀Num / ε₀Den ∈ (0, 1/32]`, finite balance ratio
   `κ = κNum / κDen ≥ 1`, centred rational query embedding `fHat = fNum / D_f` (`k ≥ 1`) with
   `‖fHat‖_π² ∈ [1 - ζ, 1 + ζ]` (`ζ ≤ ε₀ / 4`), topological SCC decomposition `comp`, compacted
   intra-SCC arcs `actEdge : Fin mIn → Fin m` and active vertices `actVert : Fin nAct → Fin n`,
   and strictly-positive intra-SCC integer circulation `hCirc` (provided by `SCC.lean`).
2. **Path-subdivided `SqOverLinData` reduction (`qolSqData`, `qolSqData_valid`)**:
   - Routing graph `H`: `k` copies of `V ∪ {r}` with `K = 2 * k * (2 * n + mIn)` bidirected arcs
     (`π`-ground, intra-SCC edge, and `d`-ground pairs) on `[0, M]`, demands `-π(v) fHat(v, j)`.
   - Resource graph `G_res = G_fix ⊔ G_gate ⊔ G_star` subdivided into `G_sub` so each costed
     subdivided arc `K + B` belongs exclusively to block `B` (`numGroup B = B`,
     `denGroup B = K + B`) and all uncosted resource arcs share one dummy group `2 * K` in
     block `0` (`blockArity ≤ 3`).
   - Exact interior starting flow `(f_0, g_0)` with uniform polynomial grid denominator `U`
     (`log U = O(log R)`), `eps = (ε₀ / 4) U`, `delta = 1`, and box-non-binding cap `M`.
3. **Exact two-outcome rational decoding (`qol_decode_from_acceptsDual`)**:
   - Approximates total energy `E = 2 * energy y.flow` from above by `E' = E'num / D_E ∈ [E, E + ε₀/256]`
     over ONE common denominator `D_E = 256 * K * ε₀Den` (zero LCM blowup!).
   - **Case 1 (`2 * ε₀Den * E'num ≤ (ε₀Den - 3 * ε₀Num) * D_E`)**:
     Exact rational `(xNum, dNum) / (y.2.1 * (8 * ε₀Den + ε₀Num))` satisfies `IsInDomainD G c x d`
     and `1/2 + (3/4) ε₀ < (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace`.
   - **Case 2 (`(ε₀Den - 3 * ε₀Num) * D_E < 2 * ε₀Den * E'num`)**:
     Exact rational centred embedding `fTildeNum / (D_π * y.2.1)` satisfies `IsCentred π fTilde`,
     `0 < normSq π fTilde`, `IsBalanced π (8 * κ / ε₀) (normalizeEmbed π fTilde)`, and
     `embedCost G c (normalizeEmbed π fTilde) ≤ (1 + 11 * ε₀) * σ`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Direct
open scoped Matrix

/-! ## 1. Input Data Structure & SCC / Circulation Helpers -/

/-- Flat rational input to one call of the Two-Outcome QOL Oracle (THEORY.md §4.2). -/
structure QOLOracleData where
  n : ℕ
  m : ℕ
  k : ℕ
  U_c : ℕ
  D_π : ℕ
  σNum : ℕ
  σDen : ℕ
  ε₀Num : ℕ
  ε₀Den : ℕ
  κNum : ℕ
  κDen : ℕ
  D_f : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  piNum : Fin n → ℕ
  cVNum : Fin n → ℕ
  cENum : Fin m → ℕ
  fNum : Fin n → Fin k → ℤ
  comp : Fin n → ℕ
  mIn : ℕ
  nAct : ℕ
  actEdge : Fin mIn → Fin m
  actVert : Fin nAct → Fin n
  vertIdx : Fin n → ℕ
  hCirc : Fin m → ℕ

namespace QOLOracleData

variable (Q : QOLOracleData)

/-- Underlying directed multigraph `G`. -/
def digraph : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph Q.n Q.m :=
  ⟨Q.tail, Q.head⟩

/-- Real scalar `σ = σNum / σDen`. -/
noncomputable def σReal : ℝ := (Q.σNum : ℝ) / Q.σDen

/-- Real scalar `ε₀ = ε₀Num / ε₀Den`. -/
noncomputable def ε₀Real : ℝ := (Q.ε₀Num : ℝ) / Q.ε₀Den

/-- Real scalar `κ = κNum / κDen`. -/
noncomputable def κReal : ℝ := (Q.κNum : ℝ) / Q.κDen

/-- Real query embedding `fHat v j = fNum v j / D_f`. -/
noncomputable def fHat : Fin Q.n → Fin Q.k → ℝ :=
  fun v j => (Q.fNum v j : ℝ) / Q.D_f

/-- Out-flow of the integer intra-SCC circulation `hCirc` at vertex `v`. -/
def hCircOut (v : Fin Q.n) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin Q.m => Q.tail e = v), Q.hCirc e

/-- In-flow of the integer intra-SCC circulation `hCirc` at vertex `v`. -/
def hCircIn (v : Fin Q.n) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin Q.m => Q.head e = v), Q.hCirc e

/-- Total integer flow `H_max = ∑_e hCirc e`. -/
def hCircSum : ℕ := ∑ e : Fin Q.m, Q.hCirc e

/-- Maximum finite capacity numerator `cMax`. -/
def cMax : ℕ :=
  max (Finset.univ.sup Q.cVNum) (Finset.univ.sup Q.cENum)

/-- Integer numerator for the finite replacement `C_inf = cInfNum / U_c` of `∞`-capacities. -/
def cInfNum : ℕ := (Q.m + 1) * (Q.cMax + 1)

/-- Finite capacity numerator for arc `e`: `cENum e` if nonzero, else `cInfNum`. -/
def cEFinNum (e : Fin Q.m) : ℕ :=
  if Q.cENum e = 0 then Q.cInfNum else Q.cENum e

/-- Finite capacity numerator for vertex `v`: `cVNum v` if nonzero, else `cInfNum`. -/
def cVFinNum (v : Fin Q.n) : ℕ :=
  if Q.cVNum v = 0 then Q.cInfNum else Q.cVNum v

/-- Maximum absolute integer entry of `fNum`. -/
def fMaxNum : ℕ :=
  Finset.univ.sup fun v : Fin Q.n => Finset.univ.sup fun j : Fin Q.k => (Q.fNum v j).natAbs

/-- Validity predicate for `QOLOracleData`. -/
structure Valid : Prop where
  n_ge2 : 2 ≤ Q.n
  k_pos : 1 ≤ Q.k
  U_c_pos : 1 ≤ Q.U_c
  D_π_pos : 1 ≤ Q.D_π
  σNum_pos : 1 ≤ Q.σNum
  σDen_pos : 1 ≤ Q.σDen
  ε₀Num_pos : 1 ≤ Q.ε₀Num
  ε₀_le : 32 * Q.ε₀Num ≤ Q.ε₀Den
  κDen_pos : 1 ≤ Q.κDen
  κ_ge1 : Q.κDen ≤ Q.κNum
  D_f_pos : 1 ≤ Q.D_f
  piNum_pos : ∀ v : Fin Q.n, 1 ≤ Q.piNum v
  piNum_sum : ∑ v : Fin Q.n, Q.piNum v = Q.D_π
  arc_finite : ∀ e : Fin Q.m, Q.cVNum (Q.head e) ≠ 0 ∨ Q.cENum e ≠ 0
  fHat_centred_int : ∀ j : Fin Q.k, ∑ v : Fin Q.n, (Q.piNum v : ℤ) * Q.fNum v j = 0
  comp_topo : ∀ e : Fin Q.m, Q.comp (Q.tail e) ≤ Q.comp (Q.head e)
  actEdge_inj : Function.Injective Q.actEdge
  actEdge_intra : ∀ idx : Fin Q.mIn,
    Q.comp (Q.tail (Q.actEdge idx)) = Q.comp (Q.head (Q.actEdge idx))
  actEdge_surj : ∀ e : Fin Q.m,
    Q.comp (Q.tail e) = Q.comp (Q.head e) → ∃ idx : Fin Q.mIn, Q.actEdge idx = e
  actVert_inj : Function.Injective Q.actVert
  actVert_pos : ∀ i : Fin Q.nAct, 1 ≤ Q.hCircOut (Q.actVert i)
  actVert_surj : ∀ v : Fin Q.n, 1 ≤ Q.hCircOut v → ∃ i : Fin Q.nAct, Q.actVert i = v
  vertIdx_spec : ∀ i : Fin Q.nAct, Q.vertIdx (Q.actVert i) = i.val
  hCirc_pos : ∀ e : Fin Q.m,
    Q.comp (Q.tail e) = Q.comp (Q.head e) → 1 ≤ Q.hCirc e ∧ Q.hCirc e ≤ 2 * Q.m + 1
  hCirc_zero : ∀ e : Fin Q.m, Q.comp (Q.tail e) ≠ Q.comp (Q.head e) → Q.hCirc e = 0
  hCirc_bal : ∀ v : Fin Q.n, Q.hCircIn v = Q.hCircOut v

/-- Normalized vertex probability measure `π(v) = piNum v / D_π`. -/
noncomputable def probMeasure (h : Q.Valid) : ProbMeasure Q.n where
  weight v := (Q.piNum v : ℝ) / Q.D_π
  pos v := div_pos (Nat.cast_pos.mpr (h.piNum_pos v)) (Nat.cast_pos.mpr h.D_π_pos)
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hs : (∑ v : Fin Q.n, (Q.piNum v : ℝ)) = (Q.D_π : ℝ) := by exact_mod_cast h.piNum_sum
    rw [hs, div_self (ne_of_gt (Nat.cast_pos.mpr h.D_π_pos))]

/-- Mixed vertex/arc capacities `c` over `U_c`. -/
noncomputable def capacities (h : Q.Valid) : Capacities Q.digraph where
  cV v := if Q.cVNum v = 0 then none else some ((Q.cVNum v : ℝ) / Q.U_c)
  cE e := if Q.cENum e = 0 then none else some ((Q.cENum e : ℝ) / Q.U_c)
  cV_pos v := by
    split_ifs with h0
    · trivial
    · exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast h.U_c_pos)
  cE_pos e := by
    split_ifs with h0
    · trivial
    · exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast h.U_c_pos)
  arc_finite e := by
    rcases h.arc_finite e with hv | he
    · exact Or.inr (by simp [digraph, hv])
    · exact Or.inl (by simp [he])

theorem Valid.fHat_isCentred {Q : QOLOracleData} (h : Q.Valid) :
    IsCentred (Q.probMeasure h) Q.fHat := by
  intro j
  change ∑ v : Fin Q.n, ((Q.piNum v : ℝ) / Q.D_π) * ((Q.fNum v j : ℝ) / Q.D_f) = 0
  have h1 : ∑ v : Fin Q.n, ((Q.piNum v : ℝ) / Q.D_π) * ((Q.fNum v j : ℝ) / Q.D_f) =
      (∑ v : Fin Q.n, (Q.piNum v : ℝ) * (Q.fNum v j : ℝ)) / ((Q.D_π : ℝ) * Q.D_f) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  have hz : (∑ v : Fin Q.n, (Q.piNum v : ℝ) * (Q.fNum v j : ℝ)) = 0 := by
    have hi := h.fHat_centred_int j
    have hcast : ((∑ v : Fin Q.n, (Q.piNum v : ℤ) * Q.fNum v j : ℤ) : ℝ) = 0 := by
      exact_mod_cast hi
    push_cast at hcast
    exact hcast
  rw [hz, zero_div]

theorem Valid.ε₀Den_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.ε₀Den := by
  have := h.ε₀Num_pos; have := h.ε₀_le; omega

theorem Valid.κNum_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.κNum := by
  have := h.κDen_pos; have := h.κ_ge1; omega

theorem Valid.σ_pos {Q : QOLOracleData} (h : Q.Valid) : 0 < Q.σReal :=
  div_pos (by exact_mod_cast h.σNum_pos) (by exact_mod_cast h.σDen_pos)

theorem Valid.ε₀_pos {Q : QOLOracleData} (h : Q.Valid) : 0 < Q.ε₀Real :=
  div_pos (by exact_mod_cast h.ε₀Num_pos) (by exact_mod_cast h.ε₀Den_pos)

theorem Valid.ε₀_le_real {Q : QOLOracleData} (h : Q.Valid) : Q.ε₀Real ≤ 1 / 32 := by
  unfold ε₀Real
  rw [div_le_div_iff₀ (by exact_mod_cast h.ε₀Den_pos) (by norm_num)]
  have : (32 * Q.ε₀Num : ℝ) ≤ Q.ε₀Den := by exact_mod_cast h.ε₀_le
  linarith

theorem Valid.κ_ge_one {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.κReal := by
  unfold κReal
  rw [one_le_div (by exact_mod_cast h.κDen_pos)]
  exact_mod_cast h.κ_ge1

theorem Valid.κ_pos {Q : QOLOracleData} (h : Q.Valid) : 0 < Q.κReal :=
  lt_of_lt_of_le zero_lt_one h.κ_ge_one

theorem Valid.mIn_le {Q : QOLOracleData} (h : Q.Valid) : Q.mIn ≤ Q.m := by
  simpa using Fintype.card_le_of_injective Q.actEdge h.actEdge_inj

theorem Valid.nAct_le {Q : QOLOracleData} (h : Q.Valid) : Q.nAct ≤ Q.n := by
  simpa using Fintype.card_le_of_injective Q.actVert h.actVert_inj

theorem Valid.hCircOut_le_sum {Q : QOLOracleData} (_h : Q.Valid) (v : Fin Q.n) :
    Q.hCircOut v ≤ Q.hCircSum :=
  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem Valid.tail_act_mem {Q : QOLOracleData} (h : Q.Valid) (idx : Fin Q.mIn) :
    ∃ i : Fin Q.nAct, Q.actVert i = Q.tail (Q.actEdge idx) := by
  apply h.actVert_surj
  have hp := (h.hCirc_pos (Q.actEdge idx) (h.actEdge_intra idx)).1
  have hmem : Q.actEdge idx ∈ Finset.univ.filter (fun e : Fin Q.m => Q.tail e = Q.tail (Q.actEdge idx)) := by
    simp
  exact le_trans hp (Finset.single_le_sum (f := Q.hCirc) (fun _ _ => Nat.zero_le _) hmem)

theorem Valid.head_act_mem {Q : QOLOracleData} (h : Q.Valid) (idx : Fin Q.mIn) :
    ∃ i : Fin Q.nAct, Q.actVert i = Q.head (Q.actEdge idx) := by
  apply h.actVert_surj
  rw [← h.hCirc_bal]
  have hp := (h.hCirc_pos (Q.actEdge idx) (h.actEdge_intra idx)).1
  have hmem : Q.actEdge idx ∈ Finset.univ.filter (fun e : Fin Q.m => Q.head e = Q.head (Q.actEdge idx)) := by
    simp
  exact le_trans hp (Finset.single_le_sum (f := Q.hCirc) (fun _ _ => Nat.zero_le _) hmem)

theorem Valid.tail_vertIdx_lt {Q : QOLOracleData} (h : Q.Valid) (idx : Fin Q.mIn) :
    Q.vertIdx (Q.tail (Q.actEdge idx)) < Q.nAct := by
  obtain ⟨i, hi⟩ := h.tail_act_mem idx
  rw [← hi, h.vertIdx_spec i]
  exact i.isLt

theorem Valid.head_vertIdx_lt {Q : QOLOracleData} (h : Q.Valid) (idx : Fin Q.mIn) :
    Q.vertIdx (Q.head (Q.actEdge idx)) < Q.nAct := by
  obtain ⟨i, hi⟩ := h.head_act_mem idx
  rw [← hi, h.vertIdx_spec i]
  exact i.isLt

theorem Valid.actVert_tail_vertIdx {Q : QOLOracleData} (h : Q.Valid) (idx : Fin Q.mIn) :
    Q.actVert ⟨Q.vertIdx (Q.tail (Q.actEdge idx)), h.tail_vertIdx_lt idx⟩ =
      Q.tail (Q.actEdge idx) := by
  obtain ⟨i, hi⟩ := h.tail_act_mem idx
  have heq : (⟨Q.vertIdx (Q.tail (Q.actEdge idx)), h.tail_vertIdx_lt idx⟩ : Fin Q.nAct) = i := by
    apply Fin.ext; dsimp only; rw [← hi, h.vertIdx_spec i]
  rw [heq, hi]

theorem Valid.actVert_head_vertIdx {Q : QOLOracleData} (h : Q.Valid) (idx : Fin Q.mIn) :
    Q.actVert ⟨Q.vertIdx (Q.head (Q.actEdge idx)), h.head_vertIdx_lt idx⟩ =
      Q.head (Q.actEdge idx) := by
  obtain ⟨i, hi⟩ := h.head_act_mem idx
  have heq : (⟨Q.vertIdx (Q.head (Q.actEdge idx)), h.head_vertIdx_lt idx⟩ : Fin Q.nAct) = i := by
    apply Fin.ext; dsimp only; rw [← hi, h.vertIdx_spec i]
  rw [heq, hi]

/-- Every `c`-bounded circulation vanishes identically on inter-SCC arcs. -/
theorem Valid.circ_interSCC_zero {Q : QOLOracleData} (h : Q.Valid)
    {x : Fin Q.m → ℝ} (hx : IsCirculation Q.digraph (Q.capacities h) x)
    {e : Fin Q.m} (hne : Q.comp (Q.tail e) ≠ Q.comp (Q.head e)) :
    x e = 0 := by
  have hlt : Q.comp (Q.tail e) < Q.comp (Q.head e) :=
    lt_of_le_of_ne (h.comp_topo e) hne
  let c0 : ℕ := Q.comp (Q.tail e)
  let φ : Fin Q.n → ℝ := fun v => if Q.comp v ≤ c0 then 1 else 0
  have hbal : ∑ e' : Fin Q.m, x e' * (φ (Q.tail e') - φ (Q.head e')) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 := Q.digraph.sum_outFlow_mul x φ
    have h2 := Q.digraph.sum_inFlow_mul x φ
    dsimp only [digraph] at h1 h2
    rw [← h1, ← h2]
    have heq : ∑ v : Fin Q.n, φ v * Q.digraph.outFlow x v =
        ∑ v : Fin Q.n, φ v * Q.digraph.inFlow x v :=
      Finset.sum_congr rfl fun v _ => by rw [hx.balanced v]
    dsimp only [digraph] at heq
    linarith
  have hterm_nn : ∀ e' : Fin Q.m, 0 ≤ x e' * (φ (Q.tail e') - φ (Q.head e')) := by
    intro e'
    have ht := h.comp_topo e'
    have hdiff : 0 ≤ φ (Q.tail e') - φ (Q.head e') := by
      dsimp only [φ]
      split_ifs <;> try norm_num
      omega
    exact mul_nonneg (hx.nonneg e') hdiff
  have he_eq : x e * (φ (Q.tail e) - φ (Q.head e)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => hterm_nn e')).mp hbal e (Finset.mem_univ e)
  have hφe : φ (Q.tail e) - φ (Q.head e) = 1 := by
    dsimp only [φ, c0]
    rw [if_pos le_rfl, if_neg (by omega)]
    ring
  rw [hφe, mul_one] at he_eq
  exact he_eq

/-- Every `c`-bounded circulation satisfies `x e ≤ cEFinNum e / U_c` and
`inFlow x v ≤ cVFinNum v / U_c`. -/
theorem Valid.circ_le_finCap {Q : QOLOracleData} (h : Q.Valid)
    {x : Fin Q.m → ℝ} (hx : IsCirculation Q.digraph (Q.capacities h) x) :
    (∀ e : Fin Q.m, x e ≤ (Q.cEFinNum e : ℝ) / Q.U_c) ∧
    (∀ v : Fin Q.n, Q.digraph.inFlow x v ≤ (Q.cVFinNum v : ℝ) / Q.U_c) := by
  have hU_pos : (0 : ℝ) < Q.U_c := by exact_mod_cast h.U_c_pos
  have harc_cMax : ∀ e : Fin Q.m, x e ≤ (Q.cMax : ℝ) / Q.U_c := by
    intro e
    have hl := hx.arc_le e
    rcases h.arc_finite e with hv | he
    · have hle : Q.digraph.inFlow x (Q.head e) ≤ (Q.cVNum (Q.head e) : ℝ) / Q.U_c := by
        have hcv := hx.capV (Q.head e)
        simp only [capacities, if_neg hv, Cap.leReal] at hcv
        exact hcv
      have hsingle : x e ≤ Q.digraph.inFlow x (Q.head e) := by
        unfold Digraph.inFlow
        apply Finset.single_le_sum (fun e' _ => hx.nonneg e')
        simp [Digraph.inArcs, digraph]
      have hnum : (Q.cVNum (Q.head e) : ℝ) ≤ Q.cMax := by
        exact_mod_cast le_trans (Finset.le_sup (f := Q.cVNum) (Finset.mem_univ _)) (le_max_left _ _)
      exact hsingle.trans (hle.trans (div_le_div_of_nonneg_right hnum hU_pos.le))
    · have hce := hx.capE e
      simp only [capacities, if_neg he, Cap.leReal] at hce
      have hnum : (Q.cENum e : ℝ) ≤ Q.cMax := by
        exact_mod_cast le_trans (Finset.le_sup (f := Q.cENum) (Finset.mem_univ _)) (le_max_right _ _)
      exact hce.trans (div_le_div_of_nonneg_right hnum hU_pos.le)
  have hinf_ge_cMax : (Q.cMax : ℝ) / Q.U_c ≤ (Q.cInfNum : ℝ) / Q.U_c := by
    apply div_le_div_of_nonneg_right _ hU_pos.le
    unfold cInfNum
    exact_mod_cast (show Q.cMax ≤ (Q.m + 1) * (Q.cMax + 1) by nlinarith)
  have hin_le_inf : ∀ v : Fin Q.n, Q.digraph.inFlow x v ≤ (Q.cInfNum : ℝ) / Q.U_c := by
    intro v
    calc Q.digraph.inFlow x v
        = ∑ e ∈ Q.digraph.inArcs v, x e := rfl
      _ ≤ ∑ _e ∈ Q.digraph.inArcs v, ((Q.cMax : ℝ) / Q.U_c) :=
            Finset.sum_le_sum fun e _ => harc_cMax e
      _ = ((Q.digraph.inArcs v).card : ℝ) * ((Q.cMax : ℝ) / Q.U_c) := by simp
      _ ≤ (Q.m : ℝ) * ((Q.cMax : ℝ) / Q.U_c) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hc : (Q.digraph.inArcs v).card ≤ Q.m := by
              calc (Q.digraph.inArcs v).card ≤ (Finset.univ : Finset (Fin Q.m)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = Q.m := Fintype.card_fin Q.m
            exact_mod_cast hc
      _ ≤ (Q.cInfNum : ℝ) / Q.U_c := by
            rw [← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ hU_pos.le
            unfold cInfNum
            exact_mod_cast (show Q.m * Q.cMax ≤ (Q.m + 1) * (Q.cMax + 1) by nlinarith)
  constructor
  · intro e
    unfold cEFinNum
    split_ifs with h0
    · exact (harc_cMax e).trans hinf_ge_cMax
    · have hce := hx.capE e
      simp only [capacities, if_neg h0, Cap.leReal] at hce
      exact hce
  · intro v
    unfold cVFinNum
    split_ifs with h0
    · exact hin_le_inf v
    · have hcv := hx.capV v
      simp only [capacities, if_neg h0, Cap.leReal] at hcv
      exact hcv

/-! ## 2. Exact Grid Scales, Graph Indexing, and `SqOverLinData` Construction -/

/-- Number of QOL blocks `K = 2 * k * (2 * n + mIn)`. -/
def qolK : ℕ := 2 * Q.k * (2 * Q.n + Q.mIn)

/-- Number of `π`-ground routing arcs (`2 * k * n`). -/
def nPiArcs : ℕ := 2 * Q.k * Q.n

/-- Number of intra-SCC edge routing arcs (`2 * k * mIn`). -/
def nEdgeArcs : ℕ := 2 * Q.k * Q.mIn

/-- Number of `d`-ground routing arcs (`2 * k * n`). -/
def nDArcs : ℕ := 2 * Q.k * Q.n

theorem qolK_eq : Q.qolK = Q.nPiArcs + Q.nEdgeArcs + Q.nDArcs := by
  unfold qolK nPiArcs nEdgeArcs nDArcs; ring

theorem nPiArcs_eq : Q.nPiArcs = 2 * (Q.k * Q.n) := by unfold nPiArcs; ring
theorem nEdgeArcs_eq : Q.nEdgeArcs = 2 * (Q.k * Q.mIn) := by unfold nEdgeArcs; ring
theorem nDArcs_eq : Q.nDArcs = 2 * (Q.k * Q.n) := by unfold nDArcs; ring

/-- Number of vertices in the routing graph `H` (`k * (n + 1)`). -/
def nVertsH : ℕ := Q.k * (Q.n + 1)

/-- Number of original resource vertices in `G_res` (`2 + 2 * nAct + 2 = 2 * nAct + 4`). -/
def nVertsResOrig : ℕ := 2 * Q.nAct + 4

/-- Total vertices in `H ⊔ G_sub`:
- `[0, nVertsH)`: routing vertices `v_H(j, v)` and `r_H(j)`.
- `[nVertsH, nVertsH + nVertsResOrig)`: original `G_res` vertices:
  `s_0`, `t_0`, `s_d`, `t_d`, and `(v_in(i), v_out(i))` for `i < nAct`.
- Internal subdivision vertices:
  - `(nPiArcs - 1)` for `r_fix`,
  - `mIn * (2 * k - 1)` for `e_gate(idx)` (`idx < mIn`),
  - `n * (2 * k - 1)` for `r_d(v)` (`v < n`). -/
def qolN : ℕ :=
  Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1) + Q.mIn * (2 * Q.k - 1) + Q.n * (2 * Q.k - 1)

/-- Total arcs in `H ⊔ G_sub`:
- `[0, K)`: routing arcs in `H` (block `B` numerator arc is `B`).
- `[K, 2*K)`: costed subdivided resource arcs in `G_sub` (block `B` denominator arc is `K + B`).
- `[2*K, 2*K + 3 + nAct)`: uncosted resource arcs (`r_fix_ret`, `r_slack`, `r_ret`, `gate(i)`). -/
def qolM : ℕ := 2 * Q.qolK + 3 + Q.nAct

/-- Total groups `J = 2 * K + 1` (last group `2 * K` is dummy group in block `0`). -/
def qolJ : ℕ := 2 * Q.qolK + 1

-- Vertex index helpers (all `< qolN` under `Q.Valid`).
def vH (j v : ℕ) : ℕ := j * (Q.n + 1) + v
def rH (j : ℕ) : ℕ := j * (Q.n + 1) + Q.n
def vS0 : ℕ := Q.nVertsH
def vT0 : ℕ := Q.nVertsH + 1
def vSd : ℕ := Q.nVertsH + 2
def vTd : ℕ := Q.nVertsH + 3
def vGateIn (i : ℕ) : ℕ := Q.nVertsH + 4 + 2 * i
def vGateOut (i : ℕ) : ℕ := Q.nVertsH + 4 + 2 * i + 1
def vFixInt (s : ℕ) : ℕ := Q.nVertsH + Q.nVertsResOrig + s
def vEdgeInt (idx s : ℕ) : ℕ :=
  Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1) + idx * (2 * Q.k - 1) + s
def vDInt (v s : ℕ) : ℕ :=
  Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1) + Q.mIn * (2 * Q.k - 1) + v * (2 * Q.k - 1) + s

/-- Common weight denominator `D_w = D_π * σNum * ε₀Den * κNum`. -/
def Dw : ℕ := Q.D_π * Q.σNum * Q.ε₀Den * Q.κNum

/-- Common resource-bound denominator `D_ℓ = 16 * n * ε₀Den * U_c * (hCircSum + 1)`. -/
def Dℓ : ℕ := 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)

/-- Base divisibility factor `D_base = Dw * Dℓ * D_f`. -/
def Dbase : ℕ := Q.Dw * Q.Dℓ * Q.D_f

/-- Upper bound `wMax` on `2 * w_B` across all blocks `B`. -/
def wMax : ℕ := 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen)

/-- Upper bound `K0_bound` on starting flow energy `energy(f_0, g_0)`. -/
def K0Bound : ℕ := Q.qolK * (1 + Q.fMaxNum) ^ 2 * Q.Dw * Q.Dℓ

/-- Upper bound `DMax` on denominator `2 * w_B * u_B`. -/
def DMax : ℕ := 4 * Q.wMax * (Q.cInfNum + 2)

/-- Non-binding integer box cap `M` on every routing arc in `H`. -/
def boxM : ℕ := max (4 * (1 + Q.fMaxNum)) (2 * (Q.K0Bound + 1) * Q.DMax + 2)

/-- Required scale `U_req` so all numerators fit in `≤ U^2`, `start_cost ≤ U`,
and `1 / U ≤ ε₀ / 128`. -/
def Ureq : ℕ :=
  max (128 * Q.ε₀Den)
    (max Q.boxM
      (max (2 * Q.cInfNum + 2)
        (max (2 * Q.wMax + 2)
          (max (2 * Q.wMax * (2 * Q.cInfNum + 2))
            (max (Q.K0Bound + 1) (Q.fMaxNum + 1))))))

/-- Grid denominator `U = Dbase * (Ureq + 1)` of the `SqOverLinData` instance. -/
def qolU : ℕ := Q.Dbase * (Q.Ureq + 1)

/-- `SqOverLinData` relative tolerance `eps = (ε₀ / 4) * U = ε₀Num * (qolU / (4 * ε₀Den))`. -/
def qolEps : ℕ := Q.ε₀Num * (Q.qolU / (4 * Q.ε₀Den))

/-- Exact integer weight `2 * w_B * Dw` for block `b : Fin Q.qolK`. -/
def twoWDwAt (h : Q.Valid) (b : Fin Q.qolK) : ℕ :=
  if b.val < Q.nPiArcs then
    let v : Fin Q.n := ⟨(b.val / 2) % Q.n, Nat.mod_lt _ (by have := h.n_ge2; omega)⟩
    2 * Q.piNum v * (Q.σNum * Q.ε₀Den * Q.κNum)
  else if b.val < Q.nPiArcs + Q.nEdgeArcs then
    2 * Q.σDen * (Q.D_π * Q.ε₀Den * Q.κNum)
  else
    2 * Q.ε₀Num * Q.κDen * (Q.D_π * Q.σNum)

/-- Real weight `w_B` for block `b : Fin Q.qolK`:
- `π(v)` on `π`-ground arcs,
- `1 / σ` on intra-SCC edge arcs,
- `ε₀ / κ` on `d`-ground arcs. -/
noncomputable def blockWeight (h : Q.Valid) (b : Fin Q.qolK) : ℝ :=
  if b.val < Q.nPiArcs then
    let v : Fin Q.n := ⟨(b.val / 2) % Q.n, Nat.mod_lt _ (by have := h.n_ge2; omega)⟩
    Q.probMeasure h v
  else if b.val < Q.nPiArcs + Q.nEdgeArcs then
    1 / Q.σReal
  else
    Q.ε₀Real / Q.κReal

theorem Valid.twoWDwAt_eq {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    (Q.twoWDwAt h b : ℝ) / Q.Dw = 2 * Q.blockWeight h b := by
  unfold twoWDwAt blockWeight Dw probMeasure σReal ε₀Real κReal
  have hDπ : (Q.D_π : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_π_pos
  have hσN : (Q.σNum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.σNum_pos
  have hσD : (Q.σDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.σDen_pos
  have hεD : (Q.ε₀Den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.ε₀Den_pos
  have hκN : (Q.κNum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.κNum_pos
  have hκD : (Q.κDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.κDen_pos
  split_ifs <;> push_cast <;> field_simp [hDπ, hσN, hσD, hεD, hκN, hκD]

theorem Valid.twoWDwAt_pos {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    1 ≤ Q.twoWDwAt h b := by
  unfold twoWDwAt
  have h1 := h.D_π_pos; have h2 := h.σNum_pos; have h3 := h.σDen_pos
  have h4 := h.ε₀Num_pos; have h5 := h.ε₀Den_pos; have h6 := h.κNum_pos; have h7 := h.κDen_pos
  split_ifs
  · have hp := h.piNum_pos ⟨(b.val / 2) % Q.n, Nat.mod_lt _ (by have := h.n_ge2; omega)⟩
    exact Nat.mul_pos (Nat.mul_pos (by omega) hp) (Nat.mul_pos (Nat.mul_pos h2 h5) h6)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) h3) (Nat.mul_pos (Nat.mul_pos h1 h5) h6)
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h4) h7) (Nat.mul_pos h1 h2)

theorem Valid.twoWDwAt_le {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    Q.twoWDwAt h b ≤ Q.wMax * Q.Dw := by
  unfold twoWDwAt wMax Dw
  split_ifs
  · have hp : Q.piNum ⟨(b.val / 2) % Q.n, Nat.mod_lt _ (by have := h.n_ge2; omega)⟩ ≤ Q.D_π := by
      rw [← h.piNum_sum]
      exact Finset.single_le_sum (f := Q.piNum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have h1 : 2 * Q.piNum ⟨(b.val / 2) % Q.n, Nat.mod_lt _ (by have := h.n_ge2; omega)⟩ ≤
        2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * Q.D_π := by
      calc 2 * Q.piNum _ ≤ 2 * Q.D_π := Nat.mul_le_mul_left 2 hp
        _ = 2 * 1 * Q.D_π := by ring
        _ ≤ 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * Q.D_π :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
    calc 2 * Q.piNum _ * (Q.σNum * Q.ε₀Den * Q.κNum)
        ≤ (2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * Q.D_π) * (Q.σNum * Q.ε₀Den * Q.κNum) :=
          Nat.mul_le_mul_right _ h1
      _ = 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * (Q.D_π * Q.σNum * Q.ε₀Den * Q.κNum) := by ring
  · have h1 : 2 * Q.σDen ≤ 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * Q.σNum := by
      calc 2 * Q.σDen ≤ 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) :=
            Nat.mul_le_mul_left 2 (by omega)
        _ ≤ 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * Q.σNum :=
            Nat.le_mul_of_pos_right _ h.σNum_pos
    calc 2 * Q.σDen * (Q.D_π * Q.ε₀Den * Q.κNum)
        ≤ (2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * Q.σNum) * (Q.D_π * Q.ε₀Den * Q.κNum) :=
          Nat.mul_le_mul_right _ h1
      _ = 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * (Q.D_π * Q.σNum * Q.ε₀Den * Q.κNum) := by ring
  · have h1 : 2 * Q.ε₀Num * Q.κDen ≤
        2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * (Q.ε₀Den * Q.κNum) := by
      have h56 : 1 ≤ Q.ε₀Den * Q.κNum := Nat.mul_pos h.ε₀Den_pos h.κNum_pos
      calc 2 * Q.ε₀Num * Q.κDen = 2 * (Q.ε₀Num * Q.κDen) := by ring
        _ ≤ 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) := Nat.mul_le_mul_left 2 (by omega)
        _ ≤ 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * (Q.ε₀Den * Q.κNum) :=
            Nat.le_mul_of_pos_right _ h56
    calc 2 * Q.ε₀Num * Q.κDen * (Q.D_π * Q.σNum)
        ≤ (2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * (Q.ε₀Den * Q.κNum)) * (Q.D_π * Q.σNum) :=
          Nat.mul_le_mul_right _ h1
      _ = 2 * (1 + Q.σDen + Q.ε₀Num * Q.κDen) * (Q.D_π * Q.σNum * Q.ε₀Den * Q.κNum) := by ring

-- Exact integer resource bounds over `Dℓ = 16 * n * ε₀Den * U_c * (hCircSum + 1)`:

/-- Integer `ℓ * Dℓ` for `r_fix` (`ℓ = 1`). -/
def fixLoDℓ : ℕ := Q.Dℓ
/-- Integer `g_0 * Dℓ` for `r_fix` (`g_0 = 1 + ε₀ / 8`). -/
def fixStDℓ : ℕ := Q.Dℓ + 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
/-- Integer `u * Dℓ` for `r_fix` (`u = 1 + ε₀ / 4`). -/
def fixHiDℓ : ℕ := Q.Dℓ + 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)

/-- Integer `ℓ * Dℓ` for `r_d(v)` (`ℓ = ε₀ / (8 n)`). -/
def dArcLoDℓ : ℕ := 2 * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
/-- Integer `g_0 * Dℓ` for `r_d(v)` (`g_0 = 1 / (2 n) + ε₀ / (8 n)`). -/
def dArcStDℓ : ℕ := 8 * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) + Q.dArcLoDℓ
/-- Integer `u * Dℓ` for `r_d(v)` (`u = 1 + ε₀ / (8 n)`). -/
def dArcHiDℓ : ℕ := Q.Dℓ + Q.dArcLoDℓ

/-- Integer `ℓ, g_0, u` over `Dℓ` for `r_slack` (`ε₀/8, 1/2 + ε₀/16, 1 + ε₀/8`). -/
def slackLoDℓ : ℕ := 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
def slackStDℓ : ℕ := 8 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
  Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
def slackHiDℓ : ℕ := Q.Dℓ + Q.slackLoDℓ

/-- Integer `ℓ, g_0, u` over `Dℓ` for `r_ret` (`1 + ε₀/8, 1 + 3ε₀/16, 1 + ε₀/4`). -/
def retLoDℓ : ℕ := Q.Dℓ + 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
def retStDℓ : ℕ := Q.Dℓ + 3 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
def retHiDℓ : ℕ := Q.Dℓ + 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)

/-- Integer `ℓ, g_0, u` over `Dℓ` for intra-SCC edge `e` (`θ * x_base`, `(1/2) * x_base`, `(1+θ) * c_fin`). -/
def edgeLoDℓ (e : Fin Q.m) : ℕ := 2 * Q.n * Q.ε₀Num * Q.hCirc e
def edgeStDℓ (e : Fin Q.m) : ℕ := 8 * Q.n * Q.ε₀Den * Q.hCirc e
def edgeHiDℓ (e : Fin Q.m) : ℕ :=
  2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cEFinNum e

/-- Integer `ℓ, g_0, u` over `Dℓ` for gate arc `v` (`θ * x_base_out`, `(1/2) * x_base_out`, `(1+θ) * cV_fin`). -/
def gateLoDℓ (v : Fin Q.n) : ℕ := 2 * Q.n * Q.ε₀Num * Q.hCircOut v
def gateStDℓ (v : Fin Q.n) : ℕ := 8 * Q.n * Q.ε₀Den * Q.hCircOut v
def gateHiDℓ (v : Fin Q.n) : ℕ :=
  2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cVFinNum v

/-- Scaling factor `qolU / Dℓ = Dw * D_f * (Ureq + 1)`. -/
def scaleDℓ : ℕ := Q.Dw * Q.D_f * (Q.Ureq + 1)

/-- Scaling factor `qolU / Dw = Dℓ * D_f * (Ureq + 1)`. -/
def scaleDw : ℕ := Q.Dℓ * Q.D_f * (Q.Ureq + 1)

/-- Scaling factor `qolU / (D_π * D_f) = σNum * ε₀Den * κNum * Dℓ * (Ureq + 1)`. -/
def scaleDem : ℕ := Q.σNum * Q.ε₀Den * Q.κNum * Q.Dℓ * (Q.Ureq + 1)

theorem qolU_eq_Dℓ : Q.qolU = Q.Dℓ * Q.scaleDℓ := by
  unfold qolU Dbase scaleDℓ; ring

theorem qolU_eq_Dw : Q.qolU = Q.Dw * Q.scaleDw := by
  unfold qolU Dbase scaleDw; ring

theorem qolU_eq_dem : Q.qolU = (Q.D_π * Q.D_f) * Q.scaleDem := by
  unfold qolU Dbase Dw scaleDem; ring

theorem Valid.Dℓ_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.Dℓ := by
  unfold Dℓ
  have h1 : 1 ≤ Q.n := by have := h.n_ge2; omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h1) h.ε₀Den_pos) h.U_c_pos)
    (Nat.succ_pos _)

theorem Valid.Dw_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.Dw := by
  unfold Dw
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.D_π_pos h.σNum_pos) h.ε₀Den_pos) h.κNum_pos

theorem Valid.Dbase_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.Dbase :=
  Nat.mul_pos (Nat.mul_pos h.Dw_pos h.Dℓ_pos) h.D_f_pos

theorem Valid.qolU_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.qolU :=
  Nat.mul_pos h.Dbase_pos (Nat.succ_pos _)

theorem Valid.qolU_ge_Ureq {Q : QOLOracleData} (h : Q.Valid) : Q.Ureq + 1 ≤ Q.qolU :=
  Nat.le_mul_of_pos_left _ h.Dbase_pos

theorem Valid.qolK_pos {Q : QOLOracleData} (h : Q.Valid) : 1 ≤ Q.qolK := by
  unfold qolK
  have := h.n_ge2; have := h.k_pos; nlinarith

theorem Valid.nPiArcs_pos {Q : QOLOracleData} (h : Q.Valid) : 2 ≤ Q.nPiArcs := by
  unfold nPiArcs; have := h.n_ge2; have := h.k_pos; nlinarith

/-- Endpoints `(tail, head)` of arc `a : Fin Q.qolM` in `H ⊔ G_sub`. -/
def qolArcEndpoints (h : Q.Valid) (a : Fin Q.qolM) : Fin Q.qolN × Fin Q.qolN :=
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have hk0 : 0 < Q.k := h.k_pos
  have h2k : 1 ≤ 2 * Q.k := by omega
  if haH : a.val < Q.qolK then
    if ha1 : a.val < Q.nPiArcs then
      let q := a.val / 2
      let dir := a.val % 2
      let j := q / Q.n
      let v := q % Q.n
      have hj : j < Q.k := by
        have hpi := Q.nPiArcs_eq
        rw [Nat.div_lt_iff_lt_mul hn0]
        have : q < Q.k * Q.n := by omega
        linarith
      have hv : v < Q.n := Nat.mod_lt _ hn0
      have hvH : Q.vH j v < Q.qolN := by
        unfold vH qolN nVertsH
        have : j * (Q.n + 1) + (Q.n + 1) ≤ Q.k * (Q.n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      have hrH : Q.rH j < Q.qolN := by
        unfold rH qolN nVertsH
        have : j * (Q.n + 1) + (Q.n + 1) ≤ Q.k * (Q.n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      if dir = 0 then (⟨Q.vH j v, hvH⟩, ⟨Q.rH j, hrH⟩)
      else (⟨Q.rH j, hrH⟩, ⟨Q.vH j v, hvH⟩)
    else if ha2 : a.val < Q.nPiArcs + Q.nEdgeArcs then
      let off := a.val - Q.nPiArcs
      let q := off / 2
      let dir := off % 2
      have hmIn0 : 0 < Q.mIn := by
        unfold nEdgeArcs at ha2
        by_contra h0; push Not at h0
        have : Q.mIn = 0 := by omega
        rw [this] at ha2; omega
      let j := q / Q.mIn
      let idx : Fin Q.mIn := ⟨q % Q.mIn, Nat.mod_lt _ hmIn0⟩
      have hj : j < Q.k := by
        have hed := Q.nEdgeArcs_eq
        rw [Nat.div_lt_iff_lt_mul hmIn0]
        have : q < Q.k * Q.mIn := by omega
        linarith
      let u := (Q.tail (Q.actEdge idx)).val
      let v := (Q.head (Q.actEdge idx)).val
      have huH : Q.vH j u < Q.qolN := by
        unfold vH qolN nVertsH
        have hu := (Q.tail (Q.actEdge idx)).isLt
        have : j * (Q.n + 1) + (Q.n + 1) ≤ Q.k * (Q.n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      have hvH : Q.vH j v < Q.qolN := by
        unfold vH qolN nVertsH
        have hv := (Q.head (Q.actEdge idx)).isLt
        have : j * (Q.n + 1) + (Q.n + 1) ≤ Q.k * (Q.n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      if dir = 0 then (⟨Q.vH j u, huH⟩, ⟨Q.vH j v, hvH⟩)
      else (⟨Q.vH j v, hvH⟩, ⟨Q.vH j u, huH⟩)
    else
      let off := a.val - (Q.nPiArcs + Q.nEdgeArcs)
      let q := off / 2
      let dir := off % 2
      let j := q / Q.n
      let v := q % Q.n
      have hj : j < Q.k := by
        have hK := Q.qolK_eq; have hda := Q.nDArcs_eq
        rw [Nat.div_lt_iff_lt_mul hn0]
        have : q < Q.k * Q.n := by omega
        linarith
      have hv : v < Q.n := Nat.mod_lt _ hn0
      have hvH : Q.vH j v < Q.qolN := by
        unfold vH qolN nVertsH
        have : j * (Q.n + 1) + (Q.n + 1) ≤ Q.k * (Q.n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      have hrH : Q.rH j < Q.qolN := by
        unfold rH qolN nVertsH
        have : j * (Q.n + 1) + (Q.n + 1) ≤ Q.k * (Q.n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      if dir = 0 then (⟨Q.vH j v, hvH⟩, ⟨Q.rH j, hrH⟩)
      else (⟨Q.rH j, hrH⟩, ⟨Q.vH j v, hvH⟩)
  else if haSub : a.val < 2 * Q.qolK then
    let b := a.val - Q.qolK
    if hb1 : b < Q.nPiArcs then
      -- Segment `b` of subdivided `r_fix : vS0 → vT0` (length `nPiArcs ≥ 2`)
      let u := if b = 0 then Q.vS0 else Q.vFixInt (b - 1)
      let v := if b + 1 = Q.nPiArcs then Q.vT0 else Q.vFixInt b
      have hu : u < Q.qolN := by
        dsimp only [u]; split_ifs
        · unfold vS0 qolN nVertsResOrig; omega
        · unfold vFixInt qolN; omega
      have hv : v < Q.qolN := by
        dsimp only [v]; split_ifs
        · unfold vT0 qolN nVertsResOrig; omega
        · unfold vFixInt qolN; omega
      (⟨u, hu⟩, ⟨v, hv⟩)
    else if hb2 : b < Q.nPiArcs + Q.nEdgeArcs then
      -- Segment `s` of subdivided `e_gate(idx) : vGateOut(uIdx) → vGateIn(vIdx)` (length `2*k ≥ 2`)
      let off := b - Q.nPiArcs
      have hmIn0 : 0 < Q.mIn := by
        unfold nEdgeArcs at hb2
        by_contra h0; push Not at h0
        have : Q.mIn = 0 := by omega
        rw [this] at hb2; omega
      let q := off / 2
      let dir := off % 2
      let j := q / Q.mIn
      let idx : Fin Q.mIn := ⟨q % Q.mIn, Nat.mod_lt _ hmIn0⟩
      let s := 2 * j + dir
      have hs : s < 2 * Q.k := by
        have hed := Q.nEdgeArcs_eq
        have hq : q < Q.k * Q.mIn := by omega
        have hj : j < Q.k := (Nat.div_lt_iff_lt_mul hmIn0).mpr (by linarith)
        omega
      let uIdx := Q.vertIdx (Q.tail (Q.actEdge idx))
      let vIdx := Q.vertIdx (Q.head (Q.actEdge idx))
      have huIdx : uIdx < Q.nAct := h.tail_vertIdx_lt idx
      have hvIdx : vIdx < Q.nAct := h.head_vertIdx_lt idx
      let u := if s = 0 then Q.vGateOut uIdx else Q.vEdgeInt idx.val (s - 1)
      let v := if s + 1 = 2 * Q.k then Q.vGateIn vIdx else Q.vEdgeInt idx.val s
      have hu : u < Q.qolN := by
        dsimp only [u]; split_ifs
        · unfold vGateOut qolN nVertsResOrig; omega
        · unfold vEdgeInt qolN
          have : idx.val * (2 * Q.k - 1) + (2 * Q.k - 1) ≤ Q.mIn * (2 * Q.k - 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ idx.isLt
          omega
      have hv : v < Q.qolN := by
        dsimp only [v]; split_ifs
        · unfold vGateIn qolN nVertsResOrig; omega
        · unfold vEdgeInt qolN
          have : idx.val * (2 * Q.k - 1) + (2 * Q.k - 1) ≤ Q.mIn * (2 * Q.k - 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ idx.isLt
          omega
      (⟨u, hu⟩, ⟨v, hv⟩)
    else
      -- Segment `s` of subdivided `r_d(v0) : vSd → vTd` (length `2*k ≥ 2`)
      let off := b - (Q.nPiArcs + Q.nEdgeArcs)
      let q := off / 2
      let dir := off % 2
      let j := q / Q.n
      let v0 := q % Q.n
      let s := 2 * j + dir
      have hv0 : v0 < Q.n := Nat.mod_lt _ hn0
      have hs : s < 2 * Q.k := by
        have hK := Q.qolK_eq; have hda := Q.nDArcs_eq
        have hq : q < Q.k * Q.n := by omega
        have hj : j < Q.k := (Nat.div_lt_iff_lt_mul hn0).mpr (by linarith)
        omega
      let u := if s = 0 then Q.vSd else Q.vDInt v0 (s - 1)
      let v := if s + 1 = 2 * Q.k then Q.vTd else Q.vDInt v0 s
      have hu : u < Q.qolN := by
        dsimp only [u]; split_ifs
        · unfold vSd qolN nVertsResOrig; omega
        · unfold vDInt qolN
          have : v0 * (2 * Q.k - 1) + (2 * Q.k - 1) ≤ Q.n * (2 * Q.k - 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv0
          omega
      have hv : v < Q.qolN := by
        dsimp only [v]; split_ifs
        · unfold vTd qolN nVertsResOrig; omega
        · unfold vDInt qolN
          have : v0 * (2 * Q.k - 1) + (2 * Q.k - 1) ≤ Q.n * (2 * Q.k - 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv0
          omega
      (⟨u, hu⟩, ⟨v, hv⟩)
  else
    -- Uncosted resource arcs (`2*K .. 2*K + 2 + nAct`)
    let r := a.val - 2 * Q.qolK
    have hS0 : Q.vS0 < Q.qolN := by unfold vS0 qolN nVertsResOrig; omega
    have hT0 : Q.vT0 < Q.qolN := by unfold vT0 qolN nVertsResOrig; omega
    have hSd : Q.vSd < Q.qolN := by unfold vSd qolN nVertsResOrig; omega
    have hTd : Q.vTd < Q.qolN := by unfold vTd qolN nVertsResOrig; omega
    if hr0 : r = 0 then (⟨Q.vT0, hT0⟩, ⟨Q.vS0, hS0⟩)
    else if hr1 : r = 1 then (⟨Q.vSd, hSd⟩, ⟨Q.vTd, hTd⟩)
    else if hr2 : r = 2 then (⟨Q.vTd, hTd⟩, ⟨Q.vSd, hSd⟩)
    else
      let i := r - 3
      have hi : i < Q.nAct := by have ha := a.isLt; unfold qolM at ha; omega
      have hin : Q.vGateIn i < Q.qolN := by unfold vGateIn qolN nVertsResOrig; omega
      have hout : Q.vGateOut i < Q.qolN := by unfold vGateOut qolN nVertsResOrig; omega
      (⟨Q.vGateIn i, hin⟩, ⟨Q.vGateOut i, hout⟩)

/-- Integer demand on vertex `w : Fin Q.qolN` over `qolU`. -/
def qolDemand (h : Q.Valid) (w : Fin Q.qolN) : ℤ :=
  if hw : w.val < Q.nVertsH then
    let j := w.val / (Q.n + 1)
    let v := w.val % (Q.n + 1)
    if hv : v < Q.n then
      have hj : j < Q.k := by
        unfold nVertsH at hw
        exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos Q.n)).mpr hw
      (-(((Q.piNum ⟨v, hv⟩ : ℤ) * Q.fNum ⟨v, hv⟩ ⟨j, hj⟩) * (Q.scaleDem : ℤ)))
    else 0
  else 0

/-- Integer `(lower, start, upper)` triples over `qolU` for arc `a : Fin Q.qolM`. -/
def qolBounds (h : Q.Valid) (a : Fin Q.qolM) : ℤ × ℤ × ℤ :=
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  if haH : a.val < Q.qolK then
    if ha1 : a.val < Q.nPiArcs then
      let q := a.val / 2
      let dir := a.val % 2
      let j := q / Q.n
      let v := q % Q.n
      have hj : j < Q.k := by
        have hpi := Q.nPiArcs_eq
        rw [Nat.div_lt_iff_lt_mul hn0]
        have : q < Q.k * Q.n := by omega
        linarith
      have hv : v < Q.n := Nat.mod_lt _ hn0
      let pf : ℤ := (Q.piNum ⟨v, hv⟩ : ℤ) * Q.fNum ⟨v, hv⟩ ⟨j, hj⟩ * (Q.scaleDem : ℤ)
      let st : ℤ := (Q.qolU : ℤ) + if dir = 0 then max 0 pf else max 0 (-pf)
      (0, st, (Q.boxM : ℤ) * (Q.qolU : ℤ))
    else
      (0, (Q.qolU : ℤ), (Q.boxM : ℤ) * (Q.qolU : ℤ))
  else if haSub : a.val < 2 * Q.qolK then
    let b := a.val - Q.qolK
    let sc : ℤ := Q.scaleDℓ
    if hb1 : b < Q.nPiArcs then
      ((Q.fixLoDℓ : ℤ) * sc, (Q.fixStDℓ : ℤ) * sc, (Q.fixHiDℓ : ℤ) * sc)
    else if hb2 : b < Q.nPiArcs + Q.nEdgeArcs then
      have hmIn0 : 0 < Q.mIn := by
        by_contra h0; push Not at h0
        have : Q.mIn = 0 := by omega
        simp [nEdgeArcs, this] at hb2; omega
      let off := b - Q.nPiArcs
      let idx : Fin Q.mIn := ⟨(off / 2) % Q.mIn, Nat.mod_lt _ hmIn0⟩
      let e := Q.actEdge idx
      ((Q.edgeLoDℓ e : ℤ) * sc, (Q.edgeStDℓ e : ℤ) * sc, (Q.edgeHiDℓ e : ℤ) * sc)
    else
      ((Q.dArcLoDℓ : ℤ) * sc, (Q.dArcStDℓ : ℤ) * sc, (Q.dArcHiDℓ : ℤ) * sc)
  else
    let r := a.val - 2 * Q.qolK
    let sc : ℤ := Q.scaleDℓ
    if hr0 : r = 0 then
      ((Q.fixLoDℓ : ℤ) * sc, (Q.fixStDℓ : ℤ) * sc, (Q.fixHiDℓ : ℤ) * sc)
    else if hr1 : r = 1 then
      ((Q.slackLoDℓ : ℤ) * sc, (Q.slackStDℓ : ℤ) * sc, (Q.slackHiDℓ : ℤ) * sc)
    else if hr2 : r = 2 then
      ((Q.retLoDℓ : ℤ) * sc, (Q.retStDℓ : ℤ) * sc, (Q.retHiDℓ : ℤ) * sc)
    else
      let i := r - 3
      have hi : i < Q.nAct := by have ha := a.isLt; unfold qolM at ha; omega
      let v := Q.actVert ⟨i, hi⟩
      ((Q.gateLoDℓ v : ℤ) * sc, (Q.gateStDℓ v : ℤ) * sc, (Q.gateHiDℓ v : ℤ) * sc)

/-- Integer `ℓ * Dℓ` for the denominator arc `K + b` of block `b : Fin Q.qolK`. -/
def blockLoDℓ (h : Q.Valid) (b : Fin Q.qolK) : ℕ :=
  if hb1 : b.val < Q.nPiArcs then Q.fixLoDℓ
  else if hb2 : b.val < Q.nPiArcs + Q.nEdgeArcs then
    have hmIn0 : 0 < Q.mIn := by
      by_contra h0; push Not at h0
      have : Q.mIn = 0 := by omega
      simp [nEdgeArcs, this] at hb2; omega
    let idx : Fin Q.mIn := ⟨((b.val - Q.nPiArcs) / 2) % Q.mIn, Nat.mod_lt _ hmIn0⟩
    Q.edgeLoDℓ (Q.actEdge idx)
  else Q.dArcLoDℓ

/-- Integer `offset B = (2 * w_B * Dw) * (ℓ_B * Dℓ) * (D_f * (Ureq + 1))`
(so `(offset B : ℝ) / qolU = 2 * w_B * ℓ_B` identically!). -/
def qolOffset (h : Q.Valid) (b : Fin Q.qolK) : ℕ :=
  Q.twoWDwAt h b * Q.blockLoDℓ h b * (Q.D_f * (Q.Ureq + 1))

/-- Exact `SqOverLinData` instance constructed from `Q : QOLOracleData`. -/
def toSqOverLinData (h : Q.Valid) : SqOverLinData where
  n := Q.qolN
  m := Q.qolM
  U := Q.qolU
  eps := Q.qolEps
  delta := 1
  tail a := (Q.qolArcEndpoints h a).1
  head a := (Q.qolArcEndpoints h a).2
  lower a := (Q.qolBounds h a).1
  upper a := (Q.qolBounds h a).2.2
  demand w := Q.qolDemand h w
  start a := (Q.qolBounds h a).2.1
  J := Q.qolJ
  K := Q.qolK
  group a :=
    if h1 : a.val < Q.qolK then ⟨a.val, by unfold qolJ; omega⟩
    else if h2 : a.val < 2 * Q.qolK then ⟨a.val, by unfold qolJ; omega⟩
    else ⟨2 * Q.qolK, by unfold qolJ; omega⟩
  coeff a :=
    if haH : a.val < Q.qolK then Q.qolU
    else if haSub : a.val < 2 * Q.qolK then
      Q.twoWDwAt h ⟨a.val - Q.qolK, by omega⟩ * Q.scaleDw
    else 1
  block j :=
    if h1 : j.val < Q.qolK then ⟨j.val, h1⟩
    else if h2 : j.val < 2 * Q.qolK then ⟨j.val - Q.qolK, by omega⟩
    else ⟨0, h.qolK_pos⟩
  numGroup b := ⟨b.val, by unfold qolJ; omega⟩
  denGroup b := ⟨Q.qolK + b.val, by unfold qolJ; omega⟩
  offset b := Q.qolOffset h b

/-! ## 3. Validity Proof: `(Q.toSqOverLinData h).Valid` -/

theorem Valid.offset_eq_real {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    ((Q.qolOffset h b : ℝ) / Q.qolU) =
      2 * Q.blockWeight h b * ((Q.blockLoDℓ h b : ℝ) / Q.Dℓ) := by
  have hDw : (Q.Dw : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.Dw_pos
  have hDℓ : (Q.Dℓ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.Dℓ_pos
  have hDf : (Q.D_f : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_f_pos
  have hUr : ((Q.Ureq + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← h.twoWDwAt_eq b]
  unfold qolOffset qolU Dbase
  push_cast
  field_simp [hDw, hDℓ, hDf, hUr]

theorem Valid.blockLoDℓ_pos {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    1 ≤ Q.blockLoDℓ h b := by
  unfold blockLoDℓ
  split_ifs with h1 h2
  · exact h.Dℓ_pos
  · unfold edgeLoDℓ
    have hn : 1 ≤ Q.n := by have := h.n_ge2; omega
    have hmIn0 : 0 < Q.mIn := by
      unfold nEdgeArcs at h2; by_contra h0; push Not at h0
      have : Q.mIn = 0 := by omega
      rw [this] at h2; omega
    let idx : Fin Q.mIn := ⟨((b.val - Q.nPiArcs) / 2) % Q.mIn, Nat.mod_lt _ hmIn0⟩
    have hc := (h.hCirc_pos (Q.actEdge idx) (h.actEdge_intra idx)).1
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) h.ε₀Num_pos) hc
  · unfold dArcLoDℓ
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h.ε₀Num_pos) h.U_c_pos) (Nat.succ_pos _)

theorem Valid.blockLoDℓ_le {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    Q.blockLoDℓ h b ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
  unfold blockLoDℓ
  split_ifs with h1 h2
  · unfold fixLoDℓ
    exact Nat.le_mul_of_pos_left _ (by omega)
  · unfold edgeLoDℓ Dℓ
    have hmIn0 : 0 < Q.mIn := by
      by_contra h0; push Not at h0
      have : Q.mIn = 0 := by omega
      simp [nEdgeArcs, this] at h2; omega
    let idx : Fin Q.mIn := ⟨((b.val - Q.nPiArcs) / 2) % Q.mIn, Nat.mod_lt _ hmIn0⟩
    have hle : Q.hCirc (Q.actEdge idx) ≤ Q.hCircSum :=
      Finset.single_le_sum (f := Q.hCirc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hε : 2 * Q.n * Q.ε₀Num ≤ 16 * Q.n * Q.ε₀Den * Q.U_c := by
      have h1 : 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
      calc 2 * Q.n * Q.ε₀Num = Q.n * (2 * Q.ε₀Num) := by ring
        _ ≤ Q.n * (16 * Q.ε₀Den) := Nat.mul_le_mul_left _ h1
        _ = 16 * Q.n * Q.ε₀Den := by ring
        _ ≤ 16 * Q.n * Q.ε₀Den * Q.U_c := Nat.le_mul_of_pos_right _ h.U_c_pos
    have hstep : 2 * Q.n * Q.ε₀Num * Q.hCirc (Q.actEdge idx) ≤
        16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) :=
      Nat.mul_le_mul hε (by omega)
    exact hstep.trans (Nat.le_mul_of_pos_left _ (by omega))
  · unfold dArcLoDℓ Dℓ
    have h1 : 2 * Q.ε₀Num ≤ 16 * Q.n * Q.ε₀Den := by
      have hε : 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
      have hn : 1 ≤ Q.n := by have := h.n_ge2; omega
      calc 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := hε
        _ = 16 * 1 * Q.ε₀Den := by ring
        _ ≤ 16 * Q.n * Q.ε₀Den := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hn)
    have hstep : 2 * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
        16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    exact hstep.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem Valid.qolEps_eq_real {Q : QOLOracleData} (h : Q.Valid) :
    (Q.qolEps : ℝ) / Q.qolU = Q.ε₀Real / 4 := by
  have hdiv : 4 * Q.ε₀Den ∣ Q.qolU := by
    unfold qolU Dbase Dℓ
    refine ⟨4 * Q.n * Q.U_c * (Q.hCircSum + 1) * Q.Dw * Q.D_f * (Q.Ureq + 1), ?_⟩
    ring
  have hmul : Q.qolEps * (4 * Q.ε₀Den) = Q.ε₀Num * Q.qolU := by
    unfold qolEps
    rw [Nat.mul_assoc, Nat.div_mul_cancel hdiv]
  have hU : (Q.qolU : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.qolU_pos
  have hε : (Q.ε₀Den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.ε₀Den_pos
  unfold ε₀Real
  rw [div_div, div_eq_div_iff hU (by positivity)]
  have hcast : ((Q.qolEps * (4 * Q.ε₀Den) : ℕ) : ℝ) = ((Q.ε₀Num * Q.qolU : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hcast
  linarith

theorem Valid.qol_inv_U_le {Q : QOLOracleData} (h : Q.Valid) :
    (1 : ℝ) / Q.qolU ≤ Q.ε₀Real / 128 := by
  unfold ε₀Real
  have h128 : 0 < Q.ε₀Den * 128 := by have := h.ε₀Den_pos; omega
  rw [div_div, div_le_div_iff₀ (by exact_mod_cast h.qolU_pos) (by exact_mod_cast h128)]
  have hU : 128 * Q.ε₀Den ≤ Q.qolU := by
    have h1 := h.qolU_ge_Ureq
    have h2 : 128 * Q.ε₀Den ≤ Q.Ureq := le_max_left _ _
    omega
  have hε1 : 1 ≤ Q.ε₀Num := h.ε₀Num_pos
  have : 1 * (Q.ε₀Den * 128) ≤ Q.ε₀Num * Q.qolU := by nlinarith
  exact_mod_cast this

/-- Every `qolBounds` triple satisfies `lower < start < upper` and `|lower|, |upper| ≤ U^2`. -/
theorem Valid.qolBounds_ok {Q : QOLOracleData} (h : Q.Valid) (a : Fin Q.qolM) :
    let b := Q.qolBounds h a
    b.1 < b.2.1 ∧ b.2.1 < b.2.2 ∧
    |b.1| ≤ (Q.qolU : ℤ) ^ 2 ∧ |b.2.2| ≤ (Q.qolU : ℤ) ^ 2 := by
  have hU_pos := h.qolU_pos
  have hU_ge := h.qolU_ge_Ureq
  have hsc_pos : 1 ≤ Q.scaleDℓ :=
    Nat.mul_pos (Nat.mul_pos h.Dw_pos h.D_f_pos) (Nat.succ_pos _)
  have hU_M : Q.boxM ≤ Q.qolU := by
    have h1 : Q.boxM ≤ Q.Ureq := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hU_cInf : 2 * Q.cInfNum + 2 ≤ Q.qolU := by
    have h1 : 2 * Q.cInfNum + 2 ≤ Q.Ureq :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  have hM_ge4 : 4 * (1 + Q.fMaxNum) ≤ Q.boxM := le_max_left _ _
  have hM_ge2 : 2 ≤ Q.boxM := by omega
  have hDℓ_pos := h.Dℓ_pos
  have h_hi_bound : ∀ hi : ℕ, hi ≤ (2 * Q.cInfNum + 2) * Q.Dℓ →
      ((hi : ℤ) * (Q.scaleDℓ : ℤ)) ≤ (Q.qolU : ℤ) ^ 2 := by
    intro hi hhi
    have h1 : hi * Q.scaleDℓ ≤ (2 * Q.cInfNum + 2) * Q.qolU := by
      calc hi * Q.scaleDℓ ≤ ((2 * Q.cInfNum + 2) * Q.Dℓ) * Q.scaleDℓ :=
            Nat.mul_le_mul_right _ hhi
        _ = (2 * Q.cInfNum + 2) * Q.qolU := by rw [Q.qolU_eq_Dℓ]; ring
    have h2 : (2 * Q.cInfNum + 2) * Q.qolU ≤ Q.qolU * Q.qolU := Nat.mul_le_mul_right _ hU_cInf
    have h3 : hi * Q.scaleDℓ ≤ Q.qolU ^ 2 := by rw [sq]; exact h1.trans h2
    exact_mod_cast h3
  dsimp only [qolBounds]
  by_cases haH : a.val < Q.qolK
  · rw [dif_pos haH]
    by_cases ha1 : a.val < Q.nPiArcs
    · rw [dif_pos ha1]
      -- `a_pi±` routing arc
      have hn0 : 0 < Q.n := by have := h.n_ge2; omega
      let q := a.val / 2
      let j := q / Q.n
      let v := q % Q.n
      have hj : j < Q.k := by
        have hpi := Q.nPiArcs_eq; rw [Nat.div_lt_iff_lt_mul hn0]
        have : q < Q.k * Q.n := by omega
        linarith
      have hv : v < Q.n := Nat.mod_lt _ hn0
      let pf : ℤ := (Q.piNum ⟨v, hv⟩ : ℤ) * Q.fNum ⟨v, hv⟩ ⟨j, hj⟩ * (Q.scaleDem : ℤ)
      have hpf_abs : |pf| ≤ (Q.fMaxNum : ℤ) * (Q.qolU : ℤ) := by
        have hpi_le : Q.piNum ⟨v, hv⟩ ≤ Q.D_π := by
          rw [← h.piNum_sum]
          exact Finset.single_le_sum (f := Q.piNum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have hf_le : (Q.fNum ⟨v, hv⟩ ⟨j, hj⟩).natAbs ≤ Q.fMaxNum :=
          le_trans (Finset.le_sup (f := fun j' => (Q.fNum ⟨v, hv⟩ j').natAbs) (Finset.mem_univ _))
            (Finset.le_sup (f := fun v' => Finset.univ.sup fun j' => (Q.fNum v' j').natAbs)
              (Finset.mem_univ _))
        have habs : |pf| = ((Q.piNum ⟨v, hv⟩ * (Q.fNum ⟨v, hv⟩ ⟨j, hj⟩).natAbs * Q.scaleDem : ℕ) : ℤ) := by
          dsimp only [pf]
          rw [abs_mul, abs_mul, Int.abs_natCast, Int.abs_natCast, ← Int.natCast_natAbs]
          push_cast; ring
        rw [habs]
        have hprod : Q.piNum ⟨v, hv⟩ * (Q.fNum ⟨v, hv⟩ ⟨j, hj⟩).natAbs * Q.scaleDem ≤
            Q.fMaxNum * Q.qolU := by
          have hDf := h.D_f_pos
          calc Q.piNum ⟨v, hv⟩ * (Q.fNum ⟨v, hv⟩ ⟨j, hj⟩).natAbs * Q.scaleDem
              ≤ Q.D_π * Q.fMaxNum * Q.scaleDem :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hpi_le hf_le)
            _ ≤ Q.D_π * Q.fMaxNum * (Q.D_f * Q.scaleDem) :=
                Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hDf)
            _ = Q.fMaxNum * ((Q.D_π * Q.D_f) * Q.scaleDem) := by ring
            _ = Q.fMaxNum * Q.qolU := by rw [← Q.qolU_eq_dem]
        exact_mod_cast hprod
      have hmax_nn : (0 : ℤ) ≤ if a.val % 2 = 0 then max 0 pf else max 0 (-pf) := by
        split_ifs <;> exact le_max_left _ _
      have hmax_le : (if a.val % 2 = 0 then max 0 pf else max 0 (-pf)) ≤
          (Q.fMaxNum : ℤ) * (Q.qolU : ℤ) := by
        split_ifs
        · exact max_le (by positivity) ((le_abs_self pf).trans hpf_abs)
        · exact max_le (by positivity) ((neg_le_abs pf).trans hpf_abs)
      have hst_lt : (Q.qolU : ℤ) + (if a.val % 2 = 0 then max 0 pf else max 0 (-pf)) <
          (Q.boxM : ℤ) * (Q.qolU : ℤ) := by
        have h4 : ((1 + Q.fMaxNum : ℕ) : ℤ) * (Q.qolU : ℤ) < (Q.boxM : ℤ) * (Q.qolU : ℤ) := by
          apply mul_lt_mul_of_pos_right _ (by exact_mod_cast hU_pos)
          exact_mod_cast (show 1 + Q.fMaxNum < Q.boxM by omega)
        push_cast at h4; linarith
      refine ⟨by dsimp only; omega, hst_lt, by simp, ?_⟩
      dsimp only
      rw [abs_of_nonneg (by positivity)]
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU_M) (by positivity)
    · rw [dif_neg ha1]
      -- `a_E±` and `a_d±` routing arcs (`(0, U, M * U)`)
      refine ⟨by dsimp only; exact_mod_cast hU_pos, ?_, by simp, ?_⟩
      · dsimp only
        have : (1 : ℤ) * (Q.qolU : ℤ) < (Q.boxM : ℤ) * (Q.qolU : ℤ) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast (show 1 < Q.boxM by omega)) (by exact_mod_cast hU_pos)
        linarith
      · dsimp only; rw [abs_of_nonneg (by positivity)]
        rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU_M) (by positivity)
  · rw [dif_neg haH]
    split_ifs with haSub hb1 hb2 hr0 hr1 hr2 <;> dsimp only
    · -- `r_fix` segments
      have hpos : 0 < Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) := by
        have hn : 0 < Q.n := by have := h.n_ge2; omega
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn h.ε₀Num_pos) h.U_c_pos) (Nat.succ_pos _)
      have h1 : Q.fixLoDℓ < Q.fixStDℓ := by
        unfold fixLoDℓ fixStDℓ
        have : 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            2 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        omega
      have h2 : Q.fixStDℓ < Q.fixHiDℓ := by
        unfold fixStDℓ fixHiDℓ
        have : 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            2 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        have : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            4 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        omega
      have hhi : Q.fixHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold fixHiDℓ Dℓ
        have h4 : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
          have hε : 4 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
          calc 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
              = (4 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
            _ ≤ (16 * Q.ε₀Den) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := Nat.mul_le_mul_right _ hε
            _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
        have h2D : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
            4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
        exact h2D.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ (by omega)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi
    · -- `e_gate` segments
      have hmIn0 : 0 < Q.mIn := by
        by_contra h0; push Not at h0
        have : Q.mIn = 0 := by omega
        simp [nEdgeArcs, this] at hb2; omega
      let idx : Fin Q.mIn := ⟨((a.val - Q.qolK - Q.nPiArcs) / 2) % Q.mIn, Nat.mod_lt _ hmIn0⟩
      let e := Q.actEdge idx
      have hce_pos : 1 ≤ Q.hCirc e := (h.hCirc_pos e (h.actEdge_intra idx)).1
      have hce_le : Q.hCirc e ≤ Q.hCircSum :=
        Finset.single_le_sum (f := Q.hCirc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hcf_pos : 1 ≤ Q.cEFinNum e := by
        unfold cEFinNum cInfNum; split_ifs with h0
        · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        · exact Nat.pos_of_ne_zero h0
      have hcf_le : Q.cEFinNum e ≤ Q.cInfNum := by
        unfold cEFinNum cInfNum; split_ifs
        · exact le_rfl
        · have h1 : Q.cENum e ≤ Q.cMax :=
            le_trans (Finset.le_sup (f := Q.cENum) (Finset.mem_univ _)) (le_max_right _ _)
          exact (by omega : Q.cENum e ≤ Q.cMax + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h1 : Q.edgeLoDℓ e < Q.edgeStDℓ e := by
        unfold edgeLoDℓ edgeStDℓ
        have hε : 2 * Q.ε₀Num < 8 * Q.ε₀Den := by have := h.ε₀_le; have := h.ε₀Num_pos; omega
        have hnc : 0 < Q.n * Q.hCirc e := Nat.mul_pos (by have := h.n_ge2; omega) hce_pos
        calc 2 * Q.n * Q.ε₀Num * Q.hCirc e = (2 * Q.ε₀Num) * (Q.n * Q.hCirc e) := by ring
          _ < (8 * Q.ε₀Den) * (Q.n * Q.hCirc e) := Nat.mul_lt_mul_of_pos_right hε hnc
          _ = 8 * Q.n * Q.ε₀Den * Q.hCirc e := by ring
      have h2 : Q.edgeStDℓ e < Q.edgeHiDℓ e := by
        unfold edgeStDℓ edgeHiDℓ
        have hn : 0 < Q.n := by have := h.n_ge2; omega
        have h8 : 8 * Q.ε₀Den < 2 * (8 * Q.ε₀Den + Q.ε₀Num) := by have := h.ε₀Den_pos; omega
        have h1' : 8 * Q.n * Q.ε₀Den < 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) := by
          calc 8 * Q.n * Q.ε₀Den = (8 * Q.ε₀Den) * Q.n := by ring
            _ < (2 * (8 * Q.ε₀Den + Q.ε₀Num)) * Q.n := Nat.mul_lt_mul_of_pos_right h8 hn
            _ = 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) := by ring
        calc 8 * Q.n * Q.ε₀Den * Q.hCirc e
            < (2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num)) * Q.hCirc e :=
              Nat.mul_lt_mul_of_pos_right h1' hce_pos
          _ ≤ 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cEFinNum e :=
              Nat.le_mul_of_pos_right _ hcf_pos
      have hhi : Q.edgeHiDℓ e ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold edgeHiDℓ Dℓ
        have hcoef : 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) ≤ 2 * (16 * Q.n * Q.ε₀Den * Q.U_c) := by
          have hε : 8 * Q.ε₀Den + Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
          calc 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num)
              ≤ 2 * Q.n * (16 * Q.ε₀Den) := Nat.mul_le_mul_left _ hε
            _ = 2 * (16 * Q.n * Q.ε₀Den) := by ring
            _ ≤ 2 * (16 * Q.n * Q.ε₀Den * Q.U_c) :=
                Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ h.U_c_pos)
        calc 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cEFinNum e
            ≤ (2 * (16 * Q.n * Q.ε₀Den * Q.U_c)) * (Q.hCircSum + 1) * Q.cInfNum :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoef) hcf_le
          _ = (2 * Q.cInfNum) * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by ring
          _ ≤ (2 * Q.cInfNum + 2) * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        exact h_hi_bound _ ((h1.le.trans h2.le).trans hhi)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi
    · -- `r_d(v)` segments
      have hbase_pos : 0 < Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) :=
        Nat.mul_pos (Nat.mul_pos h.ε₀Den_pos h.U_c_pos) (Nat.succ_pos _)
      have h1 : Q.dArcLoDℓ < Q.dArcStDℓ := by
        unfold dArcStDℓ
        have : 0 < 8 * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
          calc 0 < 8 * (Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := Nat.mul_pos (by omega) hbase_pos
            _ = 8 * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
        omega
      have h2 : Q.dArcStDℓ < Q.dArcHiDℓ := by
        unfold dArcStDℓ dArcHiDℓ Dℓ
        have h8 : 8 < 16 * Q.n := by have := h.n_ge2; omega
        have hlt : 8 * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) <
            16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
          calc 8 * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)
              = 8 * (Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by ring
            _ < (16 * Q.n) * (Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) :=
                Nat.mul_lt_mul_of_pos_right h8 hbase_pos
            _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
        omega
      have hhi : Q.dArcHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold dArcHiDℓ dArcLoDℓ Dℓ
        have h1 : 2 * Q.ε₀Num ≤ 16 * Q.n * Q.ε₀Den := by
          have hε : 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
          have hn : 1 ≤ Q.n := by have := h.n_ge2; omega
          calc 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := hε
            _ = 16 * 1 * Q.ε₀Den := by ring
            _ ≤ 16 * Q.n * Q.ε₀Den := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hn)
        have hle : 2 * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        have h2D : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
            2 * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
        exact h2D.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ (by omega)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi
    · -- `r_fix_ret`
      have hpos : 0 < Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := h.n_ge2; omega) h.ε₀Num_pos) h.U_c_pos)
          (Nat.succ_pos _)
      have h1 : Q.fixLoDℓ < Q.fixStDℓ := by
        unfold fixLoDℓ fixStDℓ
        have : 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            2 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        omega
      have h2 : Q.fixStDℓ < Q.fixHiDℓ := by
        unfold fixStDℓ fixHiDℓ
        have : 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            2 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        have : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            4 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        omega
      have hhi : Q.fixHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold fixHiDℓ Dℓ
        have hε : 4 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
        have h4 : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
          calc 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
              = (4 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
            _ ≤ (16 * Q.ε₀Den) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := Nat.mul_le_mul_right _ hε
            _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
        have h2D : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
            4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
        exact h2D.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ (by omega)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi
    · -- `r_slack`
      have hnu : 0 < Q.n * Q.U_c * (Q.hCircSum + 1) :=
        Nat.mul_pos (Nat.mul_pos (by have := h.n_ge2; omega) h.U_c_pos) (Nat.succ_pos _)
      have h1 : Q.slackLoDℓ < Q.slackStDℓ := by
        unfold slackLoDℓ slackStDℓ
        have hε : 2 * Q.ε₀Num < 8 * Q.ε₀Den + Q.ε₀Num := by
          have := h.ε₀_le; have := h.ε₀Num_pos; omega
        calc 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
            = (2 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
          _ < (8 * Q.ε₀Den + Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) :=
              Nat.mul_lt_mul_of_pos_right hε hnu
          _ = 8 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
              Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) := by ring
      have h2 : Q.slackStDℓ < Q.slackHiDℓ := by
        unfold slackStDℓ slackHiDℓ slackLoDℓ Dℓ
        have hε : 8 * Q.ε₀Den + Q.ε₀Num < 16 * Q.ε₀Den + 2 * Q.ε₀Num := by
          have := h.ε₀Den_pos; have := h.ε₀Num_pos; omega
        calc 8 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
              Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
            = (8 * Q.ε₀Den + Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
          _ < (16 * Q.ε₀Den + 2 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) :=
              Nat.mul_lt_mul_of_pos_right hε hnu
          _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
              2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) := by ring
      have hhi : Q.slackHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold slackHiDℓ slackLoDℓ Dℓ
        have hε : 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
        have hle : 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
          calc 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
              = (2 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
            _ ≤ (16 * Q.ε₀Den) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := Nat.mul_le_mul_right _ hε
            _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
        have h2D : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
            2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
        exact h2D.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ (by omega)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi
    · -- `r_ret`
      have hpos : 0 < Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := h.n_ge2; omega) h.ε₀Num_pos) h.U_c_pos)
          (Nat.succ_pos _)
      have h1 : Q.retLoDℓ < Q.retStDℓ := by
        unfold retLoDℓ retStDℓ
        have : 2 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            2 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        have : 3 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            3 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        omega
      have h2 : Q.retStDℓ < Q.retHiDℓ := by
        unfold retStDℓ retHiDℓ
        have : 3 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            3 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        have : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) =
            4 * (Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)) := by ring
        omega
      have hhi : Q.retHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold retHiDℓ Dℓ
        have hε : 4 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
        have h4 : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
          calc 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
              = (4 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
            _ ≤ (16 * Q.ε₀Den) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := Nat.mul_le_mul_right _ hε
            _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
        have h2D : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
            4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
            2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
        exact h2D.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ (by omega)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi
    · -- `gate(i)`
      have hi : a.val - 2 * Q.qolK - 3 < Q.nAct := by have ha := a.isLt; unfold qolM at ha; omega
      let v := Q.actVert ⟨a.val - 2 * Q.qolK - 3, hi⟩
      have hv_pos : 1 ≤ Q.hCircOut v := h.actVert_pos _
      have hv_le : Q.hCircOut v ≤ Q.hCircSum := h.hCircOut_le_sum v
      have hcf_pos : 1 ≤ Q.cVFinNum v := by
        unfold cVFinNum cInfNum; split_ifs with h0
        · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        · exact Nat.pos_of_ne_zero h0
      have hcf_le : Q.cVFinNum v ≤ Q.cInfNum := by
        unfold cVFinNum cInfNum; split_ifs
        · exact le_rfl
        · have h1 : Q.cVNum v ≤ Q.cMax :=
            le_trans (Finset.le_sup (f := Q.cVNum) (Finset.mem_univ _)) (le_max_left _ _)
          exact (by omega : Q.cVNum v ≤ Q.cMax + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h1 : Q.gateLoDℓ v < Q.gateStDℓ v := by
        unfold gateLoDℓ gateStDℓ
        have hε : 2 * Q.ε₀Num < 8 * Q.ε₀Den := by have := h.ε₀_le; have := h.ε₀Num_pos; omega
        have hnc : 0 < Q.n * Q.hCircOut v := Nat.mul_pos (by have := h.n_ge2; omega) hv_pos
        calc 2 * Q.n * Q.ε₀Num * Q.hCircOut v = (2 * Q.ε₀Num) * (Q.n * Q.hCircOut v) := by ring
          _ < (8 * Q.ε₀Den) * (Q.n * Q.hCircOut v) := Nat.mul_lt_mul_of_pos_right hε hnc
          _ = 8 * Q.n * Q.ε₀Den * Q.hCircOut v := by ring
      have h2 : Q.gateStDℓ v < Q.gateHiDℓ v := by
        unfold gateStDℓ gateHiDℓ
        have hn : 0 < Q.n := by have := h.n_ge2; omega
        have h8 : 8 * Q.ε₀Den < 2 * (8 * Q.ε₀Den + Q.ε₀Num) := by have := h.ε₀Den_pos; omega
        have h1' : 8 * Q.n * Q.ε₀Den < 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) := by
          calc 8 * Q.n * Q.ε₀Den = (8 * Q.ε₀Den) * Q.n := by ring
            _ < (2 * (8 * Q.ε₀Den + Q.ε₀Num)) * Q.n := Nat.mul_lt_mul_of_pos_right h8 hn
            _ = 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) := by ring
        calc 8 * Q.n * Q.ε₀Den * Q.hCircOut v
            < (2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num)) * Q.hCircOut v :=
              Nat.mul_lt_mul_of_pos_right h1' hv_pos
          _ ≤ 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cVFinNum v :=
              Nat.le_mul_of_pos_right _ hcf_pos
      have hhi : Q.gateHiDℓ v ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
        unfold gateHiDℓ Dℓ
        have hcoef : 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) ≤ 2 * (16 * Q.n * Q.ε₀Den * Q.U_c) := by
          have hε : 8 * Q.ε₀Den + Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
          calc 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num)
              ≤ 2 * Q.n * (16 * Q.ε₀Den) := Nat.mul_le_mul_left _ hε
            _ = 2 * (16 * Q.n * Q.ε₀Den) := by ring
            _ ≤ 2 * (16 * Q.n * Q.ε₀Den * Q.U_c) :=
                Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ h.U_c_pos)
        calc 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cVFinNum v
            ≤ (2 * (16 * Q.n * Q.ε₀Den * Q.U_c)) * (Q.hCircSum + 1) * Q.cInfNum :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoef) hcf_le
          _ = (2 * Q.cInfNum) * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by ring
          _ ≤ (2 * Q.cInfNum + 2) * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
      refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast h1) (by exact_mod_cast hsc_pos),
        mul_lt_mul_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hsc_pos), ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        exact h_hi_bound _ ((h1.le.trans h2.le).trans hhi)
      · rw [abs_of_nonneg (by positivity)]; exact h_hi_bound _ hhi

/-! ## 3b. Block & Arc Bijections, Inflow Decomposition, and `toSqOverLinData_valid` -/

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Block index `b ∈ [0, nPiArcs)` for `π`-ground arc `(j, v, dir)`. -/
def bPi (_h : Q.Valid) (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) : Fin Q.qolK :=
  ⟨2 * (j.val * Q.n + v.val) + dir.val, by
    have h1 := mul_add_lt_mul j.isLt v.isLt
    have hK := Q.qolK_eq; have hpi := Q.nPiArcs_eq
    omega⟩

/-- Block index `b ∈ [nPiArcs, nPiArcs + nEdgeArcs)` for intra-SCC edge `(j, idx, dir)`. -/
def bEdge (_h : Q.Valid) (j : Fin Q.k) (idx : Fin Q.mIn) (dir : Fin 2) : Fin Q.qolK :=
  ⟨Q.nPiArcs + 2 * (j.val * Q.mIn + idx.val) + dir.val, by
    have h1 := mul_add_lt_mul j.isLt idx.isLt
    have hK := Q.qolK_eq; have hed := Q.nEdgeArcs_eq
    omega⟩

/-- Block index `b ∈ [nPiArcs + nEdgeArcs, qolK)` for `d`-ground arc `(j, v, dir)`. -/
def bD (_h : Q.Valid) (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) : Fin Q.qolK :=
  ⟨Q.nPiArcs + Q.nEdgeArcs + 2 * (j.val * Q.n + v.val) + dir.val, by
    have h1 := mul_add_lt_mul j.isLt v.isLt
    have hK := Q.qolK_eq; have hda := Q.nDArcs_eq
    omega⟩

/-- Routing arc `a < qolK` for block `b : Fin Q.qolK`. -/
def aNum (b : Fin Q.qolK) : Fin Q.qolM :=
  ⟨b.val, by unfold qolM; omega⟩

/-- Subdivided `r_fix` segment `s : Fin Q.nPiArcs` in `G_sub`. -/
def aFixSeg (s : Fin Q.nPiArcs) : Fin Q.qolM :=
  ⟨Q.qolK + s.val, by have hK := Q.qolK_eq; unfold qolM; omega⟩

/-- Subdivided `e_gate(idx)` segment `s : Fin (2 * Q.k)` in `G_sub`. -/
def aEdgeSeg (idx : Fin Q.mIn) (s : Fin (2 * Q.k)) : Fin Q.qolM :=
  ⟨Q.qolK + Q.nPiArcs + 2 * ((s.val / 2) * Q.mIn + idx.val) + s.val % 2, by
    have hj : s.val / 2 < Q.k := by omega
    have h1 := mul_add_lt_mul hj idx.isLt
    have hK := Q.qolK_eq; have hed := Q.nEdgeArcs_eq
    unfold qolM
    omega⟩

/-- Subdivided `r_d(v)` segment `s : Fin (2 * Q.k)` in `G_sub`. -/
def aDSeg (v : Fin Q.n) (s : Fin (2 * Q.k)) : Fin Q.qolM :=
  ⟨Q.qolK + Q.nPiArcs + Q.nEdgeArcs + 2 * ((s.val / 2) * Q.n + v.val) + s.val % 2, by
    have hj : s.val / 2 < Q.k := by omega
    have h1 := mul_add_lt_mul hj v.isLt
    have hK := Q.qolK_eq; have hda := Q.nDArcs_eq
    unfold qolM
    omega⟩

/-- Uncosted return arc `r_fix_ret : vT0 → vS0`. -/
def aFixRet : Fin Q.qolM := ⟨2 * Q.qolK, by unfold qolM; omega⟩

/-- Uncosted slack arc `r_slack : vSd → vTd`. -/
def aSlack : Fin Q.qolM := ⟨2 * Q.qolK + 1, by unfold qolM; omega⟩

/-- Uncosted return arc `r_ret : vTd → vSd`. -/
def aRet : Fin Q.qolM := ⟨2 * Q.qolK + 2, by unfold qolM; omega⟩

/-- Uncosted vertex-capacity gate arc `gate(i) : vGateIn i → vGateOut i`. -/
def aGate (i : Fin Q.nAct) : Fin Q.qolM := ⟨2 * Q.qolK + 3 + i.val, by unfold qolM; omega⟩

/-- Bijection decomposing `Fin Q.qolK` into `π`-ground, intra-SCC edge, and `d`-ground blocks. -/
def qolKEquiv (h : Q.Valid) :
    ((Fin Q.k × Fin Q.n × Fin 2) ⊕ (Fin Q.k × Fin Q.mIn × Fin 2) ⊕
      (Fin Q.k × Fin Q.n × Fin 2)) ≃ Fin Q.qolK where
  toFun
    | .inl (j, v, dir) => Q.bPi h j v dir
    | .inr (.inl (j, idx, dir)) => Q.bEdge h j idx dir
    | .inr (.inr (j, v, dir)) => Q.bD h j v dir
  invFun b :=
    have hn0 : 0 < Q.n := by have := h.n_ge2; omega
    if h1 : b.val < Q.nPiArcs then
      let q := b.val / 2
      have hq : q < Q.k * Q.n := by have := Q.nPiArcs_eq; omega
      .inl (⟨q / Q.n, (Nat.div_lt_iff_lt_mul hn0).mpr (by linarith)⟩,
            ⟨q % Q.n, Nat.mod_lt _ hn0⟩,
            ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩)
    else if h2 : b.val < Q.nPiArcs + Q.nEdgeArcs then
      let off := b.val - Q.nPiArcs
      have hm0 : 0 < Q.mIn := by
        by_contra hc; push Not at hc
        have : Q.mIn = 0 := by omega
        simp [nEdgeArcs, this] at h2; omega
      let q := off / 2
      have hq : q < Q.k * Q.mIn := by have := Q.nEdgeArcs_eq; omega
      .inr (.inl (⟨q / Q.mIn, (Nat.div_lt_iff_lt_mul hm0).mpr (by linarith)⟩,
                  ⟨q % Q.mIn, Nat.mod_lt _ hm0⟩,
                  ⟨off % 2, Nat.mod_lt _ (by decide)⟩))
    else
      let off := b.val - (Q.nPiArcs + Q.nEdgeArcs)
      let q := off / 2
      have hq : q < Q.k * Q.n := by have hK := Q.qolK_eq; have := Q.nDArcs_eq; omega
      .inr (.inr (⟨q / Q.n, (Nat.div_lt_iff_lt_mul hn0).mpr (by linarith)⟩,
                  ⟨q % Q.n, Nat.mod_lt _ hn0⟩,
                  ⟨off % 2, Nat.mod_lt _ (by decide)⟩))
  left_inv x := by
    have hn0 : 0 < Q.n := by have := h.n_ge2; omega
    rcases x with ⟨j, v, dir⟩ | (⟨j, idx, dir⟩ | ⟨j, v, dir⟩)
    · have h1 : (Q.bPi h j v dir).val < Q.nPiArcs := by
        have := mul_add_lt_mul j.isLt v.isLt; have := Q.nPiArcs_eq; unfold bPi; dsimp only; omega
      simp only [dif_pos h1]
      have hq : (Q.bPi h j v dir).val / 2 = j.val * Q.n + v.val := by
        unfold bPi; dsimp only; omega
      have hdir : (Q.bPi h j v dir).val % 2 = dir.val := by
        unfold bPi; dsimp only; omega
      have hj : (j.val * Q.n + v.val) / Q.n = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hv : (j.val * Q.n + v.val) % Q.n = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      congr 1; apply Prod.ext
      · exact Fin.ext (by dsimp only; rw [hq, hj])
      · apply Prod.ext
        · exact Fin.ext (by dsimp only; rw [hq, hv])
        · exact Fin.ext hdir
    · have hm0 : 0 < Q.mIn := Nat.pos_of_ne_zero (by intro hz; exact Fin.elim0 (hz ▸ idx))
      have h1 : ¬ (Q.bEdge h j idx dir).val < Q.nPiArcs := by unfold bEdge; dsimp only; omega
      have h2 : (Q.bEdge h j idx dir).val < Q.nPiArcs + Q.nEdgeArcs := by
        have := mul_add_lt_mul j.isLt idx.isLt
        have := Q.nEdgeArcs_eq; unfold bEdge; dsimp only; omega
      simp only [dif_neg h1, dif_pos h2]
      have hoff : (Q.bEdge h j idx dir).val - Q.nPiArcs =
          2 * (j.val * Q.mIn + idx.val) + dir.val := by
        unfold bEdge; dsimp only; omega
      have hq : ((Q.bEdge h j idx dir).val - Q.nPiArcs) / 2 = j.val * Q.mIn + idx.val := by
        rw [hoff]; omega
      have hdir : ((Q.bEdge h j idx dir).val - Q.nPiArcs) % 2 = dir.val := by
        rw [hoff]; omega
      have hj : (j.val * Q.mIn + idx.val) / Q.mIn = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
      have hi : (j.val * Q.mIn + idx.val) % Q.mIn = idx.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
      congr 2; apply Prod.ext
      · exact Fin.ext (by dsimp only; rw [hq, hj])
      · apply Prod.ext
        · exact Fin.ext (by dsimp only; rw [hq, hi])
        · exact Fin.ext hdir
    · have h1 : ¬ (Q.bD h j v dir).val < Q.nPiArcs := by unfold bD; dsimp only; omega
      have h2 : ¬ (Q.bD h j v dir).val < Q.nPiArcs + Q.nEdgeArcs := by unfold bD; dsimp only; omega
      simp only [dif_neg h1, dif_neg h2]
      have hoff : (Q.bD h j v dir).val - (Q.nPiArcs + Q.nEdgeArcs) =
          2 * (j.val * Q.n + v.val) + dir.val := by unfold bD; dsimp only; omega
      have hq : ((Q.bD h j v dir).val - (Q.nPiArcs + Q.nEdgeArcs)) / 2 = j.val * Q.n + v.val := by
        rw [hoff]; omega
      have hdir : ((Q.bD h j v dir).val - (Q.nPiArcs + Q.nEdgeArcs)) % 2 = dir.val := by
        rw [hoff]; omega
      have hj : (j.val * Q.n + v.val) / Q.n = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hv : (j.val * Q.n + v.val) % Q.n = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      congr 2; apply Prod.ext
      · exact Fin.ext (by dsimp only; rw [hq, hj])
      · apply Prod.ext
        · exact Fin.ext (by dsimp only; rw [hq, hv])
        · exact Fin.ext hdir
  right_inv b := by
    dsimp only
    split_ifs with h1 h2
    · apply Fin.ext; unfold bPi; dsimp only
      have hdm := Nat.div_add_mod (b.val / 2) Q.n
      rw [Nat.mul_comm] at hdm; omega
    · apply Fin.ext; unfold bEdge; dsimp only
      have hdm := Nat.div_add_mod ((b.val - Q.nPiArcs) / 2) Q.mIn
      rw [Nat.mul_comm] at hdm; omega
    · apply Fin.ext; unfold bD; dsimp only
      have hdm := Nat.div_add_mod ((b.val - (Q.nPiArcs + Q.nEdgeArcs)) / 2) Q.n
      rw [Nat.mul_comm] at hdm; omega

/-- Sum decomposition over `Fin Q.qolK` into `π`-ground, intra-SCC edge, and `d`-ground pairs. -/
theorem Valid.sum_qolK {R : Type*} [AddCommMonoid R] {Q : QOLOracleData} (h : Q.Valid)
    (F : Fin Q.qolK → R) :
    ∑ b : Fin Q.qolK, F b =
      (∑ j : Fin Q.k, ∑ v : Fin Q.n, (F (Q.bPi h j v 0) + F (Q.bPi h j v 1))) +
      (∑ j : Fin Q.k, ∑ idx : Fin Q.mIn, (F (Q.bEdge h j idx 0) + F (Q.bEdge h j idx 1))) +
      (∑ j : Fin Q.k, ∑ v : Fin Q.n, (F (Q.bD h j v 0) + F (Q.bD h j v 1))) := by
  rw [← Equiv.sum_comp (Q.qolKEquiv h) F]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, qolKEquiv,
    Equiv.coe_fn_mk, add_assoc]

/-- Bijection decomposing `Fin Q.qolM` into `H` arcs, `G_sub` subdivided arcs, and uncosted arcs. -/
def qolMEquiv (h : Q.Valid) :
    (Fin Q.qolK ⊕ Fin Q.nPiArcs ⊕ (Fin Q.mIn × Fin (2 * Q.k)) ⊕ (Fin Q.n × Fin (2 * Q.k)) ⊕
      Fin 3 ⊕ Fin Q.nAct) ≃ Fin Q.qolM where
  toFun
    | .inl b => Q.aNum b
    | .inr (.inl s) => Q.aFixSeg s
    | .inr (.inr (.inl (idx, s))) => Q.aEdgeSeg idx s
    | .inr (.inr (.inr (.inl (v, s)))) => Q.aDSeg v s
    | .inr (.inr (.inr (.inr (.inl r)))) =>
        if r.val = 0 then Q.aFixRet else if r.val = 1 then Q.aSlack else Q.aRet
    | .inr (.inr (.inr (.inr (.inr i)))) => Q.aGate i
  invFun a :=
    have hn0 : 0 < Q.n := by have := h.n_ge2; omega
    if hH : a.val < Q.qolK then .inl ⟨a.val, hH⟩
    else if hSub : a.val < 2 * Q.qolK then
      let b := a.val - Q.qolK
      if hb1 : b < Q.nPiArcs then .inr (.inl ⟨b, hb1⟩)
      else if hb2 : b < Q.nPiArcs + Q.nEdgeArcs then
        let off := b - Q.nPiArcs
        have hm0 : 0 < Q.mIn := by
          by_contra hc; push Not at hc
          have : Q.mIn = 0 := by omega
          simp [nEdgeArcs, this] at hb2; omega
        let q := off / 2
        have hq : q < Q.k * Q.mIn := by have := Q.nEdgeArcs_eq; omega
        let j := q / Q.mIn
        have hj : j < Q.k := (Nat.div_lt_iff_lt_mul hm0).mpr (by linarith)
        .inr (.inr (.inl (⟨q % Q.mIn, Nat.mod_lt _ hm0⟩, ⟨2 * j + off % 2, by omega⟩)))
      else
        let off := b - (Q.nPiArcs + Q.nEdgeArcs)
        let q := off / 2
        have hq : q < Q.k * Q.n := by have hK := Q.qolK_eq; have := Q.nDArcs_eq; omega
        let j := q / Q.n
        have hj : j < Q.k := (Nat.div_lt_iff_lt_mul hn0).mpr (by linarith)
        .inr (.inr (.inr (.inl (⟨q % Q.n, Nat.mod_lt _ hn0⟩, ⟨2 * j + off % 2, by omega⟩))))
    else if hr : a.val < 2 * Q.qolK + 3 then
      .inr (.inr (.inr (.inr (.inl ⟨a.val - 2 * Q.qolK, by omega⟩))))
    else
      .inr (.inr (.inr (.inr (.inr ⟨a.val - (2 * Q.qolK + 3), by
        have ha := a.isLt; unfold qolM at ha; omega⟩))))
  left_inv x := by
    have hn0 : 0 < Q.n := by have := h.n_ge2; omega
    rcases x with b | s | ⟨idx, s⟩ | ⟨v, s⟩ | r | i
    · have hH : (Q.aNum b).val < Q.qolK := b.isLt
      simp only [dif_pos hH]; exact congrArg Sum.inl (Fin.ext rfl)
    · have hH : ¬ (Q.aFixSeg s).val < Q.qolK := by unfold aFixSeg; dsimp only; omega
      have hSub : (Q.aFixSeg s).val < 2 * Q.qolK := by
        have hK := Q.qolK_eq; unfold aFixSeg; dsimp only; omega
      have hb1 : (Q.aFixSeg s).val - Q.qolK < Q.nPiArcs := by unfold aFixSeg; dsimp only; omega
      simp only [dif_neg hH, dif_pos hSub, dif_pos hb1]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by unfold aFixSeg; dsimp only; omega))
    · have hm0 : 0 < Q.mIn := Nat.pos_of_ne_zero (by intro hz; exact Fin.elim0 (hz ▸ idx))
      have hH : ¬ (Q.aEdgeSeg idx s).val < Q.qolK := by unfold aEdgeSeg; dsimp only; omega
      have hSub : (Q.aEdgeSeg idx s).val < 2 * Q.qolK := by
        have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
        have hK := Q.qolK_eq; have := Q.nEdgeArcs_eq; unfold aEdgeSeg; dsimp only; omega
      have hb1 : ¬ (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs := by unfold aEdgeSeg; dsimp only; omega
      have hb2 : (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
        have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
        have := Q.nEdgeArcs_eq; unfold aEdgeSeg; dsimp only; omega
      simp only [dif_neg hH, dif_pos hSub, dif_neg hb1, dif_pos hb2]
      have hoff : (Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs =
          2 * ((s.val / 2) * Q.mIn + idx.val) + s.val % 2 := by unfold aEdgeSeg; dsimp only; omega
      have hq : ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) / 2 = (s.val / 2) * Q.mIn + idx.val := by
        rw [hoff]; omega
      have hdir : ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) % 2 = s.val % 2 := by
        rw [hoff]; omega
      have hj : ((s.val / 2) * Q.mIn + idx.val) / Q.mIn = s.val / 2 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
      have hi : ((s.val / 2) * Q.mIn + idx.val) % Q.mIn = idx.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
      congr 3; apply Prod.ext
      · exact Fin.ext (by dsimp only; rw [hq, hi])
      · exact Fin.ext (by
          change 2 * (((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) / 2 / Q.mIn) +
            ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) % 2 = s.val
          rw [hq, hj, hdir]; omega)
    · have hH : ¬ (Q.aDSeg v s).val < Q.qolK := by unfold aDSeg; dsimp only; omega
      have hSub : (Q.aDSeg v s).val < 2 * Q.qolK := by
        have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) v.isLt
        have hK := Q.qolK_eq; have := Q.nDArcs_eq; unfold aDSeg; dsimp only; omega
      have hb1 : ¬ (Q.aDSeg v s).val - Q.qolK < Q.nPiArcs := by unfold aDSeg; dsimp only; omega
      have hb2 : ¬ (Q.aDSeg v s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
        unfold aDSeg; dsimp only; omega
      simp only [dif_neg hH, dif_pos hSub, dif_neg hb1, dif_neg hb2]
      have hoff : (Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs) =
          2 * ((s.val / 2) * Q.n + v.val) + s.val % 2 := by unfold aDSeg; dsimp only; omega
      have hq : ((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 =
          (s.val / 2) * Q.n + v.val := by rw [hoff]; omega
      have hdir : ((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) % 2 = s.val % 2 := by
        rw [hoff]; omega
      have hj : ((s.val / 2) * Q.n + v.val) / Q.n = s.val / 2 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hv : ((s.val / 2) * Q.n + v.val) % Q.n = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      congr 4; apply Prod.ext
      · exact Fin.ext (by dsimp only; rw [hq, hv])
      · exact Fin.ext (by
          change 2 * (((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 / Q.n) +
            ((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) % 2 = s.val
          rw [hq, hj, hdir]; omega)
    · fin_cases r
      · dsimp only; simp only [↓reduceIte]
        have h1 : ¬ (Q.aFixRet).val < Q.qolK := by unfold aFixRet; dsimp only; omega
        have h2 : ¬ (Q.aFixRet).val < 2 * Q.qolK := by unfold aFixRet; dsimp only; omega
        have h3 : (Q.aFixRet).val < 2 * Q.qolK + 3 := by unfold aFixRet; dsimp only; omega
        simp only [dif_neg h1, dif_neg h2, dif_pos h3]
        congr 5; exact Fin.ext (by unfold aFixRet; dsimp only; omega)
      · dsimp only; simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
        have h1 : ¬ (Q.aSlack).val < Q.qolK := by unfold aSlack; dsimp only; omega
        have h2 : ¬ (Q.aSlack).val < 2 * Q.qolK := by unfold aSlack; dsimp only; omega
        have h3 : (Q.aSlack).val < 2 * Q.qolK + 3 := by unfold aSlack; dsimp only; omega
        simp only [dif_neg h1, dif_neg h2, dif_pos h3]
        congr 5; exact Fin.ext (by unfold aSlack; dsimp only; omega)
      · dsimp only; simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
        have h1 : ¬ (Q.aRet).val < Q.qolK := by unfold aRet; dsimp only; omega
        have h2 : ¬ (Q.aRet).val < 2 * Q.qolK := by unfold aRet; dsimp only; omega
        have h3 : (Q.aRet).val < 2 * Q.qolK + 3 := by unfold aRet; dsimp only; omega
        simp only [dif_neg h1, dif_neg h2, dif_pos h3]
        congr 5; exact Fin.ext (by unfold aRet; dsimp only; omega)
    · have h1 : ¬ (Q.aGate i).val < Q.qolK := by unfold aGate; dsimp only; omega
      have h2 : ¬ (Q.aGate i).val < 2 * Q.qolK := by unfold aGate; dsimp only; omega
      have h3 : ¬ (Q.aGate i).val < 2 * Q.qolK + 3 := by unfold aGate; dsimp only; omega
      simp only [dif_neg h1, dif_neg h2, dif_neg h3]
      congr 5; exact Fin.ext (by unfold aGate; dsimp only; omega)
  right_inv a := by
    dsimp only
    split_ifs with hH hSub hb1 hb2 hr
    · exact Fin.ext rfl
    · apply Fin.ext; unfold aFixSeg; dsimp only; omega
    · apply Fin.ext; unfold aEdgeSeg; dsimp only
      have hdm := Nat.div_add_mod ((a.val - Q.qolK - Q.nPiArcs) / 2) Q.mIn
      rw [Nat.mul_comm] at hdm
      have hdiv : (2 * ((a.val - Q.qolK - Q.nPiArcs) / 2 / Q.mIn) +
          (a.val - Q.qolK - Q.nPiArcs) % 2) / 2 = (a.val - Q.qolK - Q.nPiArcs) / 2 / Q.mIn := by
        omega
      have hmod : (2 * ((a.val - Q.qolK - Q.nPiArcs) / 2 / Q.mIn) +
          (a.val - Q.qolK - Q.nPiArcs) % 2) % 2 = (a.val - Q.qolK - Q.nPiArcs) % 2 := by
        omega
      rw [hdiv, hmod]; omega
    · apply Fin.ext; unfold aDSeg; dsimp only
      have hdm := Nat.div_add_mod ((a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2) Q.n
      rw [Nat.mul_comm] at hdm
      have hdiv : (2 * ((a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 / Q.n) +
          (a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) % 2) / 2 =
          (a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 / Q.n := by omega
      have hmod : (2 * ((a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 / Q.n) +
          (a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) % 2) % 2 =
          (a.val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) % 2 := by omega
      rw [hdiv, hmod]; omega
    · apply Fin.ext; dsimp only
      split_ifs with hr0 hr1
      · unfold aFixRet; dsimp only; omega
      · unfold aSlack; dsimp only; omega
      · unfold aRet; dsimp only; omega
    · apply Fin.ext; unfold aGate; dsimp only; omega

/-- Sum decomposition over `Fin Q.qolM` into `H` arcs and all `G_sub` arc families. -/
theorem Valid.sum_qolM {R : Type*} [AddCommMonoid R] {Q : QOLOracleData} (h : Q.Valid)
    (F : Fin Q.qolM → R) :
    ∑ a : Fin Q.qolM, F a =
      (∑ b : Fin Q.qolK, F (Q.aNum b)) +
      (∑ s : Fin Q.nPiArcs, F (Q.aFixSeg s)) +
      (∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), F (Q.aEdgeSeg idx s)) +
      (∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), F (Q.aDSeg v s)) +
      (F Q.aFixRet + F Q.aSlack + F Q.aRet + ∑ i : Fin Q.nAct, F (Q.aGate i)) := by
  rw [← Equiv.sum_comp (Q.qolMEquiv h) F]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, qolMEquiv,
    Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    if_neg (by decide : ¬ (1 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0),
    if_neg (by decide : ¬ (2 : ℕ) = 1)]
  ac_rfl

-- Exact endpoint evaluation lemmas on each arc family:

theorem Valid.endpoints_aPi {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    ((Q.qolArcEndpoints h (Q.aNum (Q.bPi h j v dir))).1.val =
      if dir.val = 0 then Q.vH j.val v.val else Q.rH j.val) ∧
    ((Q.qolArcEndpoints h (Q.aNum (Q.bPi h j v dir))).2.val =
      if dir.val = 0 then Q.rH j.val else Q.vH j.val v.val) := by
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have h1 : (Q.aNum (Q.bPi h j v dir)).val < Q.nPiArcs := by
    have := mul_add_lt_mul j.isLt v.isLt; have := Q.nPiArcs_eq; unfold aNum bPi; dsimp only; omega
  have hH : (Q.aNum (Q.bPi h j v dir)).val < Q.qolK := (Q.bPi h j v dir).isLt
  have hq : (Q.aNum (Q.bPi h j v dir)).val / 2 = j.val * Q.n + v.val := by
    unfold aNum bPi; dsimp only; omega
  have hdir : (Q.aNum (Q.bPi h j v dir)).val % 2 = dir.val := by
    unfold aNum bPi; dsimp only; omega
  have hj : (j.val * Q.n + v.val) / Q.n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hv : (j.val * Q.n + v.val) % Q.n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  unfold qolArcEndpoints
  simp only [dif_pos hH, dif_pos h1, hq, hdir, hj, hv]
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem Valid.endpoints_aEdge {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (idx : Fin Q.mIn) (dir : Fin 2) :
    ((Q.qolArcEndpoints h (Q.aNum (Q.bEdge h j idx dir))).1.val =
      if dir.val = 0 then Q.vH j.val (Q.tail (Q.actEdge idx)).val
      else Q.vH j.val (Q.head (Q.actEdge idx)).val) ∧
    ((Q.qolArcEndpoints h (Q.aNum (Q.bEdge h j idx dir))).2.val =
      if dir.val = 0 then Q.vH j.val (Q.head (Q.actEdge idx)).val
      else Q.vH j.val (Q.tail (Q.actEdge idx)).val) := by
  have hm0 : 0 < Q.mIn := Nat.pos_of_ne_zero (by intro hz; exact Fin.elim0 (hz ▸ idx))
  have hH : (Q.aNum (Q.bEdge h j idx dir)).val < Q.qolK := (Q.bEdge h j idx dir).isLt
  have h1 : ¬ (Q.aNum (Q.bEdge h j idx dir)).val < Q.nPiArcs := by
    unfold aNum bEdge; dsimp only; omega
  have h2 : (Q.aNum (Q.bEdge h j idx dir)).val < Q.nPiArcs + Q.nEdgeArcs := by
    have := mul_add_lt_mul j.isLt idx.isLt
    have := Q.nEdgeArcs_eq; unfold aNum bEdge; dsimp only; omega
  have hoff : (Q.aNum (Q.bEdge h j idx dir)).val - Q.nPiArcs =
      2 * (j.val * Q.mIn + idx.val) + dir.val := by unfold aNum bEdge; dsimp only; omega
  have hq : ((Q.aNum (Q.bEdge h j idx dir)).val - Q.nPiArcs) / 2 = j.val * Q.mIn + idx.val := by
    rw [hoff]; omega
  have hdir : ((Q.aNum (Q.bEdge h j idx dir)).val - Q.nPiArcs) % 2 = dir.val := by
    rw [hoff]; omega
  have hj : (j.val * Q.mIn + idx.val) / Q.mIn = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
  have hi : (j.val * Q.mIn + idx.val) % Q.mIn = idx.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
  have hidx_eq : (⟨(j.val * Q.mIn + idx.val) % Q.mIn, Nat.mod_lt _ hm0⟩ : Fin Q.mIn) = idx :=
    Fin.ext hi
  unfold qolArcEndpoints
  simp only [dif_pos hH, dif_neg h1, dif_pos h2, hq, hdir, hj, hidx_eq]
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem Valid.endpoints_aD {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    ((Q.qolArcEndpoints h (Q.aNum (Q.bD h j v dir))).1.val =
      if dir.val = 0 then Q.vH j.val v.val else Q.rH j.val) ∧
    ((Q.qolArcEndpoints h (Q.aNum (Q.bD h j v dir))).2.val =
      if dir.val = 0 then Q.rH j.val else Q.vH j.val v.val) := by
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have hH : (Q.aNum (Q.bD h j v dir)).val < Q.qolK := (Q.bD h j v dir).isLt
  have h1 : ¬ (Q.aNum (Q.bD h j v dir)).val < Q.nPiArcs := by unfold aNum bD; dsimp only; omega
  have h2 : ¬ (Q.aNum (Q.bD h j v dir)).val < Q.nPiArcs + Q.nEdgeArcs := by
    unfold aNum bD; dsimp only; omega
  have hoff : (Q.aNum (Q.bD h j v dir)).val - (Q.nPiArcs + Q.nEdgeArcs) =
      2 * (j.val * Q.n + v.val) + dir.val := by unfold aNum bD; dsimp only; omega
  have hq : ((Q.aNum (Q.bD h j v dir)).val - (Q.nPiArcs + Q.nEdgeArcs)) / 2 =
      j.val * Q.n + v.val := by rw [hoff]; omega
  have hdir : ((Q.aNum (Q.bD h j v dir)).val - (Q.nPiArcs + Q.nEdgeArcs)) % 2 = dir.val := by
    rw [hoff]; omega
  have hj : (j.val * Q.n + v.val) / Q.n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hv : (j.val * Q.n + v.val) % Q.n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  unfold qolArcEndpoints
  simp only [dif_pos hH, dif_neg h1, dif_neg h2, hq, hdir, hj, hv]
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem Valid.endpoints_aFixSeg {Q : QOLOracleData} (h : Q.Valid) (s : Fin Q.nPiArcs) :
    (Q.qolArcEndpoints h (Q.aFixSeg s)).1.val =
      (if s.val = 0 then Q.vS0 else Q.vFixInt (s.val - 1)) ∧
    (Q.qolArcEndpoints h (Q.aFixSeg s)).2.val =
      (if s.val + 1 = Q.nPiArcs then Q.vT0 else Q.vFixInt s.val) := by
  have hH : ¬ (Q.aFixSeg s).val < Q.qolK := by unfold aFixSeg; dsimp only; omega
  have hSub : (Q.aFixSeg s).val < 2 * Q.qolK := by
    have hK := Q.qolK_eq; unfold aFixSeg; dsimp only; omega
  have hb : (Q.aFixSeg s).val - Q.qolK = s.val := by unfold aFixSeg; dsimp only; omega
  have hb1 : (Q.aFixSeg s).val - Q.qolK < Q.nPiArcs := by rw [hb]; exact s.isLt
  unfold qolArcEndpoints
  simp only [dif_neg hH, dif_pos hSub, hb, dif_pos s.isLt, and_self]

theorem Valid.endpoints_aEdgeSeg {Q : QOLOracleData} (h : Q.Valid)
    (idx : Fin Q.mIn) (s : Fin (2 * Q.k)) :
    (Q.qolArcEndpoints h (Q.aEdgeSeg idx s)).1.val =
      (if s.val = 0 then Q.vGateOut (Q.vertIdx (Q.tail (Q.actEdge idx)))
       else Q.vEdgeInt idx.val (s.val - 1)) ∧
    (Q.qolArcEndpoints h (Q.aEdgeSeg idx s)).2.val =
      (if s.val + 1 = 2 * Q.k then Q.vGateIn (Q.vertIdx (Q.head (Q.actEdge idx)))
       else Q.vEdgeInt idx.val s.val) := by
  have hm0 : 0 < Q.mIn := Nat.pos_of_ne_zero (by intro hz; exact Fin.elim0 (hz ▸ idx))
  have hH : ¬ (Q.aEdgeSeg idx s).val < Q.qolK := by unfold aEdgeSeg; dsimp only; omega
  have hSub : (Q.aEdgeSeg idx s).val < 2 * Q.qolK := by
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
    have hK := Q.qolK_eq; have := Q.nEdgeArcs_eq; unfold aEdgeSeg; dsimp only; omega
  have hb1 : ¬ (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs := by unfold aEdgeSeg; dsimp only; omega
  have hb2 : (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
    have := Q.nEdgeArcs_eq; unfold aEdgeSeg; dsimp only; omega
  have hoff : (Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs =
      2 * ((s.val / 2) * Q.mIn + idx.val) + s.val % 2 := by unfold aEdgeSeg; dsimp only; omega
  have hq : ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) / 2 = (s.val / 2) * Q.mIn + idx.val := by
    rw [hoff]; omega
  have hdir : ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) % 2 = s.val % 2 := by
    rw [hoff]; omega
  have hj : ((s.val / 2) * Q.mIn + idx.val) / Q.mIn = s.val / 2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
  have hi : ((s.val / 2) * Q.mIn + idx.val) % Q.mIn = idx.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
  have hs : 2 * (s.val / 2) + s.val % 2 = s.val := by omega
  have hidx_eq : (⟨((s.val / 2) * Q.mIn + idx.val) % Q.mIn, Nat.mod_lt _ hm0⟩ : Fin Q.mIn) = idx :=
    Fin.ext hi
  unfold qolArcEndpoints
  simp only [dif_neg hH, dif_pos hSub, dif_neg hb1, dif_pos hb2, hq, hdir, hj, hi, hs, and_self]

theorem Valid.endpoints_aDSeg {Q : QOLOracleData} (h : Q.Valid)
    (v : Fin Q.n) (s : Fin (2 * Q.k)) :
    (Q.qolArcEndpoints h (Q.aDSeg v s)).1.val =
      (if s.val = 0 then Q.vSd else Q.vDInt v.val (s.val - 1)) ∧
    (Q.qolArcEndpoints h (Q.aDSeg v s)).2.val =
      (if s.val + 1 = 2 * Q.k then Q.vTd else Q.vDInt v.val s.val) := by
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have hH : ¬ (Q.aDSeg v s).val < Q.qolK := by unfold aDSeg; dsimp only; omega
  have hSub : (Q.aDSeg v s).val < 2 * Q.qolK := by
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) v.isLt
    have hK := Q.qolK_eq; have := Q.nDArcs_eq; unfold aDSeg; dsimp only; omega
  have hb1 : ¬ (Q.aDSeg v s).val - Q.qolK < Q.nPiArcs := by unfold aDSeg; dsimp only; omega
  have hb2 : ¬ (Q.aDSeg v s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
    unfold aDSeg; dsimp only; omega
  have hoff : (Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs) =
      2 * ((s.val / 2) * Q.n + v.val) + s.val % 2 := by unfold aDSeg; dsimp only; omega
  have hq : ((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 =
      (s.val / 2) * Q.n + v.val := by rw [hoff]; omega
  have hdir : ((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) % 2 = s.val % 2 := by
    rw [hoff]; omega
  have hj : ((s.val / 2) * Q.n + v.val) / Q.n = s.val / 2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hv : ((s.val / 2) * Q.n + v.val) % Q.n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hs : 2 * (s.val / 2) + s.val % 2 = s.val := by omega
  unfold qolArcEndpoints
  simp only [dif_neg hH, dif_pos hSub, dif_neg hb1, dif_neg hb2, hq, hdir, hj, hv, hs, and_self]

theorem Valid.endpoints_aFixRet {Q : QOLOracleData} (h : Q.Valid) :
    (Q.qolArcEndpoints h Q.aFixRet).1.val = Q.vT0 ∧
    (Q.qolArcEndpoints h Q.aFixRet).2.val = Q.vS0 := by
  have h1 : ¬ Q.aFixRet.val < Q.qolK := by unfold aFixRet; dsimp only; omega
  have h2 : ¬ Q.aFixRet.val < 2 * Q.qolK := by unfold aFixRet; dsimp only; omega
  have hr : Q.aFixRet.val - 2 * Q.qolK = 0 := by unfold aFixRet; dsimp only; omega
  unfold qolArcEndpoints; simp only [dif_neg h1, dif_neg h2, hr, ↓reduceDIte, and_self]

theorem Valid.endpoints_aSlack {Q : QOLOracleData} (h : Q.Valid) :
    (Q.qolArcEndpoints h Q.aSlack).1.val = Q.vSd ∧
    (Q.qolArcEndpoints h Q.aSlack).2.val = Q.vTd := by
  have h1 : ¬ Q.aSlack.val < Q.qolK := by unfold aSlack; dsimp only; omega
  have h2 : ¬ Q.aSlack.val < 2 * Q.qolK := by unfold aSlack; dsimp only; omega
  have hr : Q.aSlack.val - 2 * Q.qolK = 1 := by unfold aSlack; dsimp only; omega
  unfold qolArcEndpoints
  simp only [dif_neg h1, dif_neg h2, hr, dif_neg (by decide : ¬ (1 : ℕ) = 0), ↓reduceDIte, and_self]

theorem Valid.endpoints_aRet {Q : QOLOracleData} (h : Q.Valid) :
    (Q.qolArcEndpoints h Q.aRet).1.val = Q.vTd ∧
    (Q.qolArcEndpoints h Q.aRet).2.val = Q.vSd := by
  have h1 : ¬ Q.aRet.val < Q.qolK := by unfold aRet; dsimp only; omega
  have h2 : ¬ Q.aRet.val < 2 * Q.qolK := by unfold aRet; dsimp only; omega
  have hr : Q.aRet.val - 2 * Q.qolK = 2 := by unfold aRet; dsimp only; omega
  unfold qolArcEndpoints
  simp only [dif_neg h1, dif_neg h2, hr, dif_neg (by decide : ¬ (2 : ℕ) = 0),
    dif_neg (by decide : ¬ (2 : ℕ) = 1), ↓reduceDIte, and_self]

theorem Valid.endpoints_aGate {Q : QOLOracleData} (h : Q.Valid) (i : Fin Q.nAct) :
    (Q.qolArcEndpoints h (Q.aGate i)).1.val = Q.vGateIn i.val ∧
    (Q.qolArcEndpoints h (Q.aGate i)).2.val = Q.vGateOut i.val := by
  have h1 : ¬ (Q.aGate i).val < Q.qolK := by unfold aGate; dsimp only; omega
  have h2 : ¬ (Q.aGate i).val < 2 * Q.qolK := by unfold aGate; dsimp only; omega
  have hr : (Q.aGate i).val - 2 * Q.qolK = 3 + i.val := by unfold aGate; dsimp only; omega
  have hr0 : ¬ 3 + i.val = 0 := by omega
  have hr1 : ¬ 3 + i.val = 1 := by omega
  have hr2 : ¬ 3 + i.val = 2 := by omega
  have hi : 3 + i.val - 3 = i.val := by omega
  unfold qolArcEndpoints
  simp only [dif_neg h1, dif_neg h2, hr, dif_neg hr0, dif_neg hr1, dif_neg hr2, hi, and_self]

/-- Every `H` arc (`a < qolK`) has both endpoints `< nVertsH`. -/
theorem Valid.endpoints_H_lt {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    (Q.qolArcEndpoints h (Q.aNum b)).1.val < Q.nVertsH ∧
    (Q.qolArcEndpoints h (Q.aNum b)).2.val < Q.nVertsH := by
  have hvH_lt : ∀ (j : Fin Q.k) (v : Fin Q.n), Q.vH j.val v.val < Q.nVertsH := fun j v => by
    unfold vH nVertsH
    have := mul_add_lt_mul j.isLt (Nat.lt_succ_of_lt v.isLt); omega
  have hrH_lt : ∀ (j : Fin Q.k), Q.rH j.val < Q.nVertsH := fun j => by
    unfold rH nVertsH
    have := mul_add_lt_mul j.isLt (Nat.lt_succ_self Q.n); omega
  obtain ⟨x, hx⟩ := (Q.qolKEquiv h).surjective b
  subst hx
  rcases x with ⟨j, v, dir⟩ | (⟨j, idx, dir⟩ | ⟨j, v, dir⟩)
  · have hE := h.endpoints_aPi j v dir
    dsimp only [qolKEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; split_ifs <;> exact ⟨by first | exact hvH_lt _ _ | exact hrH_lt _,
      by first | exact hvH_lt _ _ | exact hrH_lt _⟩
  · have hE := h.endpoints_aEdge j idx dir
    dsimp only [qolKEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; split_ifs <;> exact ⟨hvH_lt _ _, hvH_lt _ _⟩
  · have hE := h.endpoints_aD j v dir
    dsimp only [qolKEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; split_ifs <;> exact ⟨by first | exact hvH_lt _ _ | exact hrH_lt _,
      by first | exact hvH_lt _ _ | exact hrH_lt _⟩

/-- Every `G_sub` arc (`qolK ≤ a`) has both endpoints `≥ nVertsH`. -/
theorem Valid.endpoints_Gsub_ge {Q : QOLOracleData} (h : Q.Valid) (a : Fin Q.qolM)
    (ha : Q.qolK ≤ a.val) :
    Q.nVertsH ≤ (Q.qolArcEndpoints h a).1.val ∧ Q.nVertsH ≤ (Q.qolArcEndpoints h a).2.val := by
  obtain ⟨x, hx⟩ := (Q.qolMEquiv h).surjective a
  subst hx
  rcases x with b | s | ⟨idx, s⟩ | ⟨v, s⟩ | r | i
  · exfalso; have hb := b.isLt; simp only [qolMEquiv, Equiv.coe_fn_mk, aNum] at ha; omega
  · have hE := h.endpoints_aFixSeg s
    dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; split_ifs <;>
      exact ⟨by dsimp only [vS0, vFixInt]; omega, by dsimp only [vT0, vFixInt]; omega⟩
  · have hE := h.endpoints_aEdgeSeg idx s
    dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; split_ifs <;>
      exact ⟨by dsimp only [vGateOut, vEdgeInt]; omega, by dsimp only [vGateIn, vEdgeInt]; omega⟩
  · have hE := h.endpoints_aDSeg v s
    dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; split_ifs <;>
      exact ⟨by dsimp only [vSd, vDInt]; omega, by dsimp only [vTd, vDInt]; omega⟩
  · fin_cases r
    · have hE := h.endpoints_aFixRet; dsimp only [qolMEquiv, Equiv.coe_fn_mk]
      simp only [↓reduceIte]
      rw [hE.1, hE.2]; unfold vT0 vS0; omega
    · have hE := h.endpoints_aSlack; dsimp only [qolMEquiv, Equiv.coe_fn_mk]
      simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
      rw [hE.1, hE.2]; unfold vSd vTd; omega
    · have hE := h.endpoints_aRet; dsimp only [qolMEquiv, Equiv.coe_fn_mk]
      simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      rw [hE.1, hE.2]; unfold vSd vTd; omega
  · have hE := h.endpoints_aGate i; dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    rw [hE.1, hE.2]; unfold vGateIn vGateOut; omega

/-- Helper rewriting `BlockFlow.Digraph.inflow` as a single sum over `Fin m`. -/
theorem inflow_eq_sum_sub {n m : ℕ} {R : Type*} [AddCommGroup R]
    (G : BlockFlow.Digraph n m) (f : Fin m → R) (w : Fin n) :
    G.inflow f w = ∑ a : Fin m, ((if G.head a = w then f a else 0) -
      (if G.tail a = w then f a else 0)) := rfl

/-- Net contribution of an arc `a` at vertex `w` in `(Q.toSqOverLinData h).graph`. -/
private def arcNet {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (w : Fin Q.qolN) (a : Fin Q.qolM) : R :=
  (if (Q.qolArcEndpoints h a).2.val = w.val then f a else 0) -
  (if (Q.qolArcEndpoints h a).1.val = w.val then f a else 0)

theorem Valid.inflow_eq_sum_arcNet {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (w : Fin Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f w = ∑ a : Fin Q.qolM, arcNet h f w a := by
  rw [inflow_eq_sum_sub]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold arcNet toSqOverLinData NetData.graph
  simp only [Fin.ext_iff]

private theorem arcNet_zero_of_ne {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (w : Fin Q.qolN) (a : Fin Q.qolM)
    (h1 : (Q.qolArcEndpoints h a).1.val ≠ w.val)
    (h2 : (Q.qolArcEndpoints h a).2.val ≠ w.val) :
    arcNet h f w a = 0 := by
  unfold arcNet; rw [if_neg h2, if_neg h1, sub_self]

/-- Inflow at `vH j v` (for `j < k, v < n`) depends ONLY on `H` arcs of copy `j`. -/
theorem Valid.inflow_vH {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (j : Fin Q.k) (v : Fin Q.n)
    (hw : Q.vH j.val v.val < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vH j.val v.val, hw⟩ =
      (f (Q.aNum (Q.bPi h j v 1)) - f (Q.aNum (Q.bPi h j v 0))) +
      (∑ idx : Fin Q.mIn,
        ((if Q.head (Q.actEdge idx) = v then
            f (Q.aNum (Q.bEdge h j idx 0)) - f (Q.aNum (Q.bEdge h j idx 1))
          else 0) +
         (if Q.tail (Q.actEdge idx) = v then
            f (Q.aNum (Q.bEdge h j idx 1)) - f (Q.aNum (Q.bEdge h j idx 0))
          else 0))) +
      (f (Q.aNum (Q.bD h j v 1)) - f (Q.aNum (Q.bD h j v 0))) := by
  set w : Fin Q.qolN := ⟨Q.vH j.val v.val, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  have hwH : w.val < Q.nVertsH := by
    unfold w vH nVertsH
    have := mul_add_lt_mul j.isLt (Nat.lt_succ_of_lt v.isLt); omega
  have hGsub0 : ∀ a : Fin Q.qolM, Q.qolK ≤ a.val → arcNet h f w a = 0 := fun a ha => by
    have hge := h.endpoints_Gsub_ge a ha
    exact arcNet_zero_of_ne h f w a (by omega) (by omega)
  have hvH_inj : ∀ (j' : Fin Q.k) (v' : Fin Q.n),
      Q.vH j'.val v'.val = Q.vH j.val v.val ↔ j' = j ∧ v' = v := fun j' v' => by
    constructor
    · intro heq
      unfold vH at heq
      have hdiv := congrArg (· / (Q.n + 1)) heq
      have hmod := congrArg (· % (Q.n + 1)) heq
      have h1 : (j'.val * (Q.n + 1) + v'.val) / (Q.n + 1) = j'.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos Q.n),
          Nat.div_eq_of_lt (Nat.lt_succ_of_lt v'.isLt), Nat.add_zero]
      have h2 : (j.val * (Q.n + 1) + v.val) / (Q.n + 1) = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos Q.n),
          Nat.div_eq_of_lt (Nat.lt_succ_of_lt v.isLt), Nat.add_zero]
      have h3 : (j'.val * (Q.n + 1) + v'.val) % (Q.n + 1) = v'.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt v'.isLt)]
      have h4 : (j.val * (Q.n + 1) + v.val) % (Q.n + 1) = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt v.isLt)]
      rw [h1, h2] at hdiv; rw [h3, h4] at hmod
      exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hrH_ne : ∀ (j' : Fin Q.k), Q.rH j'.val ≠ Q.vH j.val v.val := fun j' heq => by
    unfold rH vH at heq
    have hmod := congrArg (· % (Q.n + 1)) heq
    rw [Nat.mul_comm j'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self Q.n),
      Nat.mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt v.isLt)] at hmod
    omega
  rw [h.inflow_eq_sum_arcNet, h.sum_qolM]
  have hS1 : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) = 0 :=
    Finset.sum_eq_zero fun s _ => hGsub0 _ (by unfold aFixSeg; dsimp only; omega)
  have hS2 : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      hGsub0 _ (by unfold aEdgeSeg; dsimp only; omega)
  have hS3 : ∑ v' : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v' s) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      hGsub0 _ (by unfold aDSeg; dsimp only; omega)
  have hS4 : arcNet h f w Q.aFixRet + arcNet h f w Q.aSlack + arcNet h f w Q.aRet +
      ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 := by
    rw [hGsub0 _ (by unfold aFixRet; dsimp only; omega),
      hGsub0 _ (by unfold aSlack; dsimp only; omega),
      hGsub0 _ (by unfold aRet; dsimp only; omega),
      Finset.sum_eq_zero fun i _ => hGsub0 _ (by unfold aGate; dsimp only; omega)]
    simp
  rw [hS1, hS2, hS3, hS4, add_zero, add_zero, add_zero, add_zero]
  rw [h.sum_qolK]
  have hPi : ∑ j' : Fin Q.k, ∑ v' : Fin Q.n,
      (arcNet h f w (Q.aNum (Q.bPi h j' v' 0)) + arcNet h f w (Q.aNum (Q.bPi h j' v' 1))) =
      f (Q.aNum (Q.bPi h j v 1)) - f (Q.aNum (Q.bPi h j v 0)) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single v]
      · have h0 := h.endpoints_aPi j v 0; have h1 := h.endpoints_aPi j v 1
        unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
        simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
          w, if_neg (hrH_ne j)]
        abel
      · intro v' _ hne
        have h0 := h.endpoints_aPi j v' 0; have h1 := h.endpoints_aPi j v' 1
        have hnv : Q.vH j.val v'.val ≠ Q.vH j.val v.val := fun he => hne ((hvH_inj j v').mp he).2
        unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
        simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
          w, if_neg (hrH_ne j), if_neg hnv, sub_self, add_zero]
      · intro hc; exact absurd (Finset.mem_univ v) hc
    · intro j' _ hne
      refine Finset.sum_eq_zero fun v' _ => ?_
      have h0 := h.endpoints_aPi j' v' 0; have h1 := h.endpoints_aPi j' v' 1
      have hnv : Q.vH j'.val v'.val ≠ Q.vH j.val v.val := fun he => hne ((hvH_inj j' v').mp he).1
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg (hrH_ne j'), if_neg hnv, sub_self, add_zero]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  have hD : ∑ j' : Fin Q.k, ∑ v' : Fin Q.n,
      (arcNet h f w (Q.aNum (Q.bD h j' v' 0)) + arcNet h f w (Q.aNum (Q.bD h j' v' 1))) =
      f (Q.aNum (Q.bD h j v 1)) - f (Q.aNum (Q.bD h j v 0)) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single v]
      · have h0 := h.endpoints_aD j v 0; have h1 := h.endpoints_aD j v 1
        unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
        simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
          w, if_neg (hrH_ne j)]
        abel
      · intro v' _ hne
        have h0 := h.endpoints_aD j v' 0; have h1 := h.endpoints_aD j v' 1
        have hnv : Q.vH j.val v'.val ≠ Q.vH j.val v.val := fun he => hne ((hvH_inj j v').mp he).2
        unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
        simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
          w, if_neg (hrH_ne j), if_neg hnv, sub_self, add_zero]
      · intro hc; exact absurd (Finset.mem_univ v) hc
    · intro j' _ hne
      refine Finset.sum_eq_zero fun v' _ => ?_
      have h0 := h.endpoints_aD j' v' 0; have h1 := h.endpoints_aD j' v' 1
      have hnv : Q.vH j'.val v'.val ≠ Q.vH j.val v.val := fun he => hne ((hvH_inj j' v').mp he).1
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg (hrH_ne j'), if_neg hnv, sub_self, add_zero]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  have hE : ∑ j' : Fin Q.k, ∑ idx : Fin Q.mIn,
      (arcNet h f w (Q.aNum (Q.bEdge h j' idx 0)) + arcNet h f w (Q.aNum (Q.bEdge h j' idx 1))) =
      ∑ idx : Fin Q.mIn,
        ((if Q.head (Q.actEdge idx) = v then
            f (Q.aNum (Q.bEdge h j idx 0)) - f (Q.aNum (Q.bEdge h j idx 1))
          else 0) +
         (if Q.tail (Q.actEdge idx) = v then
            f (Q.aNum (Q.bEdge h j idx 1)) - f (Q.aNum (Q.bEdge h j idx 0))
          else 0)) := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun idx _ => ?_
      have h0 := h.endpoints_aEdge j idx 0; have h1 := h.endpoints_aEdge j idx 1
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0), w]
      have hhead : Q.vH j.val (Q.head (Q.actEdge idx)).val = Q.vH j.val v.val ↔
          Q.head (Q.actEdge idx) = v := by
        rw [hvH_inj j (Q.head (Q.actEdge idx))]; simp
      have htail : Q.vH j.val (Q.tail (Q.actEdge idx)).val = Q.vH j.val v.val ↔
          Q.tail (Q.actEdge idx) = v := by
        rw [hvH_inj j (Q.tail (Q.actEdge idx))]; simp
      simp only [hhead, htail]
      split_ifs <;> abel
    · intro j' _ hne
      refine Finset.sum_eq_zero fun idx _ => ?_
      have h0 := h.endpoints_aEdge j' idx 0; have h1 := h.endpoints_aEdge j' idx 1
      have hnt : Q.vH j'.val (Q.tail (Q.actEdge idx)).val ≠ Q.vH j.val v.val :=
        fun he => hne ((hvH_inj j' _).mp he).1
      have hnh : Q.vH j'.val (Q.head (Q.actEdge idx)).val ≠ Q.vH j.val v.val :=
        fun he => hne ((hvH_inj j' _).mp he).1
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg hnt, if_neg hnh, sub_self, add_zero]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  rw [hPi, hE, hD]

/-- Inflow at root `rH j` (`j < k`) in `H`. -/
theorem Valid.inflow_rH {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (j : Fin Q.k) (hw : Q.rH j.val < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.rH j.val, hw⟩ =
      (∑ v : Fin Q.n, (f (Q.aNum (Q.bPi h j v 0)) - f (Q.aNum (Q.bPi h j v 1)))) +
      (∑ v : Fin Q.n, (f (Q.aNum (Q.bD h j v 0)) - f (Q.aNum (Q.bD h j v 1)))) := by
  set w : Fin Q.qolN := ⟨Q.rH j.val, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  have hwH : w.val < Q.nVertsH := by
    unfold w rH nVertsH
    have := mul_add_lt_mul j.isLt (Nat.lt_succ_self Q.n); omega
  have hGsub0 : ∀ a : Fin Q.qolM, Q.qolK ≤ a.val → arcNet h f w a = 0 := fun a ha => by
    have hge := h.endpoints_Gsub_ge a ha
    exact arcNet_zero_of_ne h f w a (by omega) (by omega)
  have hvH_ne : ∀ (j' : Fin Q.k) (v' : Fin Q.n), Q.vH j'.val v'.val ≠ Q.rH j.val := fun j' v' he => by
    unfold vH rH at he
    have hmod := congrArg (· % (Q.n + 1)) he
    rw [Nat.mul_comm j'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt v'.isLt),
      Nat.mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self Q.n)] at hmod
    omega
  have hrH_inj : ∀ (j' : Fin Q.k), Q.rH j'.val = Q.rH j.val ↔ j' = j := fun j' => by
    constructor
    · intro he; unfold rH at he
      have hdiv := congrArg (· / (Q.n + 1)) he
      rw [Nat.mul_comm j'.val, Nat.mul_add_div (Nat.succ_pos Q.n),
        Nat.div_eq_of_lt (Nat.lt_succ_self Q.n), Nat.add_zero,
        Nat.mul_comm j.val, Nat.mul_add_div (Nat.succ_pos Q.n),
        Nat.div_eq_of_lt (Nat.lt_succ_self Q.n), Nat.add_zero] at hdiv
      exact Fin.ext hdiv
    · rintro rfl; rfl
  rw [h.inflow_eq_sum_arcNet, h.sum_qolM]
  have hS1 : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) = 0 :=
    Finset.sum_eq_zero fun _ _ => hGsub0 _ (by unfold aFixSeg; dsimp only; omega)
  have hS2 : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      hGsub0 _ (by unfold aEdgeSeg; dsimp only; omega)
  have hS3 : ∑ v' : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v' s) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      hGsub0 _ (by unfold aDSeg; dsimp only; omega)
  have hS4 : arcNet h f w Q.aFixRet + arcNet h f w Q.aSlack + arcNet h f w Q.aRet +
      ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 := by
    rw [hGsub0 _ (by unfold aFixRet; dsimp only; omega),
      hGsub0 _ (by unfold aSlack; dsimp only; omega),
      hGsub0 _ (by unfold aRet; dsimp only; omega),
      Finset.sum_eq_zero fun i _ => hGsub0 _ (by unfold aGate; dsimp only; omega)]
    simp
  rw [hS1, hS2, hS3, hS4, add_zero, add_zero, add_zero, add_zero, h.sum_qolK]
  have hPi : ∑ j' : Fin Q.k, ∑ v' : Fin Q.n,
      (arcNet h f w (Q.aNum (Q.bPi h j' v' 0)) + arcNet h f w (Q.aNum (Q.bPi h j' v' 1))) =
      ∑ v : Fin Q.n, (f (Q.aNum (Q.bPi h j v 0)) - f (Q.aNum (Q.bPi h j v 1))) := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun v' _ => ?_
      have h0 := h.endpoints_aPi j v' 0; have h1 := h.endpoints_aPi j v' 1
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg (hvH_ne j v')]
      abel
    · intro j' _ hne
      refine Finset.sum_eq_zero fun v' _ => ?_
      have h0 := h.endpoints_aPi j' v' 0; have h1 := h.endpoints_aPi j' v' 1
      have hnr : Q.rH j'.val ≠ Q.rH j.val := fun he => hne ((hrH_inj j').mp he)
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg (hvH_ne j' v'), if_neg hnr, sub_self, add_zero]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  have hE : ∑ j' : Fin Q.k, ∑ idx : Fin Q.mIn,
      (arcNet h f w (Q.aNum (Q.bEdge h j' idx 0)) + arcNet h f w (Q.aNum (Q.bEdge h j' idx 1))) = 0 := by
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun idx _ => ?_
    have h0 := h.endpoints_aEdge j' idx 0; have h1 := h.endpoints_aEdge j' idx 1
    unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
    simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
      w, if_neg (hvH_ne j' _), sub_self, add_zero]
  have hD : ∑ j' : Fin Q.k, ∑ v' : Fin Q.n,
      (arcNet h f w (Q.aNum (Q.bD h j' v' 0)) + arcNet h f w (Q.aNum (Q.bD h j' v' 1))) =
      ∑ v : Fin Q.n, (f (Q.aNum (Q.bD h j v 0)) - f (Q.aNum (Q.bD h j v 1))) := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun v' _ => ?_
      have h0 := h.endpoints_aD j v' 0; have h1 := h.endpoints_aD j v' 1
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg (hvH_ne j v')]
      abel
    · intro j' _ hne
      refine Finset.sum_eq_zero fun v' _ => ?_
      have h0 := h.endpoints_aD j' v' 0; have h1 := h.endpoints_aD j' v' 1
      have hnr : Q.rH j'.val ≠ Q.rH j.val := fun he => hne ((hrH_inj j').mp he)
      unfold arcNet; rw [h0.1, h0.2, h1.1, h1.2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0),
        w, if_neg (hvH_ne j' v'), if_neg hnr, sub_self, add_zero]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  rw [hPi, hE, hD, add_zero]

/-- For any `G_sub` vertex `w` (`nVertsH ≤ w.val`), the `H` arcs contribute `0` to `inflow f w`. -/
theorem Valid.inflow_Gsub_eq {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (w : Fin Q.qolN) (hw : Q.nVertsH ≤ w.val) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f w =
      (∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s)) +
      (∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s)) +
      (∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s)) +
      (arcNet h f w Q.aFixRet + arcNet h f w Q.aSlack + arcNet h f w Q.aRet +
        ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i)) := by
  rw [h.inflow_eq_sum_arcNet, h.sum_qolM]
  have hH0 : ∑ b : Fin Q.qolK, arcNet h f w (Q.aNum b) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      have hlt := h.endpoints_H_lt b
      exact arcNet_zero_of_ne h f w _ (by omega) (by omega)
  rw [hH0, zero_add]

/-- Inflow at `vS0` is `f(aFixRet) - f(aFixSeg 0)`. -/
theorem Valid.inflow_vS0 {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (hw : Q.vS0 < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vS0, hw⟩ =
      f Q.aFixRet - f (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) := by
  set w : Fin Q.qolN := ⟨Q.vS0, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vS0; omega)]
  have h0 : (⟨0, by have := h.nPiArcs_pos; omega⟩ : Fin Q.nPiArcs).val = 0 := rfl
  have hFix : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) =
      -f (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) := by
    rw [Finset.sum_eq_single ⟨0, by have := h.nPiArcs_pos; omega⟩]
    · have hE := h.endpoints_aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩
      have h2 := h.nPiArcs_pos
      unfold arcNet; rw [hE.1, hE.2]
      dsimp only [w]
      rw [if_neg (by unfold vS0 vT0 vFixInt nVertsResOrig; split_ifs <;> omega),
        if_pos (by rw [if_pos rfl])]
      abel
    · intro s _ hne
      have hs0 : s.val ≠ 0 := fun h0' => hne (Fin.ext h0')
      have hE := h.endpoints_aFixSeg s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1, if_neg hs0]; dsimp only [w]; unfold vS0 vFixInt nVertsResOrig; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vS0 vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) = 0 :=
    Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aEdgeSeg idx s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vS0 vGateOut vEdgeInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vS0 vGateIn vEdgeInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aDSeg v s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vS0 vSd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vS0 vTd vDInt nVertsResOrig; split_ifs <;> omega)
  have hRet : arcNet h f w Q.aFixRet = f Q.aFixRet := by
    have hE := h.endpoints_aFixRet; unfold arcNet; rw [hE.1, hE.2]
    dsimp only [w]; rw [if_pos rfl, if_neg (by unfold vS0 vT0; omega), sub_zero]
  have hSl : arcNet h f w Q.aSlack = 0 := by
    have hE := h.endpoints_aSlack
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vS0 vSd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vS0 vTd; omega)
  have hRt : arcNet h f w Q.aRet = 0 := by
    have hE := h.endpoints_aRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vS0 vTd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vS0 vSd; omega)
  have hGt : ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hE := h.endpoints_aGate i
      exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vS0 vGateIn; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vS0 vGateOut; omega)
  rw [hFix, hEdge, hD, hRet, hSl, hRt, hGt]; abel

/-- Inflow at `vT0` is `f(aFixSeg (nPiArcs - 1)) - f(aFixRet)`. -/
theorem Valid.inflow_vT0 {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (hw : Q.vT0 < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vT0, hw⟩ =
      f (Q.aFixSeg ⟨Q.nPiArcs - 1, by have := h.nPiArcs_pos; omega⟩) - f Q.aFixRet := by
  set w : Fin Q.qolN := ⟨Q.vT0, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vT0; omega)]
  have hFix : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) =
      f (Q.aFixSeg ⟨Q.nPiArcs - 1, by have := h.nPiArcs_pos; omega⟩) := by
    rw [Finset.sum_eq_single ⟨Q.nPiArcs - 1, by have := h.nPiArcs_pos; omega⟩]
    · have hE := h.endpoints_aFixSeg ⟨Q.nPiArcs - 1, by have := h.nPiArcs_pos; omega⟩
      have h2 := h.nPiArcs_pos
      unfold arcNet; rw [hE.1, hE.2]
      dsimp only [w]
      rw [if_pos (by rw [if_pos (by omega)]),
        if_neg (by unfold vS0 vT0 vFixInt nVertsResOrig; split_ifs <;> omega), sub_zero]
    · intro s _ hne
      have hs : s.val + 1 ≠ Q.nPiArcs := fun he => hne (Fin.ext (by dsimp only; omega))
      have hE := h.endpoints_aFixSeg s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vS0 vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2, if_neg hs]; dsimp only [w]; unfold vT0 vFixInt nVertsResOrig; omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) = 0 :=
    Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aEdgeSeg idx s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vT0 vGateOut vEdgeInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vT0 vGateIn vEdgeInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aDSeg v s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vT0 vSd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vT0 vTd vDInt nVertsResOrig; split_ifs <;> omega)
  have hRet : arcNet h f w Q.aFixRet = -f Q.aFixRet := by
    have hE := h.endpoints_aFixRet; unfold arcNet; rw [hE.1, hE.2]
    dsimp only [w]; rw [if_neg (by unfold vS0 vT0; omega), if_pos rfl]; abel
  have hSl : arcNet h f w Q.aSlack = 0 := by
    have hE := h.endpoints_aSlack
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vT0 vSd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vT0 vTd; omega)
  have hRt : arcNet h f w Q.aRet = 0 := by
    have hE := h.endpoints_aRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vT0 vTd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vT0 vSd; omega)
  have hGt : ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hE := h.endpoints_aGate i
      exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vT0 vGateIn; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vT0 vGateOut; omega)
  rw [hFix, hEdge, hD, hRet, hSl, hRt, hGt]; abel

/-- Inflow at internal subdivision vertex `vFixInt s` (`s < nPiArcs - 1`) is
`f(aFixSeg s) - f(aFixSeg (s + 1))`. -/
theorem Valid.inflow_vFixInt {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (s : ℕ) (hs : s < Q.nPiArcs - 1) (hw : Q.vFixInt s < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vFixInt s, hw⟩ =
      f (Q.aFixSeg ⟨s, by omega⟩) - f (Q.aFixSeg ⟨s + 1, by omega⟩) := by
  set w : Fin Q.qolN := ⟨Q.vFixInt s, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vFixInt; omega)]
  have hFix : ∑ s' : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s') =
      f (Q.aFixSeg ⟨s, by omega⟩) - f (Q.aFixSeg ⟨s + 1, by omega⟩) := by
    have h1 : ∀ s' : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s') =
        (if s'.val = s then f (Q.aFixSeg s') else 0) -
        (if s'.val = s + 1 then f (Q.aFixSeg s') else 0) := fun s' => by
      have hE := h.endpoints_aFixSeg s'; unfold arcNet; rw [hE.1, hE.2]
      have hhd : (if s'.val + 1 = Q.nPiArcs then Q.vT0 else Q.vFixInt s'.val) = w.val ↔
          s'.val = s := by
        dsimp only [w]; split_ifs with hlast
        · constructor
          · intro he; unfold vT0 vFixInt nVertsResOrig at he; omega
          · intro he; omega
        · unfold vFixInt; omega
      have htl : (if s'.val = 0 then Q.vS0 else Q.vFixInt (s'.val - 1)) = w.val ↔
          s'.val = s + 1 := by
        dsimp only [w]; split_ifs with h0
        · constructor
          · intro he; unfold vS0 vFixInt nVertsResOrig at he; omega
          · intro he; omega
        · unfold vFixInt; omega
      simp only [hhd, htl]
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨s, by omega⟩, Finset.sum_eq_single ⟨s + 1, by omega⟩]
    · simp
    · intro s' _ hne; exact if_neg (fun he => hne (Fin.ext he))
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro s' _ hne; exact if_neg (fun he => hne (Fin.ext he))
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s' : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s') = 0 :=
    Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun s' _ => by
      have hE := h.endpoints_aEdgeSeg idx s'
      have ht := h.tail_vertIdx_lt idx
      have hh := h.head_vertIdx_lt idx
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vFixInt vGateOut vEdgeInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vFixInt vGateIn vEdgeInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s' : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s') = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s' _ => by
      have hE := h.endpoints_aDSeg v s'
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vFixInt vSd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vFixInt vTd vDInt nVertsResOrig; split_ifs <;> omega)
  have hRest : arcNet h f w Q.aFixRet + arcNet h f w Q.aSlack + arcNet h f w Q.aRet +
      ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 := by
    have h1 := h.endpoints_aFixRet; have h2 := h.endpoints_aSlack; have h3 := h.endpoints_aRet
    rw [arcNet_zero_of_ne h f w _ (by rw [h1.1]; dsimp only [w]; unfold vT0 vFixInt nVertsResOrig; omega)
          (by rw [h1.2]; dsimp only [w]; unfold vS0 vFixInt nVertsResOrig; omega),
      arcNet_zero_of_ne h f w _ (by rw [h2.1]; dsimp only [w]; unfold vSd vFixInt nVertsResOrig; omega)
          (by rw [h2.2]; dsimp only [w]; unfold vTd vFixInt nVertsResOrig; omega),
      arcNet_zero_of_ne h f w _ (by rw [h3.1]; dsimp only [w]; unfold vTd vFixInt nVertsResOrig; omega)
          (by rw [h3.2]; dsimp only [w]; unfold vSd vFixInt nVertsResOrig; omega),
      Finset.sum_eq_zero fun i _ => by
        have h4 := h.endpoints_aGate i
        exact arcNet_zero_of_ne h f w _
          (by rw [h4.1]; dsimp only [w]; unfold vGateIn vFixInt nVertsResOrig; omega)
          (by rw [h4.2]; dsimp only [w]; unfold vGateOut vFixInt nVertsResOrig; omega)]
    simp
  rw [hFix, hEdge, hD, hRest, add_zero, add_zero, add_zero]

/-- Inflow at `vSd` is `f(aRet) - f(aSlack) - ∑ v, f(aDSeg v 0)`. -/
theorem Valid.inflow_vSd {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (hw : Q.vSd < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vSd, hw⟩ =
      f Q.aRet - f Q.aSlack - ∑ v : Fin Q.n, f (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) := by
  set w : Fin Q.qolN := ⟨Q.vSd, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vSd; omega)]
  have hFix : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) = 0 :=
    Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aFixSeg s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vSd vS0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vSd vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) = 0 :=
    Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aEdgeSeg idx s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vSd vGateOut vEdgeInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vSd vGateIn vEdgeInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s) =
      -∑ v : Fin Q.n, f (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single ⟨0, by have := h.k_pos; omega⟩]
    · have hE := h.endpoints_aDSeg v ⟨0, by have := h.k_pos; omega⟩
      have hk := h.k_pos
      unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
      rw [if_neg (by unfold vSd vTd vDInt nVertsResOrig; split_ifs <;> omega),
        if_pos (by rw [if_pos rfl])]; abel
    · intro s _ hne
      have hs0 : s.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      have hE := h.endpoints_aDSeg v s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1, if_neg hs0]; dsimp only [w]; unfold vSd vDInt nVertsResOrig; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vSd vTd vDInt nVertsResOrig; split_ifs <;> omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hFR : arcNet h f w Q.aFixRet = 0 := by
    have hE := h.endpoints_aFixRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vSd vT0; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vSd vS0; omega)
  have hSl : arcNet h f w Q.aSlack = -f Q.aSlack := by
    have hE := h.endpoints_aSlack; unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
    rw [if_neg (by unfold vSd vTd; omega), if_pos rfl]; abel
  have hRt : arcNet h f w Q.aRet = f Q.aRet := by
    have hE := h.endpoints_aRet; unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
    rw [if_pos rfl, if_neg (by unfold vSd vTd; omega), sub_zero]
  have hGt : ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hE := h.endpoints_aGate i
      exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vSd vGateIn; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vSd vGateOut; omega)
  rw [hFix, hEdge, hD, hFR, hSl, hRt, hGt]; abel

/-- Inflow at `vTd` is `f(aSlack) + (∑ v, f(aDSeg v (2*k - 1))) - f(aRet)`. -/
theorem Valid.inflow_vTd {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (hw : Q.vTd < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vTd, hw⟩ =
      f Q.aSlack + (∑ v : Fin Q.n, f (Q.aDSeg v ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)) -
        f Q.aRet := by
  set w : Fin Q.qolN := ⟨Q.vTd, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vTd; omega)]
  have hFix : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) = 0 :=
    Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aFixSeg s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vTd vS0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vTd vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) = 0 :=
    Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aEdgeSeg idx s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vTd vGateOut vEdgeInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vTd vGateIn vEdgeInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s) =
      ∑ v : Fin Q.n, f (Q.aDSeg v ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩]
    · have hE := h.endpoints_aDSeg v ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩
      have hk := h.k_pos
      unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
      rw [if_pos (by rw [if_pos (by omega)]),
        if_neg (by unfold vSd vTd vDInt nVertsResOrig; split_ifs <;> omega), sub_zero]
    · intro s _ hne
      have hs : s.val + 1 ≠ 2 * Q.k := fun he => hne (Fin.ext (by dsimp only; omega))
      have hE := h.endpoints_aDSeg v s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vSd vTd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2, if_neg hs]; dsimp only [w]; unfold vTd vDInt nVertsResOrig; omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hFR : arcNet h f w Q.aFixRet = 0 := by
    have hE := h.endpoints_aFixRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vTd vT0; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vTd vS0; omega)
  have hSl : arcNet h f w Q.aSlack = f Q.aSlack := by
    have hE := h.endpoints_aSlack; unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
    rw [if_pos rfl, if_neg (by unfold vSd vTd; omega), sub_zero]
  have hRt : arcNet h f w Q.aRet = -f Q.aRet := by
    have hE := h.endpoints_aRet; unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
    rw [if_neg (by unfold vSd vTd; omega), if_pos rfl]; abel
  have hGt : ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hE := h.endpoints_aGate i
      exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vTd vGateIn; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vTd vGateOut; omega)
  rw [hFix, hEdge, hD, hFR, hSl, hRt, hGt]; abel

/-- Inflow at internal subdivision vertex `vDInt v s` (`s < 2 * k - 1`) is
`f(aDSeg v s) - f(aDSeg v (s + 1))`. -/
theorem Valid.inflow_vDInt {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (v : Fin Q.n) (s : ℕ) (hs : s < 2 * Q.k - 1)
    (hw : Q.vDInt v.val s < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vDInt v.val s, hw⟩ =
      f (Q.aDSeg v ⟨s, by omega⟩) - f (Q.aDSeg v ⟨s + 1, by omega⟩) := by
  set w : Fin Q.qolN := ⟨Q.vDInt v.val s, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  have h2k1 : 0 < 2 * Q.k - 1 := by omega
  have hvD_inj : ∀ (v' : Fin Q.n) (s' : ℕ), s' < 2 * Q.k - 1 →
      (Q.vDInt v'.val s' = Q.vDInt v.val s ↔ v' = v ∧ s' = s) := fun v' s' hs' => by
    constructor
    · intro he
      unfold vDInt at he
      have he' : v'.val * (2 * Q.k - 1) + s' = v.val * (2 * Q.k - 1) + s := by omega
      have hdiv := congrArg (· / (2 * Q.k - 1)) he'
      have hmod := congrArg (· % (2 * Q.k - 1)) he'
      rw [Nat.mul_comm v'.val, Nat.mul_add_div h2k1, Nat.div_eq_of_lt hs', Nat.add_zero,
        Nat.mul_comm v.val, Nat.mul_add_div h2k1, Nat.div_eq_of_lt hs, Nat.add_zero] at hdiv
      rw [Nat.mul_comm v'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hs',
        Nat.mul_comm v.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hs] at hmod
      exact ⟨Fin.ext hdiv, hmod⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vDInt; omega)]
  have hFix : ∑ s' : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s') = 0 :=
    Finset.sum_eq_zero fun s' _ => by
      have hE := h.endpoints_aFixSeg s'
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vDInt vS0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vDInt vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s' : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s') = 0 :=
    Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun s' _ => by
      have hE := h.endpoints_aEdgeSeg idx s'
      have ht := h.tail_vertIdx_lt idx
      have hh := h.head_vertIdx_lt idx
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vDInt vGateOut vEdgeInt nVertsResOrig
            split_ifs
            · omega
            · have := mul_add_lt_mul idx.isLt (show s'.val - 1 < 2 * Q.k - 1 by omega); omega)
        (by rw [hE.2]; dsimp only [w]; unfold vDInt vGateIn vEdgeInt nVertsResOrig
            split_ifs
            · omega
            · have := mul_add_lt_mul idx.isLt (show s'.val < 2 * Q.k - 1 by omega); omega)
  have hD : ∑ v' : Fin Q.n, ∑ s' : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v' s') =
      f (Q.aDSeg v ⟨s, by omega⟩) - f (Q.aDSeg v ⟨s + 1, by omega⟩) := by
    rw [Finset.sum_eq_single v]
    · have h1 : ∀ s' : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s') =
          (if s'.val = s then f (Q.aDSeg v s') else 0) -
          (if s'.val = s + 1 then f (Q.aDSeg v s') else 0) := fun s' => by
        have hE := h.endpoints_aDSeg v s'; unfold arcNet; rw [hE.1, hE.2]
        have hhd : (if s'.val + 1 = 2 * Q.k then Q.vTd else Q.vDInt v.val s'.val) = w.val ↔
            s'.val = s := by
          dsimp only [w]; split_ifs with hlast
          · constructor
            · intro he; unfold vTd vDInt nVertsResOrig at he; omega
            · intro he; omega
          · rw [hvD_inj v s'.val (by omega)]; simp
        have htl : (if s'.val = 0 then Q.vSd else Q.vDInt v.val (s'.val - 1)) = w.val ↔
            s'.val = s + 1 := by
          dsimp only [w]; split_ifs with h0
          · constructor
            · intro he; unfold vSd vDInt nVertsResOrig at he; omega
            · intro he; omega
          · rw [hvD_inj v (s'.val - 1) (by omega)]; omega
        simp only [hhd, htl]
      simp_rw [h1, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨s, by omega⟩, Finset.sum_eq_single ⟨s + 1, by omega⟩]
      · simp
      · intro s' _ hne; exact if_neg (fun he => hne (Fin.ext he))
      · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro s' _ hne; exact if_neg (fun he => hne (Fin.ext he))
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro v' _ hne
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hE := h.endpoints_aDSeg v' s'
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; split_ifs
            · unfold vSd vDInt nVertsResOrig; omega
            · intro he; exact hne ((hvD_inj v' (s'.val - 1) (by omega)).mp he).1)
        (by rw [hE.2]; dsimp only [w]; split_ifs
            · unfold vTd vDInt nVertsResOrig; omega
            · intro he; exact hne ((hvD_inj v' s'.val (by omega)).mp he).1)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hRest : arcNet h f w Q.aFixRet + arcNet h f w Q.aSlack + arcNet h f w Q.aRet +
      ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 := by
    have h1 := h.endpoints_aFixRet; have h2 := h.endpoints_aSlack; have h3 := h.endpoints_aRet
    rw [arcNet_zero_of_ne h f w _ (by rw [h1.1]; dsimp only [w]; unfold vT0 vDInt nVertsResOrig; omega)
          (by rw [h1.2]; dsimp only [w]; unfold vS0 vDInt nVertsResOrig; omega),
      arcNet_zero_of_ne h f w _ (by rw [h2.1]; dsimp only [w]; unfold vSd vDInt nVertsResOrig; omega)
          (by rw [h2.2]; dsimp only [w]; unfold vTd vDInt nVertsResOrig; omega),
      arcNet_zero_of_ne h f w _ (by rw [h3.1]; dsimp only [w]; unfold vTd vDInt nVertsResOrig; omega)
          (by rw [h3.2]; dsimp only [w]; unfold vSd vDInt nVertsResOrig; omega),
      Finset.sum_eq_zero fun i _ => by
        have h4 := h.endpoints_aGate i
        exact arcNet_zero_of_ne h f w _
          (by rw [h4.1]; dsimp only [w]; unfold vGateIn vDInt nVertsResOrig; omega)
          (by rw [h4.2]; dsimp only [w]; unfold vGateOut vDInt nVertsResOrig; omega)]
    simp
  rw [hFix, hEdge, hD, hRest, zero_add, zero_add, add_zero]

/-- Inflow at `vGateIn i` (`i < nAct`) is
`(∑ idx with head(actEdge idx) = actVert i, f(aEdgeSeg idx (2*k - 1))) - f(aGate i)`. -/
theorem Valid.inflow_vGateIn {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (i : Fin Q.nAct) (hw : Q.vGateIn i.val < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vGateIn i.val, hw⟩ =
      (∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then
          f (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)
        else 0) - f (Q.aGate i) := by
  set w : Fin Q.qolN := ⟨Q.vGateIn i.val, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vGateIn; omega)]
  have hFix : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) = 0 :=
    Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aFixSeg s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vGateIn vS0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateIn vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aDSeg v s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vGateIn vSd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateIn vTd vDInt nVertsResOrig; split_ifs <;> omega)
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) =
      ∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then
          f (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)
        else 0 := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩]
    · have hE := h.endpoints_aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩
      have hk := h.k_pos
      unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
      have htl : (if 2 * Q.k - 1 = 0 then Q.vGateOut (Q.vertIdx (Q.tail (Q.actEdge idx)))
          else Q.vEdgeInt idx.val (2 * Q.k - 1 - 1)) ≠ Q.vGateIn i.val := by
        split_ifs
        · unfold vGateOut vGateIn; omega
        · unfold vEdgeInt vGateIn nVertsResOrig; omega
      have hlast : 2 * Q.k - 1 + 1 = 2 * Q.k := by omega
      rw [if_neg htl, sub_zero, if_pos hlast]
      have hiff : Q.vGateIn (Q.vertIdx (Q.head (Q.actEdge idx))) = Q.vGateIn i.val ↔
          Q.head (Q.actEdge idx) = Q.actVert i := by
        constructor
        · intro he
          have hv : Q.vertIdx (Q.head (Q.actEdge idx)) = i.val := by unfold vGateIn at he; omega
          have := h.actVert_head_vertIdx idx
          rw [← this]; congr 1; exact Fin.ext hv
        · intro he; rw [he, h.vertIdx_spec i]
      simp only [hiff]
    · intro s _ hne
      have hs : s.val + 1 ≠ 2 * Q.k := fun he => hne (Fin.ext (by dsimp only; omega))
      have hE := h.endpoints_aEdgeSeg idx s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vGateIn vGateOut vEdgeInt nVertsResOrig
            split_ifs <;> omega)
        (by rw [hE.2, if_neg hs]; dsimp only [w]; unfold vGateIn vEdgeInt nVertsResOrig; omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hFR : arcNet h f w Q.aFixRet = 0 := by
    have hE := h.endpoints_aFixRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateIn vT0; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vGateIn vS0; omega)
  have hSl : arcNet h f w Q.aSlack = 0 := by
    have hE := h.endpoints_aSlack
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateIn vSd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vGateIn vTd; omega)
  have hRt : arcNet h f w Q.aRet = 0 := by
    have hE := h.endpoints_aRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateIn vTd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vGateIn vSd; omega)
  have hGt : ∑ j : Fin Q.nAct, arcNet h f w (Q.aGate j) = -f (Q.aGate i) := by
    rw [Finset.sum_eq_single i]
    · have hE := h.endpoints_aGate i; unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
      rw [if_neg (by unfold vGateIn vGateOut; omega), if_pos rfl]; abel
    · intro j _ hne
      have hE := h.endpoints_aGate j
      have hij : j.val ≠ i.val := fun he => hne (Fin.ext he)
      exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateIn; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateIn vGateOut; omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hFix, hEdge, hD, hFR, hSl, hRt, hGt]; abel

/-- Inflow at `vGateOut i` (`i < nAct`) is
`f(aGate i) - ∑ idx with tail(actEdge idx) = actVert i, f(aEdgeSeg idx 0)`. -/
theorem Valid.inflow_vGateOut {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (i : Fin Q.nAct) (hw : Q.vGateOut i.val < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vGateOut i.val, hw⟩ =
      f (Q.aGate i) - ∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then
          f (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
        else 0 := by
  set w : Fin Q.qolN := ⟨Q.vGateOut i.val, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vGateOut; omega)]
  have hFix : ∑ s : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s) = 0 :=
    Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aFixSeg s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vGateOut vS0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateOut vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s _ => by
      have hE := h.endpoints_aDSeg v s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vGateOut vSd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateOut vTd vDInt nVertsResOrig; split_ifs <;> omega)
  have hEdge : ∑ idx : Fin Q.mIn, ∑ s : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s) =
      -∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then
          f (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
        else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single ⟨0, by have := h.k_pos; omega⟩]
    · have hE := h.endpoints_aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩
      have hk := h.k_pos
      unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
      have hhd : (if 0 + 1 = 2 * Q.k then Q.vGateIn (Q.vertIdx (Q.head (Q.actEdge idx)))
          else Q.vEdgeInt idx.val 0) ≠ Q.vGateOut i.val := by
        split_ifs
        · unfold vGateIn vGateOut; omega
        · unfold vEdgeInt vGateOut nVertsResOrig; omega
      rw [if_neg hhd, if_pos rfl]
      have hiff : Q.vGateOut (Q.vertIdx (Q.tail (Q.actEdge idx))) = Q.vGateOut i.val ↔
          Q.tail (Q.actEdge idx) = Q.actVert i := by
        constructor
        · intro he
          have hv : Q.vertIdx (Q.tail (Q.actEdge idx)) = i.val := by unfold vGateOut at he; omega
          have := h.actVert_tail_vertIdx idx
          rw [← this]; congr 1; exact Fin.ext hv
        · intro he; rw [he, h.vertIdx_spec i]
      simp only [hiff]; split_ifs <;> abel
    · intro s _ hne
      have hs0 : s.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      have hE := h.endpoints_aEdgeSeg idx s
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1, if_neg hs0]; dsimp only [w]; unfold vGateOut vEdgeInt nVertsResOrig; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateOut vGateIn vEdgeInt nVertsResOrig
            split_ifs <;> omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hFR : arcNet h f w Q.aFixRet = 0 := by
    have hE := h.endpoints_aFixRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateOut vT0; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vGateOut vS0; omega)
  have hSl : arcNet h f w Q.aSlack = 0 := by
    have hE := h.endpoints_aSlack
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateOut vSd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vGateOut vTd; omega)
  have hRt : arcNet h f w Q.aRet = 0 := by
    have hE := h.endpoints_aRet
    exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateOut vTd; omega)
      (by rw [hE.2]; dsimp only [w]; unfold vGateOut vSd; omega)
  have hGt : ∑ j : Fin Q.nAct, arcNet h f w (Q.aGate j) = f (Q.aGate i) := by
    rw [Finset.sum_eq_single i]
    · have hE := h.endpoints_aGate i; unfold arcNet; rw [hE.1, hE.2]; dsimp only [w]
      rw [if_pos rfl, if_neg (by unfold vGateIn vGateOut; omega), sub_zero]
    · intro j _ hne
      have hE := h.endpoints_aGate j
      have hij : j.val ≠ i.val := fun he => hne (Fin.ext he)
      exact arcNet_zero_of_ne h f w _ (by rw [hE.1]; dsimp only [w]; unfold vGateIn vGateOut; omega)
        (by rw [hE.2]; dsimp only [w]; unfold vGateOut; omega)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hFix, hEdge, hD, hFR, hSl, hRt, hGt]; abel

/-- Inflow at internal subdivision vertex `vEdgeInt idx s` (`s < 2 * k - 1`) is
`f(aEdgeSeg idx s) - f(aEdgeSeg idx (s + 1))`. -/
theorem Valid.inflow_vEdgeInt {R : Type*} [AddCommGroup R] {Q : QOLOracleData} (h : Q.Valid)
    (f : Fin Q.qolM → R) (idx : Fin Q.mIn) (s : ℕ) (hs : s < 2 * Q.k - 1)
    (hw : Q.vEdgeInt idx.val s < Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow f ⟨Q.vEdgeInt idx.val s, hw⟩ =
      f (Q.aEdgeSeg idx ⟨s, by omega⟩) - f (Q.aEdgeSeg idx ⟨s + 1, by omega⟩) := by
  set w : Fin Q.qolN := ⟨Q.vEdgeInt idx.val s, hw⟩
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = _
  have h2k1 : 0 < 2 * Q.k - 1 := by omega
  have hvE_inj : ∀ (idx' : Fin Q.mIn) (s' : ℕ), s' < 2 * Q.k - 1 →
      (Q.vEdgeInt idx'.val s' = Q.vEdgeInt idx.val s ↔ idx' = idx ∧ s' = s) := fun idx' s' hs' => by
    constructor
    · intro he
      unfold vEdgeInt at he
      have he' : idx'.val * (2 * Q.k - 1) + s' = idx.val * (2 * Q.k - 1) + s := by omega
      have hdiv := congrArg (· / (2 * Q.k - 1)) he'
      have hmod := congrArg (· % (2 * Q.k - 1)) he'
      rw [Nat.mul_comm idx'.val, Nat.mul_add_div h2k1, Nat.div_eq_of_lt hs', Nat.add_zero,
        Nat.mul_comm idx.val, Nat.mul_add_div h2k1, Nat.div_eq_of_lt hs, Nat.add_zero] at hdiv
      rw [Nat.mul_comm idx'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hs',
        Nat.mul_comm idx.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hs] at hmod
      exact ⟨Fin.ext hdiv, hmod⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [h.inflow_Gsub_eq f w (by dsimp only [w]; unfold vEdgeInt; omega)]
  have hFix : ∑ s' : Fin Q.nPiArcs, arcNet h f w (Q.aFixSeg s') = 0 :=
    Finset.sum_eq_zero fun s' _ => by
      have hE := h.endpoints_aFixSeg s'
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vEdgeInt vS0 vFixInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vEdgeInt vT0 vFixInt nVertsResOrig; split_ifs <;> omega)
  have hD : ∑ v : Fin Q.n, ∑ s' : Fin (2 * Q.k), arcNet h f w (Q.aDSeg v s') = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s' _ => by
      have hE := h.endpoints_aDSeg v s'
      have hlt := mul_add_lt_mul idx.isLt hs
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; unfold vEdgeInt vSd vDInt nVertsResOrig; split_ifs <;> omega)
        (by rw [hE.2]; dsimp only [w]; unfold vEdgeInt vTd vDInt nVertsResOrig; split_ifs <;> omega)
  have hEdge : ∑ idx' : Fin Q.mIn, ∑ s' : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx' s') =
      f (Q.aEdgeSeg idx ⟨s, by omega⟩) - f (Q.aEdgeSeg idx ⟨s + 1, by omega⟩) := by
    rw [Finset.sum_eq_single idx]
    · have h1 : ∀ s' : Fin (2 * Q.k), arcNet h f w (Q.aEdgeSeg idx s') =
          (if s'.val = s then f (Q.aEdgeSeg idx s') else 0) -
          (if s'.val = s + 1 then f (Q.aEdgeSeg idx s') else 0) := fun s' => by
        have hE := h.endpoints_aEdgeSeg idx s'; unfold arcNet; rw [hE.1, hE.2]
        have hhd : (if s'.val + 1 = 2 * Q.k then Q.vGateIn (Q.vertIdx (Q.head (Q.actEdge idx)))
            else Q.vEdgeInt idx.val s'.val) = w.val ↔ s'.val = s := by
          dsimp only [w]; split_ifs with hlast
          · constructor
            · intro he; unfold vGateIn vEdgeInt nVertsResOrig at he
              have := h.head_vertIdx_lt idx; omega
            · intro he; omega
          · rw [hvE_inj idx s'.val (by omega)]; simp
        have htl : (if s'.val = 0 then Q.vGateOut (Q.vertIdx (Q.tail (Q.actEdge idx)))
            else Q.vEdgeInt idx.val (s'.val - 1)) = w.val ↔ s'.val = s + 1 := by
          dsimp only [w]; split_ifs with h0
          · constructor
            · intro he; unfold vGateOut vEdgeInt nVertsResOrig at he
              have := h.tail_vertIdx_lt idx; omega
            · intro he; omega
          · rw [hvE_inj idx (s'.val - 1) (by omega)]; omega
        simp only [hhd, htl]
      simp_rw [h1, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨s, by omega⟩, Finset.sum_eq_single ⟨s + 1, by omega⟩]
      · simp
      · intro s' _ hne; exact if_neg (fun he => hne (Fin.ext he))
      · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro s' _ hne; exact if_neg (fun he => hne (Fin.ext he))
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro idx' _ hne
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hE := h.endpoints_aEdgeSeg idx' s'
      exact arcNet_zero_of_ne h f w _
        (by rw [hE.1]; dsimp only [w]; split_ifs
            · unfold vGateOut vEdgeInt nVertsResOrig; have := h.tail_vertIdx_lt idx'; omega
            · intro he; exact hne ((hvE_inj idx' (s'.val - 1) (by omega)).mp he).1)
        (by rw [hE.2]; dsimp only [w]; split_ifs
            · unfold vGateIn vEdgeInt nVertsResOrig; have := h.head_vertIdx_lt idx'; omega
            · intro he; exact hne ((hvE_inj idx' s'.val (by omega)).mp he).1)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hRest : arcNet h f w Q.aFixRet + arcNet h f w Q.aSlack + arcNet h f w Q.aRet +
      ∑ i : Fin Q.nAct, arcNet h f w (Q.aGate i) = 0 := by
    have h1 := h.endpoints_aFixRet; have h2 := h.endpoints_aSlack; have h3 := h.endpoints_aRet
    rw [arcNet_zero_of_ne h f w _ (by rw [h1.1]; dsimp only [w]; unfold vT0 vEdgeInt nVertsResOrig; omega)
          (by rw [h1.2]; dsimp only [w]; unfold vS0 vEdgeInt nVertsResOrig; omega),
      arcNet_zero_of_ne h f w _ (by rw [h2.1]; dsimp only [w]; unfold vSd vEdgeInt nVertsResOrig; omega)
          (by rw [h2.2]; dsimp only [w]; unfold vTd vEdgeInt nVertsResOrig; omega),
      arcNet_zero_of_ne h f w _ (by rw [h3.1]; dsimp only [w]; unfold vTd vEdgeInt nVertsResOrig; omega)
          (by rw [h3.2]; dsimp only [w]; unfold vSd vEdgeInt nVertsResOrig; omega),
      Finset.sum_eq_zero fun i _ => by
        have h4 := h.endpoints_aGate i
        exact arcNet_zero_of_ne h f w _
          (by rw [h4.1]; dsimp only [w]; unfold vGateIn vEdgeInt nVertsResOrig; omega)
          (by rw [h4.2]; dsimp only [w]; unfold vGateOut vEdgeInt nVertsResOrig; omega)]
    simp
  rw [hFix, hEdge, hD, hRest, zero_add, add_zero, add_zero]

/-- Vertex-case splitter on `w : Fin Q.qolN`: every vertex falls into one of the 11 named regions. -/
theorem Valid.vertex_cases {Q : QOLOracleData} (h : Q.Valid) (w : Fin Q.qolN) :
    (∃ (j : Fin Q.k) (v : Fin Q.n), w.val = Q.vH j.val v.val) ∨
    (∃ j : Fin Q.k, w.val = Q.rH j.val) ∨
    w.val = Q.vS0 ∨ w.val = Q.vT0 ∨ w.val = Q.vSd ∨ w.val = Q.vTd ∨
    (∃ i : Fin Q.nAct, w.val = Q.vGateIn i.val) ∨
    (∃ i : Fin Q.nAct, w.val = Q.vGateOut i.val) ∨
    (∃ s : ℕ, s < Q.nPiArcs - 1 ∧ w.val = Q.vFixInt s) ∨
    (∃ (idx : Fin Q.mIn) (s : ℕ), s < 2 * Q.k - 1 ∧ w.val = Q.vEdgeInt idx.val s) ∨
    (∃ (v : Fin Q.n) (s : ℕ), s < 2 * Q.k - 1 ∧ w.val = Q.vDInt v.val s) := by
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have hk0 : 0 < Q.k := h.k_pos
  have h2k1 : 0 < 2 * Q.k - 1 := by omega
  by_cases hH : w.val < Q.nVertsH
  · let j := w.val / (Q.n + 1)
    let v := w.val % (Q.n + 1)
    have hj : j < Q.k := by
      unfold nVertsH at hH; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos Q.n)).mpr hH
    have hdm : j * (Q.n + 1) + v = w.val := by
      have := Nat.div_add_mod w.val (Q.n + 1); rw [Nat.mul_comm] at this; exact this
    by_cases hv : v < Q.n
    · exact Or.inl ⟨⟨j, hj⟩, ⟨v, hv⟩, by unfold vH; exact hdm.symm⟩
    · have hv_eq : v = Q.n := by
        have hlt : v < Q.n + 1 := Nat.mod_lt w.val (Nat.succ_pos Q.n); omega
      exact Or.inr (Or.inl ⟨⟨j, hj⟩, by dsimp only; unfold rH; rw [← hdm, hv_eq]⟩)
  · by_cases hR : w.val < Q.nVertsH + Q.nVertsResOrig
    · let r := w.val - Q.nVertsH
      by_cases r0 : r = 0
      · exact Or.inr (Or.inr (Or.inl (by unfold vS0; omega)))
      · by_cases r1 : r = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold vT0; omega))))
        · by_cases r2 : r = 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold vSd; omega)))))
          · by_cases r3 : r = 3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold vTd; omega))))))
            · let off := r - 4
              have hi : off / 2 < Q.nAct := by unfold nVertsResOrig at hR; omega
              by_cases hp : off % 2 = 0
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨⟨off / 2, hi⟩, by dsimp only [vGateIn, off, r]; omega⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨⟨off / 2, hi⟩, by dsimp only [vGateOut, off, r]; omega⟩)))))))
    · by_cases hF : w.val < Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨w.val - (Q.nVertsH + Q.nVertsResOrig), by omega, by unfold vFixInt; omega⟩))))))))
      · by_cases hE : w.val < Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1) +
            Q.mIn * (2 * Q.k - 1)
        · let off := w.val - (Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1))
          have hidx : off / (2 * Q.k - 1) < Q.mIn :=
            (Nat.div_lt_iff_lt_mul h2k1).mpr (by omega)
          have hdm := Nat.div_add_mod off (2 * Q.k - 1)
          rw [Nat.mul_comm] at hdm
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨off / (2 * Q.k - 1), hidx⟩, off % (2 * Q.k - 1), Nat.mod_lt _ h2k1,
             by unfold vEdgeInt; dsimp only; omega⟩)))))))))
        · let off := w.val - (Q.nVertsH + Q.nVertsResOrig + (Q.nPiArcs - 1) +
              Q.mIn * (2 * Q.k - 1))
          have hv : off / (2 * Q.k - 1) < Q.n := by
            have hw := w.isLt; unfold qolN at hw
            exact (Nat.div_lt_iff_lt_mul h2k1).mpr (by dsimp only [off]; omega)
          have hdm := Nat.div_add_mod off (2 * Q.k - 1)
          rw [Nat.mul_comm] at hdm
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨⟨off / (2 * Q.k - 1), hv⟩, off % (2 * Q.k - 1), Nat.mod_lt _ h2k1,
             by unfold vDInt; dsimp only; omega⟩)))))))))

-- Evaluation of `qolBounds` on each arc family:

theorem Valid.start_aPi {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    (Q.qolBounds h (Q.aNum (Q.bPi h j v dir))).2.1 =
      (Q.qolU : ℤ) +
        let pf : ℤ := (Q.piNum v : ℤ) * Q.fNum v j * (Q.scaleDem : ℤ)
        if dir.val = 0 then max 0 pf else max 0 (-pf) := by
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have hH : (Q.aNum (Q.bPi h j v dir)).val < Q.qolK := (Q.bPi h j v dir).isLt
  have h1 : (Q.aNum (Q.bPi h j v dir)).val < Q.nPiArcs := by
    have := mul_add_lt_mul j.isLt v.isLt; have := Q.nPiArcs_eq; unfold aNum bPi; dsimp only; omega
  have hq : (Q.aNum (Q.bPi h j v dir)).val / 2 = j.val * Q.n + v.val := by
    unfold aNum bPi; dsimp only; omega
  have hdir : (Q.aNum (Q.bPi h j v dir)).val % 2 = dir.val := by
    unfold aNum bPi; dsimp only; omega
  have hj : (j.val * Q.n + v.val) / Q.n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hv : (j.val * Q.n + v.val) % Q.n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hv_eq : (⟨(j.val * Q.n + v.val) % Q.n, Nat.mod_lt _ hn0⟩ : Fin Q.n) = v := Fin.ext hv
  have hj_eq : (⟨(j.val * Q.n + v.val) / Q.n, by rw [hj]; exact j.isLt⟩ : Fin Q.k) = j := Fin.ext hj
  unfold qolBounds
  simp only [dif_pos hH, dif_pos h1, hq, hdir, hv_eq, hj_eq]

theorem Valid.start_aEdge {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (idx : Fin Q.mIn) (dir : Fin 2) :
    (Q.qolBounds h (Q.aNum (Q.bEdge h j idx dir))).2.1 = (Q.qolU : ℤ) := by
  have hH : (Q.aNum (Q.bEdge h j idx dir)).val < Q.qolK := (Q.bEdge h j idx dir).isLt
  have h1 : ¬ (Q.aNum (Q.bEdge h j idx dir)).val < Q.nPiArcs := by
    unfold aNum bEdge; dsimp only; omega
  unfold qolBounds; simp only [dif_pos hH, dif_neg h1]

theorem Valid.start_aD {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    (Q.qolBounds h (Q.aNum (Q.bD h j v dir))).2.1 = (Q.qolU : ℤ) := by
  have hH : (Q.aNum (Q.bD h j v dir)).val < Q.qolK := (Q.bD h j v dir).isLt
  have h1 : ¬ (Q.aNum (Q.bD h j v dir)).val < Q.nPiArcs := by unfold aNum bD; dsimp only; omega
  unfold qolBounds; simp only [dif_pos hH, dif_neg h1]

theorem Valid.bounds_aFixSeg {Q : QOLOracleData} (h : Q.Valid) (s : Fin Q.nPiArcs) :
    Q.qolBounds h (Q.aFixSeg s) =
      ((Q.fixLoDℓ : ℤ) * Q.scaleDℓ, (Q.fixStDℓ : ℤ) * Q.scaleDℓ, (Q.fixHiDℓ : ℤ) * Q.scaleDℓ) := by
  have hH : ¬ (Q.aFixSeg s).val < Q.qolK := by unfold aFixSeg; dsimp only; omega
  have hSub : (Q.aFixSeg s).val < 2 * Q.qolK := by
    have hK := Q.qolK_eq; unfold aFixSeg; dsimp only; omega
  have hb : (Q.aFixSeg s).val - Q.qolK < Q.nPiArcs := by unfold aFixSeg; dsimp only; omega
  unfold qolBounds; simp only [dif_neg hH, dif_pos hSub, dif_pos hb]

theorem Valid.bounds_aEdgeSeg {Q : QOLOracleData} (h : Q.Valid)
    (idx : Fin Q.mIn) (s : Fin (2 * Q.k)) :
    let e := Q.actEdge idx
    Q.qolBounds h (Q.aEdgeSeg idx s) =
      ((Q.edgeLoDℓ e : ℤ) * Q.scaleDℓ, (Q.edgeStDℓ e : ℤ) * Q.scaleDℓ,
       (Q.edgeHiDℓ e : ℤ) * Q.scaleDℓ) := by
  have hm0 : 0 < Q.mIn := Nat.pos_of_ne_zero (by intro hz; exact Fin.elim0 (hz ▸ idx))
  have hH : ¬ (Q.aEdgeSeg idx s).val < Q.qolK := by unfold aEdgeSeg; dsimp only; omega
  have hSub : (Q.aEdgeSeg idx s).val < 2 * Q.qolK := by
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
    have hK := Q.qolK_eq; have := Q.nEdgeArcs_eq; unfold aEdgeSeg; dsimp only; omega
  have hb1 : ¬ (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs := by unfold aEdgeSeg; dsimp only; omega
  have hb2 : (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
    have := Q.nEdgeArcs_eq; unfold aEdgeSeg; dsimp only; omega
  have hoff : (Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs =
      2 * ((s.val / 2) * Q.mIn + idx.val) + s.val % 2 := by unfold aEdgeSeg; dsimp only; omega
  have hq : ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) / 2 = (s.val / 2) * Q.mIn + idx.val := by
    rw [hoff]; omega
  have hi : ((s.val / 2) * Q.mIn + idx.val) % Q.mIn = idx.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
  have hidx_eq : (⟨((s.val / 2) * Q.mIn + idx.val) % Q.mIn, Nat.mod_lt _ hm0⟩ : Fin Q.mIn) = idx :=
    Fin.ext hi
  unfold qolBounds
  simp only [dif_neg hH, dif_pos hSub, dif_neg hb1, dif_pos hb2, hq, hidx_eq]

theorem Valid.bounds_aDSeg {Q : QOLOracleData} (h : Q.Valid)
    (v : Fin Q.n) (s : Fin (2 * Q.k)) :
    Q.qolBounds h (Q.aDSeg v s) =
      ((Q.dArcLoDℓ : ℤ) * Q.scaleDℓ, (Q.dArcStDℓ : ℤ) * Q.scaleDℓ, (Q.dArcHiDℓ : ℤ) * Q.scaleDℓ) := by
  have hH : ¬ (Q.aDSeg v s).val < Q.qolK := by unfold aDSeg; dsimp only; omega
  have hSub : (Q.aDSeg v s).val < 2 * Q.qolK := by
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) v.isLt
    have hK := Q.qolK_eq; have := Q.nDArcs_eq; unfold aDSeg; dsimp only; omega
  have hb1 : ¬ (Q.aDSeg v s).val - Q.qolK < Q.nPiArcs := by unfold aDSeg; dsimp only; omega
  have hb2 : ¬ (Q.aDSeg v s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
    unfold aDSeg; dsimp only; omega
  unfold qolBounds; simp only [dif_neg hH, dif_pos hSub, dif_neg hb1, dif_neg hb2]

theorem Valid.bounds_aFixRet {Q : QOLOracleData} (h : Q.Valid) :
    Q.qolBounds h Q.aFixRet =
      ((Q.fixLoDℓ : ℤ) * Q.scaleDℓ, (Q.fixStDℓ : ℤ) * Q.scaleDℓ, (Q.fixHiDℓ : ℤ) * Q.scaleDℓ) := by
  have h1 : ¬ Q.aFixRet.val < Q.qolK := by unfold aFixRet; dsimp only; omega
  have h2 : ¬ Q.aFixRet.val < 2 * Q.qolK := by unfold aFixRet; dsimp only; omega
  have hr : Q.aFixRet.val - 2 * Q.qolK = 0 := by unfold aFixRet; dsimp only; omega
  unfold qolBounds; simp only [dif_neg h1, dif_neg h2, hr, ↓reduceDIte]

theorem Valid.bounds_aSlack {Q : QOLOracleData} (h : Q.Valid) :
    Q.qolBounds h Q.aSlack =
      ((Q.slackLoDℓ : ℤ) * Q.scaleDℓ, (Q.slackStDℓ : ℤ) * Q.scaleDℓ,
       (Q.slackHiDℓ : ℤ) * Q.scaleDℓ) := by
  have h1 : ¬ Q.aSlack.val < Q.qolK := by unfold aSlack; dsimp only; omega
  have h2 : ¬ Q.aSlack.val < 2 * Q.qolK := by unfold aSlack; dsimp only; omega
  have hr : Q.aSlack.val - 2 * Q.qolK = 1 := by unfold aSlack; dsimp only; omega
  unfold qolBounds
  simp only [dif_neg h1, dif_neg h2, hr, dif_neg (by decide : ¬ (1 : ℕ) = 0), ↓reduceDIte]

theorem Valid.bounds_aRet {Q : QOLOracleData} (h : Q.Valid) :
    Q.qolBounds h Q.aRet =
      ((Q.retLoDℓ : ℤ) * Q.scaleDℓ, (Q.retStDℓ : ℤ) * Q.scaleDℓ, (Q.retHiDℓ : ℤ) * Q.scaleDℓ) := by
  have h1 : ¬ Q.aRet.val < Q.qolK := by unfold aRet; dsimp only; omega
  have h2 : ¬ Q.aRet.val < 2 * Q.qolK := by unfold aRet; dsimp only; omega
  have hr : Q.aRet.val - 2 * Q.qolK = 2 := by unfold aRet; dsimp only; omega
  unfold qolBounds
  simp only [dif_neg h1, dif_neg h2, hr, dif_neg (by decide : ¬ (2 : ℕ) = 0),
    dif_neg (by decide : ¬ (2 : ℕ) = 1), ↓reduceDIte]

theorem Valid.bounds_aGate {Q : QOLOracleData} (h : Q.Valid) (i : Fin Q.nAct) :
    let v := Q.actVert i
    Q.qolBounds h (Q.aGate i) =
      ((Q.gateLoDℓ v : ℤ) * Q.scaleDℓ, (Q.gateStDℓ v : ℤ) * Q.scaleDℓ,
       (Q.gateHiDℓ v : ℤ) * Q.scaleDℓ) := by
  have h1 : ¬ (Q.aGate i).val < Q.qolK := by unfold aGate; dsimp only; omega
  have h2 : ¬ (Q.aGate i).val < 2 * Q.qolK := by unfold aGate; dsimp only; omega
  have hr : (Q.aGate i).val - 2 * Q.qolK = 3 + i.val := by unfold aGate; dsimp only; omega
  have hr0 : ¬ 3 + i.val = 0 := by omega
  have hr1 : ¬ 3 + i.val = 1 := by omega
  have hr2 : ¬ 3 + i.val = 2 := by omega
  have hi : (⟨3 + i.val - 3, by omega⟩ : Fin Q.nAct) = i := Fin.ext (by dsimp only; omega)
  unfold qolBounds
  simp only [dif_neg h1, dif_neg h2, hr, dif_neg hr0, dif_neg hr1, dif_neg hr2, hi]

theorem Valid.qolDemand_vH {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (hw : Q.vH j.val v.val < Q.qolN) :
    Q.qolDemand h ⟨Q.vH j.val v.val, hw⟩ =
      -(((Q.piNum v : ℤ) * Q.fNum v j) * (Q.scaleDem : ℤ)) := by
  have hwH : Q.vH j.val v.val < Q.nVertsH := by
    unfold vH nVertsH; have := mul_add_lt_mul j.isLt (Nat.lt_succ_of_lt v.isLt); omega
  have hj : Q.vH j.val v.val / (Q.n + 1) = j.val := by
    unfold vH; rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos Q.n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt v.isLt), Nat.add_zero]
  have hv : Q.vH j.val v.val % (Q.n + 1) = v.val := by
    unfold vH; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt v.isLt)]
  have hv_lt : Q.vH j.val v.val % (Q.n + 1) < Q.n := by rw [hv]; exact v.isLt
  have hv_eq : (⟨Q.vH j.val v.val % (Q.n + 1), hv_lt⟩ : Fin Q.n) = v := Fin.ext hv
  have hj_eq : (⟨Q.vH j.val v.val / (Q.n + 1), by rw [hj]; exact j.isLt⟩ : Fin Q.k) = j := Fin.ext hj
  unfold qolDemand; dsimp only
  rw [dif_pos hwH, dif_pos hv_lt]; simp only [hv_eq, hj_eq]

theorem Valid.qolDemand_rH {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (hw : Q.rH j.val < Q.qolN) :
    Q.qolDemand h ⟨Q.rH j.val, hw⟩ = 0 := by
  have hwH : Q.rH j.val < Q.nVertsH := by
    unfold rH nVertsH; have := mul_add_lt_mul j.isLt (Nat.lt_succ_self Q.n); omega
  have hv : Q.rH j.val % (Q.n + 1) = Q.n := by
    unfold rH; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self Q.n)]
  unfold qolDemand; dsimp only
  rw [dif_pos hwH, dif_neg (by rw [hv]; omega)]

theorem Valid.qolDemand_Gsub {Q : QOLOracleData} (h : Q.Valid)
    (w : Fin Q.qolN) (hw : Q.nVertsH ≤ w.val) :
    Q.qolDemand h w = 0 := by
  unfold qolDemand; rw [dif_neg (by omega)]

/-- Every vertex demand satisfies `(qolDemand h w).natAbs ≤ qolU ^ 2`. -/
theorem Valid.qolDemand_small {Q : QOLOracleData} (h : Q.Valid) (w : Fin Q.qolN) :
    (Q.qolDemand h w).natAbs ≤ Q.qolU ^ 2 := by
  unfold qolDemand
  by_cases hw : w.val < Q.nVertsH
  · rw [dif_pos hw]; dsimp only
    by_cases hv : w.val % (Q.n + 1) < Q.n
    · rw [dif_pos hv]
      have hpi : Q.piNum ⟨w.val % (Q.n + 1), hv⟩ ≤ Q.D_π := by
        rw [← h.piNum_sum]
        exact Finset.single_le_sum (f := Q.piNum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hj : w.val / (Q.n + 1) < Q.k := by
        unfold nVertsH at hw
        exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos Q.n)).mpr hw
      let vi : Fin Q.n := ⟨w.val % (Q.n + 1), hv⟩
      let ji : Fin Q.k := ⟨w.val / (Q.n + 1), hj⟩
      have hf : (Q.fNum vi ji).natAbs ≤ Q.fMaxNum :=
        le_trans
          (Finset.le_sup (f := fun j' => (Q.fNum vi j').natAbs) (Finset.mem_univ ji))
          (Finset.le_sup (f := fun v' => Finset.univ.sup fun j' => (Q.fNum v' j').natAbs)
            (Finset.mem_univ vi))
      have hfU : Q.fMaxNum ≤ Q.qolU := by
        have h1 := h.qolU_ge_Ureq
        have h2 : Q.fMaxNum + 1 ≤ Q.Ureq :=
          le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_max_right _ _)))))
        omega
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hDf := h.D_f_pos
      calc Q.piNum _ * (Q.fNum _ _).natAbs * Q.scaleDem
          ≤ Q.D_π * Q.fMaxNum * Q.scaleDem := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpi hf)
        _ ≤ Q.D_π * Q.fMaxNum * (Q.D_f * Q.scaleDem) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hDf)
        _ = Q.fMaxNum * Q.qolU := by rw [Q.qolU_eq_dem]; ring
        _ ≤ Q.qolU * Q.qolU := Nat.mul_le_mul_right _ hfU
        _ = Q.qolU ^ 2 := (sq Q.qolU).symm
    · rw [dif_neg hv]; simp
  · rw [dif_neg hw]; simp

/-- Exact integer balance `inflow start w = demand w` at every vertex `w : Fin Q.qolN`. -/
theorem Valid.qolStart_balance {Q : QOLOracleData} (h : Q.Valid) (w : Fin Q.qolN) :
    (Q.toSqOverLinData h).toNetData.graph.inflow (Q.toSqOverLinData h).start w =
      (Q.toSqOverLinData h).demand w := by
  let f : Fin Q.qolM → ℤ := fun a => (Q.qolBounds h a).2.1
  change (Q.toSqOverLinData h).toNetData.graph.inflow f w = Q.qolDemand h w
  rcases h.vertex_cases w with ⟨j, v, hw⟩ | ⟨j, hw⟩ | hw | hw | hw | hw |
      ⟨i, hw⟩ | ⟨i, hw⟩ | ⟨s, hs, hw⟩ | ⟨idx, s, hs, hw⟩ | ⟨v, s, hs, hw⟩
  · -- `w = vH j v`
    have hw' : w = ⟨Q.vH j.val v.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vH f j v, h.qolDemand_vH]
    dsimp only [f]
    rw [h.start_aPi j v 1, h.start_aPi j v 0, h.start_aD j v 1, h.start_aD j v 0]
    have hE0 : ∀ idx : Fin Q.mIn,
        (Q.qolBounds h (Q.aNum (Q.bEdge h j idx 0))).2.1 -
          (Q.qolBounds h (Q.aNum (Q.bEdge h j idx 1))).2.1 = 0 := fun idx => by
      rw [h.start_aEdge j idx 0, h.start_aEdge j idx 1, sub_self]
    have hE1 : ∀ idx : Fin Q.mIn,
        (Q.qolBounds h (Q.aNum (Q.bEdge h j idx 1))).2.1 -
          (Q.qolBounds h (Q.aNum (Q.bEdge h j idx 0))).2.1 = 0 := fun idx => by
      rw [h.start_aEdge j idx 0, h.start_aEdge j idx 1, sub_self]
    simp only [hE0, hE1, ite_self, add_zero, Finset.sum_const_zero, sub_self,
      Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0)]
    have hmax : ∀ z : ℤ, max 0 (-z) - max 0 z = -z := fun z => by omega
    linarith [hmax ((Q.piNum v : ℤ) * Q.fNum v j * (Q.scaleDem : ℤ))]
  · -- `w = rH j`
    have hw' : w = ⟨Q.rH j.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_rH f j, h.qolDemand_rH]
    dsimp only [f]
    have hD0 : ∑ v : Fin Q.n,
        ((Q.qolBounds h (Q.aNum (Q.bD h j v 0))).2.1 -
          (Q.qolBounds h (Q.aNum (Q.bD h j v 1))).2.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [h.start_aD j v 0, h.start_aD j v 1, sub_self]
    rw [hD0, add_zero]
    have hPi : ∑ v : Fin Q.n,
        ((Q.qolBounds h (Q.aNum (Q.bPi h j v 0))).2.1 -
          (Q.qolBounds h (Q.aNum (Q.bPi h j v 1))).2.1) =
        (∑ v : Fin Q.n, (Q.piNum v : ℤ) * Q.fNum v j) * (Q.scaleDem : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [h.start_aPi j v 0, h.start_aPi j v 1]
      simp only [Fin.val_zero, Fin.val_one, ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0)]
      have hmax : ∀ z : ℤ, max 0 z - max 0 (-z) = z := fun z => by omega
      linarith [hmax ((Q.piNum v : ℤ) * Q.fNum v j * (Q.scaleDem : ℤ))]
    rw [hPi, h.fHat_centred_int j, zero_mul]
  · -- `w = vS0`
    have hw' : w = ⟨Q.vS0, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vS0 f, h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vS0; omega)]
    dsimp only [f]; rw [h.bounds_aFixRet, h.bounds_aFixSeg]; dsimp only; ring
  · -- `w = vT0`
    have hw' : w = ⟨Q.vT0, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vT0 f, h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vT0; omega)]
    dsimp only [f]; rw [h.bounds_aFixRet, h.bounds_aFixSeg]; dsimp only; ring
  · -- `w = vSd`
    have hw' : w = ⟨Q.vSd, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vSd f, h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vSd; omega)]
    dsimp only [f]; rw [h.bounds_aRet, h.bounds_aSlack]
    simp_rw [h.bounds_aDSeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : Q.n * Q.dArcStDℓ + Q.slackStDℓ = Q.retStDℓ := by
      unfold dArcStDℓ dArcLoDℓ slackStDℓ retStDℓ Dℓ; ring
    have heqZ : (Q.n : ℤ) * (Q.dArcStDℓ : ℤ) + (Q.slackStDℓ : ℤ) = (Q.retStDℓ : ℤ) := by
      exact_mod_cast heq
    linear_combination -(Q.scaleDℓ : ℤ) * heqZ
  · -- `w = vTd`
    have hw' : w = ⟨Q.vTd, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vTd f, h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vTd; omega)]
    dsimp only [f]; rw [h.bounds_aRet, h.bounds_aSlack]
    simp_rw [h.bounds_aDSeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : Q.n * Q.dArcStDℓ + Q.slackStDℓ = Q.retStDℓ := by
      unfold dArcStDℓ dArcLoDℓ slackStDℓ retStDℓ Dℓ; ring
    have heqZ : (Q.n : ℤ) * (Q.dArcStDℓ : ℤ) + (Q.slackStDℓ : ℤ) = (Q.retStDℓ : ℤ) := by
      exact_mod_cast heq
    linear_combination (Q.scaleDℓ : ℤ) * heqZ
  · -- `w = vGateIn i`
    have hw' : w = ⟨Q.vGateIn i.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']
    erw [h.inflow_vGateIn f i, h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vGateIn; omega)]
    dsimp only [f]; rw [h.bounds_aGate]
    simp_rw [h.bounds_aEdgeSeg]
    -- Sum of `hCirc (actEdge idx)` over `head = actVert i` equals `hCircOut (actVert i)`
    have hsum_nat : (∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then Q.hCirc (Q.actEdge idx) else 0) =
        Q.hCircOut (Q.actVert i) := by
      rw [← h.hCirc_bal (Q.actVert i)]; unfold hCircIn; rw [Finset.sum_filter]
      have himg := Finset.sum_image
        (f := fun e : Fin Q.m => if Q.head e = Q.actVert i then Q.hCirc e else 0)
        (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ heq => h.actEdge_inj heq)
      rw [← himg]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      by_cases hhe : Q.head e = Q.actVert i
      · rw [if_pos hhe]
        have hne : Q.comp (Q.tail e) ≠ Q.comp (Q.head e) := by
          intro hEq
          obtain ⟨idx, hidx⟩ := h.actEdge_surj e hEq
          exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
        exact h.hCirc_zero e hne
      · exact if_neg hhe
    have hsum_int : (∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then
          ((Q.edgeStDℓ (Q.actEdge idx) : ℤ) * (Q.scaleDℓ : ℤ)) else 0) =
        (Q.gateStDℓ (Q.actVert i) : ℤ) * (Q.scaleDℓ : ℤ) := by
      have hfactor : ∀ idx : Fin Q.mIn,
          (if Q.head (Q.actEdge idx) = Q.actVert i then
            ((Q.edgeStDℓ (Q.actEdge idx) : ℤ) * (Q.scaleDℓ : ℤ)) else 0) =
          (8 * (Q.n : ℤ) * (Q.ε₀Den : ℤ) * (Q.scaleDℓ : ℤ)) *
            ((if Q.head (Q.actEdge idx) = Q.actVert i then Q.hCirc (Q.actEdge idx) else 0 : ℕ) : ℤ) := by
        intro idx; split_ifs
        · unfold edgeStDℓ; push_cast; ring
        · simp
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← Nat.cast_sum, hsum_nat]
      unfold gateStDℓ; push_cast; ring
    rw [hsum_int, sub_self]
  · -- `w = vGateOut i`
    have hw' : w = ⟨Q.vGateOut i.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']
    erw [h.inflow_vGateOut f i,
      h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vGateOut; omega)]
    dsimp only [f]; rw [h.bounds_aGate]
    simp_rw [h.bounds_aEdgeSeg]
    have hsum_nat : (∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then Q.hCirc (Q.actEdge idx) else 0) =
        Q.hCircOut (Q.actVert i) := by
      unfold hCircOut; rw [Finset.sum_filter]
      have himg := Finset.sum_image
        (f := fun e : Fin Q.m => if Q.tail e = Q.actVert i then Q.hCirc e else 0)
        (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ heq => h.actEdge_inj heq)
      rw [← himg]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      by_cases hte : Q.tail e = Q.actVert i
      · rw [if_pos hte]
        have hne : Q.comp (Q.tail e) ≠ Q.comp (Q.head e) := by
          intro hEq
          obtain ⟨idx, hidx⟩ := h.actEdge_surj e hEq
          exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
        exact h.hCirc_zero e hne
      · exact if_neg hte
    have hsum_int : (∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then
          ((Q.edgeStDℓ (Q.actEdge idx) : ℤ) * (Q.scaleDℓ : ℤ)) else 0) =
        (Q.gateStDℓ (Q.actVert i) : ℤ) * (Q.scaleDℓ : ℤ) := by
      have hfactor : ∀ idx : Fin Q.mIn,
          (if Q.tail (Q.actEdge idx) = Q.actVert i then
            ((Q.edgeStDℓ (Q.actEdge idx) : ℤ) * (Q.scaleDℓ : ℤ)) else 0) =
          (8 * (Q.n : ℤ) * (Q.ε₀Den : ℤ) * (Q.scaleDℓ : ℤ)) *
            ((if Q.tail (Q.actEdge idx) = Q.actVert i then Q.hCirc (Q.actEdge idx) else 0 : ℕ) : ℤ) := by
        intro idx; split_ifs
        · unfold edgeStDℓ; push_cast; ring
        · simp
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← Nat.cast_sum, hsum_nat]
      unfold gateStDℓ; push_cast; ring
    rw [hsum_int, sub_self]
  · -- `w = vFixInt s`
    have hw' : w = ⟨Q.vFixInt s, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']
    erw [h.inflow_vFixInt f s hs,
      h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vFixInt; omega)]
    dsimp only [f]; rw [h.bounds_aFixSeg, h.bounds_aFixSeg]; dsimp only; ring
  · -- `w = vEdgeInt idx s`
    have hw' : w = ⟨Q.vEdgeInt idx.val s, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']
    erw [h.inflow_vEdgeInt f idx s hs,
      h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vEdgeInt; omega)]
    dsimp only [f]; rw [h.bounds_aEdgeSeg, h.bounds_aEdgeSeg]; dsimp only; ring
  · -- `w = vDInt v s`
    have hw' : w = ⟨Q.vDInt v.val s, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']
    erw [h.inflow_vDInt f v s hs,
      h.qolDemand_Gsub _ (by simp only [Fin.val_mk]; unfold vDInt; omega)]
    dsimp only [f]; rw [h.bounds_aDSeg, h.bounds_aDSeg]; dsimp only; ring

/-- Exact numerator and denominator load evaluation in `Q.toSqOverLinData h`. -/
theorem Valid.load_numGroup {Q : QOLOracleData} (h : Q.Valid) (f : Fin Q.qolM → ℝ) (b : Fin Q.qolK) :
    (Q.toSqOverLinData h).load f ((Q.toSqOverLinData h).numGroup b) = f (Q.aNum b) := by
  have hU : (Q.qolU : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.qolU_pos
  unfold SqOverLinData.load
  erw [Finset.sum_eq_single (Q.aNum b)]
  · have hlow : (Q.toSqOverLinData h).lower (Q.aNum b) = 0 := by
      unfold toSqOverLinData qolBounds aNum
      dsimp only; rw [dif_pos b.isLt]; split_ifs <;> rfl
    have hcoeff : (Q.toSqOverLinData h).coeff (Q.aNum b) = Q.qolU := by
      unfold toSqOverLinData aNum; dsimp only; rw [dif_pos b.isLt]
    rw [hcoeff, hlow]
    unfold toSqOverLinData NetData.val; dsimp only
    simp [div_self hU]
  · intro a ha hne
    exfalso; apply hne
    have hgrp : (Q.toSqOverLinData h).group a = (Q.toSqOverLinData h).numGroup b :=
      (Finset.mem_filter.mp ha).2
    unfold toSqOverLinData at hgrp; dsimp only at hgrp
    have hv := congrArg Fin.val hgrp; simp only [Fin.val_mk] at hv
    split_ifs at hv with h1 h2
    · exact Fin.ext hv
    · simp only [Fin.val_mk] at hv; omega
    · simp only [Fin.val_mk] at hv; omega
  · intro hnot; exfalso; apply hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold toSqOverLinData aNum; dsimp only; rw [dif_pos b.isLt]⟩

/-- Exact denominator expression `load f (denGroup b) + offset b / U = 2 * w_b * f(K + b)`. -/
theorem Valid.den_expr_eq {Q : QOLOracleData} (h : Q.Valid) (f : Fin Q.qolM → ℝ) (b : Fin Q.qolK) :
    (Q.toSqOverLinData h).load f ((Q.toSqOverLinData h).denGroup b) +
        ((Q.toSqOverLinData h).offset b : ℝ) / (Q.toSqOverLinData h).U =
      2 * Q.blockWeight h b * f ⟨Q.qolK + b.val, by unfold qolM; omega⟩ := by
  set aDen : Fin Q.qolM := ⟨Q.qolK + b.val, by unfold qolM; omega⟩
  have hU : (Q.qolU : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.qolU_pos
  have hDw : (Q.Dw : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.Dw_pos
  have hDℓ : (Q.Dℓ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.Dℓ_pos
  have hscDℓ : (Q.scaleDℓ : ℝ) ≠ 0 := by
    unfold scaleDℓ; have := h.Dw_pos; have := h.D_f_pos; positivity
  have hscDw : (Q.scaleDw : ℝ) ≠ 0 := by
    unfold scaleDw; have := h.Dℓ_pos; have := h.D_f_pos; positivity
  have hload : (Q.toSqOverLinData h).load f ((Q.toSqOverLinData h).denGroup b) =
      2 * Q.blockWeight h b * (f aDen - (Q.blockLoDℓ h b : ℝ) / Q.Dℓ) := by
    unfold SqOverLinData.load
    erw [Finset.sum_eq_single aDen]
    · have hcoeff : ((Q.toSqOverLinData h).coeff aDen : ℝ) / (Q.toSqOverLinData h).U =
          2 * Q.blockWeight h b := by
        have h1 : ¬ aDen.val < Q.qolK := by dsimp only [aDen]; omega
        have h2 : aDen.val < 2 * Q.qolK := by dsimp only [aDen]; omega
        have hb_eq : (⟨aDen.val - Q.qolK, by omega⟩ : Fin Q.qolK) = b :=
          Fin.ext (by dsimp only [aDen]; omega)
        unfold toSqOverLinData; dsimp only
        rw [dif_neg h1, dif_pos h2, hb_eq, ← h.twoWDwAt_eq b, Q.qolU_eq_Dw]
        push_cast; field_simp [hDw, hscDw]
      have hlow : (Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).lower aDen) =
          (Q.blockLoDℓ h b : ℝ) / Q.Dℓ := by
        have hlow_int : (Q.toSqOverLinData h).lower aDen =
            (Q.blockLoDℓ h b : ℤ) * (Q.scaleDℓ : ℤ) := by
          have h1 : ¬ aDen.val < Q.qolK := by dsimp only [aDen]; omega
          have h2 : aDen.val < 2 * Q.qolK := by dsimp only [aDen]; omega
          have hsub : aDen.val - Q.qolK = b.val := by dsimp only [aDen]; omega
          unfold toSqOverLinData qolBounds blockLoDℓ; dsimp only
          simp only [dif_neg h1, dif_pos h2, hsub]
          split_ifs <;> rfl
        rw [hlow_int]; unfold toSqOverLinData NetData.val; dsimp only
        rw [Q.qolU_eq_Dℓ]; push_cast; field_simp [hDℓ, hscDℓ]
      rw [hcoeff, hlow]
    · intro a ha hne
      exfalso; apply hne
      have hgrp : (Q.toSqOverLinData h).group a = (Q.toSqOverLinData h).denGroup b :=
        (Finset.mem_filter.mp ha).2
      unfold toSqOverLinData at hgrp; dsimp only at hgrp
      have hv := congrArg Fin.val hgrp; simp only [Fin.val_mk] at hv
      split_ifs at hv with h1 h2
      · simp only [Fin.val_mk] at hv; omega
      · exact Fin.ext hv
      · simp only [Fin.val_mk] at hv; omega
    · intro hnot; exfalso; apply hnot
      have h1 : ¬ aDen.val < Q.qolK := by dsimp only [aDen]; omega
      have h2 : aDen.val < 2 * Q.qolK := by dsimp only [aDen]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold toSqOverLinData; dsimp only; rw [dif_neg h1, dif_pos h2]⟩
  rw [hload]
  have hoff : ((Q.toSqOverLinData h).offset b : ℝ) / (Q.toSqOverLinData h).U =
      2 * Q.blockWeight h b * ((Q.blockLoDℓ h b : ℝ) / Q.Dℓ) := h.offset_eq_real b
  rw [hoff]; ring

/-- Energy of any flow `f` in `Q.toSqOverLinData h` equals
`∑ b : Fin Q.qolK, (f (aNum b)) ^ 2 / (2 * w_b * f (K + b))`. -/
theorem Valid.energy_eq {Q : QOLOracleData} (h : Q.Valid) (f : Fin Q.qolM → ℝ) :
    (Q.toSqOverLinData h).energy f =
      ∑ b : Fin Q.qolK, (f (Q.aNum b)) ^ 2 /
        (2 * Q.blockWeight h b * f ⟨Q.qolK + b.val, by unfold qolM; omega⟩) := by
  unfold SqOverLinData.energy
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h.load_numGroup f b, h.den_expr_eq f b]

/-- Every routing arc's starting flow satisfies `0 ≤ startFlow (aNum b) ≤ 1 + fMaxNum`. -/
theorem Valid.startFlow_num_le {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    0 ≤ (Q.toSqOverLinData h).toNetData.startFlow (Q.aNum b) ∧
    (Q.toSqOverLinData h).toNetData.startFlow (Q.aNum b) ≤ (1 + Q.fMaxNum : ℝ) := by
  have hU_pos : (0 : ℝ) < Q.qolU := by exact_mod_cast h.qolU_pos
  unfold NetData.startFlow NetData.val toSqOverLinData; dsimp only
  have hst_le : 0 ≤ (Q.qolBounds h (Q.aNum b)).2.1 ∧
      (Q.qolBounds h (Q.aNum b)).2.1 ≤ ((1 + Q.fMaxNum : ℕ) : ℤ) * (Q.qolU : ℤ) := by
    obtain ⟨x, hx⟩ := (Q.qolKEquiv h).surjective b
    subst hx
    rcases x with ⟨j, v, dir⟩ | (⟨j, idx, dir⟩ | ⟨j, v, dir⟩)
    · dsimp only [qolKEquiv, Equiv.coe_fn_mk]
      rw [h.start_aPi j v dir]
      have hpi_le : Q.piNum v ≤ Q.D_π := by
        rw [← h.piNum_sum]
        exact Finset.single_le_sum (f := Q.piNum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hf_le : (Q.fNum v j).natAbs ≤ Q.fMaxNum :=
        le_trans (Finset.le_sup (f := fun j' => (Q.fNum v j').natAbs) (Finset.mem_univ _))
          (Finset.le_sup (f := fun v' => Finset.univ.sup fun j' => (Q.fNum v' j').natAbs)
            (Finset.mem_univ _))
      let pf : ℤ := (Q.piNum v : ℤ) * Q.fNum v j * (Q.scaleDem : ℤ)
      have hpf_abs : |pf| ≤ (Q.fMaxNum : ℤ) * (Q.qolU : ℤ) := by
        have habs : |pf| = ((Q.piNum v * (Q.fNum v j).natAbs * Q.scaleDem : ℕ) : ℤ) := by
          dsimp only [pf]
          rw [abs_mul, abs_mul, Int.abs_natCast, Int.abs_natCast, ← Int.natCast_natAbs]
          push_cast; ring
        rw [habs]
        have hDf := h.D_f_pos
        have hprod : Q.piNum v * (Q.fNum v j).natAbs * Q.scaleDem ≤ Q.fMaxNum * Q.qolU := by
          calc Q.piNum v * (Q.fNum v j).natAbs * Q.scaleDem
              ≤ Q.D_π * Q.fMaxNum * Q.scaleDem := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpi_le hf_le)
            _ ≤ Q.D_π * Q.fMaxNum * (Q.D_f * Q.scaleDem) :=
                Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hDf)
            _ = Q.fMaxNum * Q.qolU := by rw [Q.qolU_eq_dem]; ring
        exact_mod_cast hprod
      have hmnn : (0 : ℤ) ≤ if dir.val = 0 then max 0 pf else max 0 (-pf) := by
        split_ifs <;> exact le_max_left _ _
      have hmle : (if dir.val = 0 then max 0 pf else max 0 (-pf)) ≤
          (Q.fMaxNum : ℤ) * (Q.qolU : ℤ) := by
        split_ifs
        · exact max_le (by positivity) ((le_abs_self pf).trans hpf_abs)
        · exact max_le (by positivity) ((neg_le_abs pf).trans hpf_abs)
      push_cast; constructor <;> linarith
    · dsimp only [qolKEquiv, Equiv.coe_fn_mk]
      rw [h.start_aEdge j idx dir]
      push_cast; constructor <;> nlinarith
    · dsimp only [qolKEquiv, Equiv.coe_fn_mk]
      rw [h.start_aD j v dir]
      push_cast; constructor <;> nlinarith
  constructor
  · exact div_nonneg (by exact_mod_cast hst_le.1) hU_pos.le
  · rw [div_le_iff₀ hU_pos]
    have h2 : ((Q.qolBounds h (Q.aNum b)).2.1 : ℝ) ≤ ((1 + Q.fMaxNum : ℕ) : ℝ) * (Q.qolU : ℝ) := by
      exact_mod_cast hst_le.2
    push_cast at h2; exact h2

/-- Master validity proof: `(Q.toSqOverLinData h).Valid`. -/
theorem Valid.toSqOverLinData_valid {Q : QOLOracleData} (h : Q.Valid) :
    (Q.toSqOverLinData h).Valid := by
  have hU_pos := h.qolU_pos
  have hU_ge := h.qolU_ge_Ureq
  have hNet : (Q.toSqOverLinData h).toNetData.Valid := {
    eps_pos := by
      unfold toSqOverLinData qolEps; dsimp only
      have hdiv : 4 * Q.ε₀Den ∣ Q.qolU := by
        unfold qolU Dbase Dℓ
        exact ⟨4 * Q.n * Q.U_c * (Q.hCircSum + 1) * Q.Dw * Q.D_f * (Q.Ureq + 1), by ring⟩
      have hq : 1 ≤ Q.qolU / (4 * Q.ε₀Den) := by
        have hpos : 0 < 4 * Q.ε₀Den := by have := h.ε₀Den_pos; omega
        have hle : 4 * Q.ε₀Den ≤ Q.qolU := Nat.le_of_dvd hU_pos hdiv
        exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      exact Nat.mul_pos h.ε₀Num_pos hq
    eps_le := by
      unfold toSqOverLinData; dsimp only
      have hr : (Q.qolEps : ℝ) / Q.qolU = Q.ε₀Real / 4 := h.qolEps_eq_real
      have h1 : (Q.qolEps : ℝ) ≤ Q.qolU := by
        have hε := h.ε₀_le
        have hU' : (0 : ℝ) < Q.qolU := by exact_mod_cast hU_pos
        have hεR : Q.ε₀Real ≤ 1 / 32 := by
          unfold ε₀Real
          rw [div_le_div_iff₀ (by exact_mod_cast h.ε₀Den_pos) (by positivity)]
          exact_mod_cast (show Q.ε₀Num * 32 ≤ 1 * Q.ε₀Den by omega)
        have : (Q.qolEps : ℝ) / Q.qolU ≤ 1 := by linarith
        exact (div_le_one hU').mp this
      exact_mod_cast h1
    delta_pos := le_rfl
    delta_le := hU_pos
    lower_small := fun a => by
      have hok := h.qolBounds_ok a
      have : ((Q.qolBounds h a).1.natAbs : ℤ) ≤ (Q.qolU : ℤ) ^ 2 := by
        rw [← Int.abs_eq_natAbs]; exact hok.2.2.1
      exact_mod_cast this
    upper_small := fun a => by
      have hok := h.qolBounds_ok a
      have : ((Q.qolBounds h a).2.2.natAbs : ℤ) ≤ (Q.qolU : ℤ) ^ 2 := by
        rw [← Int.abs_eq_natAbs]; exact hok.2.2.2
      exact_mod_cast this
    start_small := fun a => by
      have hok := h.qolBounds_ok a
      have habs : |(Q.qolBounds h a).2.1| ≤ (Q.qolU : ℤ) ^ 2 :=
        abs_le.mpr ⟨by have := (abs_le.mp hok.2.2.1).1; omega,
                    by have := (abs_le.mp hok.2.2.2).2; omega⟩
      have : ((Q.qolBounds h a).2.1.natAbs : ℤ) ≤ (Q.qolU : ℤ) ^ 2 := by
        rw [← Int.abs_eq_natAbs]; exact habs
      exact_mod_cast this
    demand_small := h.qolDemand_small
    interior := fun a => ⟨(h.qolBounds_ok a).1, (h.qolBounds_ok a).2.1⟩
    balance := h.qolStart_balance
  }
  refine ⟨hNet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `onto : Function.Surjective group`
    intro j
    by_cases h1 : j.val < Q.qolK
    · refine ⟨⟨j.val, by dsimp only [toSqOverLinData, qolM]; omega⟩, ?_⟩
      unfold toSqOverLinData; dsimp only; rw [dif_pos h1]; exact Fin.ext rfl
    · by_cases h2 : j.val < 2 * Q.qolK
      · refine ⟨⟨j.val, by dsimp only [toSqOverLinData, qolM]; omega⟩, ?_⟩
        unfold toSqOverLinData; dsimp only; rw [dif_neg h1, dif_pos h2]; exact Fin.ext rfl
      · refine ⟨Q.aFixRet, ?_⟩
        have hjeq : j.val = 2 * Q.qolK := by
          have hj := j.isLt; dsimp only [toSqOverLinData, qolJ] at hj; omega
        unfold toSqOverLinData aFixRet; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega)]; exact Fin.ext hjeq.symm
  · -- `coeff_pos`
    intro a; unfold toSqOverLinData; dsimp only
    split_ifs with h1 h2
    · exact hU_pos
    · exact Nat.mul_pos (h.twoWDwAt_pos _)
        (Nat.mul_pos (Nat.mul_pos h.Dℓ_pos h.D_f_pos) (Nat.succ_pos _))
    · exact le_rfl
  · -- `coeff_le`
    intro a; unfold toSqOverLinData; dsimp only
    split_ifs with h1 h2
    · rw [sq]; exact Nat.le_mul_of_pos_left _ hU_pos
    · have hw := h.twoWDwAt_le ⟨a.val - Q.qolK, by omega⟩
      have hwU : Q.wMax ≤ Q.qolU := by
        have hUr : 2 * Q.wMax + 2 ≤ Q.Ureq :=
          le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))
        omega
      calc Q.twoWDwAt h _ * Q.scaleDw
          ≤ (Q.wMax * Q.Dw) * Q.scaleDw := Nat.mul_le_mul_right _ hw
        _ = Q.wMax * Q.qolU := by rw [Q.qolU_eq_Dw]; ring
        _ ≤ Q.qolU * Q.qolU := Nat.mul_le_mul_right _ hwU
        _ = Q.qolU ^ 2 := (sq Q.qolU).symm
    · rw [sq]; exact Nat.mul_pos hU_pos hU_pos
  · -- `num_block`
    intro b; have hb : b.val < Q.qolK := b.isLt
    unfold toSqOverLinData; dsimp only
    rw [dif_pos hb]; exact Fin.ext rfl
  · -- `den_block`
    intro b; unfold toSqOverLinData; dsimp only
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact Fin.ext (by dsimp only; omega)
  · -- `offset_pos`
    intro b; unfold toSqOverLinData qolOffset; dsimp only
    exact Nat.mul_pos (Nat.mul_pos (h.twoWDwAt_pos b) (h.blockLoDℓ_pos b))
      (Nat.mul_pos h.D_f_pos (Nat.succ_pos _))
  · -- `offset_le`
    intro b; unfold toSqOverLinData qolOffset; dsimp only
    have hw := h.twoWDwAt_le b
    have hl := h.blockLoDℓ_le b
    have hprodU : Q.wMax * (2 * Q.cInfNum + 2) ≤ Q.qolU := by
      have hUr : 2 * Q.wMax * (2 * Q.cInfNum + 2) ≤ Q.Ureq :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
      have : Q.wMax * (2 * Q.cInfNum + 2) ≤ 2 * Q.wMax * (2 * Q.cInfNum + 2) := by nlinarith
      omega
    calc Q.twoWDwAt h b * Q.blockLoDℓ h b * (Q.D_f * (Q.Ureq + 1))
        ≤ (Q.wMax * Q.Dw) * ((2 * Q.cInfNum + 2) * Q.Dℓ) * (Q.D_f * (Q.Ureq + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hl)
      _ = (Q.wMax * (2 * Q.cInfNum + 2)) * Q.qolU := by unfold qolU Dbase; ring
      _ ≤ Q.qolU * Q.qolU := Nat.mul_le_mul_right _ hprodU
      _ = Q.qolU ^ 2 := (sq Q.qolU).symm
  · -- `start_cost`
    rw [h.energy_eq]
    have hDw_pos : (0 : ℝ) < Q.Dw := by exact_mod_cast h.Dw_pos
    have hDℓ_pos : (0 : ℝ) < Q.Dℓ := by exact_mod_cast h.Dℓ_pos
    have hterm : ∀ b : Fin Q.qolK,
        ((Q.toSqOverLinData h).toNetData.startFlow (Q.aNum b)) ^ 2 /
          (2 * Q.blockWeight h b *
            (Q.toSqOverLinData h).toNetData.startFlow
              ⟨Q.qolK + b.val, by dsimp only [toSqOverLinData, qolM]; omega⟩) ≤
        ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) := fun b => by
      let aDen : Fin Q.qolM := ⟨Q.qolK + b.val, by unfold qolM; omega⟩
      have hnum := h.startFlow_num_le b
      have hnum_sq : ((Q.toSqOverLinData h).toNetData.startFlow (Q.aNum b)) ^ 2 ≤
          (1 + Q.fMaxNum : ℝ) ^ 2 := by
        nlinarith [hnum.1, hnum.2]
      have hw_ge : (1 : ℝ) / Q.Dw ≤ 2 * Q.blockWeight h b := by
        rw [← h.twoWDwAt_eq b]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h.twoWDwAt_pos b) hDw_pos.le
      have hden_ge : (1 : ℝ) / Q.Dℓ ≤
          (Q.toSqOverLinData h).toNetData.startFlow aDen := by
        have hint := hNet.interior aDen
        have hlow_eq : (Q.toSqOverLinData h).lower aDen =
            (Q.blockLoDℓ h b : ℤ) * (Q.scaleDℓ : ℤ) := by
          have ha1 : ¬ aDen.val < Q.qolK := by dsimp only [aDen]; omega
          have ha2 : aDen.val < 2 * Q.qolK := by dsimp only [aDen]; omega
          have hsub : aDen.val - Q.qolK = b.val := by dsimp only [aDen]; omega
          unfold toSqOverLinData qolBounds blockLoDℓ; dsimp only
          simp only [dif_neg ha1, dif_pos ha2, hsub]
          split_ifs <;> rfl
        have hU_posR : (0 : ℝ) < Q.qolU := by exact_mod_cast hU_pos
        have hsc : (Q.scaleDℓ : ℝ) ≠ 0 := by
          unfold scaleDℓ; have := h.Dw_pos; have := h.D_f_pos; positivity
        have hlowR : (Q.blockLoDℓ h b : ℝ) / Q.Dℓ ≤
            (Q.toSqOverLinData h).toNetData.startFlow aDen := by
          unfold NetData.startFlow NetData.val
          have hle : ((Q.blockLoDℓ h b : ℤ) * (Q.scaleDℓ : ℤ) : ℝ) / Q.qolU ≤
              ((Q.toSqOverLinData h).start aDen : ℝ) / Q.qolU := by
            apply div_le_div_of_nonneg_right _ hU_posR.le
            have : (Q.toSqOverLinData h).lower aDen ≤ (Q.toSqOverLinData h).start aDen :=
              le_of_lt hint.1
            rw [hlow_eq] at this; exact_mod_cast this
          have hsimp : ((Q.blockLoDℓ h b : ℤ) * (Q.scaleDℓ : ℤ) : ℝ) / Q.qolU =
              (Q.blockLoDℓ h b : ℝ) / Q.Dℓ := by
            rw [Q.qolU_eq_Dℓ]; push_cast; field_simp [hDℓ_pos.ne', hsc]
          rwa [hsimp] at hle
        exact (div_le_div_of_nonneg_right (by exact_mod_cast h.blockLoDℓ_pos b) hDℓ_pos.le).trans
          hlowR
      have hD_ge : (1 : ℝ) / (Q.Dw * Q.Dℓ) ≤
          2 * Q.blockWeight h b * (Q.toSqOverLinData h).toNetData.startFlow aDen := by
        have hw_nn : 0 ≤ 2 * Q.blockWeight h b := le_trans (by positivity) hw_ge
        have hprod := mul_le_mul hw_ge hden_ge (by positivity) hw_nn
        have h1 : (1 : ℝ) / Q.Dw * ((1 : ℝ) / Q.Dℓ) = (1 : ℝ) / (Q.Dw * Q.Dℓ) := by ring
        rwa [h1] at hprod
      have hD_pos : 0 < 2 * Q.blockWeight h b * (Q.toSqOverLinData h).toNetData.startFlow aDen :=
        lt_of_lt_of_le (by positivity) hD_ge
      change ((Q.toSqOverLinData h).toNetData.startFlow (Q.aNum b)) ^ 2 /
        (2 * Q.blockWeight h b * (Q.toSqOverLinData h).toNetData.startFlow aDen) ≤ _
      rw [div_le_iff₀ hD_pos]
      calc ((Q.toSqOverLinData h).toNetData.startFlow (Q.aNum b)) ^ 2
          ≤ (1 + Q.fMaxNum : ℝ) ^ 2 := hnum_sq
        _ = ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) * ((1 : ℝ) / (Q.Dw * Q.Dℓ)) := by
            field_simp [hDw_pos.ne', hDℓ_pos.ne']
        _ ≤ ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) *
              (2 * Q.blockWeight h b * (Q.toSqOverLinData h).toNetData.startFlow aDen) :=
            mul_le_mul_of_nonneg_left hD_ge (by positivity)
    calc ∑ b : Fin Q.qolK, _
        ≤ ∑ _b : Fin Q.qolK, ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) :=
          Finset.sum_le_sum fun b _ => hterm b
      _ = (Q.K0Bound : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold K0Bound; push_cast; ring
      _ ≤ (Q.qolU : ℝ) := by
          have hK0U : Q.K0Bound ≤ Q.qolU := by
            have hUr : Q.K0Bound + 1 ≤ Q.Ureq :=
              le_trans (le_max_left _ _)
                (le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _)
                    (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_max_right _ _)))))
            omega
          exact_mod_cast hK0U

/-- `SqOverLinInput` wrapper for `Q.toSqOverLinData h`. -/
def toSqOverLinInput (h : Q.Valid) : SqOverLinInput :=
  ⟨Q.toSqOverLinData h, h.toSqOverLinData_valid⟩

/-- Every block of `Q.toSqOverLinData h` has at most 3 member groups (`blockArity ≤ 3`). -/
theorem Valid.qol_blockArity_le3 {Q : QOLOracleData} (h : Q.Valid) :
    blockArity (Q.toSqOverLinData h).block ≤ 3 := by
  unfold blockArity
  refine max_le (by omega) (Finset.sup_le fun B _ => ?_)
  have hB : B.val < Q.qolK := B.isLt
  let j0 : Fin (Q.toSqOverLinData h).J := ⟨B.val, by change B.val < 2 * Q.qolK + 1; omega⟩
  let j1 : Fin (Q.toSqOverLinData h).J := ⟨Q.qolK + B.val, by change Q.qolK + B.val < 2 * Q.qolK + 1; omega⟩
  let j2 : Fin (Q.toSqOverLinData h).J := ⟨2 * Q.qolK, by change 2 * Q.qolK < 2 * Q.qolK + 1; omega⟩
  have hsub : members (Q.toSqOverLinData h).block B ⊆ ({j0, j1, j2} : Finset _) := by
    intro j hj
    have hbj : (Q.toSqOverLinData h).block j = B := (Finset.mem_filter.mp hj).2
    simp only [toSqOverLinData] at hbj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : j.val < Q.qolK
    · rw [dif_pos h1] at hbj
      left; exact Fin.ext (by simpa [j0] using congrArg Fin.val hbj)
    · rw [dif_neg h1] at hbj
      by_cases h2 : j.val < 2 * Q.qolK
      · rw [dif_pos h2] at hbj
        right; left; exact Fin.ext (by have := congrArg Fin.val hbj; dsimp only [j1] at this ⊢; omega)
      · rw [dif_neg h2] at hbj
        right; right
        have hjlt : j.val < 2 * Q.qolK + 1 := j.isLt
        exact Fin.ext (by dsimp only [j2]; omega)
  calc (members (Q.toSqOverLinData h).block B).card
      ≤ ({j0, j1, j2} : Finset _).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        calc _ ≤ ({j1, j2} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({j2} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp

/-- Linear-in-`k(n+m)` size bound on the generated `SqOverLinInput`:
`size ≤ 6000 * (k * (n + m) + 1) * (Nat.sqrt (4 * ε₀Den) + 1)`. -/
theorem Valid.toSqOverLinInput_size_le {Q : QOLOracleData} (h : Q.Valid) :
    PublicInput.size (Q.toSqOverLinInput h) ≤
      6000 * (Q.k * (Q.n + Q.m) + 1) * (Nat.sqrt (4 * Q.ε₀Den) + 1) := by
  change solverSize Q.qolN Q.qolM Q.qolK (blockArity (Q.toSqOverLinData h).block)
      (blockArity (Q.toSqOverLinData h).block + 8) 3 Q.qolU Q.qolEps ≤ _
  unfold solverSize
  have hm := h.mIn_le
  have hn := h.nAct_le
  have hba : blockArity (Q.toSqOverLinData h).block ≤ 3 := h.qol_blockArity_le3
  have hqK : Q.qolK ≤ 4 * (Q.k * (Q.n + Q.m)) := by
    unfold qolK
    have : 2 * Q.n + Q.mIn ≤ 2 * (Q.n + Q.m) := by omega
    calc 2 * Q.k * (2 * Q.n + Q.mIn) ≤ 2 * Q.k * (2 * (Q.n + Q.m)) := Nat.mul_le_mul_left _ this
      _ = 4 * (Q.k * (Q.n + Q.m)) := by ring
  have hN : Q.qolN ≤ 8 * (Q.k * (Q.n + Q.m)) + 4 := by
    unfold qolN nVertsH nVertsResOrig nPiArcs
    have h1 : Q.k * (Q.n + 1) ≤ 2 * (Q.k * Q.n) := by
      have := h.n_ge2; nlinarith
    have h2 : 2 * Q.nAct ≤ 2 * (Q.k * Q.n) := by
      have := h.k_pos; nlinarith
    have h3 : Q.mIn * (2 * Q.k - 1) ≤ 2 * (Q.k * Q.m) := by
      have h1' : Q.mIn * (2 * Q.k - 1) ≤ Q.m * (2 * Q.k) := Nat.mul_le_mul hm (by omega)
      linarith
    have h4 : Q.n * (2 * Q.k - 1) ≤ 2 * (Q.k * Q.n) := by
      have h1' : Q.n * (2 * Q.k - 1) ≤ Q.n * (2 * Q.k) := Nat.mul_le_mul_left _ (by omega)
      linarith
    have h5 : 2 * Q.k * Q.n - 1 ≤ 2 * (Q.k * Q.n) := by
      have : 2 * Q.k * Q.n = 2 * (Q.k * Q.n) := by ring
      omega
    have hdist : 8 * (Q.k * (Q.n + Q.m)) = 8 * (Q.k * Q.n) + 8 * (Q.k * Q.m) := by ring
    omega
  have hM : Q.qolM ≤ 9 * (Q.k * (Q.n + Q.m)) + 3 := by
    unfold qolM
    have h2 : Q.nAct ≤ Q.k * (Q.n + Q.m) := by have := h.k_pos; nlinarith
    omega
  have hba_mul : blockArity (Q.toSqOverLinData h).block ^ 2 *
      (blockArity (Q.toSqOverLinData h).block ^ 2 +
        (blockArity (Q.toSqOverLinData h).block + 8)) ≤ 180 := by
    have hsq : blockArity (Q.toSqOverLinData h).block ^ 2 ≤ 9 := by nlinarith
    nlinarith
  have hdiv : 4 * Q.ε₀Den ∣ Q.qolU := by
    unfold qolU Dbase Dℓ
    exact ⟨4 * Q.n * Q.U_c * (Q.hCircSum + 1) * Q.Dw * Q.D_f * (Q.Ureq + 1), by ring⟩
  have hqEps_ge : Q.qolU / (4 * Q.ε₀Den) ≤ Q.qolEps := by
    unfold qolEps
    exact Nat.le_mul_of_pos_left _ h.ε₀Num_pos
  have hqEps_pos : 0 < Q.qolU / (4 * Q.ε₀Den) := by
    obtain ⟨q, hq⟩ := hdiv
    have hqpos : 0 < q := by
      by_contra h0; push Not at h0
      have hqz : q = 0 := by omega
      rw [hqz, mul_zero] at hq
      have := h.qolU_pos; omega
    have h4e : 0 < 4 * Q.ε₀Den := by have := h.ε₀Den_pos; omega
    rw [hq, Nat.mul_div_cancel_left _ h4e]; exact hqpos
  have hUdiv : Q.qolU / Q.qolEps ≤ 4 * Q.ε₀Den := by
    rw [Nat.div_le_iff_le_mul_add_pred (lt_of_lt_of_le hqEps_pos hqEps_ge)]
    have hmul : Q.qolU = 4 * Q.ε₀Den * (Q.qolU / (4 * Q.ε₀Den)) :=
      (Nat.mul_div_cancel' hdiv).symm
    have h1 : 4 * Q.ε₀Den * (Q.qolU / (4 * Q.ε₀Den)) ≤ 4 * Q.ε₀Den * Q.qolEps :=
      Nat.mul_le_mul_left _ hqEps_ge
    have h2 : 4 * Q.ε₀Den * Q.qolEps = Q.qolEps * (4 * Q.ε₀Den) := Nat.mul_comm _ _
    omega
  have hsqrt : Nat.sqrt (Q.qolU / Q.qolEps) + 1 ≤ Nat.sqrt (4 * Q.ε₀Den) + 1 :=
    Nat.add_le_add_right (Nat.sqrt_le_sqrt hUdiv) 1
  have hfirst : (Q.qolN + Q.qolM * blockArity (Q.toSqOverLinData h).block ^ 2 *
      (blockArity (Q.toSqOverLinData h).block ^ 2 +
        (blockArity (Q.toSqOverLinData h).block + 8)) +
      Q.qolK * (1 + (blockArity (Q.toSqOverLinData h).block + 8)) + 1) * 3 ≤
      6000 * (Q.k * (Q.n + Q.m) + 1) := by
    have hm1 : Q.qolM * blockArity (Q.toSqOverLinData h).block ^ 2 *
        (blockArity (Q.toSqOverLinData h).block ^ 2 +
          (blockArity (Q.toSqOverLinData h).block + 8)) ≤ Q.qolM * 180 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hba_mul
    have hk1 : Q.qolK * (1 + (blockArity (Q.toSqOverLinData h).block + 8)) ≤ Q.qolK * 12 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  exact Nat.mul_le_mul hfirst hsqrt

end QOLOracleData

end BlockFlow.Word.DirectedSpectral
