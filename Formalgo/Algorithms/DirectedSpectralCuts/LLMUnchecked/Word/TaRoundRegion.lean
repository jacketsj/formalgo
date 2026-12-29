import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SweepRegion
import BlockFlow.Word.Program.SolverRegion
import BlockFlow.Word.Applications.Direct.StreamCodec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.PaddedTaRounding

set_option linter.all false

/-!
# Compiled Genuine `Õ((n + m) · k)` Word-RAM `T_a(ξ)` Rounding (`TaRoundRegion.lean`)

Compiles the parameter-free `T_a(ξ)` min-cost-flow rounding algorithm of
`PaddedTaRounding.lean` into a standalone verified Word-RAM `VerifiedRegion` and
`SolvesNearLinearMC` program on `tdWordRAM [.less, .add, .sub, .mul, .div]`:

1. **`TaRoundData`, `TaRoundInput`, `PublicInput TaRoundInput`**:
   bidirected simple graph `(G, Γ)` on `n ≥ 2` vertices, centred `κ`-balanced `k`-dimensional
   rational embedding `f` (`3/4 ≤ ‖f‖_π² ≤ 5/4`, `max_v ‖f v‖₂² ≤ κ`), and exact rational
   edge-Lipschitz vertex lengths `ℓ ≥ 0`.
2. **Pure-Math Constant-Probability & 3-Case Out-Boundary Cut Theorems**:
   - `ta_rademacher_good_prob`: constant probability `≥ 1 / 32` (independent of `κ`, `n`, `m`,
     `k`, `β`!) that `TaFunc Γ π ℓ a (g_ξ) ≥ 1 / (8 √κ)` and `Q(ξ) ≤ 40`, proved via
     Cauchy–Schwarz on the decomposition witness `S(ξ)` + Paley–Zygmund + Markov on `Q(ξ)`.
   - `Ta_layerCake_outBoundary_cut`: 3-case out-boundary threshold-cut extraction from any
     clipped `h ∈ [-1, 1]^n` and `IsEdgeVertexLip Γ y h` (either a threshold cut of
     `h01 + y2/2`, or a threshold cut of `(1 - h01) + y2/2`, or the median index cut `S_half`).
   - `dyadic_scale_exists_or_trivial`: parameter-free dyadic sweep `a_j = 2^{-j}`
     (`0 ≤ j ≤ Nat.clog 2 (40 * n)`) covers EVERY `β > 0` without assuming connectedness.
3. **Compiled Raw-Cut-Size Sweep (`minCutSweepRegion`)**:
   `O((n + m) log(n + Smax + 2))` Word-RAM region using `Arith.radixSortRegion` and
   `forwardCutKeepRegion` to return the smallest balanced out-boundary cut `|∂⁺ S|`.
4. **Grounded `MinCostInput` Emitter + Dyadic-Scale & Multi-Trial Compiled Core
   (`taRoundCoreRegion`)**:
   sweeps `O(log n)` dyadic scales `a_j = 2^{-j}` and `64 (a + 1) (⌈log₂ R⌉ + 1)` independent
   Rademacher trials, calling `minCostDualSolverRegion 2` (`tMinCostDual`), clipping `y.price`
   to `[-1, 1]`, accumulating exact edge dual violations `viol(e)`, and running `minCutSweepRegion`.
5. **Public Parameter-Free `SolvesNearLinearMC` Theorems**:
   - `tTaRound_separatingDecomp`: weak-diameter `β`-separating decomposition at scale `1/10`
     ⇒ `(1 - 1 / (327680 κ))`-balanced separator of size `O(max(β, 1) √κ L + δ)`.
   - `tTaRound_sparseCover`: `(σ, τ)`-sparse cover at scale `1/10`
     ⇒ `(1 - 1 / (327680 κ))`-balanced separator of size `O(σ log(4τ) √κ L + δ)`.
   - `tTaRound_paddedDecomp`: `(α, 1/2, 1/10)`-padded decomposition
     ⇒ `(1 - 1 / (327680 κ))`-balanced separator of size `O(max(α, 1) √κ L + δ)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Program BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Applications.Direct

/-- Alias for directed-spectral-cuts digraphs (disambiguating from `BlockFlow.Digraph`). -/
abbrev DSDigraph := Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph

/-! ## Section 1: Input/Output Types, `PublicInput TaRoundInput`, and Acceptance Predicate -/

/-- Uniform probability measure on `Fin n` (`1 ≤ n`). -/
noncomputable def unifProbMeasure (n : ℕ) (hn : 1 ≤ n) : ProbMeasure n where
  weight := fun _ => 1 / (n : ℝ)
  pos := fun _ => by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn']

/-- Input data for the compiled parameter-free `T_a(ξ)` rounding algorithm. -/
structure TaRoundData where
  n : ℕ
  m : ℕ
  k : ℕ
  U : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  embedPos : Fin n → Fin k → ℕ
  embedNeg : Fin n → Fin k → ℕ
  embedDen : ℕ
  ellNum : Fin n → ℕ
  ellDen : ℕ
  kapNum : ℕ
  kapDen : ℕ
  deltaNum : ℕ
  deltaDen : ℕ

namespace TaRoundData

variable (d : TaRoundData)

/-- Underlying directed graph `G` on `Fin d.n` with `d.m` arcs. -/
def toDigraph : DSDigraph d.n d.m := ⟨d.tail, d.head⟩

/-- Canonical undirected simple graph `Γ`: `u ~ v` iff `u ≠ v` and there is an arc between them
in both directions (matching `IsBidirectedOf` when `d.Valid`). -/
def toSimpleGraph : SimpleGraph (Fin d.n) where
  Adj u v := u ≠ v ∧ (∃ e : Fin d.m, d.tail e = u ∧ d.head e = v) ∧
    (∃ e : Fin d.m, d.tail e = v ∧ d.head e = u)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Real rational embedding `f v j = (embedPos v j - embedNeg v j) / embedDen`. -/
noncomputable def toEmbedding : Fin d.n → Fin d.k → ℝ :=
  fun v j => ((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ)) / (d.embedDen : ℝ)

/-- Real nonnegative vertex lengths `ℓ v = ellNum v / ellDen`. -/
noncomputable def ellReal : Fin d.n → ℝ :=
  fun v => (d.ellNum v : ℝ) / (d.ellDen : ℝ)

/-- Balance parameter `κ = kapNum / kapDen`. -/
noncomputable def kappaReal : ℝ := (d.kapNum : ℝ) / (d.kapDen : ℝ)

/-- Additive accuracy `δ = deltaNum / deltaDen`. -/
noncomputable def deltaReal : ℝ := (d.deltaNum : ℝ) / (d.deltaDen : ℝ)

/-- Public scale `R ≥ 128`. -/
def R : ℕ := 128 + 2 * (2 + d.n + d.m + d.k + d.U)

/-- Public size `O((n + m + 1) · (k + 1))`. -/
def size : ℕ := (d.n + d.m + 1) * (d.k + 1)

/-- Row-major flat `embedPos` list of length `n * k`. -/
def embedPosFlat : List ℕ :=
  (List.range (d.n * d.k)).map fun idx =>
    if h : idx / d.k < d.n ∧ idx % d.k < d.k then
      d.embedPos ⟨idx / d.k, h.1⟩ ⟨idx % d.k, h.2⟩
    else 0

/-- Row-major flat `embedNeg` list of length `n * k`. -/
def embedNegFlat : List ℕ :=
  (List.range (d.n * d.k)).map fun idx =>
    if h : idx / d.k < d.n ∧ idx % d.k < d.k then
      d.embedNeg ⟨idx / d.k, h.1⟩ ⟨idx % d.k, h.2⟩
    else 0

/-- Section encoding for `PublicInput TaRoundInput`:
6 sections:
0. Header `[[[n, m, k, U, embedDen, ellDen, kapNum, kapDen, deltaNum, deltaDen]]]`
1. Arcs `List.ofFn (fun e => [(tail e).val, (head e).val])`
2. Vertex lengths `List.ofFn (fun v => [ellNum v])`
3. Embedding positive part `List.ofFn (fun v => List.ofFn (fun j => embedPos v j))`
4. Embedding negative part `List.ofFn (fun v => List.ofFn (fun j => embedNeg v j))` -/
def sections : List (List (List ℕ)) :=
  [[[d.n, d.m, d.k, d.U, d.embedDen, d.ellDen, d.kapNum, d.kapDen, d.deltaNum, d.deltaDen]],
   List.ofFn (fun e => [(d.tail e).val, (d.head e).val]),
   List.ofFn (fun v => [d.ellNum v]),
   List.ofFn (fun v => List.ofFn (fun j => d.embedPos v j)),
   List.ofFn (fun v => List.ofFn (fun j => d.embedNeg v j))]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, k, U, t, h, ep, en, eD, lN, lD, kN, kD, dN, dD⟩
    ⟨n', m', k', U', t', h', ep', en', eD', lN', lD', kN', kD', dN', dD'⟩ heq
  simp only [sections, List.cons.injEq, and_true] at heq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, harc, hlen, hep, hen⟩ := heq
  have harc := List.ofFn_injective harc
  have hlen := List.ofFn_injective hlen
  have hep := List.ofFn_injective hep
  have hen := List.ofFn_injective hen
  have ht : t = t' := funext fun e => Fin.ext (by
    have := congrFun harc e; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hh : h = h' := funext fun e => Fin.ext (by
    have := congrFun harc e; simp only [List.cons.injEq, and_true] at this; exact this.2)
  have hl : lN = lN' := funext fun v => by
    have := congrFun hlen v; simp only [List.cons.injEq, and_true] at this; exact this
  have hp : ep = ep' := funext fun v => funext fun j =>
    congrFun (List.ofFn_injective (congrFun hep v)) j
  have hn : en = en' := funext fun v => funext fun j =>
    congrFun (List.ofFn_injective (congrFun hen v)) j
  subst ht; subst hh; subst hl; subst hp; subst hn; rfl

/-- Validity predicate for `TaRoundData`. -/
structure Valid : Prop where
  n_ge_two : 2 ≤ d.n
  k_pos : 1 ≤ d.k
  U_pos : 1 ≤ d.U
  embedDen_pos : 1 ≤ d.embedDen
  embedDen_le : d.embedDen ≤ d.U
  ellDen_pos : 1 ≤ d.ellDen
  ellDen_le : d.ellDen ≤ d.U
  kapDen_pos : 1 ≤ d.kapDen
  kapDen_le_kapNum : d.kapDen ≤ d.kapNum
  kapNum_le : d.kapNum ≤ d.U
  kapDen_le : d.kapDen ≤ d.U
  deltaNum_pos : 1 ≤ d.deltaNum
  deltaDen_pos : 1 ≤ d.deltaDen
  deltaNum_le : d.deltaNum ≤ d.U
  deltaDen_le : d.deltaDen ≤ d.U
  embedPos_le : ∀ v j, d.embedPos v j ≤ d.U
  embedNeg_le : ∀ v j, d.embedNeg v j ≤ d.U
  ellNum_le : ∀ v, d.ellNum v ≤ d.U
  no_loops : ∀ e : Fin d.m, d.tail e ≠ d.head e
  sym_arcs : ∀ e : Fin d.m, ∃ e' : Fin d.m, d.tail e' = d.head e ∧ d.head e' = d.tail e
  arc_inj : ∀ e₁ e₂ : Fin d.m, d.tail e₁ = d.tail e₂ → d.head e₁ = d.head e₂ → e₁ = e₂
  embed_centred : IsCentred (unifProbMeasure d.n (by omega)) d.toEmbedding
  embed_norm_lo : (3 / 4 : ℝ) ≤ normSq (unifProbMeasure d.n (by omega)) d.toEmbedding
  embed_norm_hi : normSq (unifProbMeasure d.n (by omega)) d.toEmbedding ≤ 5 / 4
  embed_kappa : ∀ v : Fin d.n, vecNormSq (d.toEmbedding v) ≤ d.kappaReal
  ell_lip : ∀ e : Fin d.m,
    Real.sqrt (sqDist d.toEmbedding (d.tail e) (d.head e)) ≤
      (d.ellReal (d.tail e) + d.ellReal (d.head e)) / 2

theorem Valid.isBidirected (h : d.Valid) : IsBidirectedOf d.toDigraph d.toSimpleGraph where
  adj_of_arc e := ⟨h.no_loops e, ⟨e, rfl, rfl⟩, h.sym_arcs e⟩
  exists_arc _ _ huv := huv.2.1
  injective e₁ e₂ ht hh := h.arc_inj e₁ e₂ ht hh

theorem Valid.kappaReal_ge_one (h : d.Valid) : 1 ≤ d.kappaReal := by
  unfold kappaReal
  have hden : (0 : ℝ) < (d.kapDen : ℝ) := by exact_mod_cast h.kapDen_pos
  rw [one_le_div hden]; exact_mod_cast h.kapDen_le_kapNum

theorem Valid.ellReal_nonneg (_h : d.Valid) (v : Fin d.n) : 0 ≤ d.ellReal v := by
  unfold ellReal; positivity

theorem Valid.ell_lip_adj (h : d.Valid) :
    ∀ u v : Fin d.n, d.toSimpleGraph.Adj u v →
      Real.sqrt (sqDist d.toEmbedding u v) ≤ (d.ellReal u + d.ellReal v) / 2 := by
  intro u v huv
  obtain ⟨e, ht, hh⟩ := huv.2.1
  have := h.ell_lip e
  rwa [ht, hh] at this

theorem Valid.centred_int (h : d.Valid) (j : Fin d.k) :
    ∑ v : Fin d.n, ((d.embedPos v j : ℤ) - (d.embedNeg v j : ℤ)) = 0 := by
  have hc := h.embed_centred j
  have hmul : ∑ v : Fin d.n, ((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ)) = 0 := by
    have h1 : (∑ v : Fin d.n,
        (unifProbMeasure d.n (by have := h.n_ge_two; omega)) v * d.toEmbedding v j) =
        (∑ v : Fin d.n, ((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ))) /
          ((d.n : ℝ) * (d.embedDen : ℝ)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      change (1 / (d.n : ℝ)) *
        (((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ)) / (d.embedDen : ℝ)) = _
      ring
    rw [h1] at hc
    have hpos : (0 : ℝ) < (d.n : ℝ) * (d.embedDen : ℝ) := by
      have hn : (0 : ℝ) < (d.n : ℝ) := by exact_mod_cast (by have := h.n_ge_two; omega : 0 < d.n)
      have hd : (0 : ℝ) < (d.embedDen : ℝ) := by exact_mod_cast h.embedDen_pos
      positivity
    exact (div_eq_zero_iff.mp hc).resolve_right (ne_of_gt hpos)
  exact_mod_cast hmul

/-- Concrete valid witness instance on `2` vertices (empty graph, `f(0) = +1`, `f(1) = -1`). -/
def witnessData : TaRoundData where
  n := 2
  m := 0
  k := 1
  U := 2
  tail := Fin.elim0
  head := Fin.elim0
  embedPos := fun v _ => if v.val = 0 then 1 else 0
  embedNeg := fun v _ => if v.val = 0 then 0 else 1
  embedDen := 1
  ellNum := fun _ => 0
  ellDen := 1
  kapNum := 1
  kapDen := 1
  deltaNum := 1
  deltaDen := 1

theorem witnessData_valid : witnessData.Valid where
  n_ge_two := le_rfl
  k_pos := le_rfl
  U_pos := by decide
  embedDen_pos := le_rfl
  embedDen_le := by decide
  ellDen_pos := le_rfl
  ellDen_le := by decide
  kapDen_pos := le_rfl
  kapDen_le_kapNum := le_rfl
  kapNum_le := by decide
  kapDen_le := by decide
  deltaNum_pos := le_rfl
  deltaDen_pos := le_rfl
  deltaNum_le := by decide
  deltaDen_le := by decide
  embedPos_le := fun v _ => by dsimp only [witnessData]; split_ifs <;> omega
  embedNeg_le := fun v _ => by dsimp only [witnessData]; split_ifs <;> omega
  ellNum_le := fun _ => by dsimp only [witnessData]; omega
  no_loops := fun e => Fin.elim0 e
  sym_arcs := fun e => Fin.elim0 e
  arc_inj := fun e => Fin.elim0 e
  embed_centred := fun j => by
    fin_cases j
    have hu : (Finset.univ : Finset (Fin witnessData.n)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    rw [hu, Finset.sum_pair (by decide)]
    simp only [witnessData, toEmbedding, unifProbMeasure]
    norm_num
  embed_norm_lo := by
    unfold normSq vecNormSq
    have hu : (Finset.univ : Finset (Fin witnessData.n)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    have hk : (Finset.univ : Finset (Fin witnessData.k)) = {⟨0, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide), hk, Finset.sum_singleton, Finset.sum_singleton]
    simp only [witnessData, toEmbedding, unifProbMeasure]
    norm_num
  embed_norm_hi := by
    unfold normSq vecNormSq
    have hu : (Finset.univ : Finset (Fin witnessData.n)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    have hk : (Finset.univ : Finset (Fin witnessData.k)) = {⟨0, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide), hk, Finset.sum_singleton, Finset.sum_singleton]
    simp only [witnessData, toEmbedding, unifProbMeasure]
    norm_num
  embed_kappa := fun v => by
    unfold vecNormSq kappaReal
    fin_cases v <;> simp [witnessData, toEmbedding]
  ell_lip := fun e => Fin.elim0 e

end TaRoundData

/-- Public input subtype for the compiled parameter-free `T_a(ξ)` rounding algorithm. -/
abbrev TaRoundInput := {d : TaRoundData // d.Valid}

noncomputable instance : PublicInput TaRoundInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (TaRoundData.sections_injective h)
  witness := ⟨TaRoundData.witnessData, TaRoundData.witnessData_valid⟩
  R x := x.1.R
  size x := x.1.size

/-- Acceptance predicate on `Output`: `y.1 = 1`, `cutInd := y.2.2.1` is a length-`n` cut indicator
whose set `S := {v | cutInd[v] = (1, 0)}` satisfies balance `≥ 1 / (327680 * κ)`,
out-boundary size `|∂⁺ S| ≤ cutBound`, and hence `∂⁺ S` is a `(1 - 1 / (327680 * κ))`-balanced
component vertex separator of size `≤ cutBound`. -/
def TaRoundInput.AcceptsCut (x : TaRoundInput) (cutBound : ℝ) (y : Output) : Prop :=
  let π := unifProbMeasure x.1.n (by have := x.2.n_ge_two; omega)
  let G := x.1.toDigraph
  let Γ := x.1.toSimpleGraph
  let S : Finset (Fin x.1.n) := Finset.univ.filter fun v => y.2.2.1.getD v.val (0, 0) = (1, 0)
  y.1 = 1 ∧
  y.2.2.1.length = x.1.n ∧
  1 / (327680 * x.1.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
  ((G.outBoundary S).card : ℝ) ≤ cutBound ∧
  HasComponentSeparator Γ π cutBound (1 - 1 / (327680 * x.1.kappaReal))

/-- Flat RAM metadata for `taRoundCore`:
`((n, m, k, U, embedDen), (ellDen, kapNum, kapDen, deltaNum, deltaDen))`. -/
abbrev TaRoundMeta := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)

/-- Flat RAM arrays for `taRoundCore`:
`(tail, head, ellNum, embedPosFlat, embedNegFlat)`. -/
abbrev TaRoundArrays := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Flat RAM input to `taRoundCoreRegion`. -/
abbrev TaRoundFlat := TaRoundMeta × TaRoundArrays

def TaRoundData.toFlat (d : TaRoundData) : TaRoundFlat :=
  (((d.n, d.m, d.k, d.U, d.embedDen),
    (d.ellDen, d.kapNum, d.kapDen, d.deltaNum, d.deltaDen)),
   (List.ofFn (fun e => (d.tail e).val),
    List.ofFn (fun e => (d.head e).val),
    List.ofFn d.ellNum,
    d.embedPosFlat,
    d.embedNegFlat))

/-! ## Section 2: Pure-Math Constant-Probability `T_a(ξ)` & Out-Boundary Cut Theorems -/

/-- Second moment of a Rademacher linear form: `𝔼[(roundRadDot ξ x)^2] = vecNormSq x`. -/
private theorem ta_roundRadExpect_sq {k : ℕ} (x : Fin k → ℝ) :
    roundRadExpect k (fun ξ => (roundRadDot ξ x) ^ 2) = vecNormSq x := by
  induction k with
  | zero =>
    unfold roundRadExpect roundRadDot vecNormSq; simp
  | succ k ih =>
    rw [roundRadExpect_succ]
    have hsplit : ∀ (b : Bool) (ξ : Fin k → Bool),
        (roundRadDot (Fin.cons b ξ) x) ^ 2 =
          (x 0) ^ 2 + (roundRadDot ξ (fun j => x j.succ)) ^ 2 +
            2 * roundRadSign b * x 0 * roundRadDot ξ (fun j => x j.succ) := fun b ξ => by
      have hdot : roundRadDot (Fin.cons b ξ) x =
          roundRadSign b * x 0 + roundRadDot ξ (fun j => x j.succ) := by
        unfold roundRadDot; rw [Fin.sum_univ_succ]; simp
      have hsq : roundRadSign b ^ 2 = 1 := by cases b <;> simp [roundRadSign]
      rw [hdot]; nlinarith only [hsq]
    have havg : ∀ ξ : Fin k → Bool,
        ((roundRadDot (Fin.cons true ξ) x) ^ 2 + (roundRadDot (Fin.cons false ξ) x) ^ 2) / 2 =
          (x 0) ^ 2 + (roundRadDot ξ (fun j => x j.succ)) ^ 2 := fun ξ => by
      rw [hsplit true ξ, hsplit false ξ]
      simp [roundRadSign]; ring
    have heq : (roundRadExpect k (fun ξ => (roundRadDot (Fin.cons true ξ) x) ^ 2) +
        roundRadExpect k (fun ξ => (roundRadDot (Fin.cons false ξ) x) ^ 2)) / 2 =
        roundRadExpect k (fun ξ => (x 0) ^ 2 + (roundRadDot ξ (fun j => x j.succ)) ^ 2) := by
      rw [← roundRadExpect_add]
      unfold roundRadExpect
      rw [div_div, mul_comm ((2 : ℝ) ^ k) 2, ← div_div, Finset.sum_div]
      congr 1; apply Finset.sum_congr rfl; intro ξ _; exact havg ξ
    rw [heq, roundRadExpect_add, roundRadExpect_const, ih (fun j => x j.succ)]
    unfold vecNormSq; rw [Fin.sum_univ_succ]

/-- Out-boundary of any balanced cut `S` of a bidirected graph `(G, Γ)` is a component vertex
separator of `Γ` with the same size and balance `1 - α`. -/
theorem componentSeparator_of_outBoundary {n m : ℕ} {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)}
    (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n) (S : Finset (Fin n)) {K α : ℝ}
    (hbal : α ≤ min (π.measure S) (π.measure Sᶜ)) (hcut : ((G.outBoundary S).card : ℝ) ≤ K) :
    HasComponentSeparator Γ π K (1 - α) := by
  classical
  refine ⟨G.outBoundary S, hcut, fun c => ?_⟩
  let A : Finset (Fin n) := S
  let Z : Finset (Fin n) := G.outBoundary S
  let B : Finset (Fin n) := Sᶜ \ Z
  have hAZ : Disjoint A Z := Finset.disjoint_left.mpr fun v hvA hvZ =>
    (Finset.mem_compl.mp (Finset.mem_filter.mp hvZ).1) hvA
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp hvB).1) hvA
  have hZB : Disjoint Z B := Finset.disjoint_left.mpr fun v hvZ hvB =>
    (Finset.mem_sdiff.mp hvB).2 hvZ
  have huniv : A ∪ Z ∪ B = Finset.univ := by
    ext v; simp only [A, Z, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl,
      Finset.mem_univ, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inl (Or.inl hv)
    · by_cases hz : v ∈ G.outBoundary S
      · exact Or.inl (Or.inr hz)
      · exact Or.inr ⟨hv, hz⟩
  have hnoEdge : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v hadj
    have hvZ : v ∈ G.outBoundary S := by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, e, ?_, hh⟩
      rwa [ht]
    exact (Finset.mem_sdiff.mp hv).2 hvZ
  rcases compVerts_subset_left_or_right Γ hAZ hAB hZB huniv hnoEdge c with hsubA | hsubB
  · have h1 : π.measure (compVerts Γ Z c) ≤ π.measure S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubA fun v _ _ => le_of_lt (π.pos v)
    have h2 : α ≤ π.measure Sᶜ := hbal.trans (min_le_right _ _)
    have h3 := π.measure_add_compl S
    linarith
  · have h1 : π.measure (compVerts Γ Z c) ≤ π.measure Sᶜ :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsubB.trans Finset.sdiff_subset)
        fun v _ _ => le_of_lt (π.pos v)
    have h2 : α ≤ π.measure S := hbal.trans (min_le_left _ _)
    have h3 := π.measure_add_compl S
    linarith

/-- Monotonicity of `TaFunc` in the scale parameter `a`: smaller `a'` enlarges the feasible
set `IsTaFeasible` and therefore increases `TaFunc`. -/
theorem TaFunc_mono_scale {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {a' a : ℝ} (ha' : 0 < a') (hle : a' ≤ a)
    (g : Fin n → ℝ) :
    TaFunc Γ π ℓ a g ≤ TaFunc Γ π ℓ a' g := by
  have ha : 0 < a := lt_of_lt_of_le ha' hle
  have hne : {r : ℝ | ∃ h : Fin n → ℝ, IsTaFeasible Γ ℓ a h ∧
      r = ∑ v : Fin n, π v * g v * h v}.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun u v _ => by
      simp only [sub_self, abs_zero]
      exact div_nonneg (add_nonneg (div_nonneg (hℓ u) (le_of_lt ha))
        (div_nonneg (hℓ v) (le_of_lt ha))) (by norm_num)⟩, by simp⟩
  have hbdd : BddAbove {r : ℝ | ∃ h : Fin n → ℝ, IsTaFeasible Γ ℓ a' h ∧
      r = ∑ v : Fin n, π v * g v * h v} := by
    refine ⟨∑ v : Fin n, π v * |g v|, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    apply Finset.sum_le_sum; intro v _
    have habs : |h v| ≤ 1 := abs_le.mpr (hh.1 v)
    calc π v * g v * h v ≤ |π v * g v * h v| := le_abs_self _
      _ = π v * |g v| * |h v| := by rw [abs_mul, abs_mul, abs_of_pos (π.pos v)]
      _ ≤ π v * |g v| * 1 := mul_le_mul_of_nonneg_left habs
          (mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _))
      _ = π v * |g v| := mul_one _
  refine csSup_le hne ?_
  rintro _ ⟨h, hh, rfl⟩
  refine le_csSup hbdd ⟨h, ⟨hh.1, fun u v huv => (hh.2 u v huv).trans ?_⟩, rfl⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact add_le_add (div_le_div_of_nonneg_left (hℓ u) ha' hle)
    (div_le_div_of_nonneg_left (hℓ v) ha' hle)

/-- **Constant-Probability Good Rademacher Event for `T_a(ξ)`**:
under `HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β` (`0 < β`, `a = 1 / (20 β)`), at least a
`1 / 32` fraction of all `ξ : Fin k → Bool` (COMPLETELY independent of `κ`, `n`, `m`, `k`, `β`!)
simultaneously satisfy:
`1 / (8 * √κ) ≤ TaFunc Γ π ℓ a (g_ξ)` AND `∑ v, π v * (g_ξ v)^2 ≤ 40`. -/
theorem ta_rademacher_good_prob {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f)
    (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hβ : 0 < β) (hsep : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    let a : ℝ := 1 / (20 * β)
    let gξ : (Fin k → Bool) → Fin n → ℝ := fun ξ v => roundRadDot ξ (f v)
    let Qξ : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (gξ ξ v) ^ 2
    let Good := Finset.univ.filter fun ξ : Fin k → Bool =>
      1 / (8 * Real.sqrt κ) ≤ TaFunc Γ π ℓ a (gξ ξ) ∧ Qξ ξ ≤ 40
    (1 / 32 : ℝ) ≤ (Good.card : ℝ) / (2 : ℝ) ^ k := by
  classical
  intro a gξ Qξ Good
  obtain ⟨M, K, p, P, hp_nn, hp_sum, hP_diam, hP_sep⟩ := hsep
  let clus : Fin M → Fin K → Finset (Fin n) := fun ω c =>
    Finset.univ.filter fun v => P ω v = c
  let X : Fin M → Fin K → Fin k → ℝ := fun ω c j =>
    ∑ v ∈ clus ω c, π v * f v j
  let hTest : (Fin k → Bool) → Fin n → ℝ := fun ξ v =>
    ∑ ω : Fin M, p ω * (if 0 ≤ roundRadDot ξ (X ω (P ω v)) then (1 : ℝ) else -1)
  let Sξ : (Fin k → Bool) → ℝ := fun ξ =>
    ∑ ω : Fin M, p ω * ∑ c : Fin K, |roundRadDot ξ (X ω c)|
  let A : ℝ := ∑ ω : Fin M, p ω * ∑ c : Fin K, Real.sqrt (vecNormSq (X ω c))
  -- Step 1: `hTest ξ` is `IsTaFeasible Γ ℓ a` and evaluates to `Sξ ξ ≤ TaFunc`.
  have hS_le_Ta : ∀ ξ : Fin k → Bool, Sξ ξ ≤ TaFunc Γ π ℓ a (gξ ξ) := by
    intro ξ
    have hh_feas : IsTaFeasible Γ ℓ a (hTest ξ) := by
      refine ⟨fun v => ?_, fun u v huv => ?_⟩
      · have habs : |hTest ξ v| ≤ ∑ ω : Fin M, p ω * (1 : ℝ) := by
          dsimp only [hTest]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
          rw [abs_mul, abs_of_nonneg (hp_nn ω)]
          split_ifs <;> norm_num
        rw [← Finset.sum_mul, hp_sum, one_mul] at habs
        exact abs_le.mp habs
      · have hdiff : |hTest ξ u - hTest ξ v| ≤
            ∑ ω : Fin M, p ω * (if P ω u = P ω v then (0 : ℝ) else 2) := by
          have hsub : hTest ξ u - hTest ξ v =
              ∑ ω : Fin M, p ω *
                ((if 0 ≤ roundRadDot ξ (X ω (P ω u)) then (1 : ℝ) else -1) -
                 (if 0 ≤ roundRadDot ξ (X ω (P ω v)) then (1 : ℝ) else -1)) := by
            dsimp only [hTest]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ω _ => by ring
          rw [hsub]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
          rw [abs_mul, abs_of_nonneg (hp_nn ω)]
          apply mul_le_mul_of_nonneg_left _ (hp_nn ω)
          by_cases heq : P ω u = P ω v
          · rw [if_pos heq, heq, sub_self, abs_zero]
          · rw [if_neg heq]; split_ifs <;> norm_num
        have h2 : (∑ ω : Fin M, p ω * (if P ω u = P ω v then (0 : ℝ) else 2)) =
            2 * ∑ ω : Fin M, if P ω u ≠ P ω v then p ω else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _
          by_cases heq : P ω u = P ω v
          · simp [heq]
          · simp [heq]; ring
        have hsep_e := hP_sep u v huv.reachable
        have hdist_le : vertexDist Γ ℓ u v ≤ (ℓ u + ℓ v) / 2 := vertexDist_le_adj Γ hℓ huv
        have ha_eq : (ℓ u / a + ℓ v / a) / 2 = 20 * β * ((ℓ u + ℓ v) / 2) := by
          dsimp only [a]; field_simp [ne_of_gt hβ]
        have hdiv : β / (1 / 10 : ℝ) = 10 * β := by ring
        rw [hdiv] at hsep_e
        rw [ha_eq]
        have hfilt_eq : (∑ ω : Fin M, if P ω u ≠ P ω v then p ω else 0) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω :=
          (Finset.sum_filter _ _).symm
        have hmul_le : 10 * β * vertexDist Γ ℓ u v ≤ 10 * β * ((ℓ u + ℓ v) / 2) :=
          mul_le_mul_of_nonneg_left hdist_le (by positivity)
        rw [hfilt_eq] at h2
        linarith only [hdiff, h2, hsep_e, hmul_le]
    have heval : ∑ v : Fin n, π v * gξ ξ v * hTest ξ v = Sξ ξ := by
      dsimp only [hTest, Sξ]
      have h1 : ∀ v : Fin n, π v * gξ ξ v *
            (∑ ω : Fin M, p ω * (if 0 ≤ roundRadDot ξ (X ω (P ω v)) then (1 : ℝ) else -1)) =
          ∑ ω : Fin M, p ω *
            ((if 0 ≤ roundRadDot ξ (X ω (P ω v)) then (1 : ℝ) else -1) *
              (π v * gξ ξ v)) := fun v => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω _
      rw [← Finset.mul_sum]; congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := P ω) (fun v _ => Finset.mem_univ (P ω v))
        (fun v => (if 0 ≤ roundRadDot ξ (X ω (P ω v)) then (1 : ℝ) else -1) * (π v * gξ ξ v))
      rw [← hfib]
      apply Finset.sum_congr rfl; intro c _
      have hconst : ∑ v ∈ clus ω c,
            (if 0 ≤ roundRadDot ξ (X ω (P ω v)) then (1 : ℝ) else -1) * (π v * gξ ξ v) =
          (if 0 ≤ roundRadDot ξ (X ω c) then (1 : ℝ) else -1) *
            ∑ v ∈ clus ω c, π v * gξ ξ v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v hv
        rw [(Finset.mem_filter.mp hv).2]
      have hdot : ∑ v ∈ clus ω c, π v * gξ ξ v = roundRadDot ξ (X ω c) := by
        dsimp only [gξ, roundRadDot, X]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hconst, hdot]
      by_cases hnn : 0 ≤ roundRadDot ξ (X ω c)
      · rw [if_pos hnn, one_mul, abs_of_nonneg hnn]
      · rw [if_neg hnn, abs_of_neg (lt_of_not_ge hnn)]; ring
    rw [← heval]
    exact TaFunc_ge_of_feasible Γ π ℓ a (gξ ξ) (hTest ξ) hh_feas
  -- Step 2: Deterministic lower bound `1 / (2 √κ) ≤ A`.
  have hA_ge : 1 / (2 * Real.sqrt κ) ≤ A := by
    have hsum_X : ∀ ω : Fin M,
        1 / (2 * Real.sqrt κ) ≤ ∑ c : Fin K, Real.sqrt (vecNormSq (X ω c)) := by
      intro ω
      have hcluster_var : ∀ c : Fin K,
          ∑ u ∈ clus ω c, π u * vecNormSq (f u) ≤
            Real.sqrt κ * Real.sqrt (vecNormSq (X ω c)) +
              (1 / 100 : ℝ) * π.measure (clus ω c) := by
        intro c
        by_cases hne : (clus ω c).Nonempty
        · set m_c := π.measure (clus ω c)
          have hm_pos : 0 < m_c := by
            obtain ⟨u0, hu0⟩ := hne
            exact lt_of_lt_of_le (π.pos u0)
              (Finset.single_le_sum (fun v _ => le_of_lt (π.pos v)) hu0)
          let μ_c : Fin k → ℝ := fun j => X ω c j / m_c
          have horth : ∑ u ∈ clus ω c, π u * vecNormSq (f u) =
              m_c * vecNormSq μ_c +
                ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j) := by
            have h1 : ∀ u : Fin n, vecNormSq (f u) =
                vecNormSq μ_c + vecNormSq (fun j => f u j - μ_c j) +
                  2 * ∑ j : Fin k, μ_c j * (f u j - μ_c j) := fun u => by
              unfold vecNormSq
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            have hcross : ∑ u ∈ clus ω c, π u * (∑ j : Fin k, μ_c j * (f u j - μ_c j)) = 0 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_eq_zero; intro j _
              have h2 : ∑ u ∈ clus ω c, π u * (μ_c j * (f u j - μ_c j)) =
                  μ_c j * ((∑ u ∈ clus ω c, π u * f u j) - m_c * μ_c j) := by
                have h3 : ∀ u : Fin n, π u * (μ_c j * (f u j - μ_c j)) =
                    μ_c j * (π u * f u j - π u * μ_c j) := fun _ => by ring
                simp_rw [h3, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
                rfl
              rw [h2]; dsimp only [μ_c]; field_simp [ne_of_gt hm_pos]; ring
            have hexp : ∑ u ∈ clus ω c, π u * vecNormSq (f u) =
                (∑ u ∈ clus ω c, π u * vecNormSq μ_c) +
                (∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j)) +
                2 * ∑ u ∈ clus ω c, π u * (∑ j : Fin k, μ_c j * (f u j - μ_c j)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => by rw [h1 u]; ring
            rw [hexp, hcross, mul_zero, add_zero, ← Finset.sum_mul]; rfl
          have hdev_le : ∀ u ∈ clus ω c, vecNormSq (fun j => f u j - μ_c j) ≤ 1 / 100 := by
            intro u hu
            have hcoord_le : ∀ j : Fin k,
                (f u j - μ_c j) ^ 2 ≤ (∑ v ∈ clus ω c, π v * (f u j - f v j) ^ 2) / m_c := by
              intro j
              have hmean : f u j - μ_c j = (∑ v ∈ clus ω c, π v * (f u j - f v j)) / m_c := by
                have h1 : ∑ v ∈ clus ω c, π v * (f u j - f v j) = m_c * f u j - X ω c j := by
                  have hs : ∀ v, π v * (f u j - f v j) = π v * f u j - π v * f v j :=
                    fun _ => by ring
                  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
                rw [h1]; dsimp only [μ_c]; field_simp [ne_of_gt hm_pos]
              rw [hmean, div_pow, div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (clus ω c)
                (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v) * (f u j - f v j))
              have hL : ∑ v ∈ clus ω c, Real.sqrt (π v) * (Real.sqrt (π v) * (f u j - f v j)) =
                  ∑ v ∈ clus ω c, π v * (f u j - f v j) :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
              have hR1 : ∑ v ∈ clus ω c, Real.sqrt (π v) ^ 2 = m_c :=
                Finset.sum_congr rfl fun v _ => Real.sq_sqrt (le_of_lt (π.pos v))
              have hR2 : ∑ v ∈ clus ω c, (Real.sqrt (π v) * (f u j - f v j)) ^ 2 =
                  ∑ v ∈ clus ω c, π v * (f u j - f v j) ^ 2 :=
                Finset.sum_congr rfl fun v _ => by
                  rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
              rw [hL, hR1, hR2] at hcs
              nlinarith only [hcs, hm_pos]
            calc vecNormSq (fun j => f u j - μ_c j)
                ≤ ∑ j : Fin k, (∑ v ∈ clus ω c, π v * (f u j - f v j) ^ 2) / m_c :=
                  Finset.sum_le_sum fun j _ => hcoord_le j
              _ = (∑ v ∈ clus ω c, π v * sqDist f u v) / m_c := by
                  rw [← Finset.sum_div, Finset.sum_comm]
                  congr 1; exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]; rfl
              _ ≤ (∑ v ∈ clus ω c, π v * (1 / 100 : ℝ)) / m_c := by
                  apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
                  apply Finset.sum_le_sum; intro v hv
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt (π.pos v))
                  have hPu : P ω u = P ω v :=
                    (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
                  obtain ⟨hreach, hd10⟩ := hP_diam ω u v hPu
                  have hle10 : Real.sqrt (sqDist f u v) ≤ 1 / 10 :=
                    (sqrt_sqDist_le_vertexDist hf_lip hreach).trans hd10
                  have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle10 2
                  rw [Real.sq_sqrt (sqDist_nonneg f u v)] at hsq2; linarith
              _ = 1 / 100 := by
                  rw [← Finset.sum_mul]; change m_c * (1 / 100) / m_c = 1 / 100
                  field_simp [ne_of_gt hm_pos]
          have hμ_le_κ : vecNormSq μ_c ≤ κ := by
            have hnn : 0 ≤ ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j) :=
              Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (π.pos u)) (vecNormSq_nonneg _)
            have h2 : ∑ u ∈ clus ω c, π u * vecNormSq (f u) ≤ m_c * κ := by
              calc ∑ u ∈ clus ω c, π u * vecNormSq (f u)
                  ≤ ∑ u ∈ clus ω c, π u * κ :=
                    Finset.sum_le_sum fun u _ =>
                      mul_le_mul_of_nonneg_left (hbound u) (le_of_lt (π.pos u))
                _ = m_c * κ := by rw [← Finset.sum_mul]; rfl
            nlinarith only [horth, hnn, h2, hm_pos]
          have hX_norm : m_c * Real.sqrt (vecNormSq μ_c) = Real.sqrt (vecNormSq (X ω c)) := by
            have heq : vecNormSq (X ω c) = m_c ^ 2 * vecNormSq μ_c := by
              unfold vecNormSq; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by
                dsimp only [μ_c]; field_simp [ne_of_gt hm_pos]
            rw [heq, Real.sqrt_mul (sq_nonneg m_c), Real.sqrt_sq (le_of_lt hm_pos)]
          have hmμ_le : m_c * vecNormSq μ_c ≤ Real.sqrt κ * Real.sqrt (vecNormSq (X ω c)) := by
            rw [← hX_norm]
            have h1 : Real.sqrt (vecNormSq μ_c) ≤ Real.sqrt κ := Real.sqrt_le_sqrt hμ_le_κ
            have h2 := (Real.mul_self_sqrt (vecNormSq_nonneg μ_c)).symm
            have h3 : m_c * (Real.sqrt (vecNormSq μ_c) * Real.sqrt (vecNormSq μ_c)) ≤
                m_c * (Real.sqrt κ * Real.sqrt (vecNormSq μ_c)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (le_of_lt hm_pos)
            calc m_c * vecNormSq μ_c
                = m_c * (Real.sqrt (vecNormSq μ_c) * Real.sqrt (vecNormSq μ_c)) := by rw [← h2]
              _ ≤ m_c * (Real.sqrt κ * Real.sqrt (vecNormSq μ_c)) := h3
              _ = Real.sqrt κ * (m_c * Real.sqrt (vecNormSq μ_c)) := by ring
          have hdev_sum : ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j) ≤
              (1 / 100 : ℝ) * m_c := by
            calc ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j)
                ≤ ∑ u ∈ clus ω c, π u * (1 / 100 : ℝ) :=
                  Finset.sum_le_sum fun u hu =>
                    mul_le_mul_of_nonneg_left (hdev_le u hu) (le_of_lt (π.pos u))
              _ = (1 / 100 : ℝ) * m_c := by
                  rw [← Finset.sum_mul]
                  change m_c * (1 / 100 : ℝ) = (1 / 100 : ℝ) * m_c; ring
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne]; unfold ProbMeasure.measure
          simp only [Finset.sum_empty, mul_zero, add_zero]; positivity
      have hsum_all : normSq π f ≤
          Real.sqrt κ * (∑ c : Fin K, Real.sqrt (vecNormSq (X ω c))) + 1 / 100 := by
        have hfib1 : normSq π f = ∑ c : Fin K, ∑ u ∈ clus ω c, π u * vecNormSq (f u) := by
          unfold normSq
          exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := P ω) (fun v _ => Finset.mem_univ (P ω v)) (fun u => π u * vecNormSq (f u))).symm
        have hfib2 : ∑ c : Fin K, π.measure (clus ω c) = 1 := by
          unfold ProbMeasure.measure
          rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := P ω) (fun v _ => Finset.mem_univ (P ω v)) (fun u => π u)]
          exact π.sum_eq_one
        calc normSq π f
            = ∑ c : Fin K, ∑ u ∈ clus ω c, π u * vecNormSq (f u) := hfib1
          _ ≤ ∑ c : Fin K, (Real.sqrt κ * Real.sqrt (vecNormSq (X ω c)) +
                (1 / 100 : ℝ) * π.measure (clus ω c)) :=
              Finset.sum_le_sum fun c _ => hcluster_var c
          _ = Real.sqrt κ * (∑ c : Fin K, Real.sqrt (vecNormSq (X ω c))) + 1 / 100 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfib2, mul_one]
      have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt κ)]
      linarith
    calc 1 / (2 * Real.sqrt κ)
        = ∑ ω : Fin M, p ω * (1 / (2 * Real.sqrt κ)) := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ A := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hsum_X ω) (hp_nn ω)
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_ge
  -- Step 3: `A / 2 ≤ 𝔼[Sξ]` (via `ta_rademacher_abs_expect_ge`) and `𝔼[Sξ^2] ≤ A^2` (via CS).
  have hES_ge : A / 2 ≤ roundRadExpect k Sξ := by
    have hswap : roundRadExpect k Sξ =
        ∑ ω : Fin M, p ω * ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) := by
      unfold roundRadExpect Sξ
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro ω _
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
    rw [hswap]
    have h3lt2 : Real.sqrt 3 ≤ 2 := by
      have hsq : Real.sqrt 3 ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    calc A / 2
        = ∑ ω : Fin M, p ω * ∑ c : Fin K, Real.sqrt (vecNormSq (X ω c)) / 2 := by
          dsimp only [A]
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro ω _
          rw [mul_div_assoc, Finset.sum_div]
      _ ≤ ∑ ω : Fin M, p ω * ∑ c : Fin K, Real.sqrt (vecNormSq (X ω c)) / Real.sqrt 3 := by
          apply Finset.sum_le_sum; intro ω _
          apply mul_le_mul_of_nonneg_left _ (hp_nn ω)
          apply Finset.sum_le_sum; intro c _
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
            (Real.sqrt_pos.mpr (by norm_num)) h3lt2
      _ ≤ ∑ ω : Fin M, p ω * ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c _ => ta_rademacher_abs_expect_ge (X ω c)) (hp_nn ω)
  have hES2_le : roundRadExpect k (fun ξ => (Sξ ξ) ^ 2) ≤ A ^ 2 := by
    -- Write `Sξ ξ = ∑ p : Fin M × Fin K, w p * |roundRadDot ξ (X p.1 p.2)|` and apply CS on pairs.
    let Y : Fin M × Fin K → (Fin k → Bool) → ℝ := fun idx ξ =>
      p idx.1 * |roundRadDot ξ (X idx.1 idx.2)|
    have hS_eq : ∀ ξ, Sξ ξ = ∑ idx : Fin M × Fin K, Y idx ξ := fun ξ => by
      dsimp only [Sξ, Y]; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
    have hA_eq : A = ∑ idx : Fin M × Fin K, p idx.1 * Real.sqrt (vecNormSq (X idx.1 idx.2)) := by
      dsimp only [A]; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
    have hEY2 : ∀ idx : Fin M × Fin K,
        roundRadExpect k (fun ξ => (Y idx ξ) ^ 2) =
          (p idx.1 * Real.sqrt (vecNormSq (X idx.1 idx.2))) ^ 2 := fun idx => by
      dsimp only [Y, roundRadExpect]
      have h1 : ∀ ξ, (p idx.1 * |roundRadDot ξ (X idx.1 idx.2)|) ^ 2 =
          (p idx.1) ^ 2 * (roundRadDot ξ (X idx.1 idx.2)) ^ 2 := fun ξ => by
        rw [mul_pow, sq_abs]
      simp_rw [h1, ← Finset.mul_sum, mul_div_assoc]
      change p idx.1 ^ 2 * roundRadExpect k (fun ξ => (roundRadDot ξ (X idx.1 idx.2)) ^ 2) = _
      rw [ta_roundRadExpect_sq (X idx.1 idx.2), mul_pow,
        Real.sq_sqrt (vecNormSq_nonneg _)]
    have hEprod : ∀ i j : Fin M × Fin K,
        roundRadExpect k (fun ξ => Y i ξ * Y j ξ) ≤
          (p i.1 * Real.sqrt (vecNormSq (X i.1 i.2))) *
            (p j.1 * Real.sqrt (vecNormSq (X j.1 j.2))) := fun i j => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Y i) (Y j)
      have hpow : (roundRadExpect k (fun ξ => Y i ξ * Y j ξ)) ^ 2 ≤
          roundRadExpect k (fun ξ => (Y i ξ) ^ 2) * roundRadExpect k (fun ξ => (Y j ξ) ^ 2) := by
        unfold roundRadExpect
        rw [div_pow, div_mul_div_comm, ← pow_two]
        exact div_le_div_of_nonneg_right hcs (by positivity)
      rw [hEY2 i, hEY2 j, ← mul_pow] at hpow
      have hrhs_nn : 0 ≤ (p i.1 * Real.sqrt (vecNormSq (X i.1 i.2))) *
          (p j.1 * Real.sqrt (vecNormSq (X j.1 j.2))) :=
        mul_nonneg (mul_nonneg (hp_nn i.1) (Real.sqrt_nonneg _))
          (mul_nonneg (hp_nn j.1) (Real.sqrt_nonneg _))
      nlinarith only [hpow, hrhs_nn]
    have hsq_exp : roundRadExpect k (fun ξ => (Sξ ξ) ^ 2) =
        ∑ i : Fin M × Fin K, ∑ j : Fin M × Fin K, roundRadExpect k (fun ξ => Y i ξ * Y j ξ) := by
      simp_rw [hS_eq, sq, Finset.sum_mul_sum]
      unfold roundRadExpect
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hsq_exp, hA_eq, sq, Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEprod i j
  -- Step 4: Paley–Zygmund on `Sξ`: `Pr[A / 4 ≤ Sξ] ≥ 1 / 16`.
  let E1 := Finset.univ.filter fun ξ : Fin k → Bool => A / 4 ≤ Sξ ξ
  have hE1_ge : (1 / 16 : ℝ) ≤ (E1.card : ℝ) / (2 : ℝ) ^ k := by
    have hpt : ∀ ξ : Fin k → Bool, Sξ ξ ≤ A / 4 + if ξ ∈ E1 then Sξ ξ else 0 := by
      intro ξ
      by_cases hmem : ξ ∈ E1
      · rw [if_pos hmem]; linarith
      · rw [if_neg hmem, add_zero]
        have hlt : Sξ ξ < A / 4 := by
          by_contra hge; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, not_lt.mp hge⟩)
        linarith
    have h14 : A / 4 ≤ roundRadExpect k (fun ξ => if ξ ∈ E1 then Sξ ξ else 0) := by
      have h1 := hES_ge.trans (radExpect_mono hpt)
      rw [roundRadExpect_add, roundRadExpect_const] at h1; linarith
    have hcs : (roundRadExpect k (fun ξ => if ξ ∈ E1 then Sξ ξ else 0)) ^ 2 ≤
        roundRadExpect k (fun ξ => (Sξ ξ) ^ 2) * ((E1.card : ℝ) / (2 : ℝ) ^ k) := by
      unfold roundRadExpect
      rw [div_pow, div_mul_div_comm, ← pow_two]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hrew : ∑ ξ : Fin k → Bool, (if ξ ∈ E1 then Sξ ξ else 0) =
          ∑ ξ : Fin k → Bool, Sξ ξ * (if ξ ∈ E1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun ξ _ => by split_ifs <;> ring
      rw [hrew]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Sξ
        (fun ξ => if ξ ∈ E1 then (1 : ℝ) else 0)
      have hcard : ∑ ξ : Fin k → Bool, (if ξ ∈ E1 then (1 : ℝ) else 0) ^ 2 = (E1.card : ℝ) := by
        have hsq : ∀ ξ : Fin k → Bool, (if ξ ∈ E1 then (1 : ℝ) else 0) ^ 2 =
            if ξ ∈ E1 then 1 else 0 := fun ξ => by split_ifs <;> ring
        simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rwa [hcard] at h2
    have hsq14 : (A / 4) ^ 2 ≤ A ^ 2 * ((E1.card : ℝ) / (2 : ℝ) ^ k) := by
      have h1 := pow_le_pow_left₀ (by positivity) h14 2
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hES2_le (by positivity)))
    have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA_pos
    nlinarith only [hsq14, hA2_pos]
  -- Step 5: Markov on `Qξ`: `Pr[40 < Qξ] ≤ 1 / 32`.
  let BadQ := Finset.univ.filter fun ξ : Fin k → Bool => (40 : ℝ) < Qξ ξ
  have hEQ : roundRadExpect k Qξ = normSq π f := by
    dsimp only [Qξ, gξ, roundRadExpect, normSq]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    rw [← Finset.mul_sum, mul_div_assoc]; congr 1
    exact ta_roundRadExpect_sq (f v)
  have hBadQ_le : (BadQ.card : ℝ) / (2 : ℝ) ^ k ≤ 1 / 32 := by
    have hmk : 40 * ((BadQ.card : ℝ) / (2 : ℝ) ^ k) ≤ roundRadExpect k Qξ := by
      have hpt : ∀ ξ : Fin k → Bool, (if ξ ∈ BadQ then (40 : ℝ) else 0) ≤ Qξ ξ := fun ξ => by
        by_cases hm : ξ ∈ BadQ
        · rw [if_pos hm]; exact le_of_lt (Finset.mem_filter.mp hm).2
        · rw [if_neg hm]
          exact Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
      have hle := radExpect_mono hpt
      have hL : roundRadExpect k (fun ξ => if ξ ∈ BadQ then (40 : ℝ) else 0) =
          40 * ((BadQ.card : ℝ) / (2 : ℝ) ^ k) := by
        unfold roundRadExpect
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    rw [hEQ] at hmk; linarith
  -- Step 6: Union bound `E1 \ BadQ ⊆ Good` ⇒ `|Good| / 2^k ≥ 1/16 - 1/32 = 1/32`.
  have hsub : E1 \ BadQ ⊆ Good := by
    intro ξ hξ
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hξ
    have hS : A / 4 ≤ Sξ ξ := (Finset.mem_filter.mp h1).2
    have hQ : Qξ ξ ≤ 40 := by
      by_contra hgt; exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, not_le.mp hgt⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, ?_, hQ⟩
    have hTa : 1 / (8 * Real.sqrt κ) ≤ Sξ ξ := by
      have hdiv4 : 1 / (8 * Real.sqrt κ) = (1 / (2 * Real.sqrt κ)) / 4 := by ring
      linarith only [hdiv4, hA_ge, hS]
    exact hTa.trans (hS_le_Ta ξ)
  have hcard_ge : (E1.card : ℝ) - (BadQ.card : ℝ) ≤ (Good.card : ℝ) := by
    have h1 : E1.card ≤ (E1 \ BadQ).card + BadQ.card := by
      have hu : E1 ⊆ (E1 \ BadQ) ∪ BadQ := fun x hx => by
        by_cases hb : x ∈ BadQ
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩)
      exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have h2 : (E1 \ BadQ).card ≤ Good.card := Finset.card_le_card hsub
    have h3 : (E1.card : ℝ) ≤ (Good.card : ℝ) + (BadQ.card : ℝ) := by
      exact_mod_cast (by omega : E1.card ≤ Good.card + BadQ.card)
    linarith only [h3]
  have hdiv : ((E1.card : ℝ) - (BadQ.card : ℝ)) / (2 : ℝ) ^ k ≤ (Good.card : ℝ) / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right hcard_ge (by positivity)
  rw [sub_div] at hdiv
  linarith

/-- Helper: extract a single threshold `θ` from the layer-cake identity with bounded separator
`Z = threshS h01 y2 θ` and balanced upper level set `U = {v | θ < h01 v}`. -/
private theorem ta_layerCake_exists_theta {n : ℕ} (π : ProbMeasure n)
    {g h y : Fin n → ℝ} (hg_cent : ∑ v : Fin n, π v * g v = 0)
    (hh_box : ∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1) (hy_nn : ∀ v : Fin n, 0 ≤ y v)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hval : γ₀ ≤ ∑ v : Fin n, π v * g v * h v) :
    let Q : ℝ := ∑ v : Fin n, π v * (g v) ^ 2
    let h01 : Fin n → ℝ := fun v => (h v + 1) / 2
    let y2 : Fin n → ℝ := fun v => y v / 2
    0 < Q ∧
    ∃ θ : ℝ,
      let Z := threshS h01 y2 θ
      let U := Finset.univ.filter fun v : Fin n => θ < h01 v
      (Z.card : ℝ) ≤ (2 * Real.sqrt Q / γ₀) * ∑ v : Fin n, y v ∧
      γ₀ ^ 2 / (16 * Q) ≤ π.measure U ∧
      γ₀ ^ 2 / (16 * Q) ≤ π.measure Uᶜ := by
  classical
  intro Q h01 y2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  have hQ_pos : 0 < Q := by
    by_contra h0
    have hQe : Q = 0 := le_antisymm (not_lt.mp h0) hQ_nn
    have hg0 : ∀ v : Fin n, g v = 0 := fun v => by
      have h1 : π v * (g v) ^ 2 ≤ Q :=
        Finset.single_le_sum (fun w _ => mul_nonneg (le_of_lt (π.pos w)) (sq_nonneg _))
          (Finset.mem_univ v)
      exact sq_eq_zero_iff.mp (by nlinarith [π.pos v, sq_nonneg (g v)])
    have hsum0 : ∑ v : Fin n, π v * g v * h v = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hg0 v]; ring
    linarith
  have hh01_01 : ∀ v, 0 ≤ h01 v ∧ h01 v ≤ 1 := fun v => by
    dsimp only [h01]; constructor <;> linarith [(hh_box v).1, (hh_box v).2]
  have hy2_nn : ∀ v, 0 ≤ y2 v := fun v => by dsimp only [y2]; linarith [hy_nn v]
  have hsum_h01 : γ₀ / 2 ≤ ∑ v : Fin n, π v * g v * h01 v := by
    have heq : ∑ v : Fin n, π v * g v * h01 v =
        (1 / 2 : ℝ) * (∑ v : Fin n, π v * g v * h v) + (1 / 2 : ℝ) * (∑ v : Fin n, π v * g v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by dsimp only [h01]; ring
    rw [heq, hg_cent, mul_zero, add_zero]; linarith
  have hcs_set : ∀ U : Finset (Fin n),
      |∑ v ∈ U, π v * g v| ≤ Real.sqrt (π.measure U) * Real.sqrt Q := by
    intro U
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
      (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v) * g v)
    have hL : ∑ v ∈ U, Real.sqrt (π v) * (Real.sqrt (π v) * g v) = ∑ v ∈ U, π v * g v :=
      Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
    have hR1 : ∑ v ∈ U, Real.sqrt (π v) ^ 2 = π.measure U :=
      Finset.sum_congr rfl fun v _ => Real.sq_sqrt (le_of_lt (π.pos v))
    have hR2 : ∑ v ∈ U, (Real.sqrt (π v) * g v) ^ 2 = ∑ v ∈ U, π v * (g v) ^ 2 :=
      Finset.sum_congr rfl fun v _ => by rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
    rw [hL, hR1, hR2] at hcs
    have hsub : ∑ v ∈ U, π v * (g v) ^ 2 ≤ Q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        fun v _ _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
    have hsq : |∑ v ∈ U, π v * g v| ^ 2 ≤ (Real.sqrt (π.measure U) * Real.sqrt Q) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (π.measure_nonneg U), Real.sq_sqrt hQ_nn]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub (π.measure_nonneg U))
    have hrhs_nn : 0 ≤ Real.sqrt (π.measure U) * Real.sqrt Q := by positivity
    nlinarith only [hsq, hrhs_nn, abs_nonneg (∑ v ∈ U, π v * g v)]
  -- Breakpoint set `P ⊆ [0, 1]`.
  let P : Finset ℝ :=
    ({0, 1} ∪ Finset.univ.image h01 ∪
      Finset.univ.image (fun v => h01 v - y2 v / 2) ∪
      Finset.univ.image (fun v => h01 v + y2 v / 2)).filter (fun t => 0 ≤ t ∧ t ≤ 1)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self 0 {1}))), le_rfl, by norm_num⟩
  have h1P : (1 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))), by norm_num, le_rfl⟩
  have hP_card : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact h0P
      · rw [Finset.mem_singleton.mp ht']; exact h1P
    have h2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    linarith [Finset.card_le_card hsub]
  let M : ℕ := P.card
  let x : Fin M ↪o ℝ := P.orderEmbOfFin rfl
  have hx_mem : ∀ i : Fin M, x i ∈ P := fun i => Finset.orderEmbOfFin_mem P rfl i
  have hmem_x : ∀ t ∈ P, ∃ i : Fin M, x i = t := fun t ht =>
    Set.mem_range.mp ((Finset.range_orderEmbOfFin P rfl).symm ▸ Finset.mem_coe.mpr ht)
  let L_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val, by omega⟩
  let R_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val + 1, by omega⟩
  let mid : Fin (M - 1) → ℝ := fun i => (L_end i + R_end i) / 2
  have hlen_pos : ∀ i : Fin (M - 1), 0 < R_end i - L_end i := fun i => by
    have hlt : L_end i < R_end i := x.strictMono (show (⟨i.val, by omega⟩ : Fin M) <
      ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self i.val)
    linarith
  have hx0 : x ⟨0, by omega⟩ = 0 := by
    obtain ⟨i0, hi0⟩ := hmem_x 0 h0P
    exact le_antisymm (hi0 ▸ x.monotone (Nat.zero_le i0.val)) (Finset.mem_filter.mp (hx_mem _)).2.1
  have hxlast : x ⟨M - 1, by omega⟩ = 1 := by
    obtain ⟨i1, hi1⟩ := hmem_x 1 h1P
    exact le_antisymm (Finset.mem_filter.mp (hx_mem _)).2.2
      (hi1 ▸ x.monotone (show i1.val ≤ M - 1 by omega))
  have htel : ∀ (p q : Fin M), p ≤ q →
      (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => x p ≤ L_end i ∧ R_end i ≤ x q), (R_end i - L_end i)) = x q - x p := by
    intro p q hpq
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => x p ≤ L_end i ∧ R_end i ≤ x q) =
        (Finset.univ : Finset (Fin (M - 1))).filter (fun i => p.val ≤ i.val ∧ i.val < q.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L_end, R_end, x.le_iff_le]
      change (p.val ≤ i.val ∧ i.val + 1 ≤ q.val) ↔ (p.val ≤ i.val ∧ i.val < q.val); omega
    rw [hfilt]
    have hrec : ∀ (a b : ℕ) (_hab : a ≤ b) (hb : b < M),
        (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => a ≤ i.val ∧ i.val < b),
          (R_end i - L_end i)) = x ⟨b, hb⟩ - x ⟨a, by omega⟩ := by
      intro a b
      induction b with
      | zero =>
        intro hab _
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ihb =>
        intro hab hb
        rcases eq_or_lt_of_le hab with rfl | hlt
        · have hemp : (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => b + 1 ≤ i.val ∧ i.val < b + 1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty, sub_self]
        · let ib : Fin (M - 1) := ⟨b, by omega⟩
          have hsp : (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => a ≤ i.val ∧ i.val < b + 1) =
              insert ib ((Finset.univ : Finset (Fin (M - 1))).filter
                (fun i => a ≤ i.val ∧ i.val < b)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ib]; omega
          have hni : ib ∉ (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => a ≤ i.val ∧ i.val < b) := by simp [ib]
          rw [hsp, Finset.sum_insert hni, ihb (by omega) (by omega)]
          dsimp only [ib, L_end, R_end]; ring
    exact hrec p.val q.val hpq q.isLt
  have hstep : ∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P → L_end i < t → R_end i ≤ t := by
    intro i t ht hlt
    obtain ⟨j, rfl⟩ := hmem_x t ht
    have hij : i.val < j.val := x.lt_iff_lt.mp hlt
    exact x.monotone (show i.val + 1 ≤ j.val by omega)
  have hlayer : ∑ i : Fin (M - 1), (R_end i - L_end i) *
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) =
      ∑ v : Fin n, π v * g v * h01 v := by
    have hswap : (∑ i : Fin (M - 1), (R_end i - L_end i) *
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v)) =
        ∑ v : Fin n, π v * g v *
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => mid i < h01 v),
            (R_end i - L_end i) := by
      have h1 : ∀ i : Fin (M - 1), (R_end i - L_end i) *
            (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) =
          ∑ v : Fin n, if mid i < h01 v then (R_end i - L_end i) * (π v * g v) else 0 := by
        intro i; rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hswap]
    apply Finset.sum_congr rfl; intro v _; congr 1
    have hvP : h01 v ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem h01 (Finset.mem_univ v)))), (hh01_01 v).1, (hh01_01 v).2⟩
    obtain ⟨jv, hjv⟩ := hmem_x (h01 v) hvP
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter (fun i => mid i < h01 v) =
        (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => x ⟨0, by omega⟩ ≤ L_end i ∧ R_end i ≤ x jv) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx0, hjv]
      have hLi : 0 ≤ L_end i := (Finset.mem_filter.mp (hx_mem _)).2.1
      have hgap := hlen_pos i
      constructor
      · intro hm; refine ⟨hLi, ?_⟩
        by_contra hgt; push Not at hgt
        have h1 := hstep i (h01 v) hvP (by dsimp only [mid] at hm; linarith)
        linarith
      · rintro ⟨_, hR⟩; dsimp only [mid]; linarith
    rw [hfilt, htel ⟨0, by omega⟩ jv (Nat.zero_le _), hx0, hjv, sub_zero]
  have hsep_int : ∑ i : Fin (M - 1), (R_end i - L_end i) *
      ((threshS h01 y2 (mid i)).card : ℝ) ≤ ∑ v : Fin n, y2 v := by
    have hper_v : ∀ v : Fin n,
        (∑ i : Fin (M - 1),
          if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0) ≤ y2 v := by
      intro v
      let loV : ℝ := max 0 (h01 v - y2 v / 2)
      let hiV : ℝ := min 1 (h01 v + y2 v / 2)
      have hloP : loV ∈ P := by
        dsimp only [loV]
        rcases le_total 0 (h01 v - y2 v / 2) with h1 | h1
        · rw [max_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ v))),
             h1, by linarith [(hh01_01 v).2, hy2_nn v]⟩
        · rw [max_eq_left h1]; exact h0P
      have hhiP : hiV ∈ P := by
        dsimp only [hiV]
        rcases le_total 1 (h01 v + y2 v / 2) with h1 | h1
        · rw [min_eq_left h1]; exact h1P
        · rw [min_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
             by linarith [(hh01_01 v).1, hy2_nn v], h1⟩
      obtain ⟨pV, hpV⟩ := hmem_x loV hloP
      obtain ⟨qV, hqV⟩ := hmem_x hiV hhiP
      have hlo_le_hi : loV ≤ hiV := by
        dsimp only [loV, hiV]
        apply max_le (le_min (by norm_num) (by linarith [(hh01_01 v).1, hy2_nn v]))
        exact le_min (by linarith [(hh01_01 v).2, hy2_nn v]) (by linarith [hy2_nn v])
      have hsub : (∑ i : Fin (M - 1),
            if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0) ≤
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => x pV ≤ L_end i ∧ R_end i ≤ x qV), (R_end i - L_end i) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => le_of_lt (hlen_pos i))
        intro i hi
        have hvS := abs_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
        have hLi0 : 0 ≤ L_end i := (Finset.mem_filter.mp (hx_mem _)).2.1
        have hRi1 : R_end i ≤ 1 := (Finset.mem_filter.mp (hx_mem _)).2.2
        have hgap := hlen_pos i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [hpV]; apply max_le hLi0
          by_contra hlt; push Not at hlt
          have hmP : h01 v - y2 v / 2 ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ v))),
             by linarith, by linarith [(hh01_01 v).2, hy2_nn v]⟩
          have h1 := hstep i (h01 v - y2 v / 2) hmP hlt
          dsimp only [mid] at hvS; linarith
        · rw [hqV]; apply le_min hRi1
          by_contra hgt; push Not at hgt
          have hmP : h01 v + y2 v / 2 ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
             by linarith [(hh01_01 v).1, hy2_nn v], by linarith⟩
          have h1 := hstep i (h01 v + y2 v / 2) hmP (by dsimp only [mid] at hvS; linarith)
          linarith
      have htelV := htel pV qV (x.le_iff_le.mp (by rw [hpV, hqV]; exact hlo_le_hi))
      rw [hpV, hqV] at htelV hsub
      have hdiff : hiV - loV ≤ y2 v := by
        dsimp only [loV, hiV]
        linarith [min_le_right 1 (h01 v + y2 v / 2), le_max_right 0 (h01 v - y2 v / 2)]
      linarith
    have hrew : ∑ i : Fin (M - 1), (R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ) =
        ∑ v : Fin n, ∑ i : Fin (M - 1),
          if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0 := by
      have hrow : ∀ i : Fin (M - 1),
          (R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ) =
            ∑ v : Fin n, if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0 := by
        intro i
        have hf : Finset.univ.filter (fun v => v ∈ threshS h01 y2 (mid i)) =
            threshS h01 y2 (mid i) := by ext v; simp
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hrow]; exact Finset.sum_comm
    rw [hrew]; exact Finset.sum_le_sum fun v _ => hper_v v
  have hsum_len : ∑ i : Fin (M - 1), (R_end i - L_end i) = 1 := by
    have h1 := htel ⟨0, by omega⟩ ⟨M - 1, by omega⟩ (Nat.zero_le _)
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => x ⟨0, by omega⟩ ≤ L_end i ∧ R_end i ≤ x ⟨M - 1, by omega⟩) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx0, hxlast, iff_true]
      exact ⟨(Finset.mem_filter.mp (hx_mem _)).2.1, (Finset.mem_filter.mp (hx_mem _)).2.2⟩
    rw [hfilt, hx0, hxlast, sub_zero] at h1; exact h1
  set Ly : ℝ := ∑ v : Fin n, y v
  have hLy_nn : 0 ≤ Ly := Finset.sum_nonneg fun v _ => hy_nn v
  have hsum_y2 : ∑ v : Fin n, y2 v = Ly / 2 := by dsimp only [y2, Ly]; rw [← Finset.sum_div]
  let lam_cut : ℝ := if Ly = 0 then 0 else γ₀ / (2 * Ly)
  have hlam_nn : 0 ≤ lam_cut := by dsimp only [lam_cut]; split_ifs <;> positivity
  have hlam_prod : lam_cut * (∑ v : Fin n, y2 v) ≤ γ₀ / 4 := by
    rw [hsum_y2]; dsimp only [lam_cut]
    split_ifs with h0
    · rw [h0]; linarith
    · field_simp [h0]; norm_num
  have hex_i : ∃ i : Fin (M - 1),
      γ₀ / 4 ≤ (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
        lam_cut * ((threshS h01 y2 (mid i)).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt : ∑ i : Fin (M - 1), (R_end i - L_end i) *
          ((∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
            lam_cut * ((threshS h01 y2 (mid i)).card : ℝ)) <
        ∑ i : Fin (M - 1), (R_end i - L_end i) * (γ₀ / 4) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i _ => mul_lt_mul_of_pos_left (hall i) (hlen_pos i)
    have hR : ∑ i : Fin (M - 1), (R_end i - L_end i) * (γ₀ / 4) = γ₀ / 4 := by
      rw [← Finset.sum_mul, hsum_len, one_mul]
    have hL : ∑ i : Fin (M - 1), (R_end i - L_end i) *
          ((∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
            lam_cut * ((threshS h01 y2 (mid i)).card : ℝ)) =
        (∑ v : Fin n, π v * g v * h01 v) -
          lam_cut * ∑ i : Fin (M - 1),
            (R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ) := by
      have hsp : ∀ i : Fin (M - 1), (R_end i - L_end i) *
            ((∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
              lam_cut * ((threshS h01 y2 (mid i)).card : ℝ)) =
          (R_end i - L_end i) *
            (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
          lam_cut * ((R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ)) := fun _ => by ring
      simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hlayer]
    have hbound_cut := mul_le_mul_of_nonneg_left hsep_int hlam_nn
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i
  let θ := mid i₀
  let A := threshA h01 y2 θ
  let B := threshB h01 y2 θ
  let Z := threshS h01 y2 θ
  let U := Finset.univ.filter (fun v : Fin n => θ < h01 v)
  have hZ_card : (Z.card : ℝ) ≤ (2 * Real.sqrt Q / γ₀) * Ly := by
    by_cases hLy0 : Ly = 0
    · have hy0 : ∀ v : Fin n, y2 v = 0 := fun v => by
        have h1 : y v ≤ Ly := Finset.single_le_sum (fun w _ => hy_nn w) (Finset.mem_univ v)
        dsimp only [y2]; linarith [hy_nn v]
      have hZ0 : Z = ∅ := by
        ext v; simp only [Z, threshS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rw [hy0 v, zero_div, abs_le]; intro ⟨h1, h2⟩
        have hEq : h01 v = θ := by linarith
        have hvP : h01 v ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem h01 (Finset.mem_univ v)))), (hh01_01 v).1, (hh01_01 v).2⟩
        have hgap := hlen_pos i₀
        have hst := hstep i₀ (h01 v) hvP (by dsimp only [θ, mid] at hEq; linarith)
        dsimp only [θ, mid] at hEq; linarith
      rw [hZ0, Finset.card_empty, Nat.cast_zero, hLy0, mul_zero]
    · have hLy_pos : 0 < Ly := lt_of_le_of_ne hLy_nn (Ne.symm hLy0)
      have hU_le : ∑ v ∈ U, π v * g v ≤ Real.sqrt Q := by
        have h1 := (le_abs_self _).trans (hcs_set U)
        have h2 : Real.sqrt (π.measure U) ≤ 1 := by rw [Real.sqrt_le_one]; exact π.measure_le_one U
        nlinarith [Real.sqrt_nonneg Q]
      have hlam_eq : lam_cut = γ₀ / (2 * Ly) := if_neg hLy0
      rw [hlam_eq] at hi₀
      have hS_le : (γ₀ * (Z.card : ℝ)) / (2 * Ly) ≤ Real.sqrt Q := by
        have h1 : (γ₀ / (2 * Ly)) * (Z.card : ℝ) ≤ Real.sqrt Q := by linarith
        rwa [div_mul_eq_mul_div] at h1
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Ly)).mp hS_le
      rw [show 2 * Real.sqrt Q / γ₀ * Ly = (2 * Ly * Real.sqrt Q) / γ₀ by ring,
        le_div_iff₀ hγ₀]
      linarith
  have hU_ge : γ₀ / 4 ≤ ∑ v ∈ U, π v * g v := by
    have hnn : 0 ≤ lam_cut * (Z.card : ℝ) := mul_nonneg hlam_nn (Nat.cast_nonneg _)
    linarith
  have hUc_eq : ∑ v ∈ Uᶜ, π v * g v = -(∑ v ∈ U, π v * g v) := by
    have hsp : (∑ v ∈ U, π v * g v) + (∑ v ∈ Uᶜ, π v * g v) = ∑ v : Fin n, π v * g v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    linarith
  have hU_mass : γ₀ ^ 2 / (16 * Q) ≤ π.measure U := by
    have h1 := hU_ge.trans ((le_abs_self _).trans (hcs_set U))
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (π.measure_nonneg U), Real.sq_sqrt hQ_nn] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Q)]; linarith
  have hUc_mass : γ₀ ^ 2 / (16 * Q) ≤ π.measure Uᶜ := by
    have h1 : γ₀ / 4 ≤ |∑ v ∈ Uᶜ, π v * g v| := by
      rw [hUc_eq, abs_neg]; exact hU_ge.trans (le_abs_self _)
    have h2 := h1.trans (hcs_set Uᶜ)
    have hsq := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt (π.measure_nonneg Uᶜ), Real.sq_sqrt hQ_nn] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Q)]; linarith
  exact ⟨hQ_pos, θ, hZ_card, hU_mass, hUc_mass⟩

/-- **3-Case Out-Boundary Threshold-Cut Theorem**:
for any bidirected graph `(G, Γ)` on `n ≥ 2` vertices with uniform measure `π`, centred `g`,
clipped potential `h : Fin n → [-1, 1]`, nonnegative `y : Fin n → ℝ` satisfying
`IsEdgeVertexLip Γ y h`, and `0 < γ₀ ≤ ∑ v, π v * g v * h v` (with `Q := ∑ π v (g v)² > 0`),
let `h01 v := (h v + 1) / 2` and `y2 v := y v / 2`. Then AT LEAST ONE of the following holds:
1. There exists `t : ℝ` such that `S := {v | h01 v + y2 v / 2 ≤ t}` has
   `γ₀² / (32 * Q) ≤ min (π S) (π Sᶜ)` and `|(G.outBoundary S)| ≤ (2 * √Q / γ₀) * ∑ y`;
2. There exists `t : ℝ` such that `S := {v | (1 - h01 v) + y2 v / 2 ≤ t}` has
   `γ₀² / (32 * Q) ≤ min (π S) (π Sᶜ)` and `|(G.outBoundary S)| ≤ (2 * √Q / γ₀) * ∑ y`;
3. `(n : ℝ) ≤ (4 * √Q / γ₀) * ∑ y` (so ANY `1/3`-balanced cut, e.g. `{v | v.val ≤ n/2 - 1}`,
   has `|outBoundary| ≤ n ≤ (4 * √Q / γ₀) * ∑ y`). -/
theorem Ta_layerCake_outBoundary_cut {n m : ℕ} (hn : 2 ≤ n)
    {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {g h y : Fin n → ℝ}
    (hg_cent : ∑ v : Fin n, (unifProbMeasure n (by omega)) v * g v = 0)
    (hh_box : ∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1)
    (hy_nn : ∀ v : Fin n, 0 ≤ y v) (hLip : IsEdgeVertexLip Γ y h)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hval : γ₀ ≤ ∑ v : Fin n, (unifProbMeasure n (by omega)) v * g v * h v) :
    let π := unifProbMeasure n (by omega)
    let Q : ℝ := ∑ v : Fin n, π v * (g v) ^ 2
    let h01 : Fin n → ℝ := fun v => (h v + 1) / 2
    let y2 : Fin n → ℝ := fun v => y v / 2
    0 < Q ∧
    ((∃ t : ℝ,
        let S : Finset (Fin n) := Finset.univ.filter fun v => h01 v + y2 v / 2 ≤ t
        γ₀ ^ 2 / (32 * Q) ≤ min (π.measure S) (π.measure Sᶜ) ∧
        ((G.outBoundary S).card : ℝ) ≤ (2 * Real.sqrt Q / γ₀) * ∑ v : Fin n, y v) ∨
     (∃ t : ℝ,
        let S : Finset (Fin n) := Finset.univ.filter fun v => (1 - h01 v) + y2 v / 2 ≤ t
        γ₀ ^ 2 / (32 * Q) ≤ min (π.measure S) (π.measure Sᶜ) ∧
        ((G.outBoundary S).card : ℝ) ≤ (2 * Real.sqrt Q / γ₀) * ∑ v : Fin n, y v) ∨
     (n : ℝ) ≤ (4 * Real.sqrt Q / γ₀) * ∑ v : Fin n, y v) := by
  classical
  intro π Q h01 y2
  obtain ⟨hQ_pos, θ, hZ_card, hU_mass, hUc_mass⟩ :=
    ta_layerCake_exists_theta π hg_cent hh_box hy_nn hγ₀ hval
  have hQ_nn : 0 ≤ Q := le_of_lt hQ_pos
  have hy2_nn : ∀ v, 0 ≤ y2 v := fun v => by dsimp only [y2]; linarith [hy_nn v]
  have hLip2 : IsEdgeVertexLip Γ y2 h01 := fun u v huv => by
    have h1 := hLip u v huv
    have hdiff : h01 u - h01 v = (h u - h v) / 2 := by dsimp only [h01]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [y2]; linarith
  have hγ₀_le_sqrtQ : γ₀ ≤ Real.sqrt Q := by
    have h1 : ∑ v : Fin n, π v * g v * h v ≤ ∑ v : Fin n, π v * |g v| :=
      Finset.sum_le_sum fun v _ => by
        have habs : |h v| ≤ 1 := abs_le.mpr (hh_box v)
        calc π v * g v * h v ≤ |π v * g v * h v| := le_abs_self _
          _ = π v * |g v| * |h v| := by rw [abs_mul, abs_mul, abs_of_pos (π.pos v)]
          _ ≤ π v * |g v| * 1 := mul_le_mul_of_nonneg_left habs
              (mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _))
          _ = π v * |g v| := mul_one _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v : Fin n => Real.sqrt (π v)) (fun v : Fin n => Real.sqrt (π v) * |g v|)
    have hL : ∑ v : Fin n, Real.sqrt (π v) * (Real.sqrt (π v) * |g v|) =
        ∑ v : Fin n, π v * |g v| :=
      Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
    have hR1 : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = 1 := by
      calc ∑ v : Fin n, Real.sqrt (π v) ^ 2 = ∑ v : Fin n, π v :=
            Finset.sum_congr rfl fun v _ => Real.sq_sqrt (le_of_lt (π.pos v))
        _ = 1 := π.sum_eq_one
    have hR2 : ∑ v : Fin n, (Real.sqrt (π v) * |g v|) ^ 2 = Q :=
      Finset.sum_congr rfl fun v _ => by rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs]
    rw [hL, hR1, hR2, one_mul] at hcs
    have hsq : (∑ v : Fin n, π v * |g v|) ^ 2 ≤ (Real.sqrt Q) ^ 2 := by
      rwa [Real.sq_sqrt hQ_nn]
    have hnn : 0 ≤ ∑ v : Fin n, π v * |g v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _)
    nlinarith only [hval, h1, hsq, hnn, Real.sqrt_nonneg Q]
  have hα_le : γ₀ ^ 2 / (16 * Q) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq := pow_le_pow_left₀ (le_of_lt hγ₀) hγ₀_le_sqrtQ 2
    rw [Real.sq_sqrt hQ_nn] at hsq; linarith
  let A := threshA h01 y2 θ
  let B := threshB h01 y2 θ
  let Z := threshS h01 y2 θ
  let U := Finset.univ.filter fun v : Fin n => θ < h01 v
  set Ly : ℝ := ∑ v : Fin n, y v
  obtain ⟨hAZ, hAB, hZB, huniv, hnoEdge⟩ := thresh_partition Γ hy2_nn hLip2 θ
  -- `G.outBoundary A ⊆ Z` and `G.outBoundary B ⊆ Z`.
  have houtA_sub : G.outBoundary A ⊆ Z := by
    intro w hw
    obtain ⟨hwAc, e, huA, hhw⟩ := Finset.mem_filter.mp hw
    have hadj : Γ.Adj (G.tail e) w := hhw ▸ hbi.adj_of_arc e
    have hw_in : w ∈ A ∪ Z ∪ B := huniv ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hw_in with hAZw | hwB
    · rcases Finset.mem_union.mp hAZw with hwA | hwZ
      · exact absurd hwA (Finset.mem_compl.mp hwAc)
      · exact hwZ
    · exact absurd hadj (hnoEdge (G.tail e) huA w hwB)
  have houtB_sub : G.outBoundary B ⊆ Z := by
    intro w hw
    obtain ⟨hwBc, e, huB, hhw⟩ := Finset.mem_filter.mp hw
    have hadj : Γ.Adj w (G.tail e) := (hhw ▸ hbi.adj_of_arc e).symm
    have hw_in : w ∈ A ∪ Z ∪ B := huniv ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hw_in with hAZw | hwB
    · rcases Finset.mem_union.mp hAZw with hwA | hwZ
      · exact absurd hadj (hnoEdge w hwA (G.tail e) huB)
      · exact hwZ
    · exact absurd hwB (Finset.mem_compl.mp hwBc)
  -- Helper: any strict-`<` threshold set `{v | s v < c}` equals `{v | s v ≤ t}` for some `t < c`.
  have hlt_to_le : ∀ (s : Fin n → ℝ) (c : ℝ),
      ∃ t : ℝ, Finset.univ.filter (fun v => s v < c) = Finset.univ.filter (fun v => s v ≤ t) := by
    intro s c
    let Lset := Finset.univ.filter (fun v => s v < c)
    by_cases hne : Lset.Nonempty
    · let t := Lset.sup' hne s
      have ht_lt : t < c := (Finset.sup'_lt_iff hne).mpr fun v hv => (Finset.mem_filter.mp hv).2
      refine ⟨t, ?_⟩
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv => Finset.le_sup' s (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩),
        fun hv => lt_of_le_of_lt hv ht_lt⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨c - 1, ?_⟩
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : ¬ s v < c := fun hv => by
        have hm : v ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hne] at hm; exact Finset.notMem_empty v hm
      constructor
      · intro hv; exact absurd hv hnot
      · intro hv; exact absurd (show s v < c by linarith) hnot
  refine ⟨hQ_pos, ?_⟩
  -- 3-way case split on `π.measure A` and `π.measure B`!
  by_cases hA_bal : γ₀ ^ 2 / (32 * Q) ≤ π.measure A
  · left
    obtain ⟨t, ht⟩ := hlt_to_le (fun v => h01 v + y2 v / 2) θ
    have hA_eq : A = Finset.univ.filter (fun v => h01 v + y2 v / 2 ≤ t) := by
      rw [← ht]; ext v; simp only [A, threshA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linarith
    refine ⟨t, ?_, ?_⟩
    · rw [← hA_eq]
      refine le_min hA_bal ?_
      have hU_sub_Ac : U ⊆ Aᶜ := fun v hv => Finset.mem_compl.mpr fun hvA => by
        have h1 := (Finset.mem_filter.mp hv).2
        have h2 := (Finset.mem_filter.mp hvA).2
        linarith [hy2_nn v]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hU_sub_Ac fun v _ _ => le_of_lt (π.pos v)
      have h2 : γ₀ ^ 2 / (32 * Q) ≤ γ₀ ^ 2 / (16 * Q) := by
        apply div_le_div_of_nonneg_left (sq_nonneg γ₀) (by positivity) (by linarith)
      exact h2.trans (hU_mass.trans hle)
    · rw [← hA_eq]
      exact ((Nat.cast_le.mpr (Finset.card_le_card houtA_sub))).trans hZ_card
  · by_cases hB_bal : γ₀ ^ 2 / (32 * Q) ≤ π.measure B
    · right; left
      obtain ⟨t, ht⟩ := hlt_to_le (fun v => (1 - h01 v) + y2 v / 2) (1 - θ)
      have hB_eq : B = Finset.univ.filter (fun v => (1 - h01 v) + y2 v / 2 ≤ t) := by
        rw [← ht]; ext v; simp only [B, threshB, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> linarith
      refine ⟨t, ?_, ?_⟩
      · rw [← hB_eq]
        refine le_min hB_bal ?_
        have hUc_sub_Bc : Uᶜ ⊆ Bᶜ := fun v hv => Finset.mem_compl.mpr fun hvB => by
          have h1 := (Finset.mem_filter.mp hvB).2
          have h2 : h01 v ≤ θ := by
            by_contra hgt; exact (Finset.mem_compl.mp hv)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, not_le.mp hgt⟩)
          linarith [hy2_nn v]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hUc_sub_Bc fun v _ _ => le_of_lt (π.pos v)
        have h2 : γ₀ ^ 2 / (32 * Q) ≤ γ₀ ^ 2 / (16 * Q) := by
          apply div_le_div_of_nonneg_left (sq_nonneg γ₀) (by positivity) (by linarith)
        exact h2.trans (hUc_mass.trans hle)
      · rw [← hB_eq]
        exact ((Nat.cast_le.mpr (Finset.card_le_card houtB_sub))).trans hZ_card
    · right; right
      push Not at hA_bal hB_bal
      have hpart_sum : π.measure A + π.measure Z + π.measure B = 1 := by
        unfold ProbMeasure.measure
        have h1 : Disjoint (A ∪ Z) B := Finset.disjoint_union_left.mpr ⟨hAB, hZB⟩
        rw [← Finset.sum_union hAZ, ← Finset.sum_union h1, huniv]
        exact π.sum_eq_one
      have hZ_mass : (1 / 2 : ℝ) ≤ π.measure Z := by
        have hsum32 : γ₀ ^ 2 / (32 * Q) + γ₀ ^ 2 / (32 * Q) = γ₀ ^ 2 / (16 * Q) := by ring
        linarith
      have hZ_unif : π.measure Z = (Z.card : ℝ) / (n : ℝ) := by
        unfold ProbMeasure.measure
        dsimp only [π, unifProbMeasure]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hZ_unif] at hZ_mass
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le_2Z : (n : ℝ) ≤ 2 * (Z.card : ℝ) := by
        have := (le_div_iff₀ hn_pos).mp hZ_mass; linarith
      have h4 : 2 * ((2 * Real.sqrt Q / γ₀) * Ly) = (4 * Real.sqrt Q / γ₀) * Ly := by ring
      linarith

/-- **Parameter-Free Dyadic-Scale Dichotomy** (NO connectedness assumption on `Γ`!):
for ANY `β > 0` with `HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β`, either:
- `(n : ℝ) ≤ 5 * max β 1 * √κ * ∑ v, ℓ v` (so `S_half` already achieves the cut bound!), OR
- there exist a dyadic index `j ≤ Nat.clog 2 (40 * n)` and `β' > 0` such that
  `HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β'`, `1 / 2^j ≤ 1 / (20 * β')`, and
  `2^j ≤ 40 * max β 1`. -/
theorem dyadic_scale_exists_or_trivial {n : ℕ} (hn : 2 ≤ n) (Γ : SimpleGraph (Fin n))
    {κ : ℝ} (hκ : 1 ≤ κ) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {β : ℝ} (hβ : 0 < β) (hsep : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    (n : ℝ) ≤ 5 * max β 1 * Real.sqrt κ * ∑ v : Fin n, ℓ v ∨
    ∃ (j : ℕ) (β' : ℝ), j ≤ Nat.clog 2 (40 * n) ∧ 0 < β' ∧
      HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β' ∧
      (1 : ℝ) / (2 : ℝ) ^ j ≤ 1 / (20 * β') ∧
      (2 : ℝ) ^ j ≤ 40 * max β 1 := by
  classical
  have hsκ : 1 ≤ Real.sqrt κ := by
    rw [Real.one_le_sqrt]; exact hκ
  by_cases hβ_le : β ≤ 2 * (n : ℝ)
  · right
    set B : ℝ := max β 1
    have hB1 : 1 ≤ B := le_max_right β 1
    have hB_ge : β ≤ B := le_max_left β 1
    have hB_le : B ≤ 2 * (n : ℝ) := max_le hβ_le (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    have hsepB : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) B := by
      obtain ⟨M, K, p, P, hp1, hp2, hd, hsp⟩ := hsep
      refine ⟨M, K, p, P, hp1, hp2, hd, fun u v huv => (hsp u v huv).trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ (vertexDist_nonneg Γ hℓ u v)
      exact div_le_div_of_nonneg_right hB_ge (by norm_num)
    -- Pick `j := Nat.clog 2 ⌈20 * B⌉₊` (so `20 * B ≤ 2^j < 40 * B` and `j ≤ Nat.clog 2 (40 * n)`).
    let mB : ℕ := Nat.ceil (20 * B)
    let j : ℕ := Nat.clog 2 mB
    have hmB_ge : 20 ≤ mB := by
      have h20 : (20 : ℝ) ≤ (mB : ℝ) := le_trans (by linarith) (Nat.le_ceil (20 * B))
      exact_mod_cast h20
    have hmB_le : mB ≤ 40 * n := by
      apply Nat.ceil_le.mpr
      have : 20 * B ≤ 40 * (n : ℝ) := by linarith
      exact_mod_cast this
    have hj_le : j ≤ Nat.clog 2 (40 * n) := Nat.clog_mono_right 2 hmB_le
    have h2j_ge : 20 * B ≤ (2 : ℝ) ^ j := by
      have h1 : mB ≤ 2 ^ j := Nat.le_pow_clog (by decide) mB
      exact (Nat.le_ceil (20 * B)).trans (by exact_mod_cast h1)
    have h2j_le : (2 : ℝ) ^ j ≤ 40 * B := by
      have hj1 : 1 ≤ j := by
        have : 1 < mB := by omega
        exact Nat.clog_pos (by decide) this
      have hlt : 2 ^ (j - 1) < mB := by
        have := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (by omega : 1 < mB)
        exact this
      have hlt_R : (2 : ℝ) ^ (j - 1) < 20 * B := by
        by_contra hge; push Not at hge
        have hceil : mB ≤ 2 ^ (j - 1) := Nat.ceil_le.mpr (by exact_mod_cast hge)
        omega
      have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj1]
      linarith
    refine ⟨j, B, hj_le, by linarith, hsepB, ?_, h2j_le⟩
    exact one_div_le_one_div_of_le (by positivity) h2j_ge
  · push Not at hβ_le
    -- `2 * n < β`. Check whether any connected pair has `vertexDist Γ ℓ u v > 1 / 10`.
    by_cases hfar : ∃ u v : Fin n, Γ.Reachable u v ∧ (1 / 10 : ℝ) < vertexDist Γ ℓ u v
    · left
      obtain ⟨u, v, hreach, hgt⟩ := hfar
      -- Any simple `u`–`v` walk has `vertexPathLen ≤ ∑ w, ℓ w`, so `1 / 10 < ∑ w, ℓ w`.
      obtain ⟨p⟩ := hreach
      let q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_len : vertexDist Γ ℓ u v ≤ vertexPathLen ℓ q :=
        vertexDist_le_walkLen Γ hℓ q
      -- Show `vertexPathLen ℓ q ≤ ∑ w, ℓ w` for any path `q` (`q.support.Nodup`).
      have hpath_le_sum : ∀ {x y : Fin n} (w : Γ.Walk x y), w.IsPath →
          vertexPathLen ℓ w ≤ ∑ z : Fin n, ℓ z := by
        intro x y w hw
        have haux : ∀ {a b : Fin n} (w' : Γ.Walk a b), w'.support.Nodup →
            vertexPathLen ℓ w' + (ℓ a + ℓ b) / 2 = ∑ z ∈ w'.support.toFinset, ℓ z := by
          intro a b w'
          induction w' with
          | nil =>
            intro _; simp only [vertexPathLen, SimpleGraph.Walk.support_nil, List.toFinset_cons,
              List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]; ring
          | @cons a c b hadj tail ih =>
            intro hnd
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            have h1 := ih hnd.2
            have ha_not : a ∉ tail.support.toFinset := by
              simp [List.mem_toFinset, hnd.1]
            have hset : (SimpleGraph.Walk.cons hadj tail).support.toFinset =
                insert a tail.support.toFinset := by
              ext z; simp [SimpleGraph.Walk.support_cons]
            rw [hset, Finset.sum_insert ha_not]
            have hstep : vertexPathLen ℓ (SimpleGraph.Walk.cons hadj tail) =
                (ℓ a + ℓ c) / 2 + vertexPathLen ℓ tail := rfl
            linarith
        have h1 := haux w hw.support_nodup
        have h2 : ∑ z ∈ w.support.toFinset, ℓ z ≤ ∑ z : Fin n, ℓ z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hℓ z
        linarith [hℓ x, hℓ y]
      have hL_gt : (1 / 10 : ℝ) < ∑ z : Fin n, ℓ z :=
        lt_of_lt_of_le hgt (hq_len.trans (hpath_le_sum q hq_path))
      have hB_ge : (2 : ℝ) * (n : ℝ) ≤ max β 1 := (le_of_lt hβ_le).trans (le_max_left β 1)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (n : ℝ) = 5 * (2 * (n : ℝ)) * 1 * (1 / 10 : ℝ) := by ring
      have hB_k : 5 * (2 * (n : ℝ)) * 1 ≤ 5 * max β 1 * Real.sqrt κ := by
        nlinarith only [hB_ge, hsκ, hn_nn]
      have h2 : 5 * (2 * (n : ℝ)) * 1 * (1 / 10 : ℝ) ≤
          5 * max β 1 * Real.sqrt κ * ∑ z : Fin n, ℓ z :=
        mul_le_mul hB_k (le_of_lt hL_gt) (by norm_num) (by positivity)
      linarith only [h1, h2]
    · -- Every connected component has `vertexDist ≤ 1 / 10`: component partition has `β' = 1 / 20`!
      push Not at hfar
      right
      refine ⟨0, 1 / 20, Nat.zero_le _, by norm_num, ?_, by norm_num, by
        simp only [pow_zero]
        have : (1 : ℝ) ≤ max β 1 := le_max_right β 1
        linarith⟩
      let comps := Γ.ConnectedComponent
      have hfin : Fintype comps := Fintype.ofFinite comps
      let eC : comps ≃ Fin (Fintype.card comps) := Fintype.equivFin comps
      refine ⟨1, Fintype.card comps, fun _ => 1, fun _ v => eC (Γ.connectedComponentMk v),
        fun _ => by norm_num, by simp, ?_, ?_⟩
      · intro _ u v hEq
        have hcomp : Γ.connectedComponentMk u = Γ.connectedComponentMk v := eC.injective hEq
        have hreach : Γ.Reachable u v := SimpleGraph.ConnectedComponent.exact hcomp
        exact ⟨hreach, hfar u v hreach⟩
      · intro u v huv
        have hcomp : Γ.connectedComponentMk u = Γ.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.eq.mpr huv
        have hEq : eC (Γ.connectedComponentMk u) = eC (Γ.connectedComponentMk v) :=
          congrArg eC hcomp
        have hzero : (∑ ω ∈ Finset.univ.filter (fun _ : Fin 1 =>
            eC (Γ.connectedComponentMk u) ≠ eC (Γ.connectedComponentMk v)), (1 : ℝ)) = 0 := by
          simp [hEq]
        rw [hzero]
        exact mul_nonneg (by norm_num) (vertexDist_nonneg Γ hℓ u v)

/-! ## Section 3: Compiled Raw-Cut-Size Sweep (`minCutSweep`, `minCutSweepRegion`) -/

/-- Input to `minCutSweep`: `((n, m, Smax, balNum, balDen), (tail, head, score))`. -/
abbrev MinCutSweepInput := (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

/-- Output of `minCutSweep`: `((found, bestCut), cutInd)`. -/
abbrev MinCutSweepOut := (ℕ × ℕ) × List (ℕ × ℕ)

private def taMax (a b : ℕ) : ℕ := if a ≤ b then b else a
private def taMin (a b : ℕ) : ℕ := if a ≤ b then a else b

private theorem taMax_eq (a b : ℕ) : taMax a b = max a b := by
  unfold taMax; split_ifs <;> omega

private theorem taMin_eq (a b : ℕ) : taMin a b = min a b := by
  unfold taMin; split_ifs <;> omega

private abbrev McScanCtx := (MinCutSweepInput × List ℕ) × List ℕ
private abbrev McScanState := ℕ × ℕ × ℕ

/-- Prefix scan step over `i = 0 .. n - 2` (prefix size `j = i + 1`), minimizing raw
out-boundary cut size `cuts[j]` among balanced tie-free prefix cuts under uniform measure. -/
def mcScanStep (ctx : McScanCtx) (st : McScanState) (i : ℕ) : McScanState :=
  let n := ctx.1.1.1.1
  let balNum := ctx.1.1.1.2.2.2.1
  let balDen := ctx.1.1.1.2.2.2.2
  let score := ctx.1.1.2.2.2
  let perm := ctx.1.2
  let cuts := ctx.2
  let j := i + 1
  let sPrev := score.getD (perm.getD i 0) 0
  let sNext := score.getD (perm.getD j 0) 0
  if sPrev < sNext then
    let b := taMin j (n - j)
    if balNum * n ≤ balDen * b then
      let c := cuts.getD j 0
      if st.1 = 0 then (1, j, c)
      else if c < st.2.2 then (1, j, c)
      else st
    else st
  else st

/-- Pure functional raw-cut-size sweep returning `((found, bestCut), cutInd)`. -/
def minCutSweep (x : MinCutSweepInput) : MinCutSweepOut :=
  let n := x.1.1; let m := x.1.2.1; let Smax := x.1.2.2.1
  let tail := x.2.1; let head := x.2.2.1; let score := x.2.2.2
  let onesN := (List.range n).map (fun _ => (1 : ℕ))
  let onesM := (List.range m).map (fun _ => (1 : ℕ))
  let vEntries := (List.range n).map (fun v => ((score.getD v 0, (0, v)) : Arith.Entry))
  let vSorted := Arith.radixSort Smax vEntries
  let perm := (List.range n).map (fun j => (Coordinates.read vSorted j).2.2)
  let rank0 := (List.range n).map (fun _ => (0 : ℕ))
  let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
  let cuts := forwardCutArray ((n, m), (tail, head, onesN, onesM, rank))
  let finSt := (List.range (n - 1)).foldl (mcScanStep ((x, perm), cuts)) (0, 0, 0)
  let bestJ := finSt.2.1
  let cutInd := (List.range n).map (fun v => if rank.getD v 0 < bestJ then (1, 0) else (0, 0))
  ((finSt.1, finSt.2.2), cutInd)

private def mcOnesWork (len : ℕ) : ℕ := 3 * len + 4
private instance : Growth mcOnesWork := by unfold mcOnesWork; infer_instance

private noncomputable def mcOnesRegion :
    VerifiedRegion (fun len : ℕ => (len, (List.range len).map (fun _ => (1 : ℕ)))) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun (_ _ : ℕ) => (1 : ℕ)),
    mcOnesWork, fill_cost (fun len : ℕ => len) (fun (_ _ : ℕ) => (1 : ℕ)))

private noncomputable def mcZerosRegion :
    VerifiedRegion (fun len : ℕ => (len, (List.range len).map (fun _ => (0 : ℕ)))) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun (_ _ : ℕ) => (0 : ℕ)),
    mcOnesWork, fill_cost (fun len : ℕ => len) (fun (_ _ : ℕ) => (0 : ℕ)))

private def mcVScoreEntry (x : MinCutSweepInput) (v : ℕ) : Arith.Entry :=
  (x.2.2.2.getD v 0, (0, v))
private def mcVScoreWork (x : MinCutSweepInput) : ℕ := 3 * x.1.1 + 4
private instance : Growth mcVScoreWork := by unfold mcVScoreWork; infer_instance

private noncomputable def mcVScoreRegion :
    VerifiedRegion (fun x : MinCutSweepInput => (x, (List.range x.1.1).map (mcVScoreEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : MinCutSweepInput => x.1.1) mcVScoreEntry,
    mcVScoreWork, fill_cost (fun x : MinCutSweepInput => x.1.1) mcVScoreEntry)

private def mcPermEntry (z : ℕ × List Arith.Entry) (j : ℕ) : ℕ := (Coordinates.read z.2 j).2.2
private def mcPermWork (z : ℕ × List Arith.Entry) : ℕ := 3 * z.1 + 4
private instance : Growth mcPermWork := by unfold mcPermWork; infer_instance

private noncomputable def mcPermRegion :
    VerifiedRegion (fun z : ℕ × List Arith.Entry => (z, (List.range z.1).map (mcPermEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List Arith.Entry => z.1) mcPermEntry,
    mcPermWork, fill_cost (fun z : ℕ × List Arith.Entry => z.1) mcPermEntry)

private def mcRankStep (z : ℕ × List ℕ) (rk : List ℕ) (j : ℕ) : List ℕ :=
  rk.set (z.2.getD j 0) j
private def mcRankWork (z : (ℕ × List ℕ) × List ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth mcRankWork := by unfold mcRankWork; infer_instance

private noncomputable def mcRankRegion :
    VerifiedRegion (fun z : (ℕ × List ℕ) × List ℕ =>
      (z.1, (List.range z.1.1).foldl (mcRankStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) mcRankStep,
    mcRankWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) mcRankStep)

private def mcScanWork (z : McScanCtx × McScanState) : ℕ := 4 * z.1.1.1.1.1 + 3
private instance : Growth mcScanWork := by unfold mcScanWork; infer_instance

private theorem mcScan_cost_le (z : McScanCtx × McScanState) :
    (foldPlan (fun c : McScanCtx => c.1.1.1.1 - 1) mcScanStep).cost z ≤ mcScanWork z :=
  (foldPlan_cost (fun c : McScanCtx => c.1.1.1.1 - 1) mcScanStep z).trans
    (by unfold mcScanWork; omega)

private noncomputable def mcScanRegion :
    VerifiedRegion (fun z : McScanCtx × McScanState =>
      (z.1, (List.range (z.1.1.1.1.1 - 1)).foldl (mcScanStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : McScanCtx => c.1.1.1.1 - 1) mcScanStep,
    mcScanWork, mcScan_cost_le)

private def mcCutIndEntry (z : (ℕ × ℕ) × List ℕ) (v : ℕ) : ℕ × ℕ :=
  if z.2.getD v 0 < z.1.2 then (1, 0) else (0, 0)
private def mcCutIndWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.1 + 4
private instance : Growth mcCutIndWork := by unfold mcCutIndWork; infer_instance

private noncomputable def mcCutIndRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ =>
      (z, (List.range z.1.1).map (mcCutIndEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.1) mcCutIndEntry,
    mcCutIndWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.1) mcCutIndEntry)

/-- Compiled `O((n + m) log(n + Smax + 2))` Word-RAM region for `minCutSweep`. -/
noncomputable def minCutSweepRegion : VerifiedRegion minCutSweep :=
  let s1 := mcVScoreRegion
  let s2 := s1.thenDo (verified_action(fun z : MinCutSweepInput × List Arith.Entry =>
    ((z.1.1.2.2.1, z.2), z.1)))
  let s3 := s2.thenDo (Arith.radixSortRegion.first MinCutSweepInput)
  let s4 := s3.thenDo (verified_action(fun z : List Arith.Entry × MinCutSweepInput =>
    ((z.2.1.1, z.1), z.2)))
  let s5 := s4.thenDo (mcPermRegion.first MinCutSweepInput)
  let s6 := s5.thenDo (verified_action
    (fun z : ((ℕ × List Arith.Entry) × List ℕ) × MinCutSweepInput => (z.2.1.1, (z.2, z.1.2))))
  let s7 := s6.thenDo (mcZerosRegion.first (MinCutSweepInput × List ℕ))
  let s8 := s7.thenDo (verified_action(fun z : (ℕ × List ℕ) × (MinCutSweepInput × List ℕ) =>
    (((z.1.1, z.2.2), z.1.2), z.2.1)))
  let s9 := s8.thenDo (mcRankRegion.first MinCutSweepInput)
  let s10 := s9.thenDo (verified_action(fun z : ((ℕ × List ℕ) × List ℕ) × MinCutSweepInput =>
    (z.2.1.1, (z.2, z.1.1.2, z.1.2))))
  let s11 := s10.thenDo (mcOnesRegion.first (MinCutSweepInput × List ℕ × List ℕ))
  let s12 := s11.thenDo (verified_action
    (fun z : (ℕ × List ℕ) × (MinCutSweepInput × List ℕ × List ℕ) =>
      (z.2.1.1.2.1, (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))
  let s13 := s12.thenDo (mcOnesRegion.first (MinCutSweepInput × List ℕ × List ℕ × List ℕ))
  let s14 := s13.thenDo (verified_moving_action
    (fun z : (ℕ × List ℕ) × (MinCutSweepInput × List ℕ × List ℕ × List ℕ) =>
      let x := z.2.1; let perm := z.2.2.1; let rank := z.2.2.2.1
      let onesN := z.2.2.2.2; let onesM := z.1.2
      ((((x.1.1, x.1.2.1), (x.2.1, x.2.2.1, onesN, onesM, rank)) : FwdCutInput),
       (x.1, x.2.2.2, perm))))
  let s15 := s14.thenDo (forwardCutKeepRegion.first
    ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ))
  let s16 := s15.thenDo (verified_moving_action
    (fun z : (FwdCutInput × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ) =>
      let f := z.1.1; let cuts := z.1.2; let hdr := z.2.1; let score := z.2.2.1; let perm := z.2.2.2
      let x : MinCutSweepInput := (hdr, (f.2.1, f.2.2.1, score))
      ((((x, perm), cuts), ((0, 0, 0) : McScanState)), f.2.2.2.2.2)))
  let s17 := s16.thenDo (mcScanRegion.first (List ℕ))
  let s18 := s17.thenDo (verified_moving_action
    (fun z : (McScanCtx × McScanState) × List ℕ =>
      (((z.1.1.1.1.1.1, z.1.2.2.1), z.2), (z.1.2.1, z.1.2.2.2))))
  let s19 := s18.thenDo (mcCutIndRegion.first (ℕ × ℕ))
  (s19.thenDo (verified_moving_action
    (fun z : (((ℕ × ℕ) × List ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => (z.2, z.1.2)))).congr (fun _ => rfl)

/-- Explicit near-linear cost bound for `minCutSweepRegion`. -/
theorem minCutSweepRegion_cost (x : MinCutSweepInput) :
    minCutSweepRegion.plan.cost x ≤
      (Nat.log2 x.1.2.2.1 + 1) * (11 * x.1.1 + 20) +
      (Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2.1) + 20) +
      36 * x.1.1 + 10 * x.1.2.1 + 90 := by
  let n := x.1.1; let m := x.1.2.1; let Smax := x.1.2.2.1
  let vEntries := (List.range n).map (mcVScoreEntry x)
  have hlen : vEntries.length = n := by simp [vEntries]
  have hsort := Arith.radixSortRegion_cost Smax vEntries
  rw [hlen] at hsort
  let vSorted := Arith.radixSort Smax vEntries
  let perm := (List.range n).map (fun j => (Coordinates.read vSorted j).2.2)
  let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j)
    ((List.range n).map (fun _ => (0 : ℕ)))
  let fwdIn : FwdCutInput :=
    ((n, m), (x.2.1, x.2.2.1, (List.range n).map (fun _ => 1),
      (List.range m).map (fun _ => 1), rank))
  have hfwd := forwardCutKeepRegion_cost fwdIn
  dsimp only [minCutSweepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((((((((((((3 * n + 4) + 1) +
    Arith.radixSortRegion.plan.cost (Smax, vEntries)) + 1) + (3 * n + 4)) + 1) +
    (3 * n + 4)) + 1) + (4 * n + 3)) + 1) + (3 * n + 4)) + 1) + (3 * m + 4)) + 1) +
    forwardCutKeepRegion.plan.cost fwdIn) + 1) + (4 * n + 3)) + 1) + (3 * n + 4)) + 1 ≤ _
  have hfwd' : forwardCutKeepRegion.plan.cost fwdIn ≤
      (Nat.log2 (2 * n) + 1) * (11 * (n + m) + 20) + 13 * n + 7 * m + 33 := hfwd
  dsimp only [n, m, Smax] at hsort hfwd' ⊢
  omega

/-- Exact specification of `minCutSweep`:
for any digraph `G` on `n ≥ 2` vertices, uniform measure `π`, score list `score` bounded by
`Smax`, and balance threshold `(balNum, balDen)` (`1 ≤ balDen`):
1. `cutInd.length = n`;
2. if `found = 1`, then `S_out := {v | cutInd[v] = (1, 0)}` satisfies
   `balNum / balDen ≤ min (π.measure S_out) (π.measure S_outᶜ)` and
   `bestCut = (G.outBoundary S_out).card`;
3. for EVERY real threshold `t : ℝ`, if `S_t := {v | (score[v] : ℝ) ≤ t}` satisfies
   `0 < min (π.measure S_t) (π.measure S_tᶜ)` and
   `balNum / balDen ≤ min (π.measure S_t) (π.measure S_tᶜ)`, then `found = 1` and
   `(G.outBoundary S_out).card ≤ (G.outBoundary S_t).card`. -/
theorem minCutSweep_spec {n m : ℕ} (hn : 2 ≤ n) (G : DSDigraph n m)
    {Smax balNum balDen : ℕ} (hbalDen : 1 ≤ balDen)
    (score : List ℕ) (hscore : ∀ v : Fin n, score.getD v.val 0 ≤ Smax) :
    let x : MinCutSweepInput :=
      ((n, m, Smax, balNum, balDen),
       (List.ofFn (fun e => (G.tail e).val), List.ofFn (fun e => (G.head e).val), score))
    let out := minCutSweep x
    let π := unifProbMeasure n (by omega)
    let S_out : Finset (Fin n) :=
      Finset.univ.filter fun v => out.2.getD v.val (0, 0) = (1, 0)
    out.2.length = n ∧
    (out.1.1 = 1 →
      (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure S_out) (π.measure S_outᶜ) ∧
      out.1.2 = (G.outBoundary S_out).card) ∧
    (∀ t : ℝ,
      let S_t : Finset (Fin n) := Finset.univ.filter fun v => (score.getD v.val 0 : ℝ) ≤ t
      0 < min (π.measure S_t) (π.measure S_tᶜ) →
      (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure S_t) (π.measure S_tᶜ) →
      out.1.1 = 1 ∧ (G.outBoundary S_out).card ≤ (G.outBoundary S_t).card) := by
  classical
  intro x out π S_out
  let tailL := List.ofFn (fun e : Fin m => (G.tail e).val)
  let headL := List.ofFn (fun e : Fin m => (G.head e).val)
  let onesN := (List.range n).map (fun _ => (1 : ℕ))
  let onesM := (List.range m).map (fun _ => (1 : ℕ))
  let vEntries := (List.range n).map (fun v => ((score.getD v 0, (0, v)) : Arith.Entry))
  let vSorted := Arith.radixSort Smax vEntries
  let perm := (List.range n).map (fun j => (Coordinates.read vSorted j).2.2)
  let rank0 := (List.range n).map (fun _ => (0 : ℕ))
  let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
  let cuts := forwardCutArray ((n, m), (tailL, headL, onesN, onesM, rank))
  let finSt := (List.range (n - 1)).foldl (mcScanStep ((x, perm), cuts)) (0, 0, 0)
  -- Step 1: Permutation & rank properties from `Arith.radixSort`.
  have hv_keys : ∀ e ∈ vEntries, e.1 ≤ Smax := by
    intro e he
    simp only [vEntries, List.mem_map, List.mem_range] at he
    obtain ⟨v, hv, rfl⟩ := he; exact hscore ⟨v, hv⟩
  have hv_perm : vSorted.Perm vEntries := Arith.radixSort_perm Smax vEntries
  have hv_pw : vSorted.Pairwise (fun a b => a.1 ≤ b.1) :=
    Arith.radixSort_sorted Smax vEntries hv_keys
  have hv_len : vSorted.length = n := by rw [hv_perm.length_eq]; simp [vEntries]
  have hperm_len : perm.length = n := by simp [perm]
  have hperm_perm : perm.Perm (List.range n) := by
    have hmap : perm = vSorted.map (fun e => e.2.2) := by
      apply List.ext_getElem (by simp [perm, hv_len])
      intro j hj1 hj2
      simp only [perm, List.getElem_map, List.getElem_range]
      simp [Coordinates.read, List.getElem?_eq_getElem (by omega : j < vSorted.length)]
    rw [hmap]
    have h1 : (vSorted.map (fun e => e.2.2)).Perm (vEntries.map (fun e => e.2.2)) := hv_perm.map _
    have h2 : vEntries.map (fun e => e.2.2) = List.range n := by
      apply List.ext_getElem (by simp [vEntries])
      intro j hj1 hj2; simp [vEntries]
    rwa [h2] at h1
  have hperm_nodup : perm.Nodup := hperm_perm.nodup_iff.mpr List.nodup_range
  have hperm_lt : ∀ j, j < n → perm.getD j 0 < n := fun j hj => by
    have hj_pl : j < perm.length := by rw [hperm_len]; exact hj
    rw [List.getD_eq_getElem _ _ hj_pl]
    exact List.mem_range.mp (hperm_perm.subset (List.getElem_mem hj_pl))
  have hscore_entry : ∀ j (hj : j < n),
      score.getD (perm.getD j 0) 0 = (vSorted[j]'(by rw [hv_len]; exact hj)).1 := by
    intro j hj
    have hmem : vSorted[j]'(by rw [hv_len]; exact hj) ∈ vEntries :=
      hv_perm.subset (List.getElem_mem (by rw [hv_len]; exact hj))
    simp only [vEntries, List.mem_map, List.mem_range] at hmem
    obtain ⟨v, hv, heq⟩ := hmem
    have hpj : perm.getD j 0 = v := by
      have hj_pl : j < perm.length := by rw [hperm_len]; exact hj
      rw [List.getD_eq_getElem _ _ hj_pl]
      simp only [perm, List.getElem_map, List.getElem_range, Coordinates.read,
        List.getElem?_eq_getElem (by rw [hv_len]; exact hj), Option.getD_some, ← heq]
    rw [hpj, ← heq]
  have hscore_mono : ∀ i j, i ≤ j → j < n →
      score.getD (perm.getD i 0) 0 ≤ score.getD (perm.getD j 0) 0 := by
    intro i j hij hj
    rw [hscore_entry i (by omega), hscore_entry j hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hv_pw i j (by omega) (by omega) hlt
  -- Rank inverse properties by induction on `rank` fold.
  have hrank_inv : ∀ k, k ≤ n →
      ((List.range k).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0).length = n ∧
      ∀ j, j < k →
        ((List.range k).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0).getD
          (perm.getD j 0) 0 = j := by
    intro k; induction k with
    | zero => intro _; simp [rank0]
    | succ k ih =>
      intro hk
      obtain ⟨hl, hg⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨List.length_set.trans hl, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · have hne : perm.getD k 0 ≠ perm.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          exact fun heq => absurd ((List.Nodup.getElem_inj_iff hperm_nodup).mp heq) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
        exact hg j hlt
      · have hlt_j : perm.getD j 0 < n := hperm_lt j (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
  obtain ⟨hrk_len, hrk_perm⟩ := hrank_inv n le_rfl
  have hrk_v : ∀ v : Fin n, rank.getD v.val 0 < n ∧ perm.getD (rank.getD v.val 0) 0 = v.val := by
    intro v
    have hv_mem : v.val ∈ perm := hperm_perm.mem_iff.mpr (List.mem_range.mpr v.isLt)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hv_mem
    have hget : perm.getD j 0 = v.val := by rw [List.getD_eq_getElem _ _ hj_lt, hj_eq]
    have hr : rank.getD v.val 0 = j := by rw [← hget]; exact hrk_perm j (by omega)
    rw [hr]; exact ⟨by omega, hget⟩
  have hrk_inj : ∀ u v : Fin n, rank.getD u.val 0 = rank.getD v.val 0 → u = v := fun u v heq => by
    apply Fin.ext
    rw [← (hrk_v u).2, ← (hrk_v v).2, heq]
  -- Step 2: `cuts[j] = (G.outBoundary (prefCut j)).card` via `forwardCutArray_spec`.
  let prefCut : ℕ → Finset (Fin n) := fun j => Finset.univ.filter fun v => rank.getD v.val 0 < j
  have htail_lt : ∀ e : Fin m, tailL.getD e.val 0 < n := fun e => by
    rw [List.getD_eq_getElem _ _ (by simp [tailL]), List.getElem_ofFn]; exact (G.tail e).isLt
  have hhead_lt : ∀ e : Fin m, headL.getD e.val 0 < n := fun e => by
    rw [List.getD_eq_getElem _ _ (by simp [headL]), List.getElem_ofFn]; exact (G.head e).isLt
  have hfwd := forwardCutArray_spec ((n, m), (tailL, headL, onesN, onesM, rank))
    htail_lt hhead_lt (fun v => (hrk_v v).1) hrk_inj
  have hcuts_eq : ∀ j, 1 ≤ j → j ≤ n → cuts.getD j 0 = (G.outBoundary (prefCut j)).card := by
    intro j hj1 hjn
    have h1 := hfwd.2 j hj1 hjn
    dsimp only at h1
    change cuts.getD j 0 = _ at h1
    rw [h1]
    have hGeq : (Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.mk
        (fun e : Fin m => ⟨tailL.getD e.val 0, htail_lt e⟩)
        (fun e : Fin m => ⟨headL.getD e.val 0, hhead_lt e⟩)) = G := by
      cases G with
      | mk t h =>
        congr 1 <;> funext e <;> apply Fin.ext
        · change tailL.getD e.val 0 = (t e).val
          rw [List.getD_eq_getElem _ _ (by simp [tailL]), List.getElem_ofFn]
        · change headL.getD e.val 0 = (h e).val
          rw [List.getD_eq_getElem _ _ (by simp [headL]), List.getElem_ofFn]
    rw [hGeq]
    have hterm : ∀ v : Fin n,
        min (onesN.getD v.val 0)
          (∑ e ∈ G.arcsTo (prefCut j) v, onesM.getD e.val 0) =
        if (G.arcsTo (prefCut j) v).Nonempty then 1 else 0 := fun v => by
      have hoN : onesN.getD v.val 0 = 1 := by
        rw [List.getD_eq_getElem _ _ (by simp [onesN, v.isLt]),
          show onesN[v.val]'(by simp [onesN, v.isLt]) = 1 by simp [onesN]]
      have hoM : ∑ e ∈ G.arcsTo (prefCut j) v, onesM.getD e.val 0 =
          (G.arcsTo (prefCut j) v).card := by
        calc ∑ e ∈ G.arcsTo (prefCut j) v, onesM.getD e.val 0
            = ∑ _e ∈ G.arcsTo (prefCut j) v, (1 : ℕ) :=
              Finset.sum_congr rfl fun e _ => by
                rw [List.getD_eq_getElem _ _ (by simp [onesM, e.isLt]),
                  show onesM[e.val]'(by simp [onesM, e.isLt]) = 1 by simp [onesM]]
          _ = (G.arcsTo (prefCut j) v).card := by simp
      rw [hoN, hoM]
      by_cases hne : (G.arcsTo (prefCut j) v).Nonempty
      · rw [if_pos hne]; have := Finset.card_pos.mpr hne; omega
      · rw [if_neg hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; rfl
    have hsum_eq : ∑ v ∈ (prefCut j)ᶜ, min (onesN.getD v.val 0)
          (∑ e ∈ G.arcsTo (prefCut j) v, onesM.getD e.val 0) =
        ∑ v ∈ (prefCut j)ᶜ, if (G.arcsTo (prefCut j) v).Nonempty then 1 else 0 :=
      Finset.sum_congr rfl fun v _ => hterm v
    change ∑ v ∈ (prefCut j)ᶜ, min (onesN.getD v.val 0)
        (∑ e ∈ G.arcsTo (prefCut j) v, onesM.getD e.val 0) = _
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp only [Finset.mem_filter, Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outBoundary,
      Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.arcsTo, Finset.Nonempty,
      Finset.mem_univ, true_and]
  -- Step 3: Exact measure & balance of `prefCut j`.
  have hcard_pref : ∀ j, j ≤ n → (prefCut j).card = j := by
    intro j hj
    have hbij : (prefCut j).card = (Finset.range j).card := by
      refine Finset.card_bij (fun v _ => rank.getD v.val 0) ?_ ?_ ?_
      · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
      · intro u _ v _ huv; exact hrk_inj u v huv
      · intro r hr
        have hr' : r < j := Finset.mem_range.mp hr
        have hpr : perm.getD r 0 < n := hperm_lt r (by omega)
        refine ⟨⟨perm.getD r 0, hpr⟩, ?_, hrk_perm r (by omega)⟩
        simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hrk_perm r (by omega)]; exact hr'
    simpa using hbij
  have hbal_iff : ∀ j, j ≤ n →
      (balNum * n ≤ balDen * min j (n - j) ↔
        (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure (prefCut j)) (π.measure (prefCut j)ᶜ)) := by
    intro j hj
    have hm1 : π.measure (prefCut j) = (j : ℝ) / (n : ℝ) := by
      unfold ProbMeasure.measure; dsimp only [π, unifProbMeasure]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_pref j hj]; ring
    have hm2 : π.measure (prefCut j)ᶜ = ((n - j : ℕ) : ℝ) / (n : ℝ) := by
      rw [π.measure_compl, hm1, Nat.cast_sub hj]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn']
    have hmin : min (π.measure (prefCut j)) (π.measure (prefCut j)ᶜ) =
        ((min j (n - j) : ℕ) : ℝ) / (n : ℝ) := by
      rw [hm1, hm2, min_div_div_right (by exact_mod_cast (by omega : 0 ≤ n) : (0 : ℝ) ≤ n)]
      congr 1; exact (Nat.cast_min j (n - j)).symm
    rw [hmin, div_le_div_iff₀ (by exact_mod_cast hbalDen) (by exact_mod_cast (by omega : 0 < n))]
    rw [mul_comm ((min j (n - j) : ℕ) : ℝ)]
    exact_mod_cast Iff.rfl
  -- Step 4: Loop invariant on `mcScanStep`.
  have hbin : ∀ k, k ≤ n - 1 →
      let s := (List.range k).foldl (mcScanStep ((x, perm), cuts)) (0, 0, 0)
      s.1 = 0 ∨ s.1 = 1 := by
    intro k; induction k with
    | zero => intro _; exact Or.inl rfl
    | succ k ihk =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold mcScanStep; dsimp only [x]
      split_ifs <;> try exact Or.inr rfl
      all_goals exact ihk (by omega)
  have hscan : ∀ k, k ≤ n - 1 →
      let st := (List.range k).foldl (mcScanStep ((x, perm), cuts)) (0, 0, 0)
      (st.1 = 1 →
        1 ≤ st.2.1 ∧ st.2.1 ≤ n - 1 ∧
        (balNum : ℝ) / (balDen : ℝ) ≤
          min (π.measure (prefCut st.2.1)) (π.measure (prefCut st.2.1)ᶜ) ∧
        st.2.2 = (G.outBoundary (prefCut st.2.1)).card) ∧
      (∀ j, 1 ≤ j → j ≤ k →
        score.getD (perm.getD (j - 1) 0) 0 < score.getD (perm.getD j 0) 0 →
        (balNum : ℝ) / (balDen : ℝ) ≤ min (π.measure (prefCut j)) (π.measure (prefCut j)ᶜ) →
        st.1 = 1 ∧ st.2.2 ≤ (G.outBoundary (prefCut j)).card) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨fun h => by simp at h, fun j hj1 hjk => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hok, hopt⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st0 := (List.range k).foldl (mcScanStep ((x, perm), cuts)) (0, 0, 0)
      unfold mcScanStep; dsimp only [x]
      rw [taMin_eq]
      have hjk_bal := hbal_iff (k + 1) (by omega)
      have hjk_cut := hcuts_eq (k + 1) (by omega) (by omega)
      split_ifs with htie hbal h0 hlt
      · refine ⟨fun _ => ⟨Nat.succ_pos k, hk, hjk_bal.mp hbal, hjk_cut⟩,
          fun j hj1 hjk ht hb => ?_⟩
        rcases Nat.lt_or_eq_of_le hjk with hltj | rfl
        · have := (hopt j hj1 (by omega) ht hb).1; omega
        · exact ⟨rfl, le_of_eq hjk_cut⟩
      · refine ⟨fun _ => ⟨Nat.succ_pos k, hk, hjk_bal.mp hbal, hjk_cut⟩,
          fun j hj1 hjk ht hb => ?_⟩
        rcases Nat.lt_or_eq_of_le hjk with hltj | rfl
        · obtain ⟨_, hle⟩ := hopt j hj1 (by omega) ht hb
          dsimp only
          exact ⟨rfl, by omega⟩
        · exact ⟨rfl, le_of_eq hjk_cut⟩
      · refine ⟨hok, fun j hj1 hjk ht hb => ?_⟩
        rcases Nat.lt_or_eq_of_le hjk with hltj | rfl
        · exact hopt j hj1 (by omega) ht hb
        · have h1 : st0.1 = 1 := by
            rcases hbin k (by omega) with hz | ho
            · exact absurd hz h0
            · exact ho
          exact ⟨h1, by omega⟩
      · refine ⟨hok, fun j hj1 hjk ht hb => ?_⟩
        rcases Nat.lt_or_eq_of_le hjk with hltj | rfl
        · exact hopt j hj1 (by omega) ht hb
        · exact absurd (hjk_bal.mpr hb) hbal
      · refine ⟨hok, fun j hj1 hjk ht hb => ?_⟩
        rcases Nat.lt_or_eq_of_le hjk with hltj | rfl
        · exact hopt j hj1 (by omega) ht hb
        · exact absurd ht htie
  obtain ⟨hok_fin, hopt_fin⟩ := hscan (n - 1) le_rfl
  have hout2 : out.2 =
      (List.range n).map (fun v => if rank.getD v 0 < finSt.2.1 then (1, 0) else (0, 0)) := rfl
  have hS_out_eq : S_out = prefCut finSt.2.1 := by
    ext v
    simp only [S_out, prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hout2, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    split_ifs with hlt
    · simp only [hlt]
    · simp only [hlt, Prod.mk.injEq, Nat.zero_ne_one, false_and]
  refine ⟨by rw [hout2]; simp, ?_, ?_⟩
  · intro hf1
    obtain ⟨_, _, hbal, hcut⟩ := hok_fin hf1
    rw [hS_out_eq]; exact ⟨hbal, hcut⟩
  · intro t S_t hpos_t hbal_t
    have hSne : S_t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure S_t = 0 := by simp [ProbMeasure.measure, hemp]
      linarith [min_le_left (π.measure S_t) (π.measure S_tᶜ)]
    have hScne : S_tᶜ.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure S_tᶜ = 0 := by simp [ProbMeasure.measure, hemp]
      linarith [min_le_right (π.measure S_t) (π.measure S_tᶜ)]
    let j : ℕ := S_t.card
    have hj1 : 1 ≤ j := Finset.card_pos.mpr hSne
    have hjn : j ≤ n - 1 := by
      have hadd := Finset.card_add_card_compl S_t
      have hsc1 : 1 ≤ S_tᶜ.card := Finset.card_pos.mpr hScne
      simp only [Fintype.card_fin] at hadd; omega
    have hscore_lt : ∀ u ∈ S_t, ∀ w ∈ S_tᶜ, score.getD u.val 0 < score.getD w.val 0 := by
      intro u hu w hw
      have hu' : (score.getD u.val 0 : ℝ) ≤ t := (Finset.mem_filter.mp hu).2
      have hw' : t < (score.getD w.val 0 : ℝ) := by
        have hnot : w ∉ S_t := Finset.mem_compl.mp hw
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      exact_mod_cast lt_of_le_of_lt hu' hw'
    have hrk_lt_sep : ∀ u ∈ S_t, ∀ w ∈ S_tᶜ, rank.getD u.val 0 < rank.getD w.val 0 := by
      intro u hu w hw
      have hlt_s := hscore_lt u hu w hw
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have := hrk_inj u w heq.symm; subst this; exact (Finset.mem_compl.mp hw) hu
      · have hle_s := hscore_mono (rank.getD w.val 0) (rank.getD u.val 0) (le_of_lt hgt) (hrk_v u).1
        rw [(hrk_v w).2, (hrk_v u).2] at hle_s; omega
    have hSt_eq : S_t = prefCut j := by
      have hsub : S_t ⊆ prefCut j := by
        intro u hu
        simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge; push Not at hge
        have hpref_sub : prefCut j ⊆ S_t := by
          intro w hw; by_contra hwnot
          have hlt := hrk_lt_sep u hu w (Finset.mem_compl.mpr hwnot)
          have hw_rk : rank.getD w.val 0 < j := (Finset.mem_filter.mp hw).2; omega
        have hu_not : u ∉ prefCut j := by
          simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hge
        have hcard_lt : (prefCut j).card < S_t.card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hpref_sub, fun heq => hu_not (heq ▸ hu)⟩)
        rw [hcard_pref j (by omega)] at hcard_lt; omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pref j (by omega)])
    have htie_j : score.getD (perm.getD (j - 1) 0) 0 < score.getD (perm.getD j 0) 0 := by
      have hu_lt : perm.getD (j - 1) 0 < n := hperm_lt (j - 1) (by omega)
      have hw_lt : perm.getD j 0 < n := hperm_lt j (by omega)
      have hu_mem : (⟨perm.getD (j - 1) 0, hu_lt⟩ : Fin n) ∈ S_t := by
        rw [hSt_eq]; simp only [prefCut, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hrk_perm (j - 1) (by omega)]; omega
      have hw_mem : (⟨perm.getD j 0, hw_lt⟩ : Fin n) ∈ S_tᶜ := by
        rw [hSt_eq]; simp only [Finset.mem_compl, prefCut, Finset.mem_filter, Finset.mem_univ,
          true_and, not_lt]
        rw [hrk_perm j (by omega)]
      exact hscore_lt ⟨perm.getD (j - 1) 0, hu_lt⟩ hu_mem ⟨perm.getD j 0, hw_lt⟩ hw_mem
    rw [hSt_eq] at hbal_t ⊢
    obtain ⟨hf1, hle_cut⟩ := hopt_fin j hj1 hjn htie_j hbal_t
    obtain ⟨_, _, _, heq_cut⟩ := hok_fin hf1
    rw [hS_out_eq]
    exact ⟨hf1, heq_cut ▸ hle_cut⟩

/-! ## Section 4: Grounded `MinCostData` Builder, Flat Stream Emitter & Exact Score Builder -/

/-- Exact integer scaling parameters for the grounded `MinCostInput` (independent of `ξ`, `j`). -/
def taMScale (n m k U kapNum deltaDen : ℕ) : ℕ :=
  8000 * (kapNum + 1) * deltaDen + 200 * (n + m + 1) * (k + 1) * (U + 1) ^ 2 + 100

def taBBase (n embedDen ellDen : ℕ) : ℕ := 2 * n * embedDen * ellDen

def taUMc (n m k U embedDen ellDen kapNum deltaDen : ℕ) : ℕ :=
  taMScale n m k U kapNum deltaDen * taBBase n embedDen ellDen

def taUCapInt (m k U kapNum deltaDen : ℕ) : ℕ :=
  8000 * (kapNum + 1) * deltaDen + 2 * k * U + m + 10

def taUpperInt (n m k U embedDen ellDen kapNum deltaDen : ℕ) : ℕ :=
  taUCapInt m k U kapNum deltaDen * taUMc n m k U embedDen ellDen kapNum deltaDen

/-- Exact integer Rademacher dot product `gInt(ξ, v) = ∑_j (±1) * (embedPos v j - embedNeg v j)`. -/
def taGInt (d : TaRoundData) (ξ : Fin d.k → Bool) (v : Fin d.n) : ℤ :=
  ∑ j : Fin d.k, (if ξ j then (1 : ℤ) else -1) *
    ((d.embedPos v j : ℤ) - (d.embedNeg v j : ℤ))

theorem taGInt_real (d : TaRoundData) (ξ : Fin d.k → Bool) (v : Fin d.n) :
    (taGInt d ξ v : ℝ) / (d.embedDen : ℝ) = roundRadDot ξ (d.toEmbedding v) := by
  unfold taGInt roundRadDot TaRoundData.toEmbedding
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  cases ξ j
  · simp [roundRadSign]; ring
  · simp [roundRadSign]

theorem taGInt_sum_zero (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool) :
    ∑ v : Fin d.n, taGInt d ξ v = 0 := by
  unfold taGInt
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro j _
  rw [← Finset.mul_sum, TaRoundData.Valid.centred_int d hd j, mul_zero]

theorem taGInt_abs_le (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool) (v : Fin d.n) :
    (taGInt d ξ v).natAbs ≤ d.k * d.U := by
  have h1 : |taGInt d ξ v| ≤ ∑ _j : Fin d.k, (d.U : ℤ) := by
    unfold taGInt
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hp := hd.embedPos_le v j
    have hn := hd.embedNeg_le v j
    cases ξ j
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, abs_neg]
      rw [abs_le]; constructor <;> omega
    · simp only [↓reduceIte, one_mul]
      rw [abs_le]; constructor <;> omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := abs_le.mp h1
  omega

/-- Net graph inflow `#{e | head e = v} - #{e | tail e = v}` for unit flow on graph arcs. -/
def taGraphNetIn (d : TaRoundData) (v : Fin d.n) : ℤ :=
  ((Finset.univ.filter fun e : Fin d.m => d.head e = v).card : ℤ) -
  ((Finset.univ.filter fun e : Fin d.m => d.tail e = v).card : ℤ)

theorem taGraphNetIn_sum_zero (d : TaRoundData) :
    ∑ v : Fin d.n, taGraphNetIn d v = 0 := by
  unfold taGraphNetIn
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ v : Fin d.n,
      ((Finset.univ.filter fun e : Fin d.m => d.head e = v).card : ℤ) = d.m := by
    have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin d.m)))
      (t := (Finset.univ : Finset (Fin d.n))) (g := d.head)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 : ∑ v : Fin d.n,
      ((Finset.univ.filter fun e : Fin d.m => d.tail e = v).card : ℤ) = d.m := by
    have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin d.m)))
      (t := (Finset.univ : Finset (Fin d.n))) (g := d.tail)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  omega

/-- Exact grounded `MinCostData` encoding the `T_{2^{-j}}(g_ξ)` dual LP on `n + 1` vertices
(ground vertex `n`) and `m + 2 n` arcs. -/
def taMinCostData (d : TaRoundData) (ξ : Fin d.k → Bool) (j : ℕ) : MinCostData :=
  let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  let upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  let demV : Fin d.n → ℤ := fun v => (M * 2 * d.ellDen : ℤ) * taGInt d ξ v
  let exV : Fin d.n → ℤ := fun v => demV v - taGraphNetIn d v
  { n := d.n + 1
    m := d.m + 2 * d.n
    U := U_mc
    eps := U_mc / 4
    delta := 1
    tail := fun e =>
      if h1 : e.val < d.m then ⟨(d.tail ⟨e.val, h1⟩).val, by omega⟩
      else if h2 : e.val < d.m + d.n then ⟨d.n, by omega⟩
      else ⟨e.val - (d.m + d.n), by omega⟩
    head := fun e =>
      if h1 : e.val < d.m then ⟨(d.head ⟨e.val, h1⟩).val, by omega⟩
      else if h2 : e.val < d.m + d.n then ⟨e.val - d.m, by omega⟩
      else ⟨d.n, by omega⟩
    lower := fun _ => 0
    upper := fun _ => (upper_int : ℤ)
    start := fun e =>
      if _h1 : e.val < d.m then 1
      else if h2 : e.val < d.m + d.n then
        1 + max 0 (exV ⟨e.val - d.m, by omega⟩)
      else
        1 + max 0 (-(exV ⟨e.val - (d.m + d.n), by omega⟩))
    demand := fun v =>
      if hv : v.val < d.n then demV ⟨v.val, hv⟩ else 0
    cost := fun e =>
      if h1 : e.val < d.m then
        let e' : Fin d.m := ⟨e.val, h1⟩
        ((M * d.n * d.embedDen * 2 ^ j * (d.ellNum (d.tail e') + d.ellNum (d.head e')) : ℕ) : ℤ)
      else (U_mc : ℤ) }

/-- Exact flow conservation `inflow start v = demand v` for `taMinCostData d ξ j`. -/
private theorem taMinCostData_balance (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    (j : ℕ) :
    ∀ v : Fin (taMinCostData d ξ j).n,
      (taMinCostData d ξ j).graph.inflow (taMinCostData d ξ j).start v =
        (taMinCostData d ξ j).demand v := by
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  let demV : Fin d.n → ℤ := fun v => (M * 2 * d.ellDen : ℤ) * taGInt d ξ v
  let exV : Fin d.n → ℤ := fun v => demV v - taGraphNetIn d v
  set mc := taMinCostData d ξ j
  have hmc_n : mc.n = d.n + 1 := rfl
  have hmc_m : mc.m = d.m + 2 * d.n := rfl
  intro v
  unfold BlockFlow.Digraph.inflow NetData.graph
  have hsplit : ∀ f : Fin mc.m → ℤ,
      (∑ e : Fin mc.m, f e) =
        (∑ e : Fin d.m, f ⟨e.val, by omega⟩) +
        (∑ u : Fin d.n, f ⟨d.m + u.val, by omega⟩) +
        (∑ u : Fin d.n, f ⟨d.m + d.n + u.val, by omega⟩) := by
    intro f
    have h1 := Fin.sum_univ_add (a := d.m) (b := d.n + d.n)
      (fun x : Fin (d.m + (d.n + d.n)) => f ⟨x.val, by omega⟩)
    have heq : (∑ e : Fin mc.m, f e) =
        ∑ x : Fin (d.m + (d.n + d.n)), f ⟨x.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    rw [heq, h1, Fin.sum_univ_add, ← add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by
      congr 1; apply Fin.ext; simp only [Fin.val_natAdd]; omega
  have hsum_in := hsplit (fun e => if mc.head e = v then mc.start e else 0)
  have hsum_out := hsplit (fun e => if mc.tail e = v then mc.start e else 0)
  rw [Finset.sum_sub_distrib]
  change (∑ e : Fin mc.m, if mc.head e = v then mc.start e else 0) -
      (∑ e : Fin mc.m, if mc.tail e = v then mc.start e else 0) = mc.demand v
  rw [hsum_in, hsum_out]
  by_cases hv : v.val < d.n
  · let v' : Fin d.n := ⟨v.val, hv⟩
    have hg_in : (∑ e : Fin d.m,
        if mc.head ⟨e.val, by omega⟩ = v then mc.start ⟨e.val, by omega⟩ else 0) =
        ((Finset.univ.filter fun e : Fin d.m => d.head e = v').card : ℤ) := by
      have hf : (Finset.univ.filter fun e : Fin d.m => mc.head ⟨e.val, by omega⟩ = v) =
          Finset.univ.filter fun e : Fin d.m => d.head e = v' := by
        ext e; simp [mc, taMinCostData, Fin.ext_iff, v']
      have h1 : ∑ e : Fin d.m,
          (if mc.head ⟨e.val, by omega⟩ = v then mc.start ⟨e.val, by omega⟩ else 0) =
          ∑ e : Fin d.m, (if mc.head ⟨e.val, by omega⟩ = v then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun e _ => by simp [mc, taMinCostData, e.isLt]
      rw [h1, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hg_out : (∑ e : Fin d.m,
        if mc.tail ⟨e.val, by omega⟩ = v then mc.start ⟨e.val, by omega⟩ else 0) =
        ((Finset.univ.filter fun e : Fin d.m => d.tail e = v').card : ℤ) := by
      have hf : (Finset.univ.filter fun e : Fin d.m => mc.tail ⟨e.val, by omega⟩ = v) =
          Finset.univ.filter fun e : Fin d.m => d.tail e = v' := by
        ext e; simp [mc, taMinCostData, Fin.ext_iff, v']
      have h1 : ∑ e : Fin d.m,
          (if mc.tail ⟨e.val, by omega⟩ = v then mc.start ⟨e.val, by omega⟩ else 0) =
          ∑ e : Fin d.m, (if mc.tail ⟨e.val, by omega⟩ = v then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun e _ => by simp [mc, taMinCostData, e.isLt]
      rw [h1, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hup_in : (∑ u : Fin d.n,
        if mc.head ⟨d.m + u.val, by omega⟩ = v then mc.start ⟨d.m + u.val, by omega⟩ else 0) =
        1 + max 0 (exV v') := by
      have h1 : ∀ u : Fin d.n,
          (if mc.head ⟨d.m + u.val, by omega⟩ = v then mc.start ⟨d.m + u.val, by omega⟩ else 0) =
          if u = v' then 1 + max 0 (exV v') else 0 := fun u => by
        have hlt1 : ¬ (d.m + u.val < d.m) := by omega
        have hlt2 : d.m + u.val < d.m + d.n := by omega
        have hsub : d.m + u.val - d.m = u.val := by omega
        by_cases huv : u = v'
        · subst huv
          have heqh : mc.head ⟨d.m + v'.val, by omega⟩ = v := by
            apply Fin.ext; simp [mc, taMinCostData, hlt1, hlt2, v']
          rw [if_pos heqh, if_pos rfl]
          simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub, Fin.eta]; rfl
        · have hneh : mc.head ⟨d.m + u.val, by omega⟩ ≠ v := by
            intro heq
            have := congrArg Fin.val heq
            simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub] at this
            exact huv (Fin.ext this)
          rw [if_neg hneh, if_neg huv]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hup_out : (∑ u : Fin d.n,
        if mc.tail ⟨d.m + u.val, by omega⟩ = v then
          mc.start ⟨d.m + u.val, by omega⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hlt1 : ¬ (d.m + u.val < d.m) := by omega
      have hlt2 : d.m + u.val < d.m + d.n := by omega
      have hne : mc.tail ⟨d.m + u.val, by omega⟩ ≠ v := by
        intro heq; have := congrArg Fin.val heq
        simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte] at this; omega
      rw [if_neg hne]
    have hdn_in : (∑ u : Fin d.n,
        if mc.head ⟨d.m + d.n + u.val, by omega⟩ = v then
          mc.start ⟨d.m + d.n + u.val, by omega⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hlt1 : ¬ (d.m + d.n + u.val < d.m) := by omega
      have hlt2 : ¬ (d.m + d.n + u.val < d.m + d.n) := by omega
      have hne : mc.head ⟨d.m + d.n + u.val, by omega⟩ ≠ v := by
        intro heq; have := congrArg Fin.val heq
        simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte] at this; omega
      rw [if_neg hne]
    have hdn_out : (∑ u : Fin d.n,
        if mc.tail ⟨d.m + d.n + u.val, by omega⟩ = v then
          mc.start ⟨d.m + d.n + u.val, by omega⟩ else 0) =
        1 + max 0 (-(exV v')) := by
      have h1 : ∀ u : Fin d.n,
          (if mc.tail ⟨d.m + d.n + u.val, by omega⟩ = v then
            mc.start ⟨d.m + d.n + u.val, by omega⟩ else 0) =
          if u = v' then 1 + max 0 (-(exV v')) else 0 := fun u => by
        have hlt1 : ¬ (d.m + d.n + u.val < d.m) := by omega
        have hlt2 : ¬ (d.m + d.n + u.val < d.m + d.n) := by omega
        have hsub : d.m + d.n + u.val - (d.m + d.n) = u.val := by omega
        by_cases huv : u = v'
        · subst huv
          have heqt : mc.tail ⟨d.m + d.n + v'.val, by omega⟩ = v := by
            apply Fin.ext; simp [mc, taMinCostData, hlt1, hlt2, v']
          rw [if_pos heqt, if_pos rfl]
          simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub, Fin.eta]; rfl
        · have hnet : mc.tail ⟨d.m + d.n + u.val, by omega⟩ ≠ v := by
            intro heq; have := congrArg Fin.val heq
            simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub] at this
            exact huv (Fin.ext this)
          rw [if_neg hnet, if_neg huv]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hg_in, hg_out, hup_in, hup_out, hdn_in, hdn_out]
    have hdem_v : mc.demand v = demV v' := by simp [mc, taMinCostData, hv, v', demV, M]
    rw [hdem_v]
    have hmax : (1 + max (0 : ℤ) (exV v')) - (1 + max (0 : ℤ) (-(exV v'))) = exV v' := by omega
    dsimp only [exV, taGraphNetIn] at hmax ⊢
    omega
  · have hvn : v.val = d.n := by have := v.isLt; omega
    have hg_in : (∑ e : Fin d.m,
        if mc.head ⟨e.val, by omega⟩ = v then mc.start ⟨e.val, by omega⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      have hne : mc.head ⟨e.val, by omega⟩ ≠ v := by
        intro heq; have := congrArg Fin.val heq
        simp only [mc, taMinCostData, e.isLt, ↓reduceDIte] at this
        have := (d.head e).isLt; omega
      rw [if_neg hne]
    have hg_out : (∑ e : Fin d.m,
        if mc.tail ⟨e.val, by omega⟩ = v then mc.start ⟨e.val, by omega⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      have hne : mc.tail ⟨e.val, by omega⟩ ≠ v := by
        intro heq; have := congrArg Fin.val heq
        simp only [mc, taMinCostData, e.isLt, ↓reduceDIte] at this
        have := (d.tail e).isLt; omega
      rw [if_neg hne]
    have hup_in : (∑ u : Fin d.n,
        if mc.head ⟨d.m + u.val, by omega⟩ = v then
          mc.start ⟨d.m + u.val, by omega⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hlt1 : ¬ (d.m + u.val < d.m) := by omega
      have hlt2 : d.m + u.val < d.m + d.n := by omega
      have hne : mc.head ⟨d.m + u.val, by omega⟩ ≠ v := by
        intro heq; have := congrArg Fin.val heq
        simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte] at this; omega
      rw [if_neg hne]
    have hup_out : (∑ u : Fin d.n,
        if mc.tail ⟨d.m + u.val, by omega⟩ = v then mc.start ⟨d.m + u.val, by omega⟩ else 0) =
        ∑ u : Fin d.n, (1 + max (0 : ℤ) (exV u)) := by
      apply Finset.sum_congr rfl; intro u _
      have hlt1 : ¬ (d.m + u.val < d.m) := by omega
      have hlt2 : d.m + u.val < d.m + d.n := by omega
      have hsub : d.m + u.val - d.m = u.val := by omega
      have heqt : mc.tail ⟨d.m + u.val, by omega⟩ = v := by
        apply Fin.ext; simp [mc, taMinCostData, hlt1, hlt2, hvn]
      rw [if_pos heqt]; simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub, Fin.eta]; rfl
    have hdn_in : (∑ u : Fin d.n,
        if mc.head ⟨d.m + d.n + u.val, by omega⟩ = v then
          mc.start ⟨d.m + d.n + u.val, by omega⟩ else 0) =
        ∑ u : Fin d.n, (1 + max (0 : ℤ) (-(exV u))) := by
      apply Finset.sum_congr rfl; intro u _
      have hlt1 : ¬ (d.m + d.n + u.val < d.m) := by omega
      have hlt2 : ¬ (d.m + d.n + u.val < d.m + d.n) := by omega
      have hsub : d.m + d.n + u.val - (d.m + d.n) = u.val := by omega
      have heqh : mc.head ⟨d.m + d.n + u.val, by omega⟩ = v := by
        apply Fin.ext; simp [mc, taMinCostData, hlt1, hlt2, hvn]
      rw [if_pos heqh]; simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub, Fin.eta]; rfl
    have hdn_out : (∑ u : Fin d.n,
        if mc.tail ⟨d.m + d.n + u.val, by omega⟩ = v then
          mc.start ⟨d.m + d.n + u.val, by omega⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hlt1 : ¬ (d.m + d.n + u.val < d.m) := by omega
      have hlt2 : ¬ (d.m + d.n + u.val < d.m + d.n) := by omega
      have hne : mc.tail ⟨d.m + d.n + u.val, by omega⟩ ≠ v := by
        intro heq; have := congrArg Fin.val heq
        simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte] at this; omega
      rw [if_neg hne]
    rw [hg_in, hg_out, hup_in, hup_out, hdn_in, hdn_out]
    have hdem0 : mc.demand v = 0 := by simp [mc, taMinCostData, hv]
    rw [hdem0, zero_add, zero_add, zero_add, add_zero, ← Finset.sum_sub_distrib]
    have hpt : ∀ u : Fin d.n,
        (1 + max (0 : ℤ) (-(exV u))) - (1 + max (0 : ℤ) (exV u)) = -(exV u) := fun _ => by omega
    simp_rw [hpt, Finset.sum_neg_distrib]
    have hsum_ex : ∑ u : Fin d.n, exV u = 0 := by
      dsimp only [exV, demV]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, taGInt_sum_zero d hd ξ, mul_zero,
        taGraphNetIn_sum_zero d, sub_zero]
    rw [hsum_ex, neg_zero]

/-- Starting-flow cost bound `shiftedCost startFlow ≤ U_mc` for `taMinCostData d ξ j`. -/
private theorem taMinCostData_start_cost (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    (taMinCostData d ξ j).shiftedCost (taMinCostData d ξ j).startFlow ≤
      (taMinCostData d ξ j).U := by
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set B := taBBase d.n d.embedDen d.ellDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  have hn2 := hd.n_ge_two; have hk1 := hd.k_pos; have hU1 := hd.U_pos
  have heD1 := hd.embedDen_pos; have hlD1 := hd.ellDen_pos
  have hB_ge4 : 4 ≤ B := by
    dsimp only [B, taBBase]; have : 1 ≤ d.embedDen * d.ellDen := Nat.mul_pos heD1 hlD1; nlinarith
  have hM_ge : 100 ≤ M := by dsimp only [M, taMScale]; omega
  have hU_ge400 : 400 ≤ U_mc := by change 400 ≤ M * B; nlinarith
  have hpow2j : 2 ^ j ≤ 80 * d.n := by
    have h1 : 2 ^ j ≤ 2 ^ Nat.clog 2 (40 * d.n) := Nat.pow_le_pow_right (by decide) hj
    have hgt1 : 1 < 40 * d.n := by omega
    have hpos : 1 ≤ Nat.clog 2 (40 * d.n) := Nat.clog_pos (by decide) hgt1
    have hlt : 2 ^ (Nat.clog 2 (40 * d.n) - 1) < 40 * d.n :=
      Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt1
    have hpow : 2 ^ Nat.clog 2 (40 * d.n) = 2 * 2 ^ (Nat.clog 2 (40 * d.n) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  let demV : Fin d.n → ℤ := fun v => (M * 2 * d.ellDen : ℤ) * taGInt d ξ v
  let exV : Fin d.n → ℤ := fun v => demV v - taGraphNetIn d v
  have hex_abs : ∀ v : Fin d.n, (exV v).natAbs ≤ M * 2 * d.ellDen * (d.k * d.U) + d.m := fun v => by
    have hdem_abs : (demV v).natAbs ≤ M * 2 * d.ellDen * (d.k * d.U) := by
      dsimp only [demV]; rw [Int.natAbs_mul]
      have h1 : ((M : ℤ) * 2 * (d.ellDen : ℤ)).natAbs = M * 2 * d.ellDen := by
        have : (M : ℤ) * 2 * (d.ellDen : ℤ) = ((M * 2 * d.ellDen : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]
      rw [h1]; exact Nat.mul_le_mul_left _ (taGInt_abs_le d hd ξ v)
    have hnet_abs : (taGraphNetIn d v).natAbs ≤ d.m := by
      unfold taGraphNetIn
      have h1 : (Finset.univ.filter fun e : Fin d.m => d.head e = v).card ≤ d.m :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (Finset.univ.filter fun e : Fin d.m => d.tail e = v).card ≤ d.m :=
        (Finset.card_filter_le _ _).trans (by simp)
      omega
    dsimp only [exV]; omega
  unfold MinCostData.shiftedCost NetData.startFlow NetData.val
  have hUpos : (0 : ℝ) < (U_mc : ℝ) := by exact_mod_cast (by omega : 0 < U_mc)
  have hterm_le : ∀ e : Fin (d.m + 2 * d.n),
      (if 0 ≤ (taMinCostData d ξ j).cost e then
        ((taMinCostData d ξ j).cost e : ℝ) / (U_mc : ℝ) *
          (((taMinCostData d ξ j).start e : ℝ) / (U_mc : ℝ) -
            ((taMinCostData d ξ j).lower e : ℝ) / (U_mc : ℝ))
      else
        ((-(taMinCostData d ξ j).cost e : ℤ) : ℝ) / (U_mc : ℝ) *
          (((taMinCostData d ξ j).upper e : ℝ) / (U_mc : ℝ) -
            ((taMinCostData d ξ j).start e : ℝ) / (U_mc : ℝ))) ≤
      if e.val < d.m then (80 * d.n * d.U : ℝ)
      else (1 + d.k * d.U + d.m : ℝ) := by
    intro e
    have hcost_nn : 0 ≤ (taMinCostData d ξ j).cost e := by
      dsimp only [taMinCostData]; split_ifs <;> positivity
    rw [if_pos hcost_nn]
    have hlow0 : ((taMinCostData d ξ j).lower e : ℝ) / (U_mc : ℝ) = 0 := by simp [taMinCostData]
    rw [hlow0, sub_zero]
    by_cases h1 : e.val < d.m
    · rw [if_pos h1]
      have hst1 : ((taMinCostData d ξ j).start e : ℝ) = 1 := by simp [taMinCostData, h1]
      rw [hst1]
      have hll : d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩) ≤ 2 * d.U := by
        have := hd.ellNum_le (d.tail ⟨e.val, h1⟩); have := hd.ellNum_le (d.head ⟨e.val, h1⟩); omega
      have hc_le : M * d.n * d.embedDen * 2 ^ j *
            (d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩)) ≤
          80 * d.n * d.U * U_mc := by
        have hB1 : M * d.n * d.embedDen * 2 ≤ U_mc := by
          change M * d.n * d.embedDen * 2 ≤ M * (2 * d.n * d.embedDen * d.ellDen)
          calc M * d.n * d.embedDen * 2 = M * (2 * d.n * d.embedDen) * 1 := by ring
            _ ≤ M * (2 * d.n * d.embedDen) * d.ellDen := Nat.mul_le_mul_left _ hlD1
            _ = M * (2 * d.n * d.embedDen * d.ellDen) := by ring
        calc _ ≤ M * d.n * d.embedDen * (80 * d.n) * (2 * d.U) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2j) hll
          _ = (80 * d.n * d.U) * (M * d.n * d.embedDen * 2) := by ring
          _ ≤ (80 * d.n * d.U) * U_mc := Nat.mul_le_mul_left _ hB1
      have hc_eq : ((taMinCostData d ξ j).cost e : ℝ) =
          ((M * d.n * d.embedDen * 2 ^ j *
            (d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩)) : ℕ) : ℝ) := by
        simp [taMinCostData, h1, M]
      rw [hc_eq]
      have hc_R : ((M * d.n * d.embedDen * 2 ^ j *
          (d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩)) : ℕ) : ℝ) ≤
          (80 * d.n * d.U : ℝ) * (U_mc : ℝ) := by exact_mod_cast hc_le
      have hdiv : ((M * d.n * d.embedDen * 2 ^ j *
          (d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩)) : ℕ) : ℝ) / (U_mc : ℝ) ≤
          (80 * d.n * d.U : ℝ) := (div_le_iff₀ hUpos).mpr hc_R
      have h1U : (1 : ℝ) / (U_mc : ℝ) ≤ 1 := by
        rw [div_le_one hUpos]; exact_mod_cast (by omega : 1 ≤ U_mc)
      calc _ ≤ (80 * d.n * d.U : ℝ) * 1 := mul_le_mul hdiv h1U (by positivity) (by positivity)
        _ = (80 * d.n * d.U : ℝ) := mul_one _
    · rw [if_neg h1]
      have hc_eq : ((taMinCostData d ξ j).cost e : ℝ) = (U_mc : ℝ) := by
        simp [taMinCostData, h1, U_mc, taUMc, taMScale, taBBase]
      rw [hc_eq, div_self (ne_of_gt hUpos), one_mul, div_le_iff₀ hUpos]
      have hB2 : M * 2 * d.ellDen ≤ U_mc := by
        change M * 2 * d.ellDen ≤ M * (2 * d.n * d.embedDen * d.ellDen)
        have hne : 1 ≤ d.n * d.embedDen := Nat.mul_pos (by omega) heD1
        calc M * 2 * d.ellDen = M * 2 * d.ellDen * 1 := (Nat.mul_one _).symm
          _ ≤ M * 2 * d.ellDen * (d.n * d.embedDen) := Nat.mul_le_mul_left _ hne
          _ = M * (2 * d.n * d.embedDen * d.ellDen) := by ring
      have hbound : ∀ u : Fin d.n, 1 + (exV u).natAbs ≤ (1 + d.k * d.U + d.m) * U_mc := fun u => by
        have h1u := hex_abs u
        have h2u : M * 2 * d.ellDen * (d.k * d.U) ≤ (d.k * d.U) * U_mc := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hB2
        have h3u : 1 + d.m ≤ (1 + d.m) * U_mc := Nat.le_mul_of_pos_right _ (by omega)
        have hdist : (1 + d.k * d.U + d.m) * U_mc =
            (1 + d.m) * U_mc + (d.k * d.U) * U_mc := by ring
        omega
      dsimp only [taMinCostData]; rw [dif_neg h1]
      split_ifs with h2
      · have hb := hbound ⟨e.val - d.m, by omega⟩
        have hle : (1 + max (0 : ℤ) (exV ⟨e.val - d.m, by omega⟩)) ≤
            ((1 + (exV ⟨e.val - d.m, by omega⟩).natAbs : ℕ) : ℤ) := by omega
        exact_mod_cast hle.trans (by exact_mod_cast hb)
      · have hb := hbound ⟨e.val - (d.m + d.n), by omega⟩
        have hle : (1 + max (0 : ℤ) (-(exV ⟨e.val - (d.m + d.n), by omega⟩))) ≤
            ((1 + (exV ⟨e.val - (d.m + d.n), by omega⟩).natAbs : ℕ) : ℤ) := by omega
        exact_mod_cast hle.trans (by exact_mod_cast hb)
  refine (Finset.sum_le_sum fun e _ => hterm_le e).trans ?_
  have hsum_le : ∑ e : Fin (d.m + 2 * d.n),
        (if e.val < d.m then (80 * d.n * d.U : ℝ) else (1 + d.k * d.U + d.m : ℝ)) ≤
      (d.m : ℝ) * (80 * d.n * d.U : ℝ) + (2 * d.n : ℝ) * (1 + d.k * d.U + d.m : ℝ) := by
    have h1 : ∑ e : Fin (d.m + 2 * d.n),
          (if e.val < d.m then (80 * d.n * d.U : ℝ) else (1 + d.k * d.U + d.m : ℝ)) =
        (∑ e ∈ Finset.univ.filter (fun e : Fin (d.m + 2 * d.n) => e.val < d.m),
          (80 * d.n * d.U : ℝ)) +
        (∑ e ∈ Finset.univ.filter (fun e : Fin (d.m + 2 * d.n) => ¬ e.val < d.m),
          (1 + d.k * d.U + d.m : ℝ)) := by
      rw [← Finset.sum_ite]
    rw [h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun e : Fin (d.m + 2 * d.n) => e.val < d.m).card = d.m := by
      refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_ |>.trans (Finset.card_range d.m)
      · intro e he; exact Finset.mem_range.mpr (Finset.mem_filter.mp he).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
    have hc2 : (Finset.univ.filter fun e : Fin (d.m + 2 * d.n) => ¬ e.val < d.m).card =
        2 * d.n := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (d.m + 2 * d.n)))) (fun e => e.val < d.m)
      simp only [Finset.card_univ, Fintype.card_fin, hc1] at htot; omega
    rw [hc1, hc2]; push_cast; exact le_rfl
  refine hsum_le.trans ?_
  have hnat : d.m * (80 * d.n * d.U) + 2 * d.n * (1 + d.k * d.U + d.m) ≤ U_mc := by
    have hfactor : d.m * (80 * d.n * d.U) + 2 * d.n * (1 + d.k * d.U + d.m) =
        (40 * d.m * d.U + 1 + d.k * d.U + d.m) * (2 * d.n) := by ring
    have hM_ge_f : 40 * d.m * d.U + 1 + d.k * d.U + d.m ≤ M := by
      dsimp only [M, taMScale]
      have hU2 : d.U ≤ (d.U + 1) ^ 2 := by
        rw [sq]; exact le_trans (by omega)
          (Nat.le_mul_of_pos_right (d.U + 1) (by omega))
      have h1 : d.m * d.U ≤ (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 := by
        calc d.m * d.U ≤ (d.n + d.m + 1) * (d.U + 1) ^ 2 := Nat.mul_le_mul (by omega) hU2
          _ = (d.n + d.m + 1) * 1 * (d.U + 1) ^ 2 := by ring
          _ ≤ (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      have h2 : d.k * d.U ≤ (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 := by
        have hku : d.k * d.U ≤ (d.k + 1) * (d.U + 1) ^ 2 := Nat.mul_le_mul (by omega) hU2
        calc d.k * d.U = 1 * (d.k * d.U) := (Nat.one_mul _).symm
          _ ≤ (d.n + d.m + 1) * ((d.k + 1) * (d.U + 1) ^ 2) := Nat.mul_le_mul (by omega) hku
          _ = (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 := by ring
      have h3 : d.m ≤ (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 := by
        rw [Nat.mul_assoc]
        exact le_trans (by omega : d.m ≤ d.n + d.m + 1)
          (Nat.le_mul_of_pos_right _
            (Nat.mul_pos (by omega : 0 < d.k + 1) (Nat.pow_pos (by omega : 0 < d.U + 1))))
      have h40 : 40 * d.m * d.U = 40 * (d.m * d.U) := by ring
      have h200 : 200 * (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 =
          200 * ((d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2) := by ring
      omega
    have h2n_le_B : 2 * d.n ≤ B := by
      dsimp only [B, taBBase]
      have h1 : 1 ≤ d.embedDen * d.ellDen := Nat.mul_pos heD1 hlD1
      calc 2 * d.n = (2 * d.n) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * d.n) * (d.embedDen * d.ellDen) := Nat.mul_le_mul_left _ h1
        _ = 2 * d.n * d.embedDen * d.ellDen := by ring
    rw [hfactor]
    exact Nat.mul_le_mul hM_ge_f h2n_le_B
  exact_mod_cast hnat

theorem taMinCostData_valid (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    (taMinCostData d ξ j).Valid := by
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set B := taBBase d.n d.embedDen d.ellDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set U_cap := taUCapInt d.m d.k d.U d.kapNum d.deltaDen
  set upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  have hn2 := hd.n_ge_two
  have hk1 := hd.k_pos
  have hU1 := hd.U_pos
  have heD1 := hd.embedDen_pos
  have hlD1 := hd.ellDen_pos
  have hB_ge4 : 4 ≤ B := by
    dsimp only [B, taBBase]
    have h1 : 1 ≤ d.embedDen * d.ellDen := Nat.mul_pos heD1 hlD1
    nlinarith
  have hM_ge : 100 ≤ M := by dsimp only [M, taMScale]; omega
  have hU_ge400 : 400 ≤ U_mc := by
    change 400 ≤ M * B; nlinarith
  have hUcap_le_M : U_cap ≤ M := by
    dsimp only [U_cap, M, taUCapInt, taMScale]
    have h1 : 2 * d.k * d.U + d.m ≤ 200 * (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 := by
      have hku : d.k * d.U ≤ (d.k + 1) * (d.U + 1) ^ 2 := by
        calc d.k * d.U ≤ (d.k + 1) * (d.U + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d.k + 1) * (d.U + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      have hnm : 1 ≤ d.n + d.m + 1 := by omega
      have hku1 : 1 ≤ (d.k + 1) * (d.U + 1) ^ 2 := by nlinarith
      nlinarith
    omega
  have hUcap_le_U : U_cap ≤ U_mc := hUcap_le_M.trans (Nat.le_mul_of_pos_right M (by omega))
  have hupper_le_sq : upper_int ≤ U_mc ^ 2 := by
    change U_cap * U_mc ≤ U_mc ^ 2
    rw [sq]; exact Nat.mul_le_mul_right U_mc hUcap_le_U
  have hpow2j : 2 ^ j ≤ 80 * d.n := by
    have h1 : 2 ^ j ≤ 2 ^ Nat.clog 2 (40 * d.n) := Nat.pow_le_pow_right (by decide) hj
    have h2 : 2 ^ Nat.clog 2 (40 * d.n) ≤ 2 * (40 * d.n) := by
      have hgt1 : 1 < 40 * d.n := by omega
      have hpos : 1 ≤ Nat.clog 2 (40 * d.n) := Nat.clog_pos (by decide) hgt1
      have hlt : 2 ^ (Nat.clog 2 (40 * d.n) - 1) < 40 * d.n :=
        Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt1
      have hpow : 2 ^ Nat.clog 2 (40 * d.n) = 2 * 2 ^ (Nat.clog 2 (40 * d.n) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
    omega
  let demV : Fin d.n → ℤ := fun v => (M * 2 * d.ellDen : ℤ) * taGInt d ξ v
  let exV : Fin d.n → ℤ := fun v => demV v - taGraphNetIn d v
  have hdem_abs : ∀ v : Fin d.n, (demV v).natAbs ≤ M * 2 * d.ellDen * (d.k * d.U) := fun v => by
    dsimp only [demV]
    rw [Int.natAbs_mul]
    have hcast : ((M * 2 * d.ellDen : ℕ) : ℤ).natAbs = M * 2 * d.ellDen := Int.natAbs_natCast _
    have h1 : ((M : ℤ) * 2 * (d.ellDen : ℤ)).natAbs = M * 2 * d.ellDen := by
      have : (M : ℤ) * 2 * (d.ellDen : ℤ) = ((M * 2 * d.ellDen : ℕ) : ℤ) := by push_cast; ring
      rw [this, hcast]
    rw [h1]
    exact Nat.mul_le_mul_left _ (taGInt_abs_le d hd ξ v)
  have hnet_abs : ∀ v : Fin d.n, (taGraphNetIn d v).natAbs ≤ d.m := fun v => by
    unfold taGraphNetIn
    have h1 : (Finset.univ.filter fun e : Fin d.m => d.head e = v).card ≤ d.m :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (Finset.univ.filter fun e : Fin d.m => d.tail e = v).card ≤ d.m :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hex_abs : ∀ v : Fin d.n, (exV v).natAbs ≤ M * 2 * d.ellDen * (d.k * d.U) + d.m := fun v => by
    dsimp only [exV]
    have h1 := hdem_abs v; have h2 := hnet_abs v; omega
  have hex_lt_upper : ∀ v : Fin d.n, 1 + (exV v).natAbs < upper_int := fun v => by
    have h1 := hex_abs v
    have h2 : M * 2 * d.ellDen ≤ U_mc := by
      change M * 2 * d.ellDen ≤ M * (2 * d.n * d.embedDen * d.ellDen)
      have hne : 1 ≤ d.n * d.embedDen := Nat.mul_pos (by omega) heD1
      calc M * 2 * d.ellDen = M * 2 * d.ellDen * 1 := (Nat.mul_one _).symm
        _ ≤ M * 2 * d.ellDen * (d.n * d.embedDen) := Nat.mul_le_mul_left _ hne
        _ = M * (2 * d.n * d.embedDen * d.ellDen) := by ring
    have h3 : (2 * d.k * d.U + d.m + 2) ≤ U_cap := by dsimp only [U_cap, taUCapInt]; omega
    have h4 : (2 * d.k * d.U + d.m + 2) * U_mc ≤ upper_int := Nat.mul_le_mul_right U_mc h3
    have h5 : M * 2 * d.ellDen * (d.k * d.U) ≤ d.k * d.U * U_mc := by
      calc M * 2 * d.ellDen * (d.k * d.U) = (d.k * d.U) * (M * 2 * d.ellDen) := Nat.mul_comm _ _
        _ ≤ (d.k * d.U) * U_mc := Nat.mul_le_mul_left _ h2
    have h6 : d.m + 1 < (d.m + 2) * U_mc := by nlinarith
    have hdist : (2 * d.k * d.U + d.m + 2) * U_mc =
        2 * (d.k * d.U * U_mc) + (d.m + 2) * U_mc := by ring
    omega
  -- Verify `NetData.Valid` first.
  have hnet : (taMinCostData d ξ j).toNetData.Valid := by
    refine ⟨?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 1 ≤ U_mc / 4; omega
    · change U_mc / 4 ≤ U_mc; omega
    · change 1 ≤ U_mc; omega
    · intro _; unfold NetData.Small; simp [taMinCostData]
    · intro _; unfold NetData.Small; change ((upper_int : ℤ)).natAbs ≤ U_mc ^ 2
      rw [Int.natAbs_natCast]; exact hupper_le_sq
    · intro e; unfold NetData.Small; dsimp only [taMinCostData]
      split_ifs with h1 h2
      · change 1 ≤ U_mc ^ 2; nlinarith
      · have hlt := hex_lt_upper ⟨e.val - d.m, by omega⟩
        have hle : (1 + max (0 : ℤ) (exV ⟨e.val - d.m, by omega⟩)).natAbs ≤
            1 + (exV ⟨e.val - d.m, by omega⟩).natAbs := by omega
        exact hle.trans ((Nat.le_of_lt hlt).trans hupper_le_sq)
      · have hlt := hex_lt_upper ⟨e.val - (d.m + d.n), by omega⟩
        have hle : (1 + max (0 : ℤ) (-(exV ⟨e.val - (d.m + d.n), by omega⟩))).natAbs ≤
            1 + (exV ⟨e.val - (d.m + d.n), by omega⟩).natAbs := by omega
        exact hle.trans ((Nat.le_of_lt hlt).trans hupper_le_sq)
    · intro v; unfold NetData.Small; dsimp only [taMinCostData]
      split_ifs with hv
      · have h1 := hdem_abs ⟨v.val, hv⟩
        have h5 : M * 2 * d.ellDen ≤ U_mc := by
          change M * 2 * d.ellDen ≤ M * (2 * d.n * d.embedDen * d.ellDen)
          have hne : 1 ≤ d.n * d.embedDen := Nat.mul_pos (by omega) heD1
          calc M * 2 * d.ellDen = M * 2 * d.ellDen * 1 := (Nat.mul_one _).symm
            _ ≤ M * 2 * d.ellDen * (d.n * d.embedDen) := Nat.mul_le_mul_left _ hne
            _ = M * (2 * d.n * d.embedDen * d.ellDen) := by ring
        have h6 : d.k * d.U ≤ U_cap := by
          dsimp only [U_cap, taUCapInt]
          have : d.k * d.U ≤ 2 * d.k * d.U := by nlinarith
          omega
        have h7 : M * 2 * d.ellDen * (d.k * d.U) ≤ upper_int := by
          calc M * 2 * d.ellDen * (d.k * d.U)
              = (d.k * d.U) * (M * 2 * d.ellDen) := Nat.mul_comm _ _
            _ ≤ U_cap * U_mc := Nat.mul_le_mul h6 h5
        exact h1.trans (h7.trans hupper_le_sq)
      · change (0 : ℤ).natAbs ≤ U_mc ^ 2; simp
    · intro e; dsimp only [taMinCostData]
      split_ifs with h1 h2
      · constructor
        · norm_num
        · have : 1 < upper_int := by
            have := hex_lt_upper ⟨0, by omega⟩; omega
          exact_mod_cast this
      · have hlt := hex_lt_upper ⟨e.val - d.m, by omega⟩
        change (0 : ℤ) < 1 + max (0 : ℤ) (exV ⟨e.val - d.m, by omega⟩) ∧
          1 + max (0 : ℤ) (exV ⟨e.val - d.m, by omega⟩) < (upper_int : ℤ)
        constructor <;> omega
      · have hlt := hex_lt_upper ⟨e.val - (d.m + d.n), by omega⟩
        change (0 : ℤ) < 1 + max (0 : ℤ) (-(exV ⟨e.val - (d.m + d.n), by omega⟩)) ∧
          1 + max (0 : ℤ) (-(exV ⟨e.val - (d.m + d.n), by omega⟩)) < (upper_int : ℤ)
        constructor <;> omega
    · exact taMinCostData_balance d hd ξ j
  -- Verify `cost_small` and `start_cost`.
  refine ⟨hnet, ?_, ?_⟩
  · intro e; unfold NetData.Small; dsimp only [taMinCostData]
    split_ifs with h1
    · rw [Int.natAbs_natCast]
      have hll : d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩) ≤ 2 * d.U := by
        have := hd.ellNum_le (d.tail ⟨e.val, h1⟩); have := hd.ellNum_le (d.head ⟨e.val, h1⟩); omega
      have h80 : 80 * d.n * d.U ≤ M := by
        dsimp only [M, taMScale]
        have hU2 : d.U ≤ (d.U + 1) ^ 2 := by
          rw [sq]; exact le_trans (by omega) (Nat.le_mul_of_pos_right (d.U + 1) (by omega))
        have h1' : d.n * d.U ≤ (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 := by
          calc d.n * d.U ≤ (d.n + d.m + 1) * (d.U + 1) ^ 2 := Nat.mul_le_mul (by omega) hU2
            _ = (d.n + d.m + 1) * 1 * (d.U + 1) ^ 2 := by ring
            _ ≤ (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have h2' : 80 * d.n * d.U = 80 * (d.n * d.U) := by ring
        have h3' : 200 * (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 =
            200 * ((d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2) := by ring
        omega
      have hcost_le : M * d.n * d.embedDen * 2 ^ j *
            (d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩)) ≤
          M * U_mc := by
        have hB1 : M * d.n * d.embedDen * 2 ≤ U_mc := by
          change M * d.n * d.embedDen * 2 ≤ M * (2 * d.n * d.embedDen * d.ellDen)
          calc M * d.n * d.embedDen * 2
              = M * (2 * d.n * d.embedDen) * 1 := by ring
            _ ≤ M * (2 * d.n * d.embedDen) * d.ellDen := Nat.mul_le_mul_left _ hlD1
            _ = M * (2 * d.n * d.embedDen * d.ellDen) := by ring
        calc M * d.n * d.embedDen * 2 ^ j *
              (d.ellNum (d.tail ⟨e.val, h1⟩) + d.ellNum (d.head ⟨e.val, h1⟩))
            ≤ M * d.n * d.embedDen * (80 * d.n) * (2 * d.U) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left (M * d.n * d.embedDen) hpow2j) hll
          _ = (80 * d.n * d.U) * (M * d.n * d.embedDen * 2) := by ring
          _ ≤ M * U_mc := Nat.mul_le_mul h80 hB1
      have hM_le_U : M ≤ U_mc := by
        change M ≤ M * B; exact Nat.le_mul_of_pos_right M (by omega)
      have hsq : M * U_mc ≤ U_mc ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right U_mc hM_le_U
      exact hcost_le.trans hsq
    · rw [Int.natAbs_natCast, sq]; exact Nat.le_mul_of_pos_left U_mc (by omega)
  · exact taMinCostData_start_cost d hd ξ hj

/-- Valid `MinCostInput` instance for `(d, ξ, j)`. -/
def taMinCostInput (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) : MinCostInput :=
  ⟨taMinCostData d ξ j, taMinCostData_valid d hd ξ hj⟩

/-- `taMinCostInput` satisfies `IsGroundedTaMinCost` for `Γ = d.toSimpleGraph`,
`π = unifProbMeasure d.n`, `ℓ = d.ellReal`, `a = 1 / 2^j`, `g = roundRadDot ξ ∘ d.toEmbedding`,
and `U_cap = taUCapInt`. -/
theorem taMinCostInput_isGrounded (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    IsGroundedTaMinCost d.toSimpleGraph (unifProbMeasure d.n (by have := hd.n_ge_two; omega))
      d.ellReal (1 / (2 : ℝ) ^ j) (fun v => roundRadDot ξ (d.toEmbedding v))
      (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) (taMinCostInput d hd ξ hj) := by
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set B := taBBase d.n d.embedDen d.ellDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  have hn2 := hd.n_ge_two; have heD1 := hd.embedDen_pos; have hlD1 := hd.ellDen_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 100 ≤ M := by dsimp only [M, taMScale]; omega
    exact_mod_cast (by omega : 0 < M)
  have hUpos : (0 : ℝ) < (U_mc : ℝ) := by
    have : 4 ≤ B := by
      dsimp only [B, taBBase]; have : 1 ≤ d.embedDen * d.ellDen := Nat.mul_pos heD1 hlD1; nlinarith
    have : 100 ≤ M := by dsimp only [M, taMScale]; omega
    have : 400 ≤ U_mc := by change 400 ≤ M * B; nlinarith
    exact_mod_cast (by omega : 0 < U_mc)
  have hU_eq : (U_mc : ℝ) = (M : ℝ) * (2 * (d.n : ℝ) * (d.embedDen : ℝ) * (d.ellDen : ℝ)) := by
    change ((M * (2 * d.n * d.embedDen * d.ellDen) : ℕ) : ℝ) = _; push_cast; ring
  have hcost_graph : ∀ e' : Fin d.m,
      ((M * d.n * d.embedDen * 2 ^ j * (d.ellNum (d.tail e') + d.ellNum (d.head e')) : ℕ) : ℝ) /
        (U_mc : ℝ) = (d.ellReal (d.tail e') + d.ellReal (d.head e')) / (2 * (1 / (2 : ℝ) ^ j)) := by
    intro e'
    unfold TaRoundData.ellReal
    have hn_ne : (d.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.n ≠ 0)
    have heD_ne : (d.embedDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.embedDen ≠ 0)
    have hlD_ne : (d.ellDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.ellDen ≠ 0)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    rw [hU_eq]; push_cast; field_simp [hn_ne, heD_ne, hlD_ne, hM_ne, h2j_ne]
  have hmc_m : (taMinCostInput d hd ξ hj).1.m = d.m + 2 * d.n := rfl
  refine ⟨rfl, fun _ => rfl, fun e => ?_, fun e => ?_, fun v => ?_, ?_, fun v => ?_, fun v => ?_,
    fun u w hadj => ?_, fun e => ?_⟩
  · dsimp only [taMinCostInput, taMinCostData]; split_ifs <;> positivity
  · unfold NetData.val; dsimp only [taMinCostInput, taMinCostData, taUpperInt]
    push_cast
    change (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) ≤
      (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) * (U_mc : ℝ) / (U_mc : ℝ)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hUpos)]
  · unfold NetData.val unifProbMeasure
    dsimp only [taMinCostInput, taMinCostData]
    rw [dif_pos v.isLt, Fin.eta, ← taGInt_real d ξ v]
    change (((M : ℤ) * 2 * (d.ellDen : ℤ) * taGInt d ξ v : ℤ) : ℝ) / (U_mc : ℝ) = _
    rw [hU_eq]; push_cast
    have hn_ne : (d.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.n ≠ 0)
    have heD_ne : (d.embedDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.embedDen ≠ 0)
    have hlD_ne : (d.ellDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.ellDen ≠ 0)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    field_simp [hn_ne, heD_ne, hlD_ne, hM_ne]
  · simp [taMinCostInput, taMinCostData]
  · refine ⟨⟨d.m + v.val, by omega⟩, ?_, ?_, ?_⟩
    · apply Fin.ext; simp [taMinCostInput, taMinCostData, v.isLt]
    · apply Fin.ext; simp [taMinCostInput, taMinCostData, v.isLt]
    · have h1 : ¬ (d.m + v.val < d.m) := by omega
      dsimp only [taMinCostInput, taMinCostData]
      rw [dif_neg h1, Int.cast_natCast, div_self (ne_of_gt hUpos)]
  · refine ⟨⟨d.m + d.n + v.val, by omega⟩, ?_, ?_, ?_⟩
    · apply Fin.ext
      have h1 : ¬ (d.m + d.n + v.val < d.m) := by omega
      have h2 : ¬ (d.m + d.n + v.val < d.m + d.n) := by omega
      simp only [taMinCostInput, taMinCostData, h1, h2, ↓reduceDIte]; omega
    · apply Fin.ext
      have h1 : ¬ (d.m + d.n + v.val < d.m) := by omega
      have h2 : ¬ (d.m + d.n + v.val < d.m + d.n) := by omega
      simp only [taMinCostInput, taMinCostData, h1, h2, ↓reduceDIte]
    · have h1 : ¬ (d.m + d.n + v.val < d.m) := by omega
      dsimp only [taMinCostInput, taMinCostData]
      rw [dif_neg h1, Int.cast_natCast, div_self (ne_of_gt hUpos)]
  · obtain ⟨e0, ht, hh⟩ := hadj.2.1
    refine ⟨⟨e0.val, by omega⟩, ?_, ?_, ?_⟩
    · apply Fin.ext; simp [taMinCostInput, taMinCostData, e0.isLt, ht]
    · apply Fin.ext; simp [taMinCostInput, taMinCostData, e0.isLt, hh]
    · dsimp only [taMinCostInput, taMinCostData]
      rw [dif_pos e0.isLt, Int.cast_natCast]
      exact le_of_eq ((hcost_graph e0).trans (by rw [ht, hh]))
  · by_cases h1 : e.val < d.m
    · right
      let e0 : Fin d.m := ⟨e.val, h1⟩
      refine ⟨d.tail e0, d.head e0, hd.isBidirected.adj_of_arc e0, ?_, ?_, ?_⟩
      · apply Fin.ext; simp [taMinCostInput, taMinCostData, h1, e0]
      · apply Fin.ext; simp [taMinCostInput, taMinCostData, h1, e0]
      · dsimp only [taMinCostInput, taMinCostData]
        rw [dif_pos h1, Int.cast_natCast]
        exact le_of_eq (hcost_graph e0).symm
    · left
      refine ⟨?_, ?_⟩
      · by_cases h2 : e.val < d.m + d.n
        · left; apply Fin.ext; simp [taMinCostInput, taMinCostData, h1, h2]
        · right; apply Fin.ext; simp [taMinCostInput, taMinCostData, h1, h2]
      · dsimp only [taMinCostInput, taMinCostData]
        rw [dif_neg h1, Int.cast_natCast, div_self (ne_of_gt hUpos)]

/-- Size, scale, and `logScale` bounds for `taMinCostInput` (all independent of `ξ` and `j`). -/
theorem taMinCostInput_size_R_bounds (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    let x := taMinCostInput d hd ξ hj
    PublicInput.size x ≤ 60 * (d.n + d.m + 1) ∧
    800 ≤ PublicInput.R x ∧
    PublicInput.R x ≤ d.R ^ 10 ∧
    logScale x ≤ 11 * (Nat.clog 2 d.R + 1) := by
  intro x
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set B := taBBase d.n d.embedDen d.ellDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  have hn2 := hd.n_ge_two; have hk1 := hd.k_pos; have hU1 := hd.U_pos
  have heD1 := hd.embedDen_pos; have hlD1 := hd.ellDen_pos
  have hB_ge4 : 4 ≤ B := by
    dsimp only [B, taBBase]; have : 1 ≤ d.embedDen * d.ellDen := Nat.mul_pos heD1 hlD1; nlinarith
  have hM_ge : 100 ≤ M := by dsimp only [M, taMScale]; omega
  have hU_ge400 : 400 ≤ U_mc := by change 400 ≤ M * B; nlinarith
  have hR_ge128 : 128 ≤ d.R := by unfold TaRoundData.R; omega
  have hdiv4 : U_mc / (U_mc / 4) ≤ 5 := by
    have hq : 100 ≤ U_mc / 4 := by omega
    have hlt : U_mc < 6 * (U_mc / 4) := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  have hsqrt : Nat.sqrt (U_mc / (U_mc / 4)) ≤ 2 :=
    Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (lt_of_le_of_lt hdiv4 (by decide)))
  have hsz : PublicInput.size x ≤ 60 * (d.n + d.m + 1) := by
    change solverSize (d.n + 1) (d.m + 2 * d.n) (d.m + 2 * d.n) 1 1 1 U_mc (U_mc / 4) ≤ _
    unfold solverSize
    have hmul : (d.m + 2 * d.n) * 1 ^ 2 * (1 ^ 2 + 1) = 2 * (d.m + 2 * d.n) := by ring
    rw [hmul, Nat.mul_assoc]
    have hsq3 : 1 * (Nat.sqrt (U_mc / (U_mc / 4)) + 1) ≤ 3 := by omega
    calc (d.n + 1 + 2 * (d.m + 2 * d.n) + (d.m + 2 * d.n) * (1 + 1) + 1) *
          (1 * (Nat.sqrt (U_mc / (U_mc / 4)) + 1))
        ≤ (9 * d.n + 4 * d.m + 2) * 3 := Nat.mul_le_mul (by omega) hsq3
      _ ≤ 60 * (d.n + d.m + 1) := by omega
  have hR_lo : 800 ≤ PublicInput.R x := by
    change 800 ≤ 2 * (2 + (d.n + 1) + (d.m + 2 * d.n) + U_mc); omega
  have hR_hi : PublicInput.R x ≤ d.R ^ 10 := by
    have hnR : d.n ≤ d.R := by unfold TaRoundData.R; omega
    have hmR : d.m ≤ d.R := by unfold TaRoundData.R; omega
    have hkR : d.k ≤ d.R := by unfold TaRoundData.R; omega
    have hUR : d.U ≤ d.R := by unfold TaRoundData.R; omega
    have hkapR : d.kapNum + 1 ≤ d.R := by have := hd.kapNum_le; unfold TaRoundData.R; omega
    have hdelR : d.deltaDen ≤ d.R := by have := hd.deltaDen_le; unfold TaRoundData.R; omega
    have heDR : d.embedDen ≤ d.R := by have := hd.embedDen_le; unfold TaRoundData.R; omega
    have hlDR : d.ellDen ≤ d.R := by have := hd.ellDen_le; unfold TaRoundData.R; omega
    have hnm1 : d.n + d.m + 1 ≤ d.R := by unfold TaRoundData.R; omega
    have hk1R : d.k + 1 ≤ d.R := by unfold TaRoundData.R; omega
    have hU1R : d.U + 1 ≤ d.R := by unfold TaRoundData.R; omega
    have hM_le : M ≤ 8500 * d.R ^ 4 := by
      dsimp only [M, taMScale]
      have h1 : (d.kapNum + 1) * d.deltaDen ≤ d.R ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hkapR hdelR
      have h1' : (d.kapNum + 1) * d.deltaDen ≤ d.R ^ 4 :=
        h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 ≤ d.R ^ 4 := by
        calc (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2
            ≤ d.R * d.R * d.R ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hnm1 hk1R) (Nat.pow_le_pow_left hU1R 2)
          _ = d.R ^ 4 := by ring
      have h100 : 100 ≤ 100 * d.R ^ 4 := Nat.le_mul_of_pos_right 100 (by positivity)
      have ha1 : 8000 * (d.kapNum + 1) * d.deltaDen =
          8000 * ((d.kapNum + 1) * d.deltaDen) := by ring
      have ha2 : 200 * (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 =
          200 * ((d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2) := by ring
      omega
    have hB_le : B ≤ 2 * d.R ^ 3 := by
      dsimp only [B, taBBase]
      calc 2 * d.n * d.embedDen * d.ellDen
          = 2 * (d.n * d.embedDen * d.ellDen) := by ring
        _ ≤ 2 * (d.R * d.R * d.R) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul hnR heDR) hlDR)
        _ = 2 * d.R ^ 3 := by ring
    have hU_le : U_mc ≤ 17000 * d.R ^ 7 := by
      change M * B ≤ 17000 * d.R ^ 7
      calc M * B ≤ (8500 * d.R ^ 4) * (2 * d.R ^ 3) := Nat.mul_le_mul hM_le hB_le
        _ = 17000 * d.R ^ 7 := by ring
    have hRx : PublicInput.R x ≤ 35000 * d.R ^ 7 := by
      change 2 * (2 + (d.n + 1) + (d.m + 2 * d.n) + U_mc) ≤ 35000 * d.R ^ 7
      have hR1 : d.R ≤ d.R ^ 7 :=
        le_trans (by rw [pow_one]) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 7))
      have h1 : 1 ≤ d.R ^ 7 := Nat.one_le_pow 7 d.R (by omega)
      omega
    have h35k : 35000 ≤ d.R ^ 3 := by
      have : (128 : ℕ) ^ 3 ≤ d.R ^ 3 := Nat.pow_le_pow_left hR_ge128 3; omega
    calc PublicInput.R x ≤ 35000 * d.R ^ 7 := hRx
      _ ≤ d.R ^ 3 * d.R ^ 7 := Nat.mul_le_mul_right _ h35k
      _ = d.R ^ 10 := by ring
  have hlog : logScale x ≤ 11 * (Nat.clog 2 d.R + 1) := by
    have h1 : d.R ≤ 2 ^ Nat.clog 2 d.R := Nat.le_pow_clog (by decide) d.R
    have h2 : PublicInput.R x ≤ 2 ^ (10 * Nat.clog 2 d.R) := by
      calc PublicInput.R x ≤ d.R ^ 10 := hR_hi
        _ ≤ (2 ^ Nat.clog 2 d.R) ^ 10 := Nat.pow_le_pow_left h1 10
        _ = 2 ^ (10 * Nat.clog 2 d.R) := by rw [← pow_mul, Nat.mul_comm]
    have hc := Nat.clog_le_of_le_pow h2
    unfold logScale; omega
  exact ⟨hsz, hR_lo, hR_hi, hlog⟩

/-! ### Flat RAM Precomputation (`taGraphDegs`), Trial Demands, and Stream Emitter -/

/-- Precomputed graph in-degrees and out-degrees (`(inDeg, outDeg)`), each of length `n`. -/
def taGraphDegs (n m : ℕ) (tail head : List ℕ) : List ℕ × List ℕ :=
  let z := (List.range n).map (fun _ => (0 : ℕ))
  (List.range m).foldl
    (fun acc e =>
      let u := tail.getD e 0; let w := head.getD e 0
      (acc.1.set w (acc.1.getD w 0 + 1), acc.2.set u (acc.2.getD u 0 + 1)))
    (z, z)

private abbrev DegCtx := ℕ × List ℕ × List ℕ
private def taDegStep (c : DegCtx) (acc : List ℕ × List ℕ) (e : ℕ) : List ℕ × List ℕ :=
  let u := c.2.1.getD e 0; let w := c.2.2.getD e 0
  (acc.1.set w (acc.1.getD w 0 + 1), acc.2.set u (acc.2.getD u 0 + 1))
private def taDegWork (z : DegCtx × (List ℕ × List ℕ)) : ℕ := 4 * z.1.1 + 3
private instance : Growth taDegWork := by unfold taDegWork; infer_instance

private noncomputable def taDegFoldReg :
    VerifiedRegion (fun z : DegCtx × (List ℕ × List ℕ) =>
      (z.1, (List.range z.1.1).foldl (taDegStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : DegCtx => c.1) taDegStep,
    taDegWork, foldPlan_cost (fun c : DegCtx => c.1) taDegStep)

/-- Compiled `O(n + m + 1)` region computing `(inDeg, outDeg)`. -/
noncomputable def taGraphDegsRegion :
    VerifiedRegion (fun u : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      taGraphDegs u.1.1 u.1.2 u.2.1 u.2.2) :=
  ((verified_moving_action (fun u : (ℕ × ℕ) × (List ℕ × List ℕ) => (u.1.1, u)))
    |>.thenDo (mcZerosRegion.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ)) => (z.1.1, (z.1.2, z.2))))
    |>.thenDo (mcZerosRegion.first (List ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (List ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ))) =>
        (((z.2.2.1.2, z.2.2.2.1, z.2.2.2.2) : DegCtx), (z.2.1, z.1.2))))
    |>.thenDo taDegFoldReg
    |>.thenDo (verified_moving_action (fun z : DegCtx × (List ℕ × List ℕ) => z.2)))
    |>.congr (fun _ => rfl)

theorem taGraphDegsRegion_cost (u : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    taGraphDegsRegion.plan.cost u ≤ 6 * u.1.1 + 4 * u.1.2 + 16 := by
  dsimp only [taGraphDegsRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((1 + (3 * u.1.1 + 4)) + 1) + (3 * u.1.1 + 4)) + 1) + (4 * u.1.2 + 3)) + 1) ≤ _
  omega

theorem taGraphDegs_spec (d : TaRoundData) :
    let degs := taGraphDegs d.n d.m
      (List.ofFn fun e => (d.tail e).val) (List.ofFn fun e => (d.head e).val)
    degs.1.length = d.n ∧ degs.2.length = d.n ∧
    ∀ v : Fin d.n,
      degs.1.getD v.val 0 = (Finset.univ.filter fun e : Fin d.m => d.head e = v).card ∧
      degs.2.getD v.val 0 = (Finset.univ.filter fun e : Fin d.m => d.tail e = v).card := by
  let tailL := List.ofFn fun e : Fin d.m => (d.tail e).val
  let headL := List.ofFn fun e : Fin d.m => (d.head e).val
  let z := (List.range d.n).map (fun _ => (0 : ℕ))
  have hrec : ∀ r, r ≤ d.m →
      let st := (List.range r).foldl
        (fun (acc : List ℕ × List ℕ) e =>
          let u := tailL.getD e 0; let w := headL.getD e 0
          (acc.1.set w (acc.1.getD w 0 + 1), acc.2.set u (acc.2.getD u 0 + 1))) (z, z)
      st.1.length = d.n ∧ st.2.length = d.n ∧
      ∀ v : Fin d.n,
        st.1.getD v.val 0 = (Finset.univ.filter fun e : Fin d.m => e.val < r ∧ d.head e = v).card ∧
        st.2.getD v.val 0 =
          (Finset.univ.filter fun e : Fin d.m => e.val < r ∧ d.tail e = v).card := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨by simp [z], by simp [z], fun v => ⟨?_, ?_⟩⟩
      · have h0 : z.getD v.val 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [z, v.isLt])]; simp [z]
        simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, false_and,
          Finset.filter_false, Finset.card_empty]
        exact h0
      · have h0 : z.getD v.val 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [z, v.isLt])]; simp [z]
        simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, false_and,
          Finset.filter_false, Finset.card_empty]
        exact h0
    | succ r ih =>
      intro hr
      obtain ⟨hl1, hl2, hget⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st0 := (List.range r).foldl
        (fun (acc : List ℕ × List ℕ) e =>
          let u := tailL.getD e 0; let w := headL.getD e 0
          (acc.1.set w (acc.1.getD w 0 + 1), acc.2.set u (acc.2.getD u 0 + 1))) (z, z)
      let er : Fin d.m := ⟨r, by omega⟩
      have hu : tailL.getD r 0 = (d.tail er).val := by
        rw [List.getD_eq_getElem _ _ (by simp [tailL]; omega), List.getElem_ofFn]
      have hw : headL.getD r 0 = (d.head er).val := by
        rw [List.getD_eq_getElem _ _ (by simp [headL]; omega), List.getElem_ofFn]
      dsimp only
      rw [hu, hw]
      refine ⟨List.length_set.trans hl1, List.length_set.trans hl2, fun v => ⟨?_, ?_⟩⟩
      · by_cases hv : d.head er = v
        · have hv_lt : v.val < st0.1.length := by rw [hl1]; exact v.isLt
          rw [hv, List.getD_eq_getElem?_getD, List.getElem?_set_self hv_lt, Option.getD_some,
            (hget v).1]
          have hsp : (Finset.univ.filter fun e : Fin d.m => e.val < r + 1 ∧ d.head e = v) =
              insert er (Finset.univ.filter fun e : Fin d.m => e.val < r ∧ d.head e = v) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, er]
            constructor
            · rintro ⟨hlt, hhe⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact Or.inr ⟨hlt', hhe⟩
              · exact Or.inl heq
            · rintro (heq | ⟨hlt, hhe⟩)
              · exact ⟨by omega, by rw [show e = er from Fin.ext heq]; exact congrArg Fin.val hv⟩
              · exact ⟨by omega, hhe⟩
          have hni : er ∉ Finset.univ.filter (fun e : Fin d.m => e.val < r ∧ d.head e = v) := by
            simp [er]
          rw [hsp, Finset.card_insert_of_notMem hni]
        · have hne : (d.head er).val ≠ v.val := fun h => hv (Fin.ext h)
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
            (hget v).1]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hhe⟩; exact ⟨by omega, hhe⟩
          · rintro ⟨hlt, hhe⟩
            refine ⟨?_, hhe⟩
            by_contra hge
            have heval : e.val = r := by omega
            have heq : e = er := Fin.ext heval
            rw [heq] at hhe; exact hv hhe
      · by_cases hv : d.tail er = v
        · have hv_lt : v.val < st0.2.length := by rw [hl2]; exact v.isLt
          rw [hv, List.getD_eq_getElem?_getD, List.getElem?_set_self hv_lt, Option.getD_some,
            (hget v).2]
          have hsp : (Finset.univ.filter fun e : Fin d.m => e.val < r + 1 ∧ d.tail e = v) =
              insert er (Finset.univ.filter fun e : Fin d.m => e.val < r ∧ d.tail e = v) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, er]
            constructor
            · rintro ⟨hlt, hte⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact Or.inr ⟨hlt', hte⟩
              · exact Or.inl heq
            · rintro (heq | ⟨hlt, hte⟩)
              · exact ⟨by omega, by rw [show e = er from Fin.ext heq]; exact congrArg Fin.val hv⟩
              · exact ⟨by omega, hte⟩
          have hni : er ∉ Finset.univ.filter (fun e : Fin d.m => e.val < r ∧ d.tail e = v) := by
            simp [er]
          rw [hsp, Finset.card_insert_of_notMem hni]
        · have hne : (d.tail er).val ≠ v.val := fun h => hv (Fin.ext h)
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
            (hget v).2]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hte⟩; exact ⟨by omega, hte⟩
          · rintro ⟨hlt, hte⟩
            refine ⟨?_, hte⟩
            by_contra hge
            have heval : e.val = r := by omega
            have heq : e = er := Fin.ext heval
            rw [heq] at hte; exact hv hte
  obtain ⟨hl1, hl2, hget⟩ := hrec d.m le_rfl
  refine ⟨hl1, hl2, fun v => ⟨?_, ?_⟩⟩
  · unfold taGraphDegs; rw [(hget v).1]; congr 1; ext e; simp
  · unfold taGraphDegs; rw [(hget v).2]; congr 1; ext e; simp

/-- Per-trial demand & ground-flow arrays `(demPos, demNeg, stUp, stDn)` (all length `n`,
independent of the dyadic scale `j`). -/
abbrev TaTrialArrays := List ℕ × List ℕ × List ℕ × List ℕ

/-- Input to `taPrepTrial`:
`((n, k, demScale), (ePosFlat, eNegFlat, inDeg, outDeg, xiBits))`
where `demScale = M * 2 * ellDen`. -/
abbrev TaPrepTrialIn := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private abbrev GAccCtx := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def taGAccStep (c : GAccCtx) (acc : List ℕ × List ℕ) (idx : ℕ) : List ℕ × List ℕ :=
  let k := c.1.2
  let v := idx / k; let j := idx % k
  let ep := c.2.1.getD idx 0; let en := c.2.2.1.getD idx 0
  let b := c.2.2.2.getD j 0
  if b = 0 then
    (acc.1.set v (acc.1.getD v 0 + en), acc.2.set v (acc.2.getD v 0 + ep))
  else
    (acc.1.set v (acc.1.getD v 0 + ep), acc.2.set v (acc.2.getD v 0 + en))

def taPrepTrial (u : TaPrepTrialIn) : TaTrialArrays :=
  let n := u.1.1; let k := u.1.2.1; let demScale := u.1.2.2
  let ePos := u.2.1; let eNeg := u.2.2.1
  let inDeg := u.2.2.2.1; let outDeg := u.2.2.2.2.1; let xiBits := u.2.2.2.2.2
  let z := (List.range n).map (fun _ => (0 : ℕ))
  let pn := (List.range (n * k)).foldl (taGAccStep ((n * k, k), (ePos, eNeg, xiBits))) (z, z)
  let demPos := (List.range n).map fun v => demScale * (pn.1.getD v 0 - pn.2.getD v 0)
  let demNeg := (List.range n).map fun v => demScale * (pn.2.getD v 0 - pn.1.getD v 0)
  let stUp := (List.range n).map fun v =>
    1 + ((demPos.getD v 0 + outDeg.getD v 0) - (demNeg.getD v 0 + inDeg.getD v 0))
  let stDn := (List.range n).map fun v =>
    1 + ((demNeg.getD v 0 + inDeg.getD v 0) - (demPos.getD v 0 + outDeg.getD v 0))
  (demPos, demNeg, stUp, stDn)

private def taGAccWork (z : GAccCtx × (List ℕ × List ℕ)) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth taGAccWork := by unfold taGAccWork; infer_instance

private noncomputable def taGAccFoldReg :
    VerifiedRegion (fun z : GAccCtx × (List ℕ × List ℕ) =>
      (z.1, (List.range z.1.1.1).foldl (taGAccStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : GAccCtx => c.1.1) taGAccStep,
    taGAccWork, foldPlan_cost (fun c : GAccCtx => c.1.1) taGAccStep)

private abbrev DemBuildCtx := (ℕ × ℕ) × (List ℕ × List ℕ)
private def demPosWord (c : DemBuildCtx) (v : ℕ) : ℕ :=
  c.1.2 * (c.2.1.getD v 0 - c.2.2.getD v 0)
private def demNegWord (c : DemBuildCtx) (v : ℕ) : ℕ :=
  c.1.2 * (c.2.2.getD v 0 - c.2.1.getD v 0)
private def demBuildWork (c : DemBuildCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth demBuildWork := by unfold demBuildWork; infer_instance

private noncomputable def demPosReg :
    VerifiedRegion (fun c : DemBuildCtx => (c, (List.range c.1.1).map (demPosWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DemBuildCtx => c.1.1) demPosWord,
    demBuildWork, fill_cost (fun c : DemBuildCtx => c.1.1) demPosWord)

private noncomputable def demNegReg :
    VerifiedRegion (fun c : DemBuildCtx => (c, (List.range c.1.1).map (demNegWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DemBuildCtx => c.1.1) demNegWord,
    demBuildWork, fill_cost (fun c : DemBuildCtx => c.1.1) demNegWord)

private abbrev StBuildCtx := ℕ × (List ℕ × List ℕ × List ℕ × List ℕ)
private def stUpWord (c : StBuildCtx) (v : ℕ) : ℕ :=
  1 + ((c.2.1.getD v 0 + c.2.2.2.2.getD v 0) - (c.2.2.1.getD v 0 + c.2.2.2.1.getD v 0))
private def stDnWord (c : StBuildCtx) (v : ℕ) : ℕ :=
  1 + ((c.2.2.1.getD v 0 + c.2.2.2.1.getD v 0) - (c.2.1.getD v 0 + c.2.2.2.2.getD v 0))
private def stBuildWork (c : StBuildCtx) : ℕ := 3 * c.1 + 4
private instance : Growth stBuildWork := by unfold stBuildWork; infer_instance

private noncomputable def stUpReg :
    VerifiedRegion (fun c : StBuildCtx => (c, (List.range c.1).map (stUpWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : StBuildCtx => c.1) stUpWord,
    stBuildWork, fill_cost (fun c : StBuildCtx => c.1) stUpWord)

private noncomputable def stDnReg :
    VerifiedRegion (fun c : StBuildCtx => (c, (List.range c.1).map (stDnWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : StBuildCtx => c.1) stDnWord,
    stBuildWork, fill_cost (fun c : StBuildCtx => c.1) stDnWord)

/-- Compiled `O(n · k + n + 1)` region for `taPrepTrial`. -/
noncomputable def taPrepTrialRegion : VerifiedRegion taPrepTrial :=
  ((verified_moving_action (fun u : TaPrepTrialIn => (u.1.1, u)))
    |>.thenDo (mcZerosRegion.first TaPrepTrialIn)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × TaPrepTrialIn => (z.1.1, (z.1.2, z.2))))
    |>.thenDo (mcZerosRegion.first (List ℕ × TaPrepTrialIn))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (List ℕ × TaPrepTrialIn) =>
        let u := z.2.2
        (((((u.1.1 * u.1.2.1, u.1.2.1), (u.2.1, u.2.2.1, u.2.2.2.2.2)) : GAccCtx),
          (z.2.1, z.1.2)),
         ((u.1.1, u.1.2.2), (u.2.2.2.1, u.2.2.2.2.1)))))
    |>.thenDo (taGAccFoldReg.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (GAccCtx × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (List ℕ × List ℕ)) =>
        ((z.2.1, z.1.2), z.2.2)))
    |>.thenDo (demPosReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DemBuildCtx × List ℕ) × (List ℕ × List ℕ) => (z.1.1, (z.1.2, z.2))))
    |>.thenDo (demNegReg.first (List ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (DemBuildCtx × List ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        ((z.1.1.1.1, (z.2.1, z.1.2, z.2.2.1, z.2.2.2)) : StBuildCtx)))
    |>.thenDo stUpReg
    |>.thenDo (stDnReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (StBuildCtx × List ℕ) × List ℕ =>
        (z.1.1.2.1, z.1.1.2.2.1, z.2, z.1.2))))
    |>.congr (fun _ => rfl)

theorem taPrepTrialRegion_cost (u : TaPrepTrialIn) :
    taPrepTrialRegion.plan.cost u ≤ 18 * u.1.1 + 4 * (u.1.1 * u.1.2.1) + 40 := by
  dsimp only [taPrepTrialRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((((((1 + (3 * u.1.1 + 4)) + 1) + (3 * u.1.1 + 4)) + 1) +
    (4 * (u.1.1 * u.1.2.1) + 3)) + 1) + (3 * u.1.1 + 4)) + 1) + (3 * u.1.1 + 4)) + 1) +
    (3 * u.1.1 + 4)) + (3 * u.1.1 + 4)) + 1) ≤ _
  omega

/-- Exact correctness of `taPrepTrial` against `taMinCostData d ξ j`. -/
theorem taPrepTrial_spec (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool) :
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let demScale := M * 2 * d.ellDen
    let degs := taGraphDegs d.n d.m
      (List.ofFn fun e => (d.tail e).val) (List.ofFn fun e => (d.head e).val)
    let xiBits := (List.ofFn ξ).map fun b => if b then (1 : ℕ) else 0
    let tr := taPrepTrial ((d.n, d.k, demScale),
      (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits))
    let mc := taMinCostData d ξ 0
    ∀ v : Fin d.n,
      tr.1.getD v.val 0 = (mc.demand ⟨v.val, by change v.val < d.n + 1; omega⟩).toNat ∧
      tr.2.1.getD v.val 0 = (-(mc.demand ⟨v.val, by change v.val < d.n + 1; omega⟩)).toNat ∧
      tr.2.2.1.getD v.val 0 =
        (mc.start ⟨d.m + v.val, by change d.m + v.val < d.m + 2 * d.n; omega⟩).toNat ∧
      tr.2.2.2.getD v.val 0 =
        (mc.start ⟨d.m + d.n + v.val,
          by change d.m + d.n + v.val < d.m + 2 * d.n; omega⟩).toNat := by
  intro M demScale degs xiBits tr mc
  have hmc_n : mc.n = d.n + 1 := rfl
  have hmc_m : mc.m = d.m + 2 * d.n := rfl
  have hk_pos : 0 < d.k := hd.k_pos
  let z := (List.range d.n).map (fun _ => (0 : ℕ))
  let ctx : GAccCtx := ((d.n * d.k, d.k), (d.embedPosFlat, d.embedNegFlat, xiBits))
  have hfold : ∀ r, r ≤ d.n * d.k →
      let pn := (List.range r).foldl (taGAccStep ctx) (z, z)
      pn.1.length = d.n ∧ pn.2.length = d.n ∧
      ∀ v : Fin d.n,
        (pn.1.getD v.val 0 : ℤ) - (pn.2.getD v.val 0 : ℤ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d.k => v.val * d.k + j.val < r),
            (if ξ j then (1 : ℤ) else -1) * ((d.embedPos v j : ℤ) - (d.embedNeg v j : ℤ)) := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨by simp [z], by simp [z], fun v => ?_⟩
      have h0 : z.getD v.val 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [z, v.isLt])]; simp [z]
      simp only [List.range_zero, List.foldl_nil, h0, Nat.cast_zero, sub_self,
        Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
    | succ r ih =>
      intro hr
      obtain ⟨hl1, hl2, hdiff⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set pn0 := (List.range r).foldl (taGAccStep ctx) (z, z)
      have hv_lt : r / d.k < d.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr (by omega)
      have hj_lt : r % d.k < d.k := Nat.mod_lt r hk_pos
      let vr : Fin d.n := ⟨r / d.k, hv_lt⟩
      let jr : Fin d.k := ⟨r % d.k, hj_lt⟩
      have hr_eq : vr.val * d.k + jr.val = r := by
        dsimp only [vr, jr]; rw [mul_comm]; exact Nat.div_add_mod r d.k
      have hep : d.embedPosFlat.getD r 0 = d.embedPos vr jr := by
        unfold TaRoundData.embedPosFlat
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        exact dif_pos ⟨hv_lt, hj_lt⟩
      have hen : d.embedNegFlat.getD r 0 = d.embedNeg vr jr := by
        unfold TaRoundData.embedNegFlat
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        exact dif_pos ⟨hv_lt, hj_lt⟩
      have hxi : xiBits.getD (r % d.k) 0 = if ξ jr then 1 else 0 := by
        dsimp only [xiBits]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_ofFn]
      unfold taGAccStep; dsimp only [ctx]
      rw [hep, hen, hxi]
      have hlen1 : (if (if ξ jr then (1 : ℕ) else 0) = 0 then
          (pn0.1.set vr.val (pn0.1.getD vr.val 0 + d.embedNeg vr jr),
           pn0.2.set vr.val (pn0.2.getD vr.val 0 + d.embedPos vr jr))
        else
          (pn0.1.set vr.val (pn0.1.getD vr.val 0 + d.embedPos vr jr),
           pn0.2.set vr.val (pn0.2.getD vr.val 0 + d.embedNeg vr jr))).1.length = d.n := by
        cases ξ jr <;> simp [hl1]
      have hlen2 : (if (if ξ jr then (1 : ℕ) else 0) = 0 then
          (pn0.1.set vr.val (pn0.1.getD vr.val 0 + d.embedNeg vr jr),
           pn0.2.set vr.val (pn0.2.getD vr.val 0 + d.embedPos vr jr))
        else
          (pn0.1.set vr.val (pn0.1.getD vr.val 0 + d.embedPos vr jr),
           pn0.2.set vr.val (pn0.2.getD vr.val 0 + d.embedNeg vr jr))).2.length = d.n := by
        cases ξ jr <;> simp [hl2]
      refine ⟨hlen1, hlen2, fun v => ?_⟩
      by_cases hv : v = vr
      · subst hv
        have hsp : (Finset.univ.filter fun j : Fin d.k => vr.val * d.k + j.val < r + 1) =
            insert jr (Finset.univ.filter fun j : Fin d.k => vr.val * d.k + j.val < r) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · intro hlt
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
            · exact Or.inr hlt'
            · left; omega
          · rintro (heq | hlt) <;> omega
        have hni : jr ∉ Finset.univ.filter (fun j : Fin d.k => vr.val * d.k + j.val < r) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsp, Finset.sum_insert hni, ← hdiff vr]
        have hvr_eq : vr.val = r / d.k := rfl
        have hl1' : r / d.k < pn0.1.length := by rw [hl1]; exact hv_lt
        have hl2' : r / d.k < pn0.2.length := by rw [hl2]; exact hv_lt
        cases hξ : ξ jr
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, hvr_eq,
            List.getD_eq_getElem?_getD, List.getElem?_set_self hl1', List.getElem?_set_self hl2',
            Option.getD_some]
          push_cast; ring
        · simp only [↓reduceIte, Nat.one_ne_zero, one_mul, hvr_eq,
            List.getD_eq_getElem?_getD, List.getElem?_set_self hl1', List.getElem?_set_self hl2',
            Option.getD_some]
          push_cast; ring
      · have hne : r / d.k ≠ v.val := fun h => hv (Fin.ext h.symm)
        have hfilt : (Finset.univ.filter fun j : Fin d.k => v.val * d.k + j.val < r + 1) =
            Finset.univ.filter fun j : Fin d.k => v.val * d.k + j.val < r := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hneq : v.val * d.k + j.val ≠ r := by
            intro heq
            have hdiv : (v.val * d.k + j.val) / d.k = v.val := by
              rw [mul_comm v.val d.k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, add_zero]
            have : r / d.k = v.val := heq ▸ hdiv
            exact hne this
          omega
        rw [hfilt, ← hdiff v]
        cases hξ : ξ jr
        · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne hne]
        · simp only [↓reduceIte, Nat.one_ne_zero, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne hne]
  obtain ⟨_, _, hpn_diff⟩ := hfold (d.n * d.k) le_rfl
  obtain ⟨_, _, hdegs⟩ := taGraphDegs_spec d
  intro v
  set pn := (List.range (d.n * d.k)).foldl (taGAccStep ctx) (z, z)
  have hg_eq : (pn.1.getD v.val 0 : ℤ) - (pn.2.getD v.val 0 : ℤ) = taGInt d ξ v := by
    rw [hpn_diff v]
    have hall : (Finset.univ.filter fun j : Fin d.k => v.val * d.k + j.val < d.n * d.k) =
        Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 : (v.val + 1) * d.k ≤ d.n * d.k := Nat.mul_le_mul_right d.k v.isLt
      have h2 : v.val * d.k + d.k = (v.val + 1) * d.k := by ring
      omega
    rw [hall]; rfl
  have hdem_eq : mc.demand ⟨v.val, by omega⟩ = (demScale : ℤ) * taGInt d ξ v := by
    simp only [mc, taMinCostData, v.isLt, ↓reduceDIte, demScale, M]; push_cast; ring
  have hdp : tr.1.getD v.val 0 = (mc.demand ⟨v.val, by omega⟩).toNat := by
    dsimp only [tr, taPrepTrial]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    change demScale * (pn.1.getD v.val 0 - pn.2.getD v.val 0) = _
    rw [hdem_eq, ← hg_eq]
    rcases le_total (pn.2.getD v.val 0) (pn.1.getD v.val 0) with hle | hle
    · have hcast : (demScale : ℤ) * ((pn.1.getD v.val 0 : ℤ) - (pn.2.getD v.val 0 : ℤ)) =
          ((demScale * (pn.1.getD v.val 0 - pn.2.getD v.val 0) : ℕ) : ℤ) := by
        dsimp only [demScale]; push_cast [Nat.cast_sub hle]; ring
      rw [hcast, Int.toNat_natCast]
    · have h0 : pn.1.getD v.val 0 - pn.2.getD v.val 0 = 0 := Nat.sub_eq_zero_of_le hle
      have hnp : (demScale : ℤ) * ((pn.1.getD v.val 0 : ℤ) - (pn.2.getD v.val 0 : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by omega)
      rw [h0, mul_zero, Int.toNat_of_nonpos hnp]
  have hdn : tr.2.1.getD v.val 0 = (-(mc.demand ⟨v.val, by omega⟩)).toNat := by
    dsimp only [tr, taPrepTrial]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    change demScale * (pn.2.getD v.val 0 - pn.1.getD v.val 0) = _
    rw [hdem_eq, ← hg_eq, ← mul_neg, neg_sub]
    rcases le_total (pn.1.getD v.val 0) (pn.2.getD v.val 0) with hle | hle
    · have hcast : (demScale : ℤ) * ((pn.2.getD v.val 0 : ℤ) - (pn.1.getD v.val 0 : ℤ)) =
          ((demScale * (pn.2.getD v.val 0 - pn.1.getD v.val 0) : ℕ) : ℤ) := by
        dsimp only [demScale]; push_cast [Nat.cast_sub hle]; ring
      rw [hcast, Int.toNat_natCast]
    · have h0 : pn.2.getD v.val 0 - pn.1.getD v.val 0 = 0 := Nat.sub_eq_zero_of_le hle
      have hnp : (demScale : ℤ) * ((pn.2.getD v.val 0 : ℤ) - (pn.1.getD v.val 0 : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by omega)
      rw [h0, mul_zero, Int.toNat_of_nonpos hnp]
  have hdp_sub : (tr.1.getD v.val 0 : ℤ) - (tr.2.1.getD v.val 0 : ℤ) =
      mc.demand ⟨v.val, by omega⟩ := by
    rw [hdp, hdn]; omega
  have hdeg_sub : (degs.2.getD v.val 0 : ℤ) - (degs.1.getD v.val 0 : ℤ) =
      -(taGraphNetIn d v) := by
    rw [(hdegs v).1, (hdegs v).2]; unfold taGraphNetIn; ring
  have hup : tr.2.2.1.getD v.val 0 = (mc.start ⟨d.m + v.val, by omega⟩).toNat := by
    have hlt1 : ¬ (d.m + v.val < d.m) := by omega
    have hlt2 : d.m + v.val < d.m + d.n := by omega
    have hsub : d.m + v.val - d.m = v.val := by omega
    have hst : mc.start ⟨d.m + v.val, by omega⟩ =
        1 + max 0 (mc.demand ⟨v.val, by omega⟩ - taGraphNetIn d v) := by
      simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub, Fin.eta, v.isLt]
    rw [hst]
    dsimp only [tr, taPrepTrial]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    change 1 + ((tr.1.getD v.val 0 + degs.2.getD v.val 0) -
      (tr.2.1.getD v.val 0 + degs.1.getD v.val 0)) = _
    omega
  have hdn_st : tr.2.2.2.getD v.val 0 = (mc.start ⟨d.m + d.n + v.val, by omega⟩).toNat := by
    have hlt1 : ¬ (d.m + d.n + v.val < d.m) := by omega
    have hlt2 : ¬ (d.m + d.n + v.val < d.m + d.n) := by omega
    have hsub : d.m + d.n + v.val - (d.m + d.n) = v.val := by omega
    have hst : mc.start ⟨d.m + d.n + v.val, by omega⟩ =
        1 + max 0 (-(mc.demand ⟨v.val, by omega⟩ - taGraphNetIn d v)) := by
      simp only [mc, taMinCostData, hlt1, hlt2, ↓reduceDIte, hsub, Fin.eta, v.isLt]
    rw [hst]
    dsimp only [tr, taPrepTrial]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    change 1 + ((tr.2.1.getD v.val 0 + degs.1.getD v.val 0) -
      (tr.1.getD v.val 0 + degs.2.getD v.val 0)) = _
    omega
  exact ⟨hdp, hdn, hup, hdn_st⟩

/-! ### `O(n + m)` Flat `MinCostInput` Stream Emitter (`taEmitMinCostStreamKeepRegion`) -/

/-- Metadata for emitting `Code.encode (PublicInput.encode (taMinCostInput d hd ξ j hj))`:
`((n, m, U_mc, upper_int), (costScale, pow2j))`. -/
abbrev TaEmitMeta := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)

/-- Input to `taEmitMinCostStream`:
`(meta, (tail, head, ellNum), (demPos, demNeg, stUp, stDn))`. -/
abbrev TaEmitIn := TaEmitMeta × (List ℕ × List ℕ × List ℕ) × TaTrialArrays

/-- Exact length of the flat `MinCostInput` stream for `n_mc = n + 1`, `m_mc = m + 2 * n`. -/
def taMcStreamLen (n m : ℕ) : ℕ := 11 + 12 * (m + 2 * n) + 3 * (n + 1)

/-- Single word at index `idx` of the flat `MinCostInput` stream for `(d, ξ, j)`. -/
def taEmitWord (u : TaEmitIn) (idx : ℕ) : ℕ :=
  let n := u.1.1.1; let m := u.1.1.2.1; let U_mc := u.1.1.2.2.1; let upper_int := u.1.1.2.2.2
  let costScale := u.1.2.1; let pow2j := u.1.2.2
  let tail := u.2.1.1; let head := u.2.1.2.1; let ellNum := u.2.1.2.2
  let demPos := u.2.2.1; let demNeg := u.2.2.2.1
  let stUp := u.2.2.2.2.1; let stDn := u.2.2.2.2.2
  let n_mc := n + 1; let m_mc := m + 2 * n
  let off2 := 9 + 9 * m_mc
  let off3 := off2 + 1 + 3 * n_mc
  if idx = 0 then 4
  else if idx = 1 then 1
  else if idx = 2 then 5
  else if idx = 3 then n_mc
  else if idx = 4 then m_mc
  else if idx = 5 then U_mc
  else if idx = 6 then U_mc / 4
  else if idx = 7 then 1
  else if idx = 8 then m_mc
  else if idx < off2 then
    let k := idx - 9
    let e := k / 9; let c := k % 9
    if c = 0 then 8
    else if c = 1 then
      if e < m then tail.getD e 0
      else if e < m + n then n
      else e - (m + n)
    else if c = 2 then
      if e < m then head.getD e 0
      else if e < m + n then e - m
      else n
    else if c = 3 then 0
    else if c = 4 then 0
    else if c = 5 then upper_int
    else if c = 6 then 0
    else if c = 7 then
      if e < m then 1
      else if e < m + n then stUp.getD (e - m) 0
      else stDn.getD (e - (m + n)) 0
    else 0
  else if idx = off2 then n_mc
  else if idx < off3 then
    let k := idx - (off2 + 1)
    let v := k / 3; let c := k % 3
    if c = 0 then 2
    else if c = 1 then if v < n then demPos.getD v 0 else 0
    else if v < n then demNeg.getD v 0 else 0
  else if idx = off3 then m_mc
  else
    let k := idx - (off3 + 1)
    let e := k / 3; let c := k % 3
    if c = 0 then 2
    else if c = 1 then
      if e < m then
        costScale * pow2j * (ellNum.getD (tail.getD e 0) 0 + ellNum.getD (head.getD e 0) 0)
      else U_mc
    else 0

def taEmitMinCostStream (u : TaEmitIn) : List ℕ :=
  (List.range (taMcStreamLen u.1.1.1 u.1.1.2.1)).map (taEmitWord u)

private def taEmitWork (u : TaEmitIn) : ℕ := 3 * taMcStreamLen u.1.1.1 u.1.1.2.1 + 4
private instance : Growth taEmitWork := by unfold taEmitWork taMcStreamLen; infer_instance

/-- Retaining `O(n + m + 1)` region emitting `taEmitMinCostStream`. -/
noncomputable def taEmitMinCostStreamKeepRegion :
    VerifiedRegion (fun u : TaEmitIn => (u, taEmitMinCostStream u)) :=
  verified_bounded(Algorithm.fillRows (fun u : TaEmitIn => taMcStreamLen u.1.1.1 u.1.1.2.1)
    taEmitWord, taEmitWork,
    fill_cost (fun u : TaEmitIn => taMcStreamLen u.1.1.1 u.1.1.2.1) taEmitWord)

theorem taEmitMinCostStreamKeepRegion_cost (u : TaEmitIn) :
    taEmitMinCostStreamKeepRegion.plan.cost u = 3 * taMcStreamLen u.1.1.1 u.1.1.2.1 + 4 := rfl

/-- Exact stream-encoding identity: `taEmitMinCostStream` equals
`Code.encode (Value := ℕ) (PublicInput.encode (taMinCostInput d hd ξ j hj))`. -/
theorem taEmitMinCostStream_eq (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    let demScale := M * 2 * d.ellDen
    let tailL := List.ofFn fun e => (d.tail e).val
    let headL := List.ofFn fun e => (d.head e).val
    let ellL := List.ofFn d.ellNum
    let degs := taGraphDegs d.n d.m tailL headL
    let xiBits := (List.ofFn ξ).map fun b => if b then (1 : ℕ) else 0
    let tr := taPrepTrial ((d.n, d.k, demScale),
      (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits))
    taEmitMinCostStream (((d.n, d.m, U_mc, upper_int), (costScale, 2 ^ j)),
      (tailL, headL, ellL), tr) =
      Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (taMinCostInput d hd ξ hj)) := by
  intro M U_mc upper_int costScale demScale tailL headL ellL degs xiBits tr
  set mc := taMinCostData d ξ j
  set u : TaEmitIn :=
    (((d.n, d.m, U_mc, upper_int), (costScale, 2 ^ j)), (tailL, headL, ellL), tr)
  have htr := taPrepTrial_spec d hd ξ
  have hlen_edge : ∀ e : Fin mc.m, (mc.edgeRow e).length = 8 := fun e => by
    simp [NetData.edgeRow, NetData.signed]
  have hlen_dem : ∀ v : Fin mc.n, (NetData.signed (mc.demand v)).length = 2 := fun v => by
    simp [NetData.signed]
  have hlen_cost : ∀ e : Fin mc.m, (NetData.signed (mc.cost e)).length = 2 := fun e => by
    simp [NetData.signed]
  let sec0 : List ℕ := [1, 5, mc.n, mc.m, mc.U, mc.eps, mc.delta]
  let sec1 : List ℕ := mc.m :: (List.ofFn mc.edgeRow).flatMap (fun r => r.length :: r)
  let sec2 : List ℕ := mc.n :: (List.ofFn fun v => NetData.signed (mc.demand v)).flatMap
    (fun r => r.length :: r)
  let sec3 : List ℕ := mc.m :: (List.ofFn fun e => NetData.signed (mc.cost e)).flatMap
    (fun r => r.length :: r)
  have henc : Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (taMinCostInput d hd ξ hj)) =
      4 :: (sec0 ++ sec1 ++ sec2 ++ sec3) := by
    change Formalgo.Code.encode (Value := ℕ) mc.sections = _
    rw [MinCostData.sections, NetData.sections, code_encode_sections]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, List.flatMap_cons, List.flatMap_nil, List.length_ofFn, List.append_nil,
      encodeSec, sec0, sec1, sec2, sec3]
  have hl0 : sec0.length = 7 := rfl
  have hl1 : sec1.length = 1 + 9 * mc.m := by
    dsimp only [sec1]; rw [List.length_cons, flatMap_ofFn_uniform_length _ hlen_edge]; ring
  have hl2 : sec2.length = 1 + 3 * mc.n := by
    dsimp only [sec2]; rw [List.length_cons, flatMap_ofFn_uniform_length _ hlen_dem]; ring
  have hl3 : sec3.length = 1 + 3 * mc.m := by
    dsimp only [sec3]; rw [List.length_cons, flatMap_ofFn_uniform_length _ hlen_cost]; ring
  have htot_len : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)).length = taMcStreamLen d.n d.m := by
    simp only [List.length_cons, List.length_append, hl0, hl1, hl2, hl3, taMcStreamLen]
    change 7 + (1 + 9 * (d.m + 2 * d.n)) + (1 + 3 * (d.n + 1)) + (1 + 3 * (d.m + 2 * d.n)) + 1 = _
    omega
  rw [henc]
  apply List.ext_getElem (by
    simp only [taEmitMinCostStream, List.length_map, List.length_range, u]
    exact htot_len.symm)
  intro idx h1 h2
  have hidx_lt : idx < taMcStreamLen d.n d.m := by simpa [taEmitMinCostStream] using h1
  simp only [taEmitMinCostStream, List.getElem_map, List.getElem_range]
  -- Helper: read `(4 :: (sec0 ++ sec1 ++ sec2 ++ sec3))[idx]` via `getD`.
  have hgetR : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3))[idx]'h2 =
      (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)).getD idx 0 :=
    (List.getD_eq_getElem _ _ h2).symm
  rw [hgetR]
  -- Uniform table reader helper: index `i * (w + 1) + 0` is `w`, and `+ 1 + c` is `(f i).getD c 0`.
  have hrow_hdr : ∀ {k w : ℕ} (f : Fin k → List ℕ) (hw : ∀ i, (f i).length = w) (i : Fin k),
      ((List.ofFn f).flatMap (fun r => r.length :: r)).getD (i.val * (w + 1)) 0 = w := by
    intro k w f hw i
    induction k with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      rw [List.ofFn_succ, List.flatMap_cons]
      cases i using Fin.cases with
      | zero => simp [hw 0]
      | succ j =>
        have hlen0 : ((f 0).length :: f 0).length = w + 1 := by simp [hw 0]
        have heq : j.succ.val * (w + 1) = ((f 0).length :: f 0).length + j.val * (w + 1) := by
          rw [hlen0]; simp only [Fin.val_succ]; ring
        rw [heq]
        have hdrop : (((f 0).length :: f 0) ++
            (List.ofFn fun i : Fin k => f i.succ).flatMap (fun r => r.length :: r)).getD
              (((f 0).length :: f 0).length + j.val * (w + 1)) 0 =
            ((List.ofFn fun i : Fin k => f i.succ).flatMap (fun r => r.length :: r)).getD
              (j.val * (w + 1)) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        rw [hdrop]
        exact ih (fun i => f i.succ) (fun i => hw i.succ) j
  have hm_mc : mc.m = d.m + 2 * d.n := rfl
  have hn_mc : mc.n = d.n + 1 := rfl
  let off2 := 9 + 9 * (d.m + 2 * d.n)
  let off3 := off2 + 1 + 3 * (d.n + 1)
  -- Case split across the 4 sections.
  by_cases h0 : idx = 0
  · subst h0; simp [taEmitWord]
  by_cases h01 : idx < 8
  · have hcases : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [taEmitWord, u, sec0, mc, taMinCostData, U_mc]
  by_cases h8 : idx = 8
  · subst h8; simp [taEmitWord, u, sec0, sec1, mc, taMinCostData]
  by_cases hs1 : idx < off2
  · -- Section 1: edge rows (`9 ≤ idx < 9 + 9 * mc.m`).
    let k := idx - 9
    let e := k / 9
    let c := k % 9
    have he_lt : e < mc.m := (Nat.div_lt_iff_lt_mul (by decide : 0 < 9)).mpr (by omega)
    let eF : Fin mc.m := ⟨e, he_lt⟩
    have hk_eq : e * 9 + c = k := by dsimp only [e, c]; rw [mul_comm]; exact Nat.div_add_mod k 9
    have hget_s1 : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)).getD idx 0 =
        ((List.ofFn mc.edgeRow).flatMap (fun r => r.length :: r)).getD k 0 := by
      have hsub : idx = (1 + sec0.length + 1) + k := by omega
      have hrew : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)) =
          ((4 :: sec0) ++ [mc.m]) ++
            (((List.ofFn mc.edgeRow).flatMap (fun r => r.length :: r)) ++ (sec2 ++ sec3)) := by
        simp [sec1, List.append_assoc]
      rw [hrew, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hl0]; omega)]
      have hsub2 : idx - ((4 :: sec0) ++ [mc.m]).length = k := by simp [hl0]; omega
      rw [hsub2, List.getElem?_append_left (by
        rw [flatMap_ofFn_uniform_length _ hlen_edge]; omega), ← List.getD_eq_getElem?_getD]
    rw [hget_s1]
    have hlhs : taEmitWord u idx =
        if c = 0 then 8
        else if c = 1 then
          if e < d.m then tailL.getD e 0
          else if e < d.m + d.n then d.n
          else e - (d.m + d.n)
        else if c = 2 then
          if e < d.m then headL.getD e 0
          else if e < d.m + d.n then e - d.m
          else d.n
        else if c = 3 then 0
        else if c = 4 then 0
        else if c = 5 then upper_int
        else if c = 6 then 0
        else if c = 7 then
          if e < d.m then 1
          else if e < d.m + d.n then tr.2.2.1.getD (e - d.m) 0
          else tr.2.2.2.getD (e - (d.m + d.n)) 0
        else 0 := by
      unfold taEmitWord; dsimp only [u]
      rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h8, if_pos hs1]
    rw [hlhs]
    have hc_lt : c < 9 := Nat.mod_lt k (by decide)
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
    rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8
    · rw [← hk_eq, hc0, add_zero, if_pos rfl]
      exact (hrow_hdr mc.edgeRow hlen_edge eF).symm
    · have hk1 : k = eF.val * (8 + 1) + 1 + 0 := by dsimp only [eF]; omega
      rw [hk1, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 0 (by decide), hc1]
      simp only [Nat.one_ne_zero, ↓reduceIte, NetData.edgeRow, List.cons_append,
        List.getD_cons_zero]
      dsimp only [mc, taMinCostData, eF]
      split_ifs with he1 he2
      · rw [List.getD_eq_getElem _ _ (by simp [tailL, he1]), List.getElem_ofFn]
      · rfl
      · rfl
    · have hk2 : k = eF.val * (8 + 1) + 1 + 1 := by dsimp only [eF]; omega
      rw [hk2, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 1 (by decide), hc2]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, NetData.edgeRow,
        List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
      dsimp only [mc, taMinCostData, eF]
      split_ifs with he1 he2
      · rw [List.getD_eq_getElem _ _ (by simp [headL, he1]), List.getElem_ofFn]
      · rfl
      · rfl
    · have hk3 : k = eF.val * (8 + 1) + 1 + 2 := by dsimp only [eF]; omega
      rw [hk3, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 2 (by decide), hc3]
      simp [NetData.edgeRow, NetData.signed, mc, taMinCostData]
    · have hk4 : k = eF.val * (8 + 1) + 1 + 3 := by dsimp only [eF]; omega
      rw [hk4, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 3 (by decide), hc4]
      simp [NetData.edgeRow, NetData.signed, mc, taMinCostData]
    · have hk5 : k = eF.val * (8 + 1) + 1 + 4 := by dsimp only [eF]; omega
      rw [hk5, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 4 (by decide), hc5]
      simp [NetData.edgeRow, NetData.signed, mc, taMinCostData, upper_int]
    · have hk6 : k = eF.val * (8 + 1) + 1 + 5 := by dsimp only [eF]; omega
      rw [hk6, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 5 (by decide), hc6]
      simp [NetData.edgeRow, NetData.signed, mc, taMinCostData, upper_int]
    · have hk7 : k = eF.val * (8 + 1) + 1 + 6 := by dsimp only [eF]; omega
      rw [hk7, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 6 (by decide), hc7]
      simp only [show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
        show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide,
        show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ↓reduceIte,
        NetData.edgeRow, NetData.signed, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      by_cases he1 : e < d.m
      · rw [if_pos he1]; simp [mc, taMinCostData, eF, he1]
      · rw [if_neg he1]
        by_cases he2 : e < d.m + d.n
        · rw [if_pos he2]
          let vF : Fin d.n := ⟨e - d.m, by omega⟩
          have h1 := (htr vF).2.2.1
          have hst_eq : (taMinCostData d ξ 0).start
              ⟨d.m + vF.val, by change d.m + vF.val < d.m + 2 * d.n; omega⟩ = mc.start eF := by
            have hlt1 : ¬ (d.m + vF.val < d.m) := by omega
            have hlt2 : d.m + vF.val < d.m + d.n := by omega
            have hsub1 : d.m + vF.val - d.m = e - d.m := by dsimp only [vF]; omega
            simp only [mc, taMinCostData, hlt1, hlt2, he1, he2, ↓reduceDIte, eF, hsub1]
          rw [h1, hst_eq]
        · rw [if_neg he2]
          let vF : Fin d.n := ⟨e - (d.m + d.n), by omega⟩
          have h1 := (htr vF).2.2.2
          have hst_eq : (taMinCostData d ξ 0).start
              ⟨d.m + d.n + vF.val, by change d.m + d.n + vF.val < d.m + 2 * d.n; omega⟩ =
              mc.start eF := by
            have hlt1 : ¬ (d.m + d.n + vF.val < d.m) := by omega
            have hlt2 : ¬ (d.m + d.n + vF.val < d.m + d.n) := by omega
            have hsub1 : d.m + d.n + vF.val - (d.m + d.n) = e - (d.m + d.n) := by
              dsimp only [vF]; omega
            simp only [mc, taMinCostData, hlt1, hlt2, he1, he2, ↓reduceDIte, eF, hsub1]
          rw [h1, hst_eq]
    · have hk8 : k = eF.val * (8 + 1) + 1 + 7 := by dsimp only [eF]; omega
      rw [hk8, flatMap_ofFn_uniform_getD mc.edgeRow hlen_edge eF 7 (by decide), hc8]
      simp only [show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide,
        show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 4 by decide,
        show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide,
        ↓reduceIte, NetData.edgeRow, NetData.signed, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      have hst_pos : 0 ≤ mc.start eF := by
        dsimp only [mc, taMinCostData]; split_ifs <;> omega
      omega
  by_cases hoff2 : idx = off2
  · subst hoff2
    have hrew : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)) =
        ((4 :: sec0) ++ sec1) ++ (sec2 ++ sec3) := by simp [List.append_assoc]
    rw [hrew, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [hl0, hl1, off2]; omega)]
    have hsub : off2 - ((4 :: sec0) ++ sec1).length = 0 := by simp [hl0, hl1, off2]; omega
    rw [hsub]
    simp only [sec2, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
    unfold taEmitWord; dsimp only [u]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]
    rfl
  by_cases hs2 : idx < off3
  · -- Section 2: demand rows (`off2 + 1 ≤ idx < off3`).
    let k := idx - (off2 + 1)
    let v := k / 3
    let c := k % 3
    have hv_lt : v < mc.n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
    let vF : Fin mc.n := ⟨v, hv_lt⟩
    have hk_eq : v * 3 + c = k := by dsimp only [v, c]; rw [mul_comm]; exact Nat.div_add_mod k 3
    have hget_s2 : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)).getD idx 0 =
        ((List.ofFn fun w : Fin mc.n => NetData.signed (mc.demand w)).flatMap
          (fun r => r.length :: r)).getD k 0 := by
      have hrew : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)) =
          ((4 :: sec0) ++ sec1 ++ [mc.n]) ++
            (((List.ofFn fun w : Fin mc.n => NetData.signed (mc.demand w)).flatMap
              (fun r => r.length :: r)) ++ sec3) := by
        simp [sec2, List.append_assoc]
      rw [hrew, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hl0, hl1]; omega)]
      have hsub : idx - ((4 :: sec0) ++ sec1 ++ [mc.n]).length = k := by
        simp [hl0, hl1]; omega
      rw [hsub, List.getElem?_append_left (by
        rw [flatMap_ofFn_uniform_length _ hlen_dem]; omega), ← List.getD_eq_getElem?_getD]
    rw [hget_s2]
    have hlhs : taEmitWord u idx =
        if c = 0 then 2
        else if c = 1 then if v < d.n then tr.1.getD v 0 else 0
        else if v < d.n then tr.2.1.getD v 0 else 0 := by
      unfold taEmitWord; dsimp only [u]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg hs1, if_neg hoff2, if_pos hs2]
    rw [hlhs]
    have hc_lt : c < 3 := Nat.mod_lt k (by decide)
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · rw [← hk_eq, hc0, add_zero, if_pos rfl]
      exact (hrow_hdr (fun w : Fin mc.n => NetData.signed (mc.demand w)) hlen_dem vF).symm
    · have hk1 : k = vF.val * (2 + 1) + 1 + 0 := by dsimp only [vF]; omega
      rw [hk1, flatMap_ofFn_uniform_getD _ hlen_dem vF 0 (by decide), hc1]
      simp only [Nat.one_ne_zero, ↓reduceIte, NetData.signed, List.getD_cons_zero]
      by_cases hv : v < d.n
      · rw [if_pos hv]
        have h1 := (htr ⟨v, hv⟩).1
        have hdeq : (taMinCostData d ξ 0).demand ⟨v, by change v < d.n + 1; omega⟩ =
            mc.demand vF := by
          simp [mc, taMinCostData, vF, hv]
        rw [h1, hdeq]
      · rw [if_neg hv]; simp [mc, taMinCostData, vF, hv]
    · have hk2 : k = vF.val * (2 + 1) + 1 + 1 := by dsimp only [vF]; omega
      rw [hk2, flatMap_ofFn_uniform_getD _ hlen_dem vF 1 (by decide), hc2]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, NetData.signed,
        List.getD_cons_succ, List.getD_cons_zero]
      by_cases hv : v < d.n
      · rw [if_pos hv]
        have h1 := (htr ⟨v, hv⟩).2.1
        have hdeq : (taMinCostData d ξ 0).demand ⟨v, by change v < d.n + 1; omega⟩ =
            mc.demand vF := by
          simp [mc, taMinCostData, vF, hv]
        rw [h1, hdeq]
      · rw [if_neg hv]; simp [mc, taMinCostData, vF, hv]
  by_cases hoff3 : idx = off3
  · subst hoff3
    have hrew : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)) =
        ((4 :: sec0) ++ sec1 ++ sec2) ++ sec3 := by simp [List.append_assoc]
    rw [hrew, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [hl0, hl1, hl2, off3, off2]; omega)]
    have hsub : off3 - ((4 :: sec0) ++ sec1 ++ sec2).length = 0 := by
      simp [hl0, hl1, hl2, off3, off2]; omega
    rw [hsub]
    simp only [sec3, List.getElem?_cons_zero, Option.getD_some]
    unfold taEmitWord; dsimp only [u]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg hs1, if_neg hoff2, if_neg hs2, if_pos rfl]
    rfl
  · -- Section 3: cost rows (`off3 + 1 ≤ idx < taMcStreamLen d.n d.m`).
    let k := idx - (off3 + 1)
    let e := k / 3
    let c := k % 3
    have he_lt : e < mc.m := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      (by unfold taMcStreamLen at hidx_lt; omega)
    let eF : Fin mc.m := ⟨e, he_lt⟩
    have hk_eq : e * 3 + c = k := by dsimp only [e, c]; rw [mul_comm]; exact Nat.div_add_mod k 3
    have hget_s3 : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)).getD idx 0 =
        ((List.ofFn fun e' : Fin mc.m => NetData.signed (mc.cost e')).flatMap
          (fun r => r.length :: r)).getD k 0 := by
      have hrew : (4 :: (sec0 ++ sec1 ++ sec2 ++ sec3)) =
          ((4 :: sec0) ++ sec1 ++ sec2 ++ [mc.m]) ++
            ((List.ofFn fun e' : Fin mc.m => NetData.signed (mc.cost e')).flatMap
              (fun r => r.length :: r)) := by
        simp [sec3, List.append_assoc]
      rw [hrew, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hl0, hl1, hl2]; omega)]
      have hsub : idx - ((4 :: sec0) ++ sec1 ++ sec2 ++ [mc.m]).length = k := by
        simp [hl0, hl1, hl2]; omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
    rw [hget_s3]
    have hlhs : taEmitWord u idx =
        if c = 0 then 2
        else if c = 1 then
          if e < d.m then
            costScale * 2 ^ j * (ellL.getD (tailL.getD e 0) 0 + ellL.getD (headL.getD e 0) 0)
          else U_mc
        else 0 := by
      unfold taEmitWord; dsimp only [u]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg hs1, if_neg hoff2, if_neg hs2, if_neg hoff3]
    rw [hlhs]
    have hc_lt : c < 3 := Nat.mod_lt k (by decide)
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · rw [← hk_eq, hc0, add_zero, if_pos rfl]
      exact (hrow_hdr (fun e' : Fin mc.m => NetData.signed (mc.cost e')) hlen_cost eF).symm
    · have hk1 : k = eF.val * (2 + 1) + 1 + 0 := by dsimp only [eF]; omega
      rw [hk1, flatMap_ofFn_uniform_getD _ hlen_cost eF 0 (by decide), hc1]
      simp only [Nat.one_ne_zero, ↓reduceIte, NetData.signed, List.getD_cons_zero]
      by_cases he : e < d.m
      · rw [if_pos he]
        have ht : tailL.getD e 0 = (d.tail ⟨e, he⟩).val := by
          rw [List.getD_eq_getElem _ _ (by simp [tailL, he]), List.getElem_ofFn]
        have hh : headL.getD e 0 = (d.head ⟨e, he⟩).val := by
          rw [List.getD_eq_getElem _ _ (by simp [headL, he]), List.getElem_ofFn]
        rw [ht, hh,
          List.getD_eq_getElem _ _ (by simp [ellL]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [ellL]), List.getElem_ofFn]
        simp only [mc, taMinCostData, eF, he, ↓reduceDIte, costScale, M]
        exact (Int.toNat_natCast _).symm
      · rw [if_neg he]; simp [mc, taMinCostData, eF, he, U_mc]
    · have hk2 : k = eF.val * (2 + 1) + 1 + 1 := by dsimp only [eF]; omega
      rw [hk2, flatMap_ofFn_uniform_getD _ hlen_cost eF 1 (by decide), hc2]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, NetData.signed,
        List.getD_cons_succ, List.getD_cons_zero]
      have hcnn : 0 ≤ mc.cost eF := by dsimp only [mc, taMinCostData]; split_ifs <;> positivity
      omega

/-! ### Section 4c: Exact Integer Score Builder (`taBuildScores`, `taBuildScoresRegion`) -/

/-- Input to `taBuildScores`:
`((n, m, U_mc, costScale, pow2j), (tail, head, ellNum), y)`. -/
abbrev TaBuildScoresIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) × Output

private abbrev ViolFoldCtx :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ))

private def taViolStep (c : ViolFoldCtx) (acc : List ℕ) (e : ℕ) : List ℕ :=
  let U_mc := c.1.2.1; let costScale := c.1.2.2.1
  let pow2j := c.1.2.2.2.1; let D_y := c.1.2.2.2.2
  let tail := c.2.1; let head := c.2.2.1
  let ellNum := c.2.2.2.1; let prices := c.2.2.2.2
  let uV := tail.getD e 0; let wV := head.getD e 0
  let pu := prices.getD uV (0, 0); let pw := prices.getD wV (0, 0)
  let ce := costScale * pow2j * (ellNum.getD uV 0 + ellNum.getD wV 0)
  let ve := (pw.1 + pu.2) * U_mc - ((pw.2 + pu.1) * U_mc + ce * D_y)
  let acc1 := acc.set uV (acc.getD uV 0 + ve)
  acc1.set wV (acc1.getD wV 0 + ve)

private abbrev ScFillCtx :=
  (ℕ × ℕ × ℕ × ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ × List (ℕ × ℕ))

private def taScorePlusWord (c : ScFillCtx) (v : ℕ) : ℕ :=
  let D_y := c.1.2.1; let U_mc := c.1.2.2.1
  let ellCoeff := c.1.2.2.2.1; let p0 := c.1.2.2.2.2
  let ellNum := c.2.1; let vViol := c.2.2.1; let prices := c.2.2.2
  let pv := prices.getD v (0, 0)
  let h01Num :=
    if pv.1 + p0.2 + D_y ≤ pv.2 + p0.1 then 0
    else taMin (2 * D_y) (pv.1 + p0.2 + D_y - (pv.2 + p0.1))
  let yQ := ellCoeff * ellNum.getD v 0 + vViol.getD v 0
  2 * U_mc * h01Num + yQ

private def taScoreMinusWord (c : ScFillCtx) (v : ℕ) : ℕ :=
  let D_y := c.1.2.1; let U_mc := c.1.2.2.1
  let ellCoeff := c.1.2.2.2.1; let p0 := c.1.2.2.2.2
  let ellNum := c.2.1; let vViol := c.2.2.1; let prices := c.2.2.2
  let pv := prices.getD v (0, 0)
  let h01Num :=
    if pv.1 + p0.2 + D_y ≤ pv.2 + p0.1 then 0
    else taMin (2 * D_y) (pv.1 + p0.2 + D_y - (pv.2 + p0.1))
  let yQ := ellCoeff * ellNum.getD v 0 + vViol.getD v 0
  2 * U_mc * (2 * D_y - h01Num) + yQ

private abbrev SmaxCtx := ℕ × List ℕ × List ℕ
private def taSmaxStep (c : SmaxCtx) (acc v : ℕ) : ℕ :=
  taMax acc (taMax (c.2.1.getD v 0) (c.2.2.getD v 0))

/-- Exact integer score builder `(Smax, scorePlus, scoreMinus)` over common denominator
`4 * D_y * U_mc`, computing `h01 + y2 / 2` and `(1 - h01) + y2 / 2` with zero rounding error. -/
def taBuildScores (u : TaBuildScoresIn) : ℕ × List ℕ × List ℕ :=
  let n := u.1.1; let m := u.1.2.1; let U_mc := u.1.2.2.1
  let costScale := u.1.2.2.2.1; let pow2j := u.1.2.2.2.2
  let tail := u.2.1.1; let head := u.2.1.2.1; let ellNum := u.2.1.2.2
  let y := u.2.2
  let D_y := taMax 1 y.2.1
  let prices := y.2.2.2
  let p0 := prices.getD n (0, 0)
  let z := (List.range n).map (fun _ => (0 : ℕ))
  let vCtx : ViolFoldCtx := ((m, U_mc, costScale, pow2j, D_y), (tail, head, ellNum, prices))
  let vViol := (List.range m).foldl (taViolStep vCtx) z
  let scCtx : ScFillCtx :=
    ((n, D_y, U_mc, 2 * costScale * pow2j * D_y, p0), (ellNum, vViol, prices))
  let scP := (List.range n).map (taScorePlusWord scCtx)
  let scM := (List.range n).map (taScoreMinusWord scCtx)
  let Smax := (List.range n).foldl (taSmaxStep (n, scP, scM)) 0
  (Smax, scP, scM)

private def taZeroFillWork (n : ℕ) : ℕ := 3 * n + 4
private def taViolFoldWork (z : ViolFoldCtx × List ℕ) : ℕ := 4 * z.1.1.1 + 3
private def taScFillWork (c : ScFillCtx) : ℕ := 3 * c.1.1 + 4
private def taSmaxWork (z : SmaxCtx × ℕ) : ℕ := 4 * z.1.1 + 3

private instance : Growth taZeroFillWork := by unfold taZeroFillWork; infer_instance
private instance : Growth taViolFoldWork := by unfold taViolFoldWork; infer_instance
private instance : Growth taScFillWork := by unfold taScFillWork; infer_instance
private instance : Growth taSmaxWork := by unfold taSmaxWork; infer_instance

private noncomputable def taZeroFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (fun _ => (0 : ℕ)))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) (fun _ _ => (0 : ℕ)),
    taZeroFillWork, fill_cost (fun n : ℕ => n) (fun _ _ => (0 : ℕ)))

private noncomputable def taViolFoldReg :
    VerifiedRegion (fun z : ViolFoldCtx × List ℕ =>
      (z.1, (List.range z.1.1.1).foldl (taViolStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : ViolFoldCtx => c.1.1) taViolStep,
    taViolFoldWork, foldPlan_cost (fun c : ViolFoldCtx => c.1.1) taViolStep)

private noncomputable def taScPlusReg :
    VerifiedRegion (fun c : ScFillCtx => (c, (List.range c.1.1).map (taScorePlusWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ScFillCtx => c.1.1) taScorePlusWord,
    taScFillWork, fill_cost (fun c : ScFillCtx => c.1.1) taScorePlusWord)

private noncomputable def taScMinusReg :
    VerifiedRegion (fun c : ScFillCtx => (c, (List.range c.1.1).map (taScoreMinusWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ScFillCtx => c.1.1) taScoreMinusWord,
    taScFillWork, fill_cost (fun c : ScFillCtx => c.1.1) taScoreMinusWord)

private noncomputable def taSmaxFoldReg :
    VerifiedRegion (fun z : SmaxCtx × ℕ =>
      (z.1, (List.range z.1.1).foldl (taSmaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : SmaxCtx => c.1) taSmaxStep,
    taSmaxWork, foldPlan_cost (fun c : SmaxCtx => c.1) taSmaxStep)

/-- Compiled `O(n + m + 1)` region computing `taBuildScores`. -/
noncomputable def taBuildScoresRegion : VerifiedRegion taBuildScores :=
  (verified_moving_action (fun u : TaBuildScoresIn => (u.1.1, u))
    |>.thenDo (taZeroFillReg.first TaBuildScoresIn)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × TaBuildScoresIn =>
        let n := z.1.1; let z0 := z.1.2; let u := z.2
        let m := u.1.2.1; let U_mc := u.1.2.2.1
        let costScale := u.1.2.2.2.1; let pow2j := u.1.2.2.2.2
        let D_y := taMax 1 u.2.2.2.1
        let prices := u.2.2.2.2.2
        (((((m, U_mc, costScale, pow2j, D_y),
           (u.2.1.1, u.2.1.2.1, u.2.1.2.2, prices)) : ViolFoldCtx), z0),
         n)))
    |>.thenDo (taViolFoldReg.first ℕ)
    |>.thenDo (verified_moving_action
      (fun z : (ViolFoldCtx × List ℕ) × ℕ =>
        let c := z.1.1; let vViol := z.1.2; let n := z.2
        let U_mc := c.1.2.1; let costScale := c.1.2.2.1
        let pow2j := c.1.2.2.2.1; let D_y := c.1.2.2.2.2
        let ellNum := c.2.2.2.1; let prices := c.2.2.2.2
        let p0 := prices.getD n (0, 0)
        (((n, D_y, U_mc, 2 * costScale * pow2j * D_y, p0), (ellNum, vViol, prices)) : ScFillCtx)))
    |>.thenDo taScPlusReg
    |>.thenDo (taScMinusReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ScFillCtx × List ℕ) × List ℕ =>
        let n := z.1.1.1.1; let scM := z.1.2; let scP := z.2
        (((n, scP, scM) : SmaxCtx), (0 : ℕ))))
    |>.thenDo taSmaxFoldReg
    |>.thenDo (verified_moving_action
      (fun z : SmaxCtx × ℕ => (z.2, z.1.2.1, z.1.2.2))))
    |>.congr (fun _ => rfl)

theorem taBuildScoresRegion_cost (u : TaBuildScoresIn) :
    taBuildScoresRegion.plan.cost u ≤ 15 * u.1.1 + 5 * u.1.2.1 + 30 := by
  dsimp only [taBuildScoresRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((1 + (3 * u.1.1 + 4)) + 1) + (4 * u.1.2.1 + 3)) + 1) +
    (3 * u.1.1 + 4)) + (3 * u.1.1 + 4)) + 1) + (4 * u.1.1 + 3)) + 1) ≤ _
  omega

/-- Unconditional entry-size extraction from `inputMetric (y : Output)`:
`y.2.1 ≤ inputMetric y` and every price pair entry is `≤ inputMetric y`. -/
private theorem output_entries_le_inputMetric (y : Output) :
    y.2.1 ≤ inputMetric y ∧
    ∀ v : ℕ, (y.2.2.2.getD v (0, 0)).1 ≤ inputMetric y ∧
      (y.2.2.2.getD v (0, 0)).2 ≤ inputMetric y := by
  rcases y with ⟨flag, D, fl, pr⟩
  constructor
  · have h1 : D ≤ inputMetric D := by
      rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; exact le_max_right 1 D
    have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le D (fl, pr)
    have h3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le flag (D, fl, pr)
    exact (h1.trans h2).trans h3
  · intro v; dsimp only
    by_cases hv : v < pr.length
    · rw [List.getD_eq_getElem _ _ hv]
      have h1 := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_pair_le_inputMetric
        (List.getElem_mem hv)
      have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le fl pr
      have h3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le D (fl, pr)
      have h4 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le flag (D, fl, pr)
      exact ⟨((h1.1.trans h2).trans h3).trans h4, ((h1.2.trans h2).trans h3).trans h4⟩
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Unconditional polynomial upper bound on `Smax := (taBuildScores u).1` in terms of
`inputMetric y` and the problem parameters (used in the near-linear cost proof). -/
theorem taBuildScores_Smax_le (n m U_mc costScale pow2j U_ell : ℕ)
    (tail head ellNum : List ℕ) (y : Output)
    (hell : ∀ v, ellNum.getD v 0 ≤ U_ell) :
    let sc := taBuildScores ((n, m, U_mc, costScale, pow2j), (tail, head, ellNum), y)
    sc.1 ≤ 4 * U_mc * (inputMetric y + 1) +
      2 * costScale * pow2j * (inputMetric y + 1) * U_ell +
      4 * m * (inputMetric y + 1) * U_mc := by
  intro sc
  set M_y := inputMetric y
  have hmet := output_entries_le_inputMetric y
  have hD_le : taMax 1 y.2.1 ≤ M_y + 1 := by rw [taMax_eq]; omega
  set D_y := taMax 1 y.2.1
  set vCtx : ViolFoldCtx := ((m, U_mc, costScale, pow2j, D_y), (tail, head, ellNum, y.2.2.2))
  set z0 := (List.range n).map (fun _ => (0 : ℕ))
  have hve_le : ∀ e : ℕ,
      ((y.2.2.2.getD (head.getD e 0) (0, 0)).1 + (y.2.2.2.getD (tail.getD e 0) (0, 0)).2) * U_mc -
        (((y.2.2.2.getD (head.getD e 0) (0, 0)).2 + (y.2.2.2.getD (tail.getD e 0) (0, 0)).1) *
          U_mc +
          costScale * pow2j * (ellNum.getD (tail.getD e 0) 0 + ellNum.getD (head.getD e 0) 0) *
            D_y) ≤ 2 * (M_y + 1) * U_mc := by
    intro e
    have h1 := (hmet.2 (head.getD e 0)).1
    have h2 := (hmet.2 (tail.getD e 0)).2
    have hsum : (y.2.2.2.getD (head.getD e 0) (0, 0)).1 +
        (y.2.2.2.getD (tail.getD e 0) (0, 0)).2 ≤ 2 * (M_y + 1) := by omega
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right U_mc hsum)
  have hvViol_le : ∀ r : ℕ, ∀ v : ℕ,
      ((List.range r).foldl (taViolStep vCtx) z0).getD v 0 ≤ 4 * r * (M_y + 1) * U_mc := by
    intro r
    induction r with
    | zero =>
      intro v
      simp only [List.range_zero, List.foldl_nil, z0]
      by_cases hv : v < n
      · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map]
        exact Nat.zero_le _
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
    | succ r ih =>
      intro v
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (taViolStep vCtx) z0
      have hset_le : ∀ (l : List ℕ) (idx val k : ℕ),
          l.getD k 0 ≤ 4 * r * (M_y + 1) * U_mc →
          val ≤ 4 * r * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc →
          (l.set idx val).getD k 0 ≤ 4 * r * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc := by
        intro l idx val k hlk hval
        by_cases hki : k = idx
        · subst hki
          by_cases hk : k < l.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]; exact hval
          · rw [List.getD_eq_default _ _ (by rw [List.length_set]; omega)]; exact Nat.zero_le _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki),
            ← List.getD_eq_getElem?_getD]
          omega
      unfold taViolStep; dsimp only [vCtx]
      set ve := ((y.2.2.2.getD (head.getD r 0) (0, 0)).1 +
        (y.2.2.2.getD (tail.getD r 0) (0, 0)).2) * U_mc -
        (((y.2.2.2.getD (head.getD r 0) (0, 0)).2 +
          (y.2.2.2.getD (tail.getD r 0) (0, 0)).1) * U_mc +
          costScale * pow2j * (ellNum.getD (tail.getD r 0) 0 +
            ellNum.getD (head.getD r 0) 0) * D_y)
      have hve : ve ≤ 2 * (M_y + 1) * U_mc := hve_le r
      set acc1 := acc.set (tail.getD r 0) (acc.getD (tail.getD r 0) 0 + ve)
      have hacc1 : ∀ k, acc1.getD k 0 ≤ 4 * r * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc := fun k =>
        hset_le acc (tail.getD r 0) _ k (ih k) (by have := ih (tail.getD r 0); omega)
      have hacc2 : (acc1.set (head.getD r 0) (acc1.getD (head.getD r 0) 0 + ve)).getD v 0 ≤
          4 * r * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc := by
        by_cases hvi : v = head.getD r 0
        · rw [hvi]
          by_cases hv : head.getD r 0 < acc1.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hv, Option.getD_some]
            have := hacc1 (head.getD r 0); omega
          · rw [List.getD_eq_default _ _ (by rw [List.length_set]; omega)]; exact Nat.zero_le _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hvi),
            ← List.getD_eq_getElem?_getD]
          have := hacc1 v; omega
      have hmul : 4 * (r + 1) * (M_y + 1) * U_mc =
          4 * r * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc + 2 * (M_y + 1) * U_mc := by ring
      omega
  set vViol := (List.range m).foldl (taViolStep vCtx) z0
  set p0 := y.2.2.2.getD n (0, 0)
  set scCtx : ScFillCtx :=
    ((n, D_y, U_mc, 2 * costScale * pow2j * D_y, p0), (ellNum, vViol, y.2.2.2))
  set B := 4 * U_mc * (M_y + 1) + 2 * costScale * pow2j * (M_y + 1) * U_ell +
    4 * m * (M_y + 1) * U_mc
  have hword_le : ∀ v : ℕ, taScorePlusWord scCtx v ≤ B ∧ taScoreMinusWord scCtx v ≤ B := by
    intro v
    have hyQ : 2 * costScale * pow2j * D_y * ellNum.getD v 0 + vViol.getD v 0 ≤
        2 * costScale * pow2j * (M_y + 1) * U_ell + 4 * m * (M_y + 1) * U_mc := by
      have h1 : 2 * costScale * pow2j * D_y * ellNum.getD v 0 ≤
          2 * costScale * pow2j * (M_y + 1) * U_ell :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hD_le) (hell v)
      have h2 : vViol.getD v 0 ≤ 4 * m * (M_y + 1) * U_mc := hvViol_le m v
      omega
    have hh01_le : (if (y.2.2.2.getD v (0, 0)).1 + p0.2 + D_y ≤
          (y.2.2.2.getD v (0, 0)).2 + p0.1 then 0
        else taMin (2 * D_y) ((y.2.2.2.getD v (0, 0)).1 + p0.2 + D_y -
          ((y.2.2.2.getD v (0, 0)).2 + p0.1))) ≤ 2 * D_y := by
      split_ifs
      · exact Nat.zero_le _
      · rw [taMin_eq]; exact min_le_left _ _
    have h4U : 2 * U_mc * (2 * D_y) ≤ 4 * U_mc * (M_y + 1) := by
      calc 2 * U_mc * (2 * D_y) = 4 * U_mc * D_y := by ring
        _ ≤ 4 * U_mc * (M_y + 1) := Nat.mul_le_mul_left _ hD_le
    constructor
    · unfold taScorePlusWord; dsimp only [scCtx]
      have h1 := Nat.mul_le_mul_left (2 * U_mc) hh01_le
      omega
    · unfold taScoreMinusWord; dsimp only [scCtx]
      have h1 : ∀ t, 2 * U_mc * (2 * D_y - t) ≤ 2 * U_mc * (2 * D_y) := fun t =>
        Nat.mul_le_mul_left _ (Nat.sub_le _ t)
      have := h1 (if (y.2.2.2.getD v (0, 0)).1 + p0.2 + D_y ≤ (y.2.2.2.getD v (0, 0)).2 + p0.1
        then 0 else taMin (2 * D_y)
          ((y.2.2.2.getD v (0, 0)).1 + p0.2 + D_y - ((y.2.2.2.getD v (0, 0)).2 + p0.1)))
      omega
  have hfold_ub : ∀ r : ℕ, r ≤ n →
      (List.range r).foldl (taSmaxStep (n, (List.range n).map (taScorePlusWord scCtx),
        (List.range n).map (taScoreMinusWord scCtx))) 0 ≤ B := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold taSmaxStep; rw [taMax_eq, taMax_eq]
      refine max_le (ih (by omega)) (max_le ?_ ?_)
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        exact (hword_le r).1
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        exact (hword_le r).2
  exact hfold_ub n le_rfl

/-- Exact mathematical specification of `taBuildScores` on a dual-accepted `MinCostInput` output
`y : Output`:
1. `scP[v], scM[v] ≤ Smax` for all `v : Fin d.n`.
2. `yR v := 2^j * d.ellReal v + vViolR v ≥ 0` satisfies `IsEdgeVertexLip d.toSimpleGraph yR h`
   and `∑ v, yR v ≤ 2^j * ∑ v, d.ellReal v + 2 * ∑ e, viol e`.
3. `(scP[v] : ℝ) / (4 * D_y * U_mc) = h01 v + (yR v / 2) / 2` and
   `(scM[v] : ℝ) / (4 * D_y * U_mc) = (1 - h01 v) + (yR v / 2) / 2` EXACTLY! -/
theorem taBuildScores_spec (d : TaRoundData) (hd : d.Valid) (ξ : Fin d.k → Bool)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n))
    (y : Output) (hy : MinCostInput.acceptsDual (taMinCostInput d hd ξ hj) y) :
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    let mc := taMinCostInput d hd ξ hj
    let sc := taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ j),
      (List.ofFn (fun e => (d.tail e).val), List.ofFn (fun e => (d.head e).val),
        List.ofFn d.ellNum), y)
    let D_y : ℕ := y.2.1
    let p0 : ℝ := y.price (⟨d.n, by change d.n < d.n + 1; omega⟩ : Fin mc.1.n)
    let h : Fin d.n → ℝ := fun v =>
      max (-1) (min 1 (y.price (⟨v.val, by change v.val < d.n + 1; omega⟩ : Fin mc.1.n) - p0))
    let h01 : Fin d.n → ℝ := fun v => (h v + 1) / 2
    let viol : Fin mc.1.m → ℝ := fun e =>
      max 0 (y.price (mc.1.head e) - y.price (mc.1.tail e) - (mc.1.cost e : ℝ) / mc.1.U)
    let vViolR : Fin d.n → ℝ := fun v =>
      (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => d.tail e = v),
        viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) +
      (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => d.head e = v),
        viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩)
    let yR : Fin d.n → ℝ := fun v => (2 : ℝ) ^ j * d.ellReal v + vViolR v
    (0 : ℝ) < 4 * (D_y : ℝ) * (U_mc : ℝ) ∧
    (∀ v : Fin d.n, sc.2.1.getD v.val 0 ≤ sc.1 ∧ sc.2.2.getD v.val 0 ≤ sc.1) ∧
    (∀ v : Fin d.n, 0 ≤ yR v) ∧
    IsEdgeVertexLip d.toSimpleGraph yR h ∧
    ∑ v : Fin d.n, yR v ≤
      (2 : ℝ) ^ j * ∑ v : Fin d.n, d.ellReal v + 2 * ∑ e : Fin mc.1.m, viol e ∧
    (∀ v : Fin d.n,
      (sc.2.1.getD v.val 0 : ℝ) / (4 * (D_y : ℝ) * (U_mc : ℝ)) = h01 v + (yR v / 2) / 2 ∧
      (sc.2.2.getD v.val 0 : ℝ) / (4 * (D_y : ℝ) * (U_mc : ℝ)) = (1 - h01 v) + (yR v / 2) / 2) := by
  classical
  intro M U_mc costScale mc sc D_y p0 h h01 viol vViolR yR
  have hDy_pos : 0 < D_y := hy.1
  have hDy_eq : taMax 1 y.2.1 = D_y := by rw [taMax_eq]; dsimp only [D_y]; omega
  have hDy_posR : (0 : ℝ) < (D_y : ℝ) := by exact_mod_cast hDy_pos
  have hn2 := hd.n_ge_two; have heD1 := hd.embedDen_pos; have hlD1 := hd.ellDen_pos
  have hM_pos : 0 < M := by dsimp only [M, taMScale]; omega
  have hU_pos : 0 < U_mc := by
    change 0 < M * (2 * d.n * d.embedDen * d.ellDen)
    exact Nat.mul_pos hM_pos (Nat.mul_pos (Nat.mul_pos (by omega) heD1) hlD1)
  have hU_posR : (0 : ℝ) < (U_mc : ℝ) := by exact_mod_cast hU_pos
  have hden_pos : (0 : ℝ) < 4 * (D_y : ℝ) * (U_mc : ℝ) := by positivity
  set tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
  set headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
  set ellL := List.ofFn d.ellNum
  set z0 := (List.range d.n).map (fun _ => (0 : ℕ))
  set vCtx : ViolFoldCtx := ((d.m, U_mc, costScale, 2 ^ j, D_y), (tailL, headL, ellL, y.2.2.2))
  set vViol := (List.range d.m).foldl (taViolStep vCtx) z0
  set p0P := y.2.2.2.getD d.n (0, 0)
  set scCtx : ScFillCtx :=
    ((d.n, D_y, U_mc, 2 * costScale * 2 ^ j * D_y, p0P), (ellL, vViol, y.2.2.2))
  have hviol_nn : ∀ e : Fin mc.1.m, 0 ≤ viol e := fun _ => le_max_left _ _
  -- Step 1: Exact value of each edge violation term `ve(e)`.
  have hve_real : ∀ e : Fin d.m,
      let uV := d.tail e; let wV := d.head e
      let pu := y.2.2.2.getD uV.val (0, 0); let pw := y.2.2.2.getD wV.val (0, 0)
      let ce := costScale * 2 ^ j * (d.ellNum uV + d.ellNum wV)
      let ve := (pw.1 + pu.2) * U_mc - ((pw.2 + pu.1) * U_mc + ce * D_y)
      (ve : ℝ) = (D_y : ℝ) * (U_mc : ℝ) *
        viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ := by
    intro e uV wV pu pw ce ve
    have hmc_t : mc.1.tail ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ =
        ⟨uV.val, by change uV.val < d.n + 1; omega⟩ := by
      apply Fin.ext; simp [mc, taMinCostInput, taMinCostData, e.isLt, uV]
    have hmc_h : mc.1.head ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ =
        ⟨wV.val, by change wV.val < d.n + 1; omega⟩ := by
      apply Fin.ext; simp [mc, taMinCostInput, taMinCostData, e.isLt, wV]
    have hmc_c : (mc.1.cost ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ : ℝ) = (ce : ℝ) := by
      simp only [mc, taMinCostInput, taMinCostData, e.isLt, ↓reduceDIte, ce, costScale, M, uV, wV]
      push_cast; rfl
    have hmc_U : (mc.1.U : ℝ) = (U_mc : ℝ) := rfl
    have hdiff : (D_y : ℝ) * (U_mc : ℝ) *
        (y.price (mc.1.head ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) -
         y.price (mc.1.tail ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) -
         (mc.1.cost ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ : ℝ) / mc.1.U) =
        (((pw.1 + pu.2) * U_mc : ℕ) : ℝ) - (((pw.2 + pu.1) * U_mc + ce * D_y : ℕ) : ℝ) := by
      rw [hmc_h, hmc_t, hmc_c, hmc_U]
      unfold Output.price readNumber
      change (D_y : ℝ) * (U_mc : ℝ) *
        (((pw.1 : ℝ) - (pw.2 : ℝ)) / (D_y : ℝ) -
         ((pu.1 : ℝ) - (pu.2 : ℝ)) / (D_y : ℝ) - (ce : ℝ) / (U_mc : ℝ)) = _
      push_cast
      field_simp [ne_of_gt hDy_posR, ne_of_gt hU_posR]
      ring
    dsimp only [viol]
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, hdiff]
    rcases le_total ((pw.2 + pu.1) * U_mc + ce * D_y) ((pw.1 + pu.2) * U_mc) with hle | hle
    · have hleR : (((pw.2 + pu.1) * U_mc + ce * D_y : ℕ) : ℝ) ≤
          (((pw.1 + pu.2) * U_mc : ℕ) : ℝ) := by exact_mod_cast hle
      rw [max_eq_right (by linarith), ← Nat.cast_sub hle]
    · have hleR : (((pw.1 + pu.2) * U_mc : ℕ) : ℝ) ≤
          (((pw.2 + pu.1) * U_mc + ce * D_y : ℕ) : ℝ) := by exact_mod_cast hle
      have h0 : ve = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, Nat.cast_zero, max_eq_left (by linarith)]
  -- Step 2: Fold invariant for `vViol`: `vViol[v] = D_y * U_mc * vViolR v`.
  have hvViol_eq : ∀ r : ℕ, r ≤ d.m →
      let st := (List.range r).foldl (taViolStep vCtx) z0
      st.length = d.n ∧
      ∀ v : Fin d.n, (st.getD v.val 0 : ℝ) = (D_y : ℝ) * (U_mc : ℝ) *
        ((∑ e ∈ Finset.univ.filter (fun e : Fin d.m => e.val < r ∧ d.tail e = v),
          viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) +
         (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => e.val < r ∧ d.head e = v),
          viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp [z0], fun v => ?_⟩
      simp only [List.range_zero, List.foldl_nil, z0]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map]
      simp
    | succ r ih =>
      intro hr
      obtain ⟨hlen, hget⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st0 := (List.range r).foldl (taViolStep vCtx) z0
      let er : Fin d.m := ⟨r, hr⟩
      have ht : tailL.getD r 0 = (d.tail er).val := by
        rw [List.getD_eq_getElem _ _ (by simp [tailL]; omega), List.getElem_ofFn]
      have hh : headL.getD r 0 = (d.head er).val := by
        rw [List.getD_eq_getElem _ _ (by simp [headL]; omega), List.getElem_ofFn]
      have hell_t : ellL.getD (d.tail er).val 0 = d.ellNum (d.tail er) := by
        rw [List.getD_eq_getElem _ _ (by simp [ellL]), List.getElem_ofFn]
      have hell_h : ellL.getD (d.head er).val 0 = d.ellNum (d.head er) := by
        rw [List.getD_eq_getElem _ _ (by simp [ellL]), List.getElem_ofFn]
      have hne_th : (d.tail er).val ≠ (d.head er).val := fun h => hd.no_loops er (Fin.ext h)
      unfold taViolStep; dsimp only [vCtx]
      rw [ht, hh, hell_t, hell_h]
      set ve := ((y.2.2.2.getD (d.head er).val (0, 0)).1 +
        (y.2.2.2.getD (d.tail er).val (0, 0)).2) * U_mc -
        (((y.2.2.2.getD (d.head er).val (0, 0)).2 +
          (y.2.2.2.getD (d.tail er).val (0, 0)).1) * U_mc +
          costScale * 2 ^ j * (d.ellNum (d.tail er) + d.ellNum (d.head er)) * D_y)
      have hveR : (ve : ℝ) = (D_y : ℝ) * (U_mc : ℝ) *
          viol ⟨er.val, by change er.val < d.m + 2 * d.n; omega⟩ := hve_real er
      refine ⟨by simp [hlen], fun v => ?_⟩
      have hfilter_step : ∀ (f : Fin d.m → Fin d.n),
          (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => e.val < r + 1 ∧ f e = v),
            viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) =
          (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => e.val < r ∧ f e = v),
            viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) +
          (if f er = v then viol ⟨er.val, by change er.val < d.m + 2 * d.n; omega⟩ else 0) := by
        intro f
        by_cases hf : f er = v
        · rw [if_pos hf]
          have hsp : (Finset.univ.filter fun e : Fin d.m => e.val < r + 1 ∧ f e = v) =
              insert er (Finset.univ.filter fun e : Fin d.m => e.val < r ∧ f e = v) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, er]
            constructor
            · rintro ⟨hlt, hfe⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact Or.inr ⟨hlt', hfe⟩
              · exact Or.inl heq
            · rintro (heq | ⟨hlt, hfe⟩)
              · exact ⟨by omega, by rw [show e = er from Fin.ext heq]; exact congrArg Fin.val hf⟩
              · exact ⟨by omega, hfe⟩
          have hni : er ∉ Finset.univ.filter (fun e : Fin d.m => e.val < r ∧ f e = v) := by
            simp [er]
          rw [hsp, Finset.sum_insert hni, add_comm]
        · rw [if_neg hf, add_zero]
          congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hfe⟩
            refine ⟨?_, hfe⟩
            by_contra hge
            have heq : e = er := Fin.ext (by dsimp only [er]; omega)
            rw [heq] at hfe; exact hf hfe
          · rintro ⟨hlt, hfe⟩; exact ⟨by omega, hfe⟩
      rw [hfilter_step d.tail, hfilter_step d.head]
      set st1 := st0.set (d.tail er).val (st0.getD (d.tail er).val 0 + ve)
      have hst1_len : st1.length = d.n := by simp [st1, hlen]
      by_cases hvt : d.tail er = v
      · have hvh : d.head er ≠ v := fun h => hd.no_loops er (hvt.trans h.symm)
        have hne_hv : (d.head er).val ≠ v.val := fun h => hvh (Fin.ext h)
        rw [if_pos hvt, if_neg hvh, add_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_hv, ← List.getD_eq_getElem?_getD]
        dsimp only [st1]
        rw [hvt, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hlen]; exact v.isLt),
          Option.getD_some, Nat.cast_add, hget v, hveR]
        ring
      · by_cases hvh : d.head er = v
        · have hne_tv : (d.tail er).val ≠ v.val := fun h => hvt (Fin.ext h)
          rw [if_neg hvt, if_pos hvh, add_zero]
          rw [hvh, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by rw [hst1_len]; exact v.isLt), Option.getD_some]
          dsimp only [st1]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_tv, ← List.getD_eq_getElem?_getD,
            Nat.cast_add, hget v, hveR]
          ring
        · have hne_tv : (d.tail er).val ≠ v.val := fun h => hvt (Fin.ext h)
          have hne_hv : (d.head er).val ≠ v.val := fun h => hvh (Fin.ext h)
          rw [if_neg hvt, if_neg hvh, add_zero, add_zero]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_hv, ← List.getD_eq_getElem?_getD]
          dsimp only [st1]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_tv, ← List.getD_eq_getElem?_getD,
            hget v]
  have hvViol_fin : ∀ v : Fin d.n,
      (vViol.getD v.val 0 : ℝ) = (D_y : ℝ) * (U_mc : ℝ) * vViolR v := by
    intro v
    have h1 := (hvViol_eq d.m le_rfl).2 v
    dsimp only [vViol, vViolR]
    rw [h1]; congr 1; congr 1
    · congr 1; ext e; simp
    · congr 1; ext e; simp
  -- Step 3: `yR ≥ 0`, `IsEdgeVertexLip`, and `∑ yR ≤ 2^j ∑ ℓ + 2 ∑ viol`.
  have hyR_nn : ∀ v : Fin d.n, 0 ≤ yR v := fun v =>
    add_nonneg (mul_nonneg (by positivity) (TaRoundData.Valid.ellReal_nonneg d hd v))
      (add_nonneg (Finset.sum_nonneg fun _ _ => hviol_nn _)
        (Finset.sum_nonneg fun _ _ => hviol_nn _))
  have hLip : IsEdgeVertexLip d.toSimpleGraph yR h := by
    have hG_inst := taMinCostInput_isGrounded d hd ξ hj
    have hU_ge : ∑ v : Fin d.n, (unifProbMeasure d.n (by omega)) v *
        |roundRadDot ξ (d.toEmbedding v)| ≤
        (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) := by
      have h1 : ∀ v : Fin d.n, |roundRadDot ξ (d.toEmbedding v)| ≤ (d.k * d.U : ℝ) := fun v => by
        rw [← taGInt_real d ξ v, abs_div,
          abs_of_pos (by exact_mod_cast heD1 : (0 : ℝ) < d.embedDen)]
        have hga : |(taGInt d ξ v : ℝ)| ≤ ((d.k * d.U : ℕ) : ℝ) := by
          have := taGInt_abs_le d hd ξ v
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast this
        calc |(taGInt d ξ v : ℝ)| / (d.embedDen : ℝ)
            ≤ |(taGInt d ξ v : ℝ)| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by exact_mod_cast heD1)
          _ = |(taGInt d ξ v : ℝ)| := div_one _
          _ ≤ (d.k * d.U : ℝ) := by simpa using hga
      calc ∑ v : Fin d.n, (unifProbMeasure d.n (by omega)) v * |roundRadDot ξ (d.toEmbedding v)|
          ≤ ∑ v : Fin d.n, (unifProbMeasure d.n (by omega)) v * (d.k * d.U : ℝ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v)
              (le_of_lt ((unifProbMeasure d.n (by omega)).pos v))
        _ = (d.k * d.U : ℝ) := by
            rw [← Finset.sum_mul, (unifProbMeasure d.n (by omega)).sum_eq_one, one_mul]
        _ ≤ (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) := by
            unfold taUCapInt; push_cast; nlinarith
    have hta := minCostInput_acceptsDual_to_Ta_approx
      (unifProbMeasure d.n (by omega)) (TaRoundData.Valid.ellReal_nonneg d hd)
      (by positivity : (0 : ℝ) < 1 / 2 ^ j)
      (fun v => roundRadDot ξ (d.toEmbedding v))
      (by unfold taUCapInt; positivity) hU_ge mc hG_inst y hy
    intro u w hadj
    obtain ⟨e, he_lip, hdir⟩ := hta.2.2.2.1 u w hadj
    have he_lt : e.val < d.m := by
      by_contra hge
      have hnlt : ¬ e.val < d.m := hge
      rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · by_cases h2 : e.val < d.m + d.n
        · have ht_val : (mc.1.tail e).val = d.n := by
            simp [mc, taMinCostInput, taMinCostData, hnlt, h2]
          have := congrArg Fin.val ht; dsimp only at this; omega
        · have hh_val : (mc.1.head e).val = d.n := by
            simp [mc, taMinCostInput, taMinCostData, hnlt, h2]
          have := congrArg Fin.val hh; dsimp only at this; omega
      · by_cases h2 : e.val < d.m + d.n
        · have ht_val : (mc.1.tail e).val = d.n := by
            simp [mc, taMinCostInput, taMinCostData, hnlt, h2]
          have := congrArg Fin.val ht; dsimp only at this; omega
        · have hh_val : (mc.1.head e).val = d.n := by
            simp [mc, taMinCostInput, taMinCostData, hnlt, h2]
          have := congrArg Fin.val hh; dsimp only at this; omega
    let e0 : Fin d.m := ⟨e.val, he_lt⟩
    have he_eq : (⟨e0.val, by change e0.val < d.m + 2 * d.n; omega⟩ : Fin mc.1.m) = e := Fin.ext rfl
    have hve_u : viol e ≤ vViolR u := by
      rw [← he_eq]
      rcases hdir with ⟨ht, _⟩ | ⟨_, hh⟩
      · have ht0 : d.tail e0 = u := Fin.ext (by
          have := congrArg Fin.val ht
          simpa [mc, taMinCostInput, taMinCostData, he_lt, e0] using this)
        exact le_add_of_le_of_nonneg
          (Finset.single_le_sum
            (f := fun e' : Fin d.m => viol ⟨e'.val, by change e'.val < d.m + 2 * d.n; omega⟩)
            (fun _ _ => hviol_nn _) (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, ht0⟩))
          (Finset.sum_nonneg fun _ _ => hviol_nn _)
      · have hh0 : d.head e0 = u := Fin.ext (by
          have := congrArg Fin.val hh
          simpa [mc, taMinCostInput, taMinCostData, he_lt, e0] using this)
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => hviol_nn _)
          (Finset.single_le_sum
            (f := fun e' : Fin d.m => viol ⟨e'.val, by change e'.val < d.m + 2 * d.n; omega⟩)
            (fun _ _ => hviol_nn _) (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hh0⟩))
    have hve_w : viol e ≤ vViolR w := by
      rw [← he_eq]
      rcases hdir with ⟨_, hh⟩ | ⟨ht, _⟩
      · have hh0 : d.head e0 = w := Fin.ext (by
          have := congrArg Fin.val hh
          simpa [mc, taMinCostInput, taMinCostData, he_lt, e0] using this)
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => hviol_nn _)
          (Finset.single_le_sum
            (f := fun e' : Fin d.m => viol ⟨e'.val, by change e'.val < d.m + 2 * d.n; omega⟩)
            (fun _ _ => hviol_nn _) (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hh0⟩))
      · have ht0 : d.tail e0 = w := Fin.ext (by
          have := congrArg Fin.val ht
          simpa [mc, taMinCostInput, taMinCostData, he_lt, e0] using this)
        exact le_add_of_le_of_nonneg
          (Finset.single_le_sum
            (f := fun e' : Fin d.m => viol ⟨e'.val, by change e'.val < d.m + 2 * d.n; omega⟩)
            (fun _ _ => hviol_nn _) (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, ht0⟩))
          (Finset.sum_nonneg fun _ _ => hviol_nn _)
    have h2a : (d.ellReal u + d.ellReal w) / (2 * (1 / (2 : ℝ) ^ j)) =
        ((2 : ℝ) ^ j * d.ellReal u + (2 : ℝ) ^ j * d.ellReal w) / 2 := by
      have : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      field_simp [this]
    have hsym : |h u - h w| = |h w - h u| := abs_sub_comm _ _
    dsimp only [yR]; rw [hsym]; linarith
  have hsum_yR : ∑ v : Fin d.n, yR v ≤
      (2 : ℝ) ^ j * ∑ v : Fin d.n, d.ellReal v + 2 * ∑ e : Fin mc.1.m, viol e := by
    have hfib : ∀ (f : Fin d.m → Fin d.n),
        (∑ v : Fin d.n, ∑ e ∈ Finset.univ.filter (fun e : Fin d.m => f e = v),
          viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) =
        ∑ e : Fin d.m, viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ := fun f => by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
    have hm_le : ∑ e : Fin d.m, viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩ ≤
        ∑ e : Fin mc.1.m, viol e := by
      have heq : (∑ e : Fin d.m, viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) =
          ∑ e ∈ Finset.univ.filter (fun e : Fin mc.1.m => e.val < d.m), viol e := by
        refine Finset.sum_bij (fun e _ => ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩)
          ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.isLt⟩
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro e he; exact ⟨⟨e.val, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hviol_nn e
    dsimp only [yR, vViolR]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hfib d.tail, hfib d.head]
    linarith
  -- Step 4: `scP[v], scM[v] ≤ Smax` and exact score formulas!
  have hSmax_ge : ∀ v : Fin d.n, sc.2.1.getD v.val 0 ≤ sc.1 ∧ sc.2.2.getD v.val 0 ≤ sc.1 := by
    have haux : ∀ r : ℕ, r ≤ d.n → ∀ v : ℕ, v < r →
        ((List.range d.n).map (taScorePlusWord scCtx)).getD v 0 ≤
          (List.range r).foldl (taSmaxStep (d.n, (List.range d.n).map (taScorePlusWord scCtx),
            (List.range d.n).map (taScoreMinusWord scCtx))) 0 ∧
        ((List.range d.n).map (taScoreMinusWord scCtx)).getD v 0 ≤
          (List.range r).foldl (taSmaxStep (d.n, (List.range d.n).map (taScorePlusWord scCtx),
            (List.range d.n).map (taScoreMinusWord scCtx))) 0 := by
      intro r
      induction r with
      | zero => intro _ v hv; omega
      | succ r ih =>
        intro hr v hv
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold taSmaxStep; rw [taMax_eq, taMax_eq]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | rfl
        · obtain ⟨h1, h2⟩ := ih (by omega) v hlt
          exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
        · exact ⟨(le_max_left _ _).trans (le_max_right _ _),
            (le_max_right _ _).trans (le_max_right _ _)⟩
    intro v
    dsimp only [sc, taBuildScores]
    rw [hDy_eq]
    exact haux d.n le_rfl v.val v.isLt
  have hsc_exact : ∀ v : Fin d.n,
      (sc.2.1.getD v.val 0 : ℝ) / (4 * (D_y : ℝ) * (U_mc : ℝ)) = h01 v + (yR v / 2) / 2 ∧
      (sc.2.2.getD v.val 0 : ℝ) / (4 * (D_y : ℝ) * (U_mc : ℝ)) =
        (1 - h01 v) + (yR v / 2) / 2 := by
    intro v
    set pv := y.2.2.2.getD v.val (0, 0)
    set h01Num := if pv.1 + p0P.2 + D_y ≤ pv.2 + p0P.1 then 0
      else taMin (2 * D_y) (pv.1 + p0P.2 + D_y - (pv.2 + p0P.1))
    have hh01Num_le : h01Num ≤ 2 * D_y := by
      dsimp only [h01Num]; split_ifs
      · exact Nat.zero_le _
      · rw [taMin_eq]; exact min_le_left _ _
    have hh01_eq : (h01Num : ℝ) / (2 * (D_y : ℝ)) = h01 v := by
      have hdiff_p : y.price (⟨v.val, by change v.val < d.n + 1; omega⟩ : Fin mc.1.n) - p0 + 1 =
          (((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ)) / (D_y : ℝ) := by
        unfold p0 Output.price readNumber
        change ((pv.1 : ℝ) - (pv.2 : ℝ)) / (D_y : ℝ) -
          ((p0P.1 : ℝ) - (p0P.2 : ℝ)) / (D_y : ℝ) + 1 = _
        push_cast; field_simp [ne_of_gt hDy_posR]; ring
      have hh01_alt : h01 v = max 0 (min 1
          ((y.price (⟨v.val, by change v.val < d.n + 1; omega⟩ : Fin mc.1.n) - p0 + 1) / 2)) := by
        dsimp only [h01, h]
        set x := y.price (⟨v.val, by change v.val < d.n + 1; omega⟩ : Fin mc.1.n) - p0
        rcases le_total x (-1) with h1 | h1
        · rw [min_eq_right (by linarith), max_eq_left h1, min_eq_right (by linarith),
            max_eq_left (by linarith)]; norm_num
        · rcases le_total x 1 with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, min_eq_right (by linarith),
              max_eq_right (by linarith)]
          · rw [min_eq_left h2, max_eq_right (by norm_num), min_eq_left (by linarith),
              max_eq_right (by norm_num)]; norm_num
      rw [hh01_alt, hdiff_p, div_div, mul_comm (D_y : ℝ) 2]
      dsimp only [h01Num]
      split_ifs with hle
      · have hleR : (((pv.1 + p0P.2 + D_y : ℕ) : ℝ)) ≤ ((pv.2 + p0P.1 : ℕ) : ℝ) := by
          exact_mod_cast hle
        have hnp : (((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ)) /
            (2 * (D_y : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        rw [Nat.cast_zero, zero_div, min_eq_right (by linarith), max_eq_left hnp]
      · push Not at hle
        rw [taMin_eq]
        have hsub : (((pv.1 + p0P.2 + D_y - (pv.2 + p0P.1) : ℕ) : ℝ)) =
            ((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ) :=
          Nat.cast_sub (le_of_lt hle)
        rcases le_total (2 * D_y) (pv.1 + p0P.2 + D_y - (pv.2 + p0P.1)) with h2 | h2
        · rw [min_eq_left h2]
          have h2R : 2 * (D_y : ℝ) ≤ ((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ) := by
            rw [← hsub]; exact_mod_cast h2
          have hge1 : (1 : ℝ) ≤ (((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ)) /
              (2 * (D_y : ℝ)) := (one_le_div (by positivity)).mpr h2R
          rw [min_eq_left hge1, max_eq_right (by norm_num)]
          push_cast; field_simp [ne_of_gt hDy_posR]
        · rw [min_eq_right h2, hsub]
          have h2R : ((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ) ≤ 2 * (D_y : ℝ) := by
            rw [← hsub]; exact_mod_cast h2
          have hnn : 0 ≤ (((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ)) /
              (2 * (D_y : ℝ)) := div_nonneg (by rw [← hsub]; positivity) (by positivity)
          have hle1 : (((pv.1 + p0P.2 + D_y : ℕ) : ℝ) - ((pv.2 + p0P.1 : ℕ) : ℝ)) /
              (2 * (D_y : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h2R
          rw [min_eq_right hle1, max_eq_right hnn]
    have hell_v : ellL.getD v.val 0 = d.ellNum v := by
      rw [List.getD_eq_getElem _ _ (by simp [ellL]), List.getElem_ofFn]
    have hyQ_eq : ((2 * costScale * 2 ^ j * D_y * d.ellNum v + vViol.getD v.val 0 : ℕ) : ℝ) /
        (4 * (D_y : ℝ) * (U_mc : ℝ)) = (yR v / 2) / 2 := by
      rw [Nat.cast_add, hvViol_fin v]
      have hU_eq : (U_mc : ℝ) = (2 * (costScale : ℝ)) * (d.ellDen : ℝ) := by
        change ((M * (2 * d.n * d.embedDen * d.ellDen) : ℕ) : ℝ) =
          (2 * ((M * d.n * d.embedDen : ℕ) : ℝ)) * (d.ellDen : ℝ)
        push_cast; ring
      dsimp only [yR, TaRoundData.ellReal]
      have hcs_ne : (costScale : ℝ) ≠ 0 := by
        dsimp only [costScale]
        exact_mod_cast (ne_of_gt (Nat.mul_pos (Nat.mul_pos hM_pos (by omega)) heD1))
      have hlD_ne : (d.ellDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.ellDen ≠ 0)
      rw [hU_eq]; push_cast
      field_simp [ne_of_gt hDy_posR, hcs_ne, hlD_ne]
      ring
    have hgetP : sc.2.1.getD v.val 0 =
        2 * U_mc * h01Num + (2 * costScale * 2 ^ j * D_y * d.ellNum v + vViol.getD v.val 0) := by
      dsimp only [sc, taBuildScores]
      rw [hDy_eq, List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      unfold taScorePlusWord; dsimp only [scCtx]; rw [hell_v]
    have hgetM : sc.2.2.getD v.val 0 =
        2 * U_mc * (2 * D_y - h01Num) +
          (2 * costScale * 2 ^ j * D_y * d.ellNum v + vViol.getD v.val 0) := by
      dsimp only [sc, taBuildScores]
      rw [hDy_eq, List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      unfold taScoreMinusWord; dsimp only [scCtx]; rw [hell_v]
    constructor
    · rw [hgetP, Nat.cast_add, add_div, hyQ_eq]
      congr 1; rw [← hh01_eq]; push_cast
      field_simp [ne_of_gt hDy_posR, ne_of_gt hU_posR]; ring
    · rw [hgetM, Nat.cast_add, add_div, hyQ_eq]
      congr 1; rw [← hh01_eq, Nat.cast_mul, Nat.cast_sub hh01Num_le]
      push_cast; field_simp [ne_of_gt hDy_posR, ne_of_gt hU_posR]; ring
  exact ⟨hden_pos, hSmax_ge, hyR_nn, hLip, hsum_yR, hsc_exact⟩

/-! ## Section 5: Compiled Dyadic-Scale & Multi-Trial Loops (`taRoundCoreRegion`) -/

/-! ### Section 5a: Clamped Best-Cut Tracker, Copy/Slice Helpers, and Compiled Loops -/

/-- Clamped best-cut state `((found, bestCut), cutInd)`. -/
abbrev TaBestCut := (ℕ × ℕ) × List (ℕ × ℕ)

/-- Clamp a `MinCutSweepOut` against `bestCut ≤ n` (a no-op on valid graphs since
`|(G.outBoundary S)| ≤ n`). -/
def taClampBest (n : ℕ) (out : MinCutSweepOut) : TaBestCut :=
  ((if out.1.1 = 1 ∧ out.1.2 ≤ n then 1 else 0,
    if out.1.1 = 1 ∧ out.1.2 ≤ n then out.1.2 else 0),
   out.2)

/-- Keep the smaller balanced out-boundary cut between `cur` and `cand`. -/
def taBestUpdate (cur cand : TaBestCut) : TaBestCut :=
  if cand.1.1 = 0 then cur
  else if cur.1.1 = 0 then cand
  else if cand.1.2 < cur.1.2 then cand
  else cur

private def taPickCand (p : TaBestCut × TaBestCut) : Prop :=
  p.2.1.1 ≠ 0 ∧ (p.1.1.1 = 0 ∨ p.2.1.2 < p.1.1.2)

private instance : DecidablePred taPickCand :=
  fun p => inferInstanceAs (Decidable (p.2.1.1 ≠ 0 ∧ (p.1.1.1 = 0 ∨ p.2.1.2 < p.1.1.2)))

private noncomputable def taPickCandProbe : CheckedProbe taPickCand :=
  compile_checked_probe(taPickCand)

private noncomputable def taBestUpdateRegion :
    VerifiedRegion (fun p : TaBestCut × TaBestCut => taBestUpdate p.1 p.2) :=
  (VerifiedRegion.branch taPickCand taPickCandProbe
    (verified_moving_action (fun p : TaBestCut × TaBestCut => p.2))
    (verified_moving_action (fun p : TaBestCut × TaBestCut => p.1)))
    |>.congr (fun p => by
      dsimp only [taBestUpdate, taPickCand]
      by_cases h1 : p.2.1.1 = 0
      · rw [if_pos h1, if_neg (by tauto)]
      · rw [if_neg h1]
        by_cases h2 : p.1.1.1 = 0
        · rw [if_pos h2, if_pos ⟨h1, Or.inl h2⟩]
        · rw [if_neg h2]
          by_cases h3 : p.2.1.2 < p.1.1.2
          · rw [if_pos h3, if_pos ⟨h1, Or.inr h3⟩]
          · rw [if_neg h3, if_neg (by tauto)])

private theorem taBestUpdateRegion_cost (p : TaBestCut × TaBestCut) :
    taBestUpdateRegion.plan.cost p ≤ 3 := by
  dsimp only [taBestUpdateRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.action_cost]
  split_ifs <;> omega

private theorem minCutSweep_out_01 (x : MinCutSweepInput) :
    (minCutSweep x).2.length = x.1.1 ∧
    ∀ p ∈ (minCutSweep x).2, p = (0, 0) ∨ p = (1, 0) := by
  unfold minCutSweep; dsimp only
  refine ⟨by simp, fun p hp => ?_⟩
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨v, _, rfl⟩ := hp
  split_ifs <;> simp

private theorem taSizeOK_pairList {M : ℕ} {xs : List (ℕ × ℕ)}
    (hlen : xs.length < M) (h2len : 2 * xs.length < M)
    (hmem : ∀ p ∈ xs, p.1 < M ∧ p.2 < M) : SizeOK M xs := by
  have hrows_len : (rows xs).2.length = 2 * xs.length := by
    have h := length_payload (A := ℕ × ℕ) xs
    simpa [Layout.width] using h
  refine ⟨?_, ?_⟩
  · intro v hv
    change v ∈ [xs.length, (rows xs).2.length] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hlen
    · rw [hrows_len]; exact h2len
  · intro a ha v hv
    change a ∈ [(rows xs).2.toArray] at ha
    have ha_eq := List.mem_singleton.mp ha
    subst a
    have hv' : v ∈ (rows xs).2 := by simpa using hv
    change v ∈ xs.flatMap words at hv'
    rw [List.mem_flatMap] at hv'
    obtain ⟨p, hp, hvp⟩ := hv'
    change v ∈ [p.1, p.2] at hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with rfl | rfl
    · exact (hmem p hp).1
    · exact (hmem p hp).2

private theorem taClampBest_sizeOK {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : n < m)
    (out : MinCutSweepOut) (hlen : out.2.length = n)
    (h01 : ∀ p ∈ out.2, p = (0, 0) ∨ p = (1, 0)) :
    SizeOK (4 * m) (taClampBest n out) := by
  have hlist : SizeOK (4 * m) out.2 :=
    taSizeOK_pairList (by omega) (by omega) fun p hp => by
      rcases h01 p hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
  unfold taClampBest
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by split_ifs <;> omega),
    SizeOK.nat_iff.mpr (by split_ifs <;> omega)⟩, hlist⟩

private theorem taBestUpdate_sizeOK {M : ℕ} (a b : TaBestCut)
    (ha : SizeOK M a) (hb : SizeOK M b) : SizeOK M (taBestUpdate a b) := by
  unfold taBestUpdate; split_ifs <;> assumption

private def taSliceWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1

private def taSliceWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth taSliceWork := by unfold taSliceWork; infer_instance

private noncomputable def taSliceWinReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ =>
      (z, (List.range z.1.2).map (taSliceWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) taSliceWord,
    taSliceWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) taSliceWord)

private theorem taSliceWord_eq (off len : ℕ) (xs : List ℕ) :
    (List.range len).map (taSliceWord ((off, len), xs)) = roundSliceBits off len xs := rfl

private noncomputable def taCopy2Reg :
    VerifiedRegion (fun a : List ℕ × List ℕ => (a, a)) :=
  ((copyNatListRegion.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × List ℕ => (z.2, (z.1.1, z.1.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        ((z.2.1, z.1.1), (z.2.2, z.1.2)))))
    |>.congr (fun _ => rfl)

private theorem taCopy2Reg_cost (a : List ℕ × List ℕ) :
    taCopy2Reg.plan.cost a ≤ 7 * (a.1.length + a.2.length) + 15 := by
  dsimp only [taCopy2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private noncomputable def taCopy3Reg :
    VerifiedRegion (fun a : List ℕ × List ℕ × List ℕ => (a, a)) :=
  ((copyNatListRegion.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ) => (z.2, (z.1.1, z.1.2))))
    |>.thenDo (taCopy2Reg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        ((z.2.1, z.1.1.1, z.1.1.2), (z.2.2, z.1.2.1, z.1.2.2)))))
    |>.congr (fun _ => rfl)

private theorem taCopy3Reg_cost (a : List ℕ × List ℕ × List ℕ) :
    taCopy3Reg.plan.cost a ≤ 7 * (a.1.length + a.2.1.length + a.2.2.length) + 25 := by
  have h2 := taCopy2Reg_cost a.2
  dsimp only [taCopy3Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private noncomputable def taCopy4Reg :
    VerifiedRegion (fun a : List ℕ × List ℕ × List ℕ × List ℕ => (a, a)) :=
  ((verified_moving_action
      (fun a : List ℕ × List ℕ × List ℕ × List ℕ => ((a.1, a.2.1), (a.2.2.1, a.2.2.2))))
    |>.thenDo (taCopy2Reg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        (z.2, z.1)))
    |>.thenDo (taCopy2Reg.first ((List ℕ × List ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          ((List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
        ((z.2.1.1, z.2.1.2, z.1.1.1, z.1.1.2), (z.2.2.1, z.2.2.2, z.1.2.1, z.1.2.2)))))
    |>.congr (fun _ => rfl)

private theorem taCopy4Reg_cost (a : List ℕ × List ℕ × List ℕ × List ℕ) :
    taCopy4Reg.plan.cost a ≤
      7 * (a.1.length + a.2.1.length + a.2.2.1.length + a.2.2.2.length) + 35 := by
  have h1 := taCopy2Reg_cost (a.1, a.2.1)
  have h2 := taCopy2Reg_cost (a.2.2.1, a.2.2.2)
  dsimp only at h1 h2
  dsimp only [taCopy4Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  omega

/-! #### Inner Dyadic-Scale Loop (`taScaleStep`, `taScaleLoopReg`) -/

/-- Read-only environment for the inner dyadic-scale loop:
`(((n, m, U_mc, upper_int, costScale), (kapNum, kapDen, powCap, mcLen, baseOff)),
  (tail, head, ellNum, tr, xs))`. -/
abbrev TaScaleEnv :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) ×
  (List ℕ × List ℕ × List ℕ × TaTrialArrays × List ℕ)

/-- Inner dyadic-scale loop state: `((rem, jIdx, pow2j), curBest, env)`. -/
abbrev TaScaleState := (ℕ × ℕ × ℕ) × TaBestCut × TaScaleEnv

private def taScaleRem (s : TaScaleState) : ℕ := s.1.1
private def taScaleFlag (_s : TaScaleState) : ℕ := 0

/-- One dyadic-scale step: emit `MinCostInput`, invoke `mcRun`, and if `y.1 = 1`
build exact scores `(scP, scM)` and run `minCutSweep` on both. -/
def taScaleStep (mcRun : List ℕ × List ℕ → Output) (s : TaScaleState) : TaScaleState :=
  let rem := s.1.1; let jIdx := s.1.2.1; let pow2j := s.1.2.2
  let cur := s.2.1; let env := s.2.2
  let n := env.1.1.1; let m := env.1.1.2.1; let U_mc := env.1.1.2.2.1
  let upper_int := env.1.1.2.2.2.1; let costScale := env.1.1.2.2.2.2
  let kapNum := env.1.2.1; let kapDen := env.1.2.2.1
  let powCap := env.1.2.2.2.1; let mcLen := env.1.2.2.2.2.1; let baseOff := env.1.2.2.2.2.2
  let tail := env.2.1; let head := env.2.2.1; let ellNum := env.2.2.2.1
  let tr := env.2.2.2.2.1; let xs := env.2.2.2.2.2
  let rawMc := taEmitMinCostStream
    (((n, m, U_mc, upper_int), costScale, pow2j), (tail, head, ellNum), tr)
  let mcBits := roundSliceBits (baseOff + jIdx * mcLen) mcLen xs
  let y := mcRun (rawMc, mcBits)
  let nextBest :=
    if y.1 = 1 then
      let sc := taBuildScores ((n, m, U_mc, costScale, pow2j), (tail, head, ellNum), y)
      let swP := minCutSweep ((n, m, sc.1, kapDen, 327680 * kapNum), (tail, head, sc.2.1))
      let b1 := taBestUpdate cur (taClampBest n swP)
      let swM := minCutSweep ((n, m, sc.1, kapDen, 327680 * kapNum), (tail, head, sc.2.2))
      taBestUpdate b1 (taClampBest n swM)
    else cur
  ((rem - 1, jIdx + 1, taMin (2 * pow2j) powCap), nextBest, env)

private abbrev TaScaleMcOut := Output × TaScaleState
private def taMcOkTest (z : TaScaleMcOut) : Prop := z.1.1 = 1
private instance : DecidablePred taMcOkTest := fun z => inferInstanceAs (Decidable (z.1.1 = 1))
private noncomputable def taMcOkProbe : CheckedProbe taMcOkTest :=
  compile_checked_probe(taMcOkTest)

private def taScalePrepFn (s : TaScaleState) : (List ℕ × List ℕ) × TaScaleState :=
  let jIdx := s.1.2.1; let pow2j := s.1.2.2; let env := s.2.2
  let n := env.1.1.1; let m := env.1.1.2.1; let U_mc := env.1.1.2.2.1
  let upper_int := env.1.1.2.2.2.1; let costScale := env.1.1.2.2.2.2
  let mcLen := env.1.2.2.2.2.1; let baseOff := env.1.2.2.2.2.2
  let tail := env.2.1; let head := env.2.2.1; let ellNum := env.2.2.2.1
  let tr := env.2.2.2.2.1; let xs := env.2.2.2.2.2
  let rawMc := taEmitMinCostStream
    (((n, m, U_mc, upper_int), costScale, pow2j), (tail, head, ellNum), tr)
  let mcBits := roundSliceBits (baseOff + jIdx * mcLen) mcLen xs
  ((rawMc, mcBits), s)

private noncomputable def taScalePrepReg : VerifiedRegion taScalePrepFn :=
  ((verified_moving_action (fun s : TaScaleState =>
      let env := s.2.2
      let u : TaEmitIn :=
        (((env.1.1.1, env.1.1.2.1, env.1.1.2.2.1, env.1.1.2.2.2.1),
          env.1.1.2.2.2.2, s.1.2.2),
         (env.2.1, env.2.2.1, env.2.2.2.1), env.2.2.2.2.1)
      (u, (s.1, s.2.1, env.1, env.2.2.2.2.2))))
    |>.thenDo (taEmitMinCostStreamKeepRegion.first
      ((ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (TaEmitIn × List ℕ) × ((ℕ × ℕ × ℕ) × TaBestCut ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × List ℕ) =>
        let u := z.1.1; let rawMc := z.1.2
        let hdr := z.2.1; let cur := z.2.2.1
        let e1 := z.2.2.2.1; let xs := z.2.2.2.2
        let mcLen := e1.2.2.2.2.1; let baseOff := e1.2.2.2.2.2
        (((baseOff + hdr.2.1 * mcLen, mcLen), xs),
         (rawMc, hdr, cur, e1, u.2.1.1, u.2.1.2.1, u.2.1.2.2, u.2.2))))
    |>.thenDo (taSliceWinReg.first
      (List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) ×
        List ℕ × List ℕ × List ℕ × TaTrialArrays))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) ×
            List ℕ × List ℕ × List ℕ × TaTrialArrays) =>
        let xs := z.1.1.2; let mcBits := z.1.2
        let rawMc := z.2.1; let hdr := z.2.2.1; let cur := z.2.2.2.1
        let e1 := z.2.2.2.2.1; let tail := z.2.2.2.2.2.1
        let head := z.2.2.2.2.2.2.1; let ell := z.2.2.2.2.2.2.2.1
        let tr := z.2.2.2.2.2.2.2.2
        ((rawMc, mcBits), (hdr, cur, (e1, (tail, head, ell, tr, xs)))))))
    |>.congr (fun _ => rfl)

private theorem taScalePrepReg_cost (s : TaScaleState) :
    let n := s.2.2.1.1.1; let m := s.2.2.1.1.2.1; let mcLen := s.2.2.1.2.2.2.2.1
    taScalePrepReg.plan.cost s ≤ 90 * n + 40 * m + 3 * mcLen + 60 := by
  have he := taEmitMinCostStreamKeepRegion_cost
    (((s.2.2.1.1.1, s.2.2.1.1.2.1, s.2.2.1.1.2.2.1, s.2.2.1.1.2.2.2.1),
      s.2.2.1.1.2.2.2.2, s.1.2.2),
     (s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), s.2.2.2.2.2.2.1)
  unfold taMcStreamLen at he
  dsimp only at he
  dsimp only [taScalePrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + taEmitMinCostStreamKeepRegion.plan.cost _) + 1) +
    (3 * s.2.2.1.2.2.2.2.1 + 4)) + 1) ≤ _
  omega

private def taScaleSweepFn (z : TaScaleMcOut) : TaScaleState :=
  let y := z.1; let s := z.2
  let rem := s.1.1; let jIdx := s.1.2.1; let pow2j := s.1.2.2
  let cur := s.2.1; let env := s.2.2
  let n := env.1.1.1; let m := env.1.1.2.1; let U_mc := env.1.1.2.2.1
  let costScale := env.1.1.2.2.2.2; let kapNum := env.1.2.1
  let kapDen := env.1.2.2.1; let powCap := env.1.2.2.2.1
  let tail := env.2.1; let head := env.2.2.1; let ellNum := env.2.2.2.1
  let sc := taBuildScores ((n, m, U_mc, costScale, pow2j), (tail, head, ellNum), y)
  let swP := minCutSweep ((n, m, sc.1, kapDen, 327680 * kapNum), (tail, head, sc.2.1))
  let b1 := taBestUpdate cur (taClampBest n swP)
  let swM := minCutSweep ((n, m, sc.1, kapDen, 327680 * kapNum), (tail, head, sc.2.2))
  ((rem - 1, jIdx + 1, taMin (2 * pow2j) powCap), taBestUpdate b1 (taClampBest n swM), env)

private abbrev TaScaleMidRest :=
  (List ℕ × List ℕ) × List ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ) ×
    ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ

private abbrev TaScaleMidState := TaBestCut × TaScaleMidRest

private def taScaleSweep1Fn (z : TaScaleMcOut) : TaScaleMidState :=
  let y := z.1; let s := z.2; let env := s.2.2
  let n := env.1.1.1; let m := env.1.1.2.1; let U_mc := env.1.1.2.2.1
  let costScale := env.1.1.2.2.2.2; let kapNum := env.1.2.1; let kapDen := env.1.2.2.1
  let tail := env.2.1; let head := env.2.2.1; let ellNum := env.2.2.2.1
  let sc := taBuildScores ((n, m, U_mc, costScale, s.1.2.2), (tail, head, ellNum), y)
  let swP := minCutSweep ((n, m, sc.1, kapDen, 327680 * kapNum), (tail, head, sc.2.1))
  let b1 := taBestUpdate s.2.1 (taClampBest n swP)
  (b1, ((tail, head), ellNum, sc.1, sc.2.2, s.1, env.1, env.2.2.2.2.1, env.2.2.2.2.2))

private noncomputable def taScaleSweep1Reg : VerifiedRegion taScaleSweep1Fn :=
  ((verified_moving_action (fun z : TaScaleMcOut =>
      let s := z.2; let env := s.2.2
      ((env.2.1, env.2.2.1, env.2.2.2.1),
       (z.1, s.1, s.2.1, env.1, env.2.2.2.2.1, env.2.2.2.2.2))))
    |>.thenDo (taCopy3Reg.first
      (Output × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)) ×
          (Output × (ℕ × ℕ × ℕ) × TaBestCut ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ) =>
        let c1 := z.1.1; let c2 := z.1.2
        let y := z.2.1; let hdr := z.2.2.1; let cur := z.2.2.2.1
        let e1 := z.2.2.2.2.1; let tr := z.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2
        ((((e1.1.1, e1.1.2.1, e1.1.2.2.1, e1.1.2.2.2.2, hdr.2.2), c1, y) : TaBuildScoresIn),
         (c2, hdr, cur, e1, tr, xs))))
    |>.thenDo (taBuildScoresRegion.first
      ((List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ × List ℕ) × ((List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × TaBestCut ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ) =>
        let sc := z.1; let c2 := z.2.1
        ((c2.1, c2.2.1), (c2.2.2, sc, z.2.2))))
    |>.thenDo (taCopy2Reg.first
      (List ℕ × (ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          (List ℕ × (ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × TaBestCut ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ) =>
        let th1 := z.1.1; let th2 := z.1.2
        let ell := z.2.1; let sc := z.2.2.1; let hdr := z.2.2.2.1
        let cur := z.2.2.2.2.1; let e1 := z.2.2.2.2.2.1
        let tr := z.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2
        ((((e1.1.1, e1.1.2.1, sc.1, e1.2.2.1, 327680 * e1.2.1),
           (th1.1, th1.2, sc.2.1)) : MinCutSweepInput),
         (th2, ell, sc.1, sc.2.2, hdr, cur, e1, tr, xs))))
    |>.thenDo (minCutSweepRegion.first
      ((List ℕ × List ℕ) × List ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : MinCutSweepOut × ((List ℕ × List ℕ) × List ℕ × ℕ × List ℕ ×
          (ℕ × ℕ × ℕ) × TaBestCut × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) ×
          TaTrialArrays × List ℕ) =>
        let swP := z.1; let th2 := z.2.1; let ell := z.2.2.1
        let Smax := z.2.2.2.1; let scM := z.2.2.2.2.1; let hdr := z.2.2.2.2.2.1
        let cur := z.2.2.2.2.2.2.1; let e1 := z.2.2.2.2.2.2.2.1
        let tr := z.2.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2.2
        ((cur, taClampBest e1.1.1 swP),
         ((th2, ell, Smax, scM, hdr, e1, tr, xs) : TaScaleMidRest))))
    |>.thenDo (taBestUpdateRegion.first TaScaleMidRest))
    |>.congr (fun _ => rfl)

private def taScaleSweep2Fn (u : TaScaleMidState) : TaScaleState :=
  let b1 := u.1; let th2 := u.2.1; let ell := u.2.2.1
  let Smax := u.2.2.2.1; let scM := u.2.2.2.2.1; let hdr := u.2.2.2.2.2.1
  let e1 := u.2.2.2.2.2.2.1; let tr := u.2.2.2.2.2.2.2.1; let xs := u.2.2.2.2.2.2.2.2
  let swM := minCutSweep ((e1.1.1, e1.1.2.1, Smax, e1.2.2.1, 327680 * e1.2.1),
    (th2.1, th2.2, scM))
  ((hdr.1 - 1, hdr.2.1 + 1, taMin (2 * hdr.2.2) e1.2.2.2.1),
   taBestUpdate b1 (taClampBest e1.1.1 swM),
   (e1, (th2.1, th2.2, ell, tr, xs)))

private noncomputable def taScaleSweep2Reg : VerifiedRegion taScaleSweep2Fn :=
  ((verified_moving_action (fun u : TaScaleMidState =>
      (u.2.1, (u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1,
        u.1, u.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.2))))
    |>.thenDo (taCopy2Reg.first
      (List ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          (List ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ) =>
        let th1 := z.1.1; let th2 := z.1.2
        let ell := z.2.1; let Smax := z.2.2.1; let scM := z.2.2.2.1
        let hdr := z.2.2.2.2.1; let b1 := z.2.2.2.2.2.1; let e1 := z.2.2.2.2.2.2.1
        let tr := z.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2
        ((((e1.1.1, e1.1.2.1, Smax, e1.2.2.1, 327680 * e1.2.1),
           (th1.1, th1.2, scM)) : MinCutSweepInput),
         (th2, ell, hdr, b1, e1, tr, xs))))
    |>.thenDo (minCutSweepRegion.first
      ((List ℕ × List ℕ) × List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : MinCutSweepOut × ((List ℕ × List ℕ) × List ℕ × (ℕ × ℕ × ℕ) × TaBestCut ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ) =>
        let swM := z.1; let th2 := z.2.1; let ell := z.2.2.1
        let hdr := z.2.2.2.1; let b1 := z.2.2.2.2.1; let e1 := z.2.2.2.2.2.1
        let tr := z.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2
        ((b1, taClampBest e1.1.1 swM), (th2, ell, hdr, e1, tr, xs))))
    |>.thenDo (taBestUpdateRegion.first
      ((List ℕ × List ℕ) × List ℕ × (ℕ × ℕ × ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : TaBestCut × ((List ℕ × List ℕ) × List ℕ × (ℕ × ℕ × ℕ) ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) × TaTrialArrays × List ℕ) =>
        let b2 := z.1; let th2 := z.2.1; let ell := z.2.2.1
        let hdr := z.2.2.2.1; let e1 := z.2.2.2.2.1
        let tr := z.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2
        ((hdr.1 - 1, hdr.2.1 + 1, taMin (2 * hdr.2.2) e1.2.2.2.1),
         b2, (e1, (th2.1, th2.2, ell, tr, xs))))))
    |>.congr (fun _ => rfl)

private noncomputable def taScaleSweepReg : VerifiedRegion taScaleSweepFn :=
  (taScaleSweep1Reg.thenDo taScaleSweep2Reg).congr (fun _ => rfl)

private theorem taScaleSweepReg_cost (z : TaScaleMcOut) :
    let y := z.1; let s := z.2; let env := s.2.2
    let n := env.1.1.1; let m := env.1.1.2.1
    let sc := taBuildScores ((n, m, env.1.1.2.2.1, env.1.1.2.2.2.2, s.1.2.2),
      (env.2.1, env.2.2.1, env.2.2.2.1), y)
    taScaleSweepReg.plan.cost z ≤
      7 * (env.2.1.length + env.2.2.1.length + env.2.2.2.1.length) +
      14 * (env.2.1.length + env.2.2.1.length) +
      200 * (n + m + 1) * (sc.1.log2 + (2 * n).log2 + 2) + 400 := by
  intro y s env n m sc
  have hc3 := taCopy3Reg_cost (env.2.1, env.2.2.1, env.2.2.2.1)
  have hc2 := taCopy2Reg_cost (env.2.1, env.2.2.1)
  have hbs := taBuildScoresRegion_cost
    ((n, m, env.1.1.2.2.1, env.1.1.2.2.2.2, s.1.2.2), (env.2.1, env.2.2.1, env.2.2.2.1), y)
  have hsw1 := minCutSweepRegion_cost
    ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.1))
  have hsw2 := minCutSweepRegion_cost
    ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.2))
  have hu1 := taBestUpdateRegion_cost (s.2.1, taClampBest n
    (minCutSweep ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.1))))
  have hu2 := taBestUpdateRegion_cost
    (taBestUpdate s.2.1 (taClampBest n
      (minCutSweep ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.1)))),
     taClampBest n
      (minCutSweep ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.2))))
  dsimp only at hc3 hc2 hbs hsw1 hsw2
  have hl1 : (sc.1.log2 + 1) * (11 * n + 20) ≤ 20 * (n + m + 1) * (sc.1.log2 + 1) := by
    calc (sc.1.log2 + 1) * (11 * n + 20)
        ≤ (sc.1.log2 + 1) * (20 * (n + m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * (n + m + 1) * (sc.1.log2 + 1) := by ring
  have hl2 : ((2 * n).log2 + 1) * (11 * (n + m) + 20) ≤
      20 * (n + m + 1) * ((2 * n).log2 + 1) := by
    calc ((2 * n).log2 + 1) * (11 * (n + m) + 20)
        ≤ ((2 * n).log2 + 1) * (20 * (n + m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * (n + m + 1) * ((2 * n).log2 + 1) := by ring
  have h40 : 2 * (20 * (n + m + 1) * (sc.1.log2 + 1)) +
      2 * (20 * (n + m + 1) * ((2 * n).log2 + 1)) + 90 * (n + m + 1) ≤
      200 * (n + m + 1) * (sc.1.log2 + (2 * n).log2 + 2) := by
    nlinarith
  have hcost_eq : taScaleSweepReg.plan.cost z =
      1 + taCopy3Reg.plan.cost (env.2.1, env.2.2.1, env.2.2.2.1) + 1 +
      taBuildScoresRegion.plan.cost
        ((n, m, env.1.1.2.2.1, env.1.1.2.2.2.2, s.1.2.2), (env.2.1, env.2.2.1, env.2.2.2.1), y) +
      1 + taCopy2Reg.plan.cost (env.2.1, env.2.2.1) + 1 +
      minCutSweepRegion.plan.cost
        ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.1)) + 1 +
      taBestUpdateRegion.plan.cost (s.2.1, taClampBest n
        (minCutSweep ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1),
          (env.2.1, env.2.2.1, sc.2.1)))) +
      1 + taCopy2Reg.plan.cost (env.2.1, env.2.2.1) + 1 +
      minCutSweepRegion.plan.cost
        ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1), (env.2.1, env.2.2.1, sc.2.2)) + 1 +
      taBestUpdateRegion.plan.cost
        (taBestUpdate s.2.1 (taClampBest n
          (minCutSweep ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1),
            (env.2.1, env.2.2.1, sc.2.1)))),
         taClampBest n
          (minCutSweep ((n, m, sc.1, env.1.2.2.1, 327680 * env.1.2.1),
            (env.2.1, env.2.2.1, sc.2.2)))) +
      1 := by
    dsimp only [taScaleSweepReg, taScaleSweep1Reg, taScaleSweep2Reg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost, taScaleSweep1Fn]
    ring
  rw [hcost_eq]; omega

private def taScaleFailFn (z : TaScaleMcOut) : TaScaleState :=
  let s := z.2; let env := s.2.2
  ((s.1.1 - 1, s.1.2.1 + 1, taMin (2 * s.1.2.2) env.1.2.2.2.1), s.2.1, env)

private noncomputable def taScaleFailReg : VerifiedRegion taScaleFailFn :=
  verified_moving_action(taScaleFailFn)

private noncomputable def taScaleStepRegion {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) : VerifiedRegion (taScaleStep mcRun) :=
  (taScalePrepReg
    |>.thenDo (mcReg.first TaScaleState)
    |>.thenDo (VerifiedRegion.branch taMcOkTest taMcOkProbe taScaleSweepReg taScaleFailReg))
    |>.congr (fun s => by
      dsimp only [taScaleStep, taScalePrepFn, taMcOkTest, taScaleSweepFn, taScaleFailFn]
      split_ifs <;> rfl)

private theorem taScaleStepRegion_cost {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) (s : TaScaleState) :
    let p := taScalePrepFn s
    let y := mcRun p.1
    (taScaleStepRegion mcReg).plan.cost s ≤
      taScalePrepReg.plan.cost s + mcReg.plan.cost p.1 + 1 +
        (if y.1 = 1 then taScaleSweepReg.plan.cost (y, s) else 1) := by
  dsimp only [taScaleStepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost]
  dsimp only [taMcOkTest, taScaleFailReg]
  simp only [VerifiedRegion.action_cost]
  have hs2 : (taScalePrepFn s).2 = s := rfl
  rw [hs2]
  split_ifs <;> omega

private def taScaleBound {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) :
    IterationBound (Kernel.call (taScaleStep mcRun) (taScaleStepRegion mcReg).plan.cost) where
  cap := (Envelope.plus.thenDo Envelope.plus).thenDo (Envelope.linear 2)
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK (4 * m) s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h122, h21.widen (by omega), h22⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hj, hpow, hcur, henv⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hjv := SizeOK.nat_iff.mp hj
    have he1 := (SizeOK.pair_iff.mp henv).1
    have hn_lt : s.2.2.1.1.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp he1).1).1
    have hpowCap_lt : s.2.2.1.2.2.2.1 < m :=
      SizeOK.nat_iff.mp
        (SizeOK.pair_iff.mp
          (SizeOK.pair_iff.mp
            (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp he1).2).2).2).1
    have hpow' : taMin (2 * s.1.2.2) s.2.2.1.2.2.2.1 < m := by
      rw [taMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hpowCap_lt
    unfold taScaleStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr hpow', ?_, henv⟩
    split_ifs
    · set yOut := mcRun (taEmitMinCostStream
        (((s.2.2.1.1.1, s.2.2.1.1.2.1, s.2.2.1.1.2.2.1, s.2.2.1.1.2.2.2.1),
          s.2.2.1.1.2.2.2.2, s.1.2.2),
         (s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), s.2.2.2.2.2.2.1),
        roundSliceBits (s.2.2.1.2.2.2.2.2 + s.1.2.1 * s.2.2.1.2.2.2.2.1)
          s.2.2.1.2.2.2.2.1 s.2.2.2.2.2.2.2)
      set sc := taBuildScores
        ((s.2.2.1.1.1, s.2.2.1.1.2.1, s.2.2.1.1.2.2.1, s.2.2.1.1.2.2.2.2, s.1.2.2),
         (s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), yOut)
      have hp := minCutSweep_out_01
        ((s.2.2.1.1.1, s.2.2.1.1.2.1, sc.1, s.2.2.1.2.2.1, 327680 * s.2.2.1.2.1),
         (s.2.2.2.1, s.2.2.2.2.1, sc.2.1))
      have hm' := minCutSweep_out_01
        ((s.2.2.1.1.1, s.2.2.1.1.2.1, sc.1, s.2.2.1.2.2.1, 327680 * s.2.2.1.2.1),
         (s.2.2.2.1, s.2.2.2.2.1, sc.2.2))
      have hP := taClampBest_sizeOK hm hn_lt _ hp.1 hp.2
      have hM := taClampBest_sizeOK hm hn_lt _ hm'.1 hm'.2
      exact taBestUpdate_sizeOK _ _ (taBestUpdate_sizeOK _ _ hcur hP) hM
    · exact hcur
  fits := by
    intro m t s _ hst
    obtain ⟨_, hrem, hj, hpow, hcur, henv⟩ := hst
    change SizeOK (((m + m) + (m + m)) + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hj.widen (by omega), hpow.widen (by omega)⟩⟩,
      SizeOK.pair_iff.mpr ⟨hcur.widen (by omega), henv.widen (by omega)⟩⟩

private instance : Growth taScaleRem := by unfold taScaleRem; infer_instance

private noncomputable def taScaleLoopRegion {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) :
    VerifiedRegion (Countdown.output taScaleRem taScaleFlag (taScaleStep mcRun)) :=
  VerifiedRegion.countdown taScaleRem taScaleFlag (taScaleStep mcRun)
    (taScaleStepRegion mcReg)
    (compile_checked_probe(Countdown.more taScaleRem taScaleFlag))
    (fun s _ => by unfold taScaleRem taScaleStep; rfl)
    (taScaleBound mcReg)

private theorem taScaleLoop_preserves (mcRun : List ℕ × List ℕ → Output)
    (rem : ℕ) (s : TaScaleState) :
    (Countdown.run taScaleFlag (taScaleStep mcRun) rem s).2.2 = s.2.2 ∧
    ∀ {m : ℕ}, 0 < m → s.2.2.1.1.1 < m → SizeOK (4 * m) s.2.1 →
      SizeOK (4 * m) (Countdown.run taScaleFlag (taScaleStep mcRun) rem s).2.1 := by
  induction rem generalizing s with
  | zero => exact ⟨rfl, fun _ _ h => h⟩
  | succ rem ih =>
    simp only [Countdown.run, taScaleFlag, ↓reduceIte]
    have hstep_env : (taScaleStep mcRun s).2.2 = s.2.2 := rfl
    have hrec := ih (taScaleStep mcRun s)
    refine ⟨hrec.1.trans hstep_env, fun hm hn hcur => ?_⟩
    apply hrec.2 hm (by rw [hstep_env]; exact hn)
    unfold taScaleStep; dsimp only
    split_ifs
    · set yOut := mcRun (taEmitMinCostStream
        (((s.2.2.1.1.1, s.2.2.1.1.2.1, s.2.2.1.1.2.2.1, s.2.2.1.1.2.2.2.1),
          s.2.2.1.1.2.2.2.2, s.1.2.2),
         (s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), s.2.2.2.2.2.2.1),
        roundSliceBits (s.2.2.1.2.2.2.2.2 + s.1.2.1 * s.2.2.1.2.2.2.2.1)
          s.2.2.1.2.2.2.2.1 s.2.2.2.2.2.2.2)
      set sc := taBuildScores
        ((s.2.2.1.1.1, s.2.2.1.1.2.1, s.2.2.1.1.2.2.1, s.2.2.1.1.2.2.2.2, s.1.2.2),
         (s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), yOut)
      have hp := minCutSweep_out_01
        ((s.2.2.1.1.1, s.2.2.1.1.2.1, sc.1, s.2.2.1.2.2.1, 327680 * s.2.2.1.2.1),
         (s.2.2.2.1, s.2.2.2.2.1, sc.2.1))
      have hm' := minCutSweep_out_01
        ((s.2.2.1.1.1, s.2.2.1.1.2.1, sc.1, s.2.2.1.2.2.1, 327680 * s.2.2.1.2.1),
         (s.2.2.2.1, s.2.2.2.2.1, sc.2.2))
      exact taBestUpdate_sizeOK _ _
        (taBestUpdate_sizeOK _ _ hcur (taClampBest_sizeOK hm hn _ hp.1 hp.2))
        (taClampBest_sizeOK hm hn _ hm'.1 hm'.2)
    · exact hcur

/-! #### Outer Multi-Trial Loop (`taTrialStep`, `taTrialLoopRegion`) -/

/-- Read-only environment for the outer multi-trial loop:
`(((n, m, k, U_mc, upper_int), (costScale, demScale, kapNum, kapDen, powCap),
   (numScales, mcLen, slLen)),
  ((tail, head, ellNum, ePos, eNeg), (inDeg, outDeg, xs)))`. -/
abbrev TaTrialEnv :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
  ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ))

/-- Outer multi-trial loop state: `((rem, tIdx), curBest, env)`. -/
abbrev TaTrialState := (ℕ × ℕ) × TaBestCut × TaTrialEnv

private def taTrialRem (s : TaTrialState) : ℕ := s.1.1
private def taTrialFlag (_s : TaTrialState) : ℕ := 0

/-- One independent Rademacher trial: slice `k` bits, compute `taPrepTrial`, and run the
inner dyadic-scale sweep across `numScales` scales. -/
def taTrialStep (mcRun : List ℕ × List ℕ → Output) (s : TaTrialState) : TaTrialState :=
  let rem := s.1.1; let tIdx := s.1.2; let cur := s.2.1; let env := s.2.2
  let n := env.1.1.1; let m := env.1.1.2.1; let k := env.1.1.2.2.1
  let U_mc := env.1.1.2.2.2.1; let upper_int := env.1.1.2.2.2.2
  let costScale := env.1.2.1.1; let demScale := env.1.2.1.2.1
  let kapNum := env.1.2.1.2.2.1; let kapDen := env.1.2.1.2.2.2.1
  let powCap := env.1.2.1.2.2.2.2
  let numScales := env.1.2.2.1; let mcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2
  let tail := env.2.1.1; let head := env.2.1.2.1; let ellNum := env.2.1.2.2.1
  let ePos := env.2.1.2.2.2.1; let eNeg := env.2.1.2.2.2.2
  let inDeg := env.2.2.1; let outDeg := env.2.2.2.1; let xs := env.2.2.2.2
  let xiBits := roundSliceBits (tIdx * slLen) k xs
  let tr := taPrepTrial ((n, k, demScale), (ePos, eNeg, inDeg, outDeg, xiBits))
  let scEnv : TaScaleEnv :=
    (((n, m, U_mc, upper_int, costScale), (kapNum, kapDen, powCap, mcLen, tIdx * slLen + k)),
     (tail, head, ellNum, tr, xs))
  let scFin := Countdown.output taScaleRem taScaleFlag (taScaleStep mcRun)
    ((numScales, 0, 1), cur, scEnv)
  ((rem - 1, tIdx + 1), scFin.2.1, env)

private noncomputable def taTrialStepRegion {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) : VerifiedRegion (taTrialStep mcRun) :=
  ((verified_moving_action (fun s : TaTrialState =>
      let env := s.2.2
      let k := env.1.1.2.2.1; let slLen := env.1.2.2.2.2
      (((s.1.2 * slLen, k), env.2.2.2.2),
       (s.1, s.2.1, env.1, env.2.1, env.2.2.1, env.2.2.2.1))))
    |>.thenDo (taSliceWinReg.first
      ((ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
        (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × ((ℕ × ℕ) × TaBestCut ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ) =>
        let xs := z.1.1.2; let xiBits := z.1.2
        let hdr := z.2.1; let cur := z.2.2.1; let e1 := z.2.2.2.1
        let a5 := z.2.2.2.2.1; let inDeg := z.2.2.2.2.2.1; let outDeg := z.2.2.2.2.2.2
        ((a5.2.2.2.1, a5.2.2.2.2, inDeg, outDeg),
         (xiBits, xs, hdr, cur, e1, a5.1, a5.2.1, a5.2.2.1))))
    |>.thenDo (taCopy4Reg.first
      (List ℕ × List ℕ × (ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
        List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (List ℕ × List ℕ × (ℕ × ℕ) × TaBestCut ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
            List ℕ × List ℕ × List ℕ) =>
        let c1 := z.1.1; let c2 := z.1.2
        let xiBits := z.2.1; let xs := z.2.2.1; let hdr := z.2.2.2.1
        let cur := z.2.2.2.2.1; let e1 := z.2.2.2.2.2.1
        let tail := z.2.2.2.2.2.2.1; let head := z.2.2.2.2.2.2.2.1
        let ell := z.2.2.2.2.2.2.2.2
        ((((e1.1.1, e1.1.2.2.1, e1.2.1.2.1),
           (c1.1, c1.2.1, c1.2.2.1, c1.2.2.2, xiBits)) : TaPrepTrialIn),
         (c2, xs, hdr, cur, e1, tail, head, ell))))
    |>.thenDo (taPrepTrialRegion.first
      ((List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × (ℕ × ℕ) × TaBestCut ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
        List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : TaTrialArrays × ((List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ ×
          (ℕ × ℕ) × TaBestCut ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
          List ℕ × List ℕ × List ℕ) =>
        let tr := z.1; let c2 := z.2.1; let xs := z.2.2.1
        let hdr := z.2.2.2.1; let cur := z.2.2.2.2.1; let e1 := z.2.2.2.2.2.1
        let tail := z.2.2.2.2.2.2.1; let head := z.2.2.2.2.2.2.2.1
        let ell := z.2.2.2.2.2.2.2.2
        let n := e1.1.1; let m := e1.1.2.1; let k := e1.1.2.2.1
        let U_mc := e1.1.2.2.2.1; let upper_int := e1.1.2.2.2.2
        let costScale := e1.2.1.1; let kapNum := e1.2.1.2.2.1
        let kapDen := e1.2.1.2.2.2.1; let powCap := e1.2.1.2.2.2.2
        let numScales := e1.2.2.1; let mcLen := e1.2.2.2.1; let slLen := e1.2.2.2.2
        let scEnv : TaScaleEnv :=
          (((n, m, U_mc, upper_int, costScale),
            (kapNum, kapDen, powCap, mcLen, hdr.2 * slLen + k)),
           (tail, head, ell, tr, xs))
        ((((numScales, 0, 1), cur, scEnv) : TaScaleState), (c2, hdr, e1))))
    |>.thenDo ((taScaleLoopRegion mcReg).first
      ((List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : TaScaleState × ((List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × ℕ) ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) =>
        let scFin := z.1; let c2 := z.2.1; let hdr := z.2.2.1; let e1 := z.2.2.2
        let tail := scFin.2.2.2.1; let head := scFin.2.2.2.2.1
        let ell := scFin.2.2.2.2.2.1; let xs := scFin.2.2.2.2.2.2.2
        ((hdr.1 - 1, hdr.2 + 1), scFin.2.1,
         (e1, ((tail, head, ell, c2.1, c2.2.1), (c2.2.2.1, c2.2.2.2, xs)))))))
    |>.congr (fun s => by
      dsimp only [taTrialStep, Countdown.output, taScaleRem]
      set xiB := roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2) s.2.2.1.1.2.2.1 s.2.2.2.2.2.2
      set s0 : TaScaleState :=
        ((s.2.2.1.2.2.1, 0, 1), s.2.1,
         (((s.2.2.1.1.1, s.2.2.1.1.2.1, s.2.2.1.1.2.2.2.1, s.2.2.1.1.2.2.2.2, s.2.2.1.2.1.1),
           (s.2.2.1.2.1.2.2.1, s.2.2.1.2.1.2.2.2.1, s.2.2.1.2.1.2.2.2.2, s.2.2.1.2.2.2.1,
            s.1.2 * s.2.2.1.2.2.2.2 + s.2.2.1.1.2.2.1)),
          (s.2.2.2.1.1, s.2.2.2.1.2.1, s.2.2.2.1.2.2.1,
           taPrepTrial ((s.2.2.1.1.1, s.2.2.1.1.2.2.1, s.2.2.1.2.1.2.1),
             (s.2.2.2.1.2.2.2.1, s.2.2.2.1.2.2.2.2, s.2.2.2.2.1, s.2.2.2.2.2.1, xiB)),
           s.2.2.2.2.2.2)))
      have hpres : (Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.2 = s0.2.2 :=
        (taScaleLoop_preserves mcRun s.2.2.1.2.2.1 s0).1
      change ((s.1.1 - 1, s.1.2 + 1),
        (Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.1,
        (s.2.2.1,
         (((Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.2.2.1,
           (Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.2.2.2.1,
           (Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.2.2.2.2.1,
           s.2.2.2.1.2.2.2.1, s.2.2.2.1.2.2.2.2),
          (s.2.2.2.2.1, s.2.2.2.2.2.1,
           (Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.2.2.2.2.2.2)))) =
        ((s.1.1 - 1, s.1.2 + 1),
         (Countdown.run taScaleFlag (taScaleStep mcRun) s.2.2.1.2.2.1 s0).2.1, s.2.2)
      rw [hpres])

private def taTrialBound {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) :
    IterationBound (Kernel.call (taTrialStep mcRun) (taTrialStepRegion mcReg).plan.cost) where
  cap := (Envelope.plus.thenDo Envelope.plus).thenDo (Envelope.linear 2)
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2 ∧
      SizeOK (4 * m) s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21.widen (by omega), h22⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, ht, hcur, henv⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have htv := SizeOK.nat_iff.mp ht
    have hn_lt : s.2.2.1.1.1 < m :=
      SizeOK.nat_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp henv).1).1).1
    unfold taTrialStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), ?_, henv⟩
    exact (taScaleLoop_preserves mcRun s.2.2.1.2.2.1 _).2 hm hn_lt hcur
  fits := by
    intro m t s _ hst
    obtain ⟨_, hrem, ht, hcur, henv⟩ := hst
    change SizeOK (((m + m) + (m + m)) + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), ht.widen (by omega)⟩,
      SizeOK.pair_iff.mpr ⟨hcur.widen (by omega), henv.widen (by omega)⟩⟩

private instance : Growth taTrialRem := by unfold taTrialRem; infer_instance

private noncomputable def taTrialLoopRegion {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) :
    VerifiedRegion (Countdown.output taTrialRem taTrialFlag (taTrialStep mcRun)) :=
  VerifiedRegion.countdown taTrialRem taTrialFlag (taTrialStep mcRun)
    (taTrialStepRegion mcReg)
    (compile_checked_probe(Countdown.more taTrialRem taTrialFlag))
    (fun s _ => by unfold taTrialRem taTrialStep; rfl)
    (taTrialBound mcReg)

/-! #### Top-Level Compiled Core (`taRoundCoreFn`, `taRoundCoreRegionImpl`) -/

private def taIdScoreWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth taIdScoreWork := by unfold taIdScoreWork; infer_instance

private noncomputable def taIdScoreReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (fun v => v))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) (fun _ v => v),
    taIdScoreWork, fill_cost (fun n : ℕ => n) (fun _ v => v))

/-- Pure functional parameter-free `T_a(ξ)` rounding core parameterized by
`(a, C_mc, d_mc, mcRun)`. -/
def taRoundCoreFn (a C_mc d_mc : ℕ) (mcRun : List ℕ × List ℕ → Output)
    (u : TaRoundFlat × List ℕ) : Output :=
  let x := u.1; let xs := u.2
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2.1
  let U := x.1.1.2.2.2.1; let embedDen := x.1.1.2.2.2.2
  let ellDen := x.1.2.1; let kapNum := x.1.2.2.1; let kapDen := x.1.2.2.2.1
  let deltaDen := x.1.2.2.2.2.2
  let tail := x.2.1; let head := x.2.2.1; let ellNum := x.2.2.2.1
  let ePos := x.2.2.2.2.1; let eNeg := x.2.2.2.2.2
  let degs := taGraphDegs n m tail head
  let R_val := 2 * (2 + n + m + k + U) + 128
  let logR := Nat.clog 2 R_val + 1
  let numScales := Nat.clog 2 (40 * n) + 1
  let M := taMScale n m k U kapNum deltaDen
  let U_mc := taUMc n m k U embedDen ellDen kapNum deltaDen
  let upper_int := taUpperInt n m k U embedDen ellDen kapNum deltaDen
  let costScale := M * n * embedDen
  let demScale := M * 2 * ellDen
  let powCap := 160 * n + 2
  let mcLen := C_mc * 60 * (n + m + 1) * (11 * logR) ^ d_mc
  let slLen := k + numScales * mcLen
  let numTrials := 64 * (a + 1) * logR
  let initSw := minCutSweep ((n, m, n, kapDen, 327680 * kapNum),
    (tail, head, (List.range n).map (fun v => v)))
  let initBest := taClampBest n initSw
  let env : TaTrialEnv :=
    (((n, m, k, U_mc, upper_int), (costScale, demScale, kapNum, kapDen, powCap),
      (numScales, mcLen, slLen)),
     ((tail, head, ellNum, ePos, eNeg), (degs.1, degs.2, xs)))
  let fin := Countdown.output taTrialRem taTrialFlag (taTrialStep mcRun)
    ((numTrials, 0), initBest, env)
  (fin.2.1.1.1, 1, fin.2.1.2, [])

private theorem taRoundCore_binary_flag (a C_mc d_mc : ℕ)
    (mcRun : List ℕ × List ℕ → Output) (u : TaRoundFlat × List ℕ) :
    (taRoundCoreFn a C_mc d_mc mcRun u).1 = 0 ∨
    (taRoundCoreFn a C_mc d_mc mcRun u).1 = 1 := by
  have hclamp : ∀ n out, (taClampBest n out).1.1 = 0 ∨ (taClampBest n out).1.1 = 1 := by
    intro n out; unfold taClampBest; split_ifs <;> simp
  have hupd : ∀ b1 b2, (b1.1.1 = 0 ∨ b1.1.1 = 1) → (b2.1.1 = 0 ∨ b2.1.1 = 1) →
      (taBestUpdate b1 b2).1.1 = 0 ∨ (taBestUpdate b1 b2).1.1 = 1 := by
    intro b1 b2 h1 h2; unfold taBestUpdate; split_ifs <;> assumption
  have hsc : ∀ rem s, (s.2.1.1.1 = 0 ∨ s.2.1.1.1 = 1) →
      (Countdown.run taScaleFlag (taScaleStep mcRun) rem s).2.1.1.1 = 0 ∨
      (Countdown.run taScaleFlag (taScaleStep mcRun) rem s).2.1.1.1 = 1 := by
    intro rem; induction rem with
    | zero => intro s hs; exact hs
    | succ rem ih =>
      intro s hs
      simp only [Countdown.run, taScaleFlag, ↓reduceIte]
      apply ih; unfold taScaleStep; dsimp only
      split_ifs
      · exact hupd _ _ (hupd _ _ hs (hclamp _ _)) (hclamp _ _)
      · exact hs
  have htr : ∀ rem s, (s.2.1.1.1 = 0 ∨ s.2.1.1.1 = 1) →
      (Countdown.run taTrialFlag (taTrialStep mcRun) rem s).2.1.1.1 = 0 ∨
      (Countdown.run taTrialFlag (taTrialStep mcRun) rem s).2.1.1.1 = 1 := by
    intro rem; induction rem with
    | zero => intro s hs; exact hs
    | succ rem ih =>
      intro s hs
      simp only [Countdown.run, taTrialFlag, ↓reduceIte]
      apply ih; unfold taTrialStep; dsimp only
      exact hsc _ _ hs
  unfold taRoundCoreFn; dsimp only
  exact htr _ _ (hclamp _ _)

private def taEmptyPairWork (_u : TaTrialState) : ℕ := 4
private instance : Growth taEmptyPairWork := by unfold taEmptyPairWork; infer_instance

private noncomputable def taEmptyPairReg :
    VerifiedRegion (fun u : TaTrialState =>
      (u, (List.range 0).map (fun _ => ((0 : ℕ), (0 : ℕ))))) :=
  verified_bounded(Algorithm.fillRows (fun _ : TaTrialState => (0 : ℕ))
    (fun _ _ => ((0 : ℕ), (0 : ℕ))),
    taEmptyPairWork,
    fill_cost (fun _ : TaTrialState => (0 : ℕ)) (fun _ _ => ((0 : ℕ), (0 : ℕ))))

/-- Compiled Word-RAM `VerifiedRegion` for `taRoundCoreFn`. -/
noncomputable def taRoundCoreRegionImpl (a C_mc d_mc : ℕ)
    {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun) :
    VerifiedRegion (taRoundCoreFn a C_mc d_mc mcRun) :=
  -- Step 1: copy `(tail, head)` twice: once for `taGraphDegs`, once for `initSw`.
  ((verified_moving_action (fun u : TaRoundFlat × List ℕ =>
      ((u.1.2.1, u.1.2.2.1),
       (u.1.1, u.1.2.2.2.1, u.1.2.2.2.2.1, u.1.2.2.2.2.2, u.2))))
    |>.thenDo (taCopy2Reg.first
      (TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          (TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.1.2, (z.1.1, z.2))))
    |>.thenDo (taCopy2Reg.first
      ((List ℕ × List ℕ) × TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          ((List ℕ × List ℕ) × TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let th1 := z.2.1; let th2 := z.1.1; let th3 := z.1.2
        let md := z.2.2.1
        (((md.1.1, md.1.2.1), th1), (th2, th3, z.2.2))))
    |>.thenDo (taGraphDegsRegion.first
      ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    -- Step 2: compute `initSw := minCutSweep` on `score_id := List.range n`.
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.2.1.1.1, (z.1, z.2))))
    |>.thenDo (taIdScoreReg.first
      ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          (List ℕ × List ℕ) × TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let n := z.1.1; let idSc := z.1.2
        let degs := z.2.1; let th2 := z.2.2.1; let th3 := z.2.2.2.1
        let md := z.2.2.2.2.1
        ((((n, md.1.2.1, n, md.2.2.2.1, 327680 * md.2.2.1),
           (th2.1, th2.2, idSc)) : MinCutSweepInput),
         (degs, th3, z.2.2.2.2))))
    |>.thenDo (minCutSweepRegion.first
      ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    -- Step 3: compute `logR = Nat.clog 2 R_val + 1`, `numScales = Nat.clog 2 (40 * n) + 1`,
    -- `(11 * logR) ^ d_mc`, and load `(C_mc, a)` from constant table `[C_mc, a]`.
    |>.thenDo (verified_moving_action
      (fun z : MinCutSweepOut × ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let md := z.2.2.2.1
        let initBest := taClampBest md.1.1 z.1
        let R_val := 2 * (2 + md.1.1 + md.1.2.1 + md.1.2.2.1 + md.1.2.2.2.1) + 128
        (R_val, (initBest, z.2))))
    |>.thenDo (ceilLogRegion.first
      (TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let logR := z.1 + 1
        let n := z.2.2.2.2.1.1.1
        (40 * n, (logR, z.2))))
    |>.thenDo (ceilLogRegion.first
      (ℕ × TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let numScales := z.1 + 1; let logR := z.2.1
        (11 * logR, (numScales, logR, z.2.2))))
    |>.thenDo ((powNatRegion d_mc).first
      (ℕ × ℕ × TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × ℕ × TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).first
      (ℕ × ℕ × ℕ × TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ))
    -- Step 4: assemble initial `TaTrialState`, run `taTrialLoopRegion`, and emit `Output`.
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × ℕ × ℕ × TaBestCut × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
          TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let cMc := Coordinates.read z.1 0; let aVal := Coordinates.read z.1 1
        let powLog := z.2.1; let numScales := z.2.2.1; let logR := z.2.2.2.1
        let initBest := z.2.2.2.2.1; let degs := z.2.2.2.2.2.1; let th3 := z.2.2.2.2.2.2.1
        let md := z.2.2.2.2.2.2.2.1
        let ell := z.2.2.2.2.2.2.2.2.1
        let ePos := z.2.2.2.2.2.2.2.2.2.1
        let eNeg := z.2.2.2.2.2.2.2.2.2.2.1
        let xs := z.2.2.2.2.2.2.2.2.2.2.2
        let n := md.1.1; let m := md.1.2.1; let k := md.1.2.2.1
        let U := md.1.2.2.2.1; let embedDen := md.1.2.2.2.2
        let ellDen := md.2.1; let kapNum := md.2.2.1; let kapDen := md.2.2.2.1
        let deltaDen := md.2.2.2.2.2
        let M := taMScale n m k U kapNum deltaDen
        let U_mc := taUMc n m k U embedDen ellDen kapNum deltaDen
        let upper_int := taUpperInt n m k U embedDen ellDen kapNum deltaDen
        let costScale := M * n * embedDen
        let demScale := M * 2 * ellDen
        let powCap := 160 * n + 2
        let mcLen := cMc * 60 * (n + m + 1) * powLog
        let slLen := k + numScales * mcLen
        let numTrials := 64 * (aVal + 1) * logR
        let env : TaTrialEnv :=
          (((n, m, k, U_mc, upper_int), (costScale, demScale, kapNum, kapDen, powCap),
            (numScales, mcLen, slLen)),
           ((th3.1, th3.2, ell, ePos, eNeg), (degs.1, degs.2, xs)))
        (((numTrials, 0), initBest, env) : TaTrialState)))
    |>.thenDo (taTrialLoopRegion mcReg)
    |>.thenDo taEmptyPairReg
    |>.thenDo (verified_moving_action
      (fun z : TaTrialState × List (ℕ × ℕ) =>
        ((z.1.2.1.1.1, 1, z.1.2.1.2, z.2) : Output))))
    |>.congr (fun u => by
      dsimp only [taRoundCoreFn]
      simp only [Coordinates.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.range_zero, List.map_nil])

/-! ### Section 5b: Near-Linear Word-RAM Cost Bound (`taRoundCore_cost_bound`) -/

private theorem taLog2_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    x.log2 ≤ (C.log2 + 1) + d * Nat.clog 2 R := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : C ≤ 2 ^ (Nat.log 2 C + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (Nat.log 2 C + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

private theorem taPow2_le_80n (n : ℕ) (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * n)) :
    2 ^ j ≤ 80 * n := by
  have h1 : 2 ^ j ≤ 2 ^ Nat.clog 2 (40 * n) := Nat.pow_le_pow_right (by decide) hj
  have hgt1 : 1 < 40 * n := by omega
  have hpos : 1 ≤ Nat.clog 2 (40 * n) := Nat.clog_pos (by decide) hgt1
  have hlt : 2 ^ (Nat.clog 2 (40 * n) - 1) < 40 * n :=
    Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt1
  have hpow : 2 ^ Nat.clog 2 (40 * n) = 2 * 2 ^ (Nat.clog 2 (40 * n) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  omega

/-- Polynomial bounds on all intermediate integer parameters of `taRoundCoreFn` in `d.R`. -/
private theorem taRoundData_param_poly (d : TaRoundData) (hd : d.Valid) :
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    128 ≤ d.R ∧
    Nat.clog 2 (40 * d.n) + 1 ≤ 2 * (Nat.clog 2 d.R + 1) ∧
    Nat.clog 2 d.R + 1 ≤ d.R ∧
    M ≤ d.R ^ 6 ∧
    U_mc ≤ d.R ^ 10 ∧
    upper_int ≤ d.R ^ 14 ∧
    costScale ≤ d.R ^ 9 := by
  intro M U_mc upper_int costScale
  have hR128 : 128 ≤ d.R := by unfold TaRoundData.R; omega
  have hnR : d.n ≤ d.R := by unfold TaRoundData.R; omega
  have hmR : d.m ≤ d.R := by unfold TaRoundData.R; omega
  have hkR : d.k ≤ d.R := by unfold TaRoundData.R; omega
  have hUR : d.U ≤ d.R := by unfold TaRoundData.R; omega
  have hkapR : d.kapNum + 1 ≤ d.R := by have := hd.kapNum_le; unfold TaRoundData.R; omega
  have hdelR : d.deltaDen ≤ d.R := by have := hd.deltaDen_le; unfold TaRoundData.R; omega
  have heDR : d.embedDen ≤ d.R := by have := hd.embedDen_le; unfold TaRoundData.R; omega
  have hlDR : d.ellDen ≤ d.R := by have := hd.ellDen_le; unfold TaRoundData.R; omega
  have hnm1 : d.n + d.m + 1 ≤ d.R := by unfold TaRoundData.R; omega
  have hk1R : d.k + 1 ≤ d.R := by unfold TaRoundData.R; omega
  have hU1R : d.U + 1 ≤ d.R := by unfold TaRoundData.R; omega
  have hnumSc : Nat.clog 2 (40 * d.n) + 1 ≤ 2 * (Nat.clog 2 d.R + 1) := by
    have h40 : 40 * d.n ≤ d.R ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hnR
    have h1 : d.R ≤ 2 ^ Nat.clog 2 d.R := Nat.le_pow_clog (by decide) d.R
    have h2 : 40 * d.n ≤ 2 ^ (2 * Nat.clog 2 d.R) := by
      calc 40 * d.n ≤ d.R ^ 2 := h40
        _ ≤ (2 ^ Nat.clog 2 d.R) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * Nat.clog 2 d.R) := by rw [← pow_mul, Nat.mul_comm]
    have := Nat.clog_le_of_le_pow h2; omega
  have hlogR_le : Nat.clog 2 d.R + 1 ≤ d.R := by
    have h1 : d.R ≤ 2 ^ (d.R - 1) := by
      have : d.R - 1 < 2 ^ (d.R - 1) := Nat.lt_two_pow_self
      omega
    have := Nat.clog_le_of_le_pow h1; omega
  have hM_le : M ≤ d.R ^ 6 := by
    have h1 : (d.kapNum + 1) * d.deltaDen ≤ d.R ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hkapR hdelR
    have h1' : (d.kapNum + 1) * d.deltaDen ≤ d.R ^ 4 :=
      h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 ≤ d.R ^ 4 := by
      calc (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2
          ≤ d.R * d.R * d.R ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hnm1 hk1R) (Nat.pow_le_pow_left hU1R 2)
        _ = d.R ^ 4 := by ring
    have h100 : 100 ≤ 100 * d.R ^ 4 := Nat.le_mul_of_pos_right 100 (by positivity)
    have hM8500 : M ≤ 8500 * d.R ^ 4 := by
      dsimp only [M, taMScale]
      have ha1 : 8000 * (d.kapNum + 1) * d.deltaDen =
          8000 * ((d.kapNum + 1) * d.deltaDen) := by ring
      have ha2 : 200 * (d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2 =
          200 * ((d.n + d.m + 1) * (d.k + 1) * (d.U + 1) ^ 2) := by ring
      omega
    have h8500 : 8500 ≤ d.R ^ 2 := by
      have : 128 ^ 2 ≤ d.R ^ 2 := Nat.pow_le_pow_left hR128 2; omega
    calc M ≤ 8500 * d.R ^ 4 := hM8500
      _ ≤ d.R ^ 2 * d.R ^ 4 := Nat.mul_le_mul_right _ h8500
      _ = d.R ^ 6 := by ring
  have hB_le : taBBase d.n d.embedDen d.ellDen ≤ d.R ^ 4 := by
    unfold taBBase
    calc 2 * d.n * d.embedDen * d.ellDen
        = 2 * (d.n * d.embedDen * d.ellDen) := by ring
      _ ≤ d.R * (d.R * d.R * d.R) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hnR heDR) hlDR)
      _ = d.R ^ 4 := by ring
  have hU_le : U_mc ≤ d.R ^ 10 := by
    change M * taBBase d.n d.embedDen d.ellDen ≤ d.R ^ 10
    calc M * taBBase d.n d.embedDen d.ellDen
        ≤ d.R ^ 6 * d.R ^ 4 := Nat.mul_le_mul hM_le hB_le
      _ = d.R ^ 10 := by ring
  have hUcap_le : taUCapInt d.m d.k d.U d.kapNum d.deltaDen ≤ d.R ^ 4 := by
    unfold taUCapInt
    have h1 : (d.kapNum + 1) * d.deltaDen ≤ d.R ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hkapR hdelR
    have h2 : d.k * d.U ≤ d.R ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkR hUR
    have h3 : d.m ≤ d.R ^ 2 := hmR.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
    have h4 : 1 ≤ d.R ^ 2 := Nat.one_le_pow 2 d.R (by omega)
    have h9000 : 9000 ≤ d.R ^ 2 := by
      have : 128 ^ 2 ≤ d.R ^ 2 := Nat.pow_le_pow_left hR128 2; omega
    have hsum : 8000 * (d.kapNum + 1) * d.deltaDen + 2 * d.k * d.U + d.m + 10 ≤
        9000 * d.R ^ 2 := by
      have ha1 : 8000 * (d.kapNum + 1) * d.deltaDen =
          8000 * ((d.kapNum + 1) * d.deltaDen) := by ring
      have ha2 : 2 * d.k * d.U = 2 * (d.k * d.U) := by ring
      omega
    calc _ ≤ 9000 * d.R ^ 2 := hsum
      _ ≤ d.R ^ 2 * d.R ^ 2 := Nat.mul_le_mul_right _ h9000
      _ = d.R ^ 4 := by ring
  have hupper_le : upper_int ≤ d.R ^ 14 := by
    change taUCapInt d.m d.k d.U d.kapNum d.deltaDen * U_mc ≤ d.R ^ 14
    calc _ ≤ d.R ^ 4 * d.R ^ 10 := Nat.mul_le_mul hUcap_le hU_le
      _ = d.R ^ 14 := by ring
  have hcs_le : costScale ≤ d.R ^ 9 := by
    dsimp only [costScale]
    calc M * d.n * d.embedDen
        ≤ d.R ^ 6 * d.R * d.R := Nat.mul_le_mul (Nat.mul_le_mul hM_le hnR) heDR
      _ = d.R ^ 8 := by ring
      _ ≤ d.R ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hR128, hnumSc, hlogR_le, hM_le, hU_le, hupper_le, hcs_le⟩

/-- `inputMetric` of the emitted grounded `MinCostInput` stream is `≤ d.R ^ 21`. -/
private theorem taMinCostStream_inputMetric_le (d : TaRoundData) (hd : d.Valid)
    (ξ : Fin d.k → Bool) {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    inputMetric (Code.encode (Value := ℕ) (PublicInput.encode (taMinCostInput d hd ξ hj))) ≤
      d.R ^ 21 := by
  have hpar := taRoundData_param_poly d hd
  have hR128 := hpar.1
  have hU_le := hpar.2.2.2.2.1
  have hupper_le := hpar.2.2.2.2.2.1
  have hcs_le := hpar.2.2.2.2.2.2
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set costScale := M * d.n * d.embedDen
  set demScale := M * 2 * d.ellDen
  set tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
  set headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
  set ellL := List.ofFn d.ellNum
  set degs := taGraphDegs d.n d.m tailL headL
  set xiBits := (List.ofFn ξ).map (fun b => if b then 1 else 0)
  set tr := taPrepTrial ((d.n, d.k, demScale),
    (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits))
  set u : TaEmitIn := (((d.n, d.m, U_mc, upper_int), costScale, 2 ^ j), (tailL, headL, ellL), tr)
  have hlen : (taEmitMinCostStream u).length ≤ 30 * (d.n + d.m + 1) := by
    unfold taEmitMinCostStream taMcStreamLen; dsimp only [u]
    simp only [List.length_map, List.length_range]; omega
  rw [← taEmitMinCostStream_eq d hd ξ hj]
  apply (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le _
    (d.R ^ 20) ?_).trans
  · have h30 : 30 * (d.n + d.m + 1) ≤ d.R ^ 2 := by
      have hnm : d.n + d.m + 1 ≤ d.R := by unfold TaRoundData.R; omega
      rw [sq]; exact Nat.mul_le_mul (by omega) hnm
    have hR2 : d.R ^ 2 ≤ d.R ^ 20 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 1 ≤ d.R ^ 20 := Nat.one_le_pow 20 d.R (by omega)
    have h21 : 3 * d.R ^ 20 ≤ d.R ^ 21 := by
      have : 3 * d.R ^ 20 ≤ d.R * d.R ^ 20 := Nat.mul_le_mul_right _ (by omega)
      have hp : d.R * d.R ^ 20 = d.R ^ 21 := by ring
      omega
    have hlen' : (taEmitMinCostStream u).length ≤ d.R ^ 20 := hlen.trans (h30.trans hR2)
    change (taEmitMinCostStream u).length + d.R ^ 20 + 1 ≤ d.R ^ 21
    omega
  · intro a ha
    unfold taEmitMinCostStream at ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨idx, _, rfl⟩ := ha
    have htr := taPrepTrial_spec d hd ξ
    have hnR : d.n ≤ d.R := by unfold TaRoundData.R; omega
    have hmR : d.m ≤ d.R := by unfold TaRoundData.R; omega
    have hUR : d.U ≤ d.R := by unfold TaRoundData.R; omega
    have hpow2j : 2 ^ j ≤ 80 * d.n := taPow2_le_80n d.n hd.n_ge_two hj
    have hR1_20 : d.R ≤ d.R ^ 20 :=
      le_trans (by rw [pow_one]) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 20))
    have hU_20 : U_mc ≤ d.R ^ 20 :=
      hU_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hU2_20 : U_mc ^ 2 ≤ d.R ^ 20 := by
      calc U_mc ^ 2 ≤ (d.R ^ 10) ^ 2 := Nat.pow_le_pow_left hU_le 2
        _ = d.R ^ 20 := by ring
    have hup_20 : upper_int ≤ d.R ^ 20 :=
      hupper_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hnm_20 : d.m + 2 * d.n ≤ d.R ^ 20 := by
      have : d.m + 2 * d.n ≤ d.R := by unfold TaRoundData.R; omega
      exact this.trans hR1_20
    have htr_le : ∀ v < d.n,
        tr.1.getD v 0 ≤ d.R ^ 20 ∧ tr.2.1.getD v 0 ≤ d.R ^ 20 ∧
        tr.2.2.1.getD v 0 ≤ d.R ^ 20 ∧ tr.2.2.2.getD v 0 ≤ d.R ^ 20 := by
      intro v hv
      have htv := htr ⟨v, hv⟩
      dsimp only at htv
      have hv_mc := taMinCostData_valid d hd ξ (Nat.zero_le _)
      have hdem_sm : ((taMinCostData d ξ 0).demand ⟨v, by change v < d.n + 1; omega⟩).natAbs ≤
          U_mc ^ 2 := hv_mc.1.demand_small ⟨v, by change v < d.n + 1; omega⟩
      have hst1_sm : ((taMinCostData d ξ 0).start
            ⟨d.m + v, by change d.m + v < d.m + 2 * d.n; omega⟩).natAbs ≤
          U_mc ^ 2 := hv_mc.1.start_small ⟨d.m + v, by change d.m + v < d.m + 2 * d.n; omega⟩
      have hst2_sm : ((taMinCostData d ξ 0).start
            ⟨d.m + d.n + v, by change d.m + d.n + v < d.m + 2 * d.n; omega⟩).natAbs ≤
          U_mc ^ 2 :=
        hv_mc.1.start_small ⟨d.m + d.n + v, by change d.m + d.n + v < d.m + 2 * d.n; omega⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htv.1]; omega
      · rw [htv.2.1]; omega
      · rw [htv.2.2.1]; omega
      · rw [htv.2.2.2]; omega
    have htail_le : ∀ e : ℕ, tailL.getD e 0 ≤ d.R ^ 20 := fun e => by
      by_cases he : e < d.m
      · rw [List.getD_eq_getElem _ _ (by simp [tailL, he]), List.getElem_ofFn]
        exact le_trans (le_of_lt (d.tail ⟨e, he⟩).isLt) (hnR.trans hR1_20)
      · rw [List.getD_eq_default _ _ (by simp [tailL]; omega)]; exact Nat.zero_le _
    have hhead_le : ∀ e : ℕ, headL.getD e 0 ≤ d.R ^ 20 := fun e => by
      by_cases he : e < d.m
      · rw [List.getD_eq_getElem _ _ (by simp [headL, he]), List.getElem_ofFn]
        exact le_trans (le_of_lt (d.head ⟨e, he⟩).isLt) (hnR.trans hR1_20)
      · rw [List.getD_eq_default _ _ (by simp [headL]; omega)]; exact Nat.zero_le _
    have hell_le : ∀ v : ℕ, ellL.getD v 0 ≤ d.U := fun v => by
      by_cases hv : v < d.n
      · rw [List.getD_eq_getElem _ _ (by simp [ellL, hv]), List.getElem_ofFn]
        exact hd.ellNum_le ⟨v, hv⟩
      · rw [List.getD_eq_default _ _ (by simp [ellL]; omega)]; exact Nat.zero_le _
    have hcost_le : ∀ e : ℕ,
        costScale * 2 ^ j * (ellL.getD (tailL.getD e 0) 0 + ellL.getD (headL.getD e 0) 0) ≤
          d.R ^ 20 := fun e => by
      have h1 : ellL.getD (tailL.getD e 0) 0 + ellL.getD (headL.getD e 0) 0 ≤ 2 * d.U := by
        have := hell_le (tailL.getD e 0); have := hell_le (headL.getD e 0); omega
      have h2 : 2 ^ j ≤ d.R ^ 2 := by
        calc 2 ^ j ≤ 80 * d.n := hpow2j
          _ ≤ d.R * d.R := Nat.mul_le_mul (by omega) hnR
          _ = d.R ^ 2 := by ring
      have h3 : ellL.getD (tailL.getD e 0) 0 + ellL.getD (headL.getD e 0) 0 ≤ d.R ^ 2 := by
        calc _ ≤ 2 * d.U := h1
          _ ≤ d.R * d.R := Nat.mul_le_mul (by omega) hUR
          _ = d.R ^ 2 := by ring
      calc costScale * 2 ^ j * (ellL.getD (tailL.getD e 0) 0 + ellL.getD (headL.getD e 0) 0)
          ≤ d.R ^ 9 * d.R ^ 2 * d.R ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hcs_le h2) h3
        _ = d.R ^ 13 := by ring
        _ ≤ d.R ^ 20 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold taEmitWord; dsimp only [u]
    by_cases h0 : idx = 0
    · rw [if_pos h0]; omega
    rw [if_neg h0]
    by_cases h1 : idx = 1
    · rw [if_pos h1]; omega
    rw [if_neg h1]
    by_cases h2 : idx = 2
    · rw [if_pos h2]; omega
    rw [if_neg h2]
    by_cases h3 : idx = 3
    · rw [if_pos h3]; omega
    rw [if_neg h3]
    by_cases h4 : idx = 4
    · rw [if_pos h4]; omega
    rw [if_neg h4]
    by_cases h5 : idx = 5
    · rw [if_pos h5]; omega
    rw [if_neg h5]
    by_cases h6 : idx = 6
    · rw [if_pos h6]; omega
    rw [if_neg h6]
    by_cases h7 : idx = 7
    · rw [if_pos h7]; omega
    rw [if_neg h7]
    by_cases h8 : idx = 8
    · rw [if_pos h8]; omega
    rw [if_neg h8]
    by_cases hs1 : idx < 9 + 9 * (d.m + 2 * d.n)
    · rw [if_pos hs1]
      set k := idx - 9; set e := k / 9; set c := k % 9
      by_cases hc0 : c = 0; · rw [if_pos hc0]; omega
      rw [if_neg hc0]
      by_cases hc1 : c = 1
      · rw [if_pos hc1]; split_ifs
        · exact htail_le e
        · omega
        · omega
      rw [if_neg hc1]
      by_cases hc2 : c = 2
      · rw [if_pos hc2]; split_ifs
        · exact hhead_le e
        · omega
        · omega
      rw [if_neg hc2]
      by_cases hc3 : c = 3; · rw [if_pos hc3]; omega
      rw [if_neg hc3]
      by_cases hc4 : c = 4; · rw [if_pos hc4]; omega
      rw [if_neg hc4]
      by_cases hc5 : c = 5; · rw [if_pos hc5]; omega
      rw [if_neg hc5]
      by_cases hc6 : c = 6; · rw [if_pos hc6]; omega
      rw [if_neg hc6]
      by_cases hc7 : c = 7
      · rw [if_pos hc7]
        split_ifs with he1 he2
        · omega
        · exact (htr_le (e - d.m) (by omega)).2.2.1
        · by_cases he3 : e - (d.m + d.n) < d.n
          · exact (htr_le (e - (d.m + d.n)) he3).2.2.2
          · rw [List.getD_eq_default _ _ (by
              have : tr.2.2.2.length = d.n := by simp [tr, taPrepTrial]
              omega)]; exact Nat.zero_le _
      rw [if_neg hc7]; omega
    rw [if_neg hs1]
    set off2 := 9 + 9 * (d.m + 2 * d.n)
    by_cases hoff2 : idx = off2
    · rw [if_pos hoff2]; omega
    rw [if_neg hoff2]
    by_cases hs2 : idx < off2 + 1 + 3 * (d.n + 1)
    · rw [if_pos hs2]
      set k := idx - (off2 + 1); set v := k / 3; set c := k % 3
      by_cases hc0 : c = 0; · rw [if_pos hc0]; omega
      rw [if_neg hc0]
      by_cases hc1 : c = 1
      · rw [if_pos hc1]; split_ifs with hv
        · exact (htr_le v hv).1
        · omega
      rw [if_neg hc1]
      split_ifs with hv
      · exact (htr_le v hv).2.1
      · omega
    rw [if_neg hs2]
    set off3 := off2 + 1 + 3 * (d.n + 1)
    by_cases hoff3 : idx = off3
    · rw [if_pos hoff3]; omega
    rw [if_neg hoff3]
    set k := idx - (off3 + 1); set e := k / 3; set c := k % 3
    by_cases hc0 : c = 0; · rw [if_pos hc0]; omega
    rw [if_neg hc0]
    by_cases hc1 : c = 1
    · rw [if_pos hc1]; split_ifs
      · exact hcost_le e
      · exact hU_20
    rw [if_neg hc1]; omega

/-- Per-scale-step near-linear cost bound inside `taRoundCoreRegionImpl`. -/
private theorem taScaleStep_cost_bound (C_mc0 d_mc0 C_mcc0 d_mcc0 C_mcm0 d_mcm0 : ℕ)
    {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun)
    (hMC_cost : ∀ (x : MinCostInput) (w : List ℕ),
      mcReg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), w) ≤
        C_mcc0 * (PublicInput.size x + w.length + 1) * (logScale x) ^ d_mcc0)
    (hMC_met : ∀ (x : MinCostInput) (w : List ℕ),
      inputMetric (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), w)) ≤
        C_mcm0 * (inputMetric (Code.encode (Value := ℕ) (PublicInput.encode x)) +
          inputMetric w + PublicInput.R x + 2) ^ d_mcm0)
    (d : TaRoundData) (hd : d.Valid) (xs : List ℕ)
    (ξ : Fin d.k → Bool) (baseOff rem j : ℕ) (cur : TaBestCut)
    (hj : j ≤ Nat.clog 2 (40 * d.n)) :
    let C_mc := C_mc0 + 1
    let d_mc := d_mc0
    let C_mcc := C_mcc0 + 1
    let d_mcc := d_mcc0
    let C_mcm := C_mcm0 + 1
    let d_mcm := d_mcm0 + 1
    let C_in := C_mc * 60 * 11 ^ d_mc + 10
    let d_in := d_mc + 21
    let C_sc := 16 * C_mcm * C_in ^ d_mcm + 16
    let d_sc := d_mcm * d_in + 12
    let C_step_sc := 600 + 250 * (C_sc.log2 + d_sc + 6) +
      200 * C_mc * 11 ^ d_mc + 60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc)
    let logR := Nat.clog 2 d.R + 1
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    let demScale := M * 2 * d.ellDen
    let powCap := 160 * d.n + 2
    let mcLen := C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc
    let tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
    let headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
    let ellL := List.ofFn d.ellNum
    let degs := taGraphDegs d.n d.m tailL headL
    let xiBits := (List.ofFn ξ).map (fun b => if b then 1 else 0)
    let tr := taPrepTrial ((d.n, d.k, demScale),
      (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits))
    let scEnv : TaScaleEnv :=
      (((d.n, d.m, U_mc, upper_int, costScale), (d.kapNum, d.kapDen, powCap, mcLen, baseOff)),
       (tailL, headL, ellL, tr, xs))
    (taScaleStepRegion mcReg).plan.cost ((rem, j, 2 ^ j), cur, scEnv) ≤
      C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) := by
  intro C_mc d_mc C_mcc d_mcc C_mcm d_mcm C_in d_in C_sc d_sc C_step_sc logR M U_mc upper_int
    costScale demScale powCap mcLen tailL headL ellL degs xiBits tr scEnv
  have hpar := taRoundData_param_poly d hd
  have hR128 := hpar.1
  have hlogR_le_R := hpar.2.2.1
  have hU_le := hpar.2.2.2.2.1
  have hcs_le := hpar.2.2.2.2.2.2
  have hn2 := hd.n_ge_two
  have hlogR1 : 1 ≤ logR := by omega
  have htail_len : tailL.length = d.m := by simp [tailL]
  have hhead_len : headL.length = d.m := by simp [headL]
  have hell_len : ellL.length = d.n := by simp [ellL]
  have hlog2n : (2 * d.n).log2 ≤ logR := by
    have h1 : 2 * d.n ≤ d.R := by unfold TaRoundData.R; omega
    have h2 : d.R ≤ 2 ^ Nat.clog 2 d.R := Nat.le_pow_clog (by decide) d.R
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (h1.trans h2)).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
      |>.trans (by omega)
  have hmcLen_le_R : mcLen ≤ C_mc * 60 * 11 ^ d_mc * d.R ^ (d_mc + 1) := by
    have hnmR : d.n + d.m + 1 ≤ d.R := by unfold TaRoundData.R; omega
    have h11 : (11 * logR) ^ d_mc ≤ 11 ^ d_mc * d.R ^ d_mc := by
      rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogR_le_R d_mc)
    calc mcLen = C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc := rfl
      _ ≤ C_mc * 60 * d.R * (11 ^ d_mc * d.R ^ d_mc) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hnmR) h11
      _ = C_mc * 60 * 11 ^ d_mc * d.R ^ (d_mc + 1) := by rw [pow_succ']; ring
  set mcIn := taMinCostInput d hd ξ hj
  set rawMc := Code.encode (Value := ℕ) (PublicInput.encode mcIn)
  set mcBits := roundSliceBits (baseOff + j * mcLen) mcLen xs
  have hraw_eq : taEmitMinCostStream (((d.n, d.m, U_mc, upper_int), costScale, 2 ^ j),
      (tailL, headL, ellL), tr) = rawMc := taEmitMinCostStream_eq d hd ξ hj
  have hmc_bds := taMinCostInput_size_R_bounds d hd ξ hj
  have hmcBits_len : mcBits.length = mcLen := by simp [mcBits, roundSliceBits]
  have hmcBits_met : inputMetric mcBits ≤ mcLen + 2 := by
    apply (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le mcBits
      1 ?_).trans
    · rw [hmcBits_len]
    · intro b hb; simp only [mcBits, roundSliceBits, List.mem_map] at hb
      obtain ⟨_, _, rfl⟩ := hb; split_ifs <;> omega
  have hprep_c := taScalePrepReg_cost ((rem, j, 2 ^ j), cur, scEnv)
  have hstep_c := taScaleStepRegion_cost mcReg ((rem, j, 2 ^ j), cur, scEnv)
  have hprep_eq : taScalePrepFn ((rem, j, 2 ^ j), cur, scEnv) =
      ((rawMc, mcBits), ((rem, j, 2 ^ j), cur, scEnv)) := by
    unfold taScalePrepFn; dsimp only [scEnv]; rw [hraw_eq]
  rw [hprep_eq] at hstep_c
  have hmc_c : mcReg.plan.cost (rawMc, mcBits) ≤
      60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc) * (d.n + d.m + 1) *
        logR ^ (d_mcc + d_mc + 1) := by
    have h1 := hMC_cost mcIn mcBits
    rw [hmcBits_len] at h1
    have hsz_add : PublicInput.size mcIn + mcLen + 1 ≤
        60 * (C_mc + 2) * (d.n + d.m + 1) * (11 * logR) ^ d_mc := by
      have h11p : 1 ≤ (11 * logR) ^ d_mc := Nat.one_le_pow _ _ (by omega)
      have h60 : 60 * (d.n + d.m + 1) + 1 ≤ 120 * (d.n + d.m + 1) := by omega
      have h120 : 120 * (d.n + d.m + 1) ≤ 120 * (d.n + d.m + 1) * (11 * logR) ^ d_mc :=
        Nat.le_mul_of_pos_right _ h11p
      have hdist : 60 * (C_mc + 2) * (d.n + d.m + 1) * (11 * logR) ^ d_mc =
          C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc +
          120 * (d.n + d.m + 1) * (11 * logR) ^ d_mc := by ring
      have hsz_mc : PublicInput.size mcIn ≤ 60 * (d.n + d.m + 1) := hmc_bds.1
      change PublicInput.size mcIn + C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc + 1 ≤ _
      omega
    have hlog_pow : (logScale mcIn) ^ d_mcc ≤ (11 * logR) ^ d_mcc :=
      Nat.pow_le_pow_left hmc_bds.2.2.2 d_mcc
    have hpow_le : logR ^ (d_mcc + d_mc) ≤ logR ^ (d_mcc + d_mc + 1) :=
      Nat.pow_le_pow_right hlogR1 (by omega)
    calc mcReg.plan.cost (rawMc, mcBits)
        ≤ C_mcc0 * (PublicInput.size mcIn + mcLen + 1) * (logScale mcIn) ^ d_mcc := h1
      _ ≤ C_mcc * (60 * (C_mc + 2) * (d.n + d.m + 1) * (11 * logR) ^ d_mc) *
            (11 * logR) ^ d_mcc :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsz_add) hlog_pow
      _ = 60 * C_mcc * (C_mc + 2) * (11 * logR) ^ (d_mcc + d_mc) * (d.n + d.m + 1) := by
          rw [pow_add]; ring
      _ = 60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc) * (d.n + d.m + 1) *
            logR ^ (d_mcc + d_mc) := by rw [Nat.mul_pow]; ring
      _ ≤ 60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc) * (d.n + d.m + 1) *
            logR ^ (d_mcc + d_mc + 1) := Nat.mul_le_mul_left _ hpow_le
  set yOut := mcRun (rawMc, mcBits)
  have hyOut_met : inputMetric yOut ≤ C_mcm * C_in ^ d_mcm * d.R ^ (d_mcm * d_in) := by
    have hm1 := hMC_met mcIn mcBits
    have hraw_met : inputMetric rawMc ≤ d.R ^ 21 := taMinCostStream_inputMetric_le d hd ξ hj
    have hRmc : PublicInput.R mcIn ≤ d.R ^ 10 := hmc_bds.2.2.1
    have harg : inputMetric rawMc + inputMetric mcBits + PublicInput.R mcIn + 2 ≤
        C_in * d.R ^ d_in := by
      have h21 : d.R ^ 21 ≤ d.R ^ d_in := Nat.pow_le_pow_right (by omega) (by omega)
      have h10 : d.R ^ 10 ≤ d.R ^ d_in := Nat.pow_le_pow_right (by omega) (by omega)
      have hdm : d.R ^ (d_mc + 1) ≤ d.R ^ d_in := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 1 ≤ d.R ^ d_in := Nat.one_le_pow _ _ (by omega)
      have hmc1 : mcLen ≤ C_mc * 60 * 11 ^ d_mc * d.R ^ d_in :=
        hmcLen_le_R.trans (Nat.mul_le_mul_left _ hdm)
      have hdist : C_in * d.R ^ d_in =
          C_mc * 60 * 11 ^ d_mc * d.R ^ d_in + 10 * d.R ^ d_in := by
        dsimp only [C_in]; ring
      omega
    have hpow_m : (inputMetric rawMc + inputMetric mcBits + PublicInput.R mcIn + 2) ^ d_mcm0 ≤
        (C_in * d.R ^ d_in) ^ d_mcm :=
      (Nat.pow_le_pow_right (by omega) (by dsimp only [d_mcm]; omega)).trans
        (Nat.pow_le_pow_left harg d_mcm)
    calc inputMetric yOut
        ≤ C_mcm0 * (inputMetric rawMc + inputMetric mcBits + PublicInput.R mcIn + 2) ^ d_mcm0 := hm1
      _ ≤ C_mcm * (C_in * d.R ^ d_in) ^ d_mcm := Nat.mul_le_mul (by omega) hpow_m
      _ = C_mcm * C_in ^ d_mcm * d.R ^ (d_mcm * d_in) := by
          rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm d_in d_mcm]; ring
  have hSmax_le : (taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ j),
      (tailL, headL, ellL), yOut)).1 ≤ C_sc * d.R ^ d_sc := by
    have hell_ub : ∀ v, ellL.getD v 0 ≤ d.U := fun v => by
      by_cases hv : v < d.n
      · rw [List.getD_eq_getElem _ _ (by simp [ellL, hv]), List.getElem_ofFn]
        exact hd.ellNum_le ⟨v, hv⟩
      · rw [List.getD_eq_default _ _ (by simp [ellL]; omega)]; exact Nat.zero_le _
    have hs1 := taBuildScores_Smax_le d.n d.m U_mc costScale (2 ^ j) d.U
      tailL headL ellL yOut hell_ub
    have hM1 : inputMetric yOut + 1 ≤ (C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in) := by
      have h1 : 1 ≤ d.R ^ (d_mcm * d_in) := Nat.one_le_pow _ _ (by omega)
      have hdist : (C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in) =
          C_mcm * C_in ^ d_mcm * d.R ^ (d_mcm * d_in) + d.R ^ (d_mcm * d_in) := by ring
      omega
    have h2j_R : 2 ^ j ≤ d.R ^ 2 := by
      have h1 := taPow2_le_80n d.n hn2 hj
      have hnR : d.n ≤ d.R := by unfold TaRoundData.R; omega
      calc 2 ^ j ≤ 80 * d.n := h1
        _ ≤ d.R * d.R := Nat.mul_le_mul (by omega) hnR
        _ = d.R ^ 2 := by ring
    have hUR : d.U ≤ d.R := by unfold TaRoundData.R; omega
    have hmR : d.m ≤ d.R := by unfold TaRoundData.R; omega
    have hterm1 : 4 * U_mc * (inputMetric yOut + 1) ≤
        4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc := by
      calc 4 * U_mc * (inputMetric yOut + 1)
          ≤ 4 * d.R ^ 10 * ((C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hU_le) hM1
        _ = 4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in + 10) := by
            rw [pow_add]; ring
        _ ≤ 4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d_sc]; omega))
    have hterm2 : 2 * costScale * 2 ^ j * (inputMetric yOut + 1) * d.U ≤
        2 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc := by
      calc 2 * costScale * 2 ^ j * (inputMetric yOut + 1) * d.U
          ≤ 2 * d.R ^ 9 * d.R ^ 2 * ((C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in)) * d.R :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcs_le) h2j_R) hM1) hUR
        _ = 2 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc := by
            dsimp only [d_sc]; ring
    have hterm3 : 4 * d.m * (inputMetric yOut + 1) * U_mc ≤
        4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc := by
      calc 4 * d.m * (inputMetric yOut + 1) * U_mc
          ≤ 4 * d.R * ((C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in)) * d.R ^ 10 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hmR) hM1) hU_le
        _ = 4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ (d_mcm * d_in + 11) := by
            rw [pow_add]; ring
        _ ≤ 4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d_sc]; omega))
    have hsum10 : 10 * (C_mcm * C_in ^ d_mcm + 1) ≤ C_sc := by
      have h16 : 16 * C_mcm * C_in ^ d_mcm = 16 * (C_mcm * C_in ^ d_mcm) := by ring
      dsimp only [C_sc]; omega
    have hmul10 := Nat.mul_le_mul_right (d.R ^ d_sc) hsum10
    have hdist : 4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc +
        2 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc +
        4 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc =
        10 * (C_mcm * C_in ^ d_mcm + 1) * d.R ^ d_sc := by ring
    dsimp only at hs1; omega
  have hlogS : (taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ j),
      (tailL, headL, ellL), yOut)).1.log2 + (2 * d.n).log2 + 2 ≤
      (C_sc.log2 + d_sc + 6) * logR := by
    have h1 := taLog2_le_poly _ hSmax_le
    have hdist : (C_sc.log2 + d_sc + 6) * logR =
        (C_sc.log2 + 1) * logR + d_sc * logR + 5 * logR := by ring
    have hc1 : C_sc.log2 + 1 ≤ (C_sc.log2 + 1) * logR := Nat.le_mul_of_pos_right _ hlogR1
    have hd1 : d_sc * Nat.clog 2 d.R ≤ d_sc * logR := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsweep_c : taScaleSweepReg.plan.cost (yOut, ((rem, j, 2 ^ j), cur, scEnv)) ≤
      (450 + 250 * (C_sc.log2 + d_sc + 6)) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) := by
    have hs : taScaleSweepReg.plan.cost (yOut, ((rem, j, 2 ^ j), cur, scEnv)) ≤
        7 * (tailL.length + headL.length + ellL.length) +
        14 * (tailL.length + headL.length) +
        200 * (d.n + d.m + 1) *
          ((taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ j), (tailL, headL, ellL), yOut)).1.log2 +
            (2 * d.n).log2 + 2) + 400 :=
      taScaleSweepReg_cost (yOut, ((rem, j, 2 ^ j), cur, scEnv))
    rw [htail_len, hhead_len, hell_len] at hs
    have hpow1 : logR ≤ logR ^ (d_mcc + d_mc + 1) :=
      le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hlogR1 (by omega))
    have h200 : 200 * (d.n + d.m + 1) * ((taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ j),
        (tailL, headL, ellL), yOut)).1.log2 + (2 * d.n).log2 + 2) ≤
        200 * (C_sc.log2 + d_sc + 6) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) := by
      calc 200 * (d.n + d.m + 1) * _
          ≤ 200 * (d.n + d.m + 1) * ((C_sc.log2 + d_sc + 6) * logR) :=
            Nat.mul_le_mul_left _ hlogS
        _ = 200 * (C_sc.log2 + d_sc + 6) * (d.n + d.m + 1) * logR := by ring
        _ ≤ 200 * (C_sc.log2 + d_sc + 6) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) :=
            Nat.mul_le_mul_left _ hpow1
    have hlin : 7 * (d.m + d.m + d.n) + 14 * (d.m + d.m) + 400 ≤ 450 * (d.n + d.m + 1) := by
      omega
    have hlin2 : 450 * (d.n + d.m + 1) ≤
        450 * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hlogR1)
    have h250 : 200 * (C_sc.log2 + d_sc + 6) ≤ 250 * (C_sc.log2 + d_sc + 6) := by omega
    have h250m := Nat.mul_le_mul_right ((d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1)) h250
    have hd1 : (450 + 250 * (C_sc.log2 + d_sc + 6)) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) =
        450 * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) +
        250 * (C_sc.log2 + d_sc + 6) * ((d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1)) := by ring
    have hd2 : 200 * (C_sc.log2 + d_sc + 6) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) =
        200 * (C_sc.log2 + d_sc + 6) * ((d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1)) := by ring
    omega
  have hprep_fin : taScalePrepReg.plan.cost ((rem, j, 2 ^ j), cur, scEnv) + 2 ≤
      (150 + 200 * C_mc * 11 ^ d_mc) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) := by
    have hp0 : taScalePrepReg.plan.cost ((rem, j, 2 ^ j), cur, scEnv) ≤
        90 * d.n + 40 * d.m + 3 * mcLen + 60 := hprep_c
    have hpow1 : logR ^ d_mc ≤ logR ^ (d_mcc + d_mc + 1) :=
      Nat.pow_le_pow_right hlogR1 (by omega)
    have h3m : 3 * mcLen ≤ 200 * C_mc * 11 ^ d_mc * (d.n + d.m + 1) *
        logR ^ (d_mcc + d_mc + 1) := by
      calc 3 * mcLen = 180 * C_mc * 11 ^ d_mc * (d.n + d.m + 1) * logR ^ d_mc := by
            dsimp only [mcLen]; rw [Nat.mul_pow]; ring
        _ ≤ 200 * C_mc * 11 ^ d_mc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (by decide)))) hpow1
    have h150 : 90 * d.n + 40 * d.m + 62 ≤
        150 * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) :=
      (by omega : 90 * d.n + 40 * d.m + 62 ≤ 150 * (d.n + d.m + 1)).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hlogR1))
    have hd1 : (150 + 200 * C_mc * 11 ^ d_mc) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) =
        150 * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) +
        200 * C_mc * 11 ^ d_mc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) := by ring
    omega
  have hdist_tot : C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) =
      (150 + 200 * C_mc * 11 ^ d_mc) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) +
      60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc) * (d.n + d.m + 1) *
        logR ^ (d_mcc + d_mc + 1) +
      (450 + 250 * (C_sc.log2 + d_sc + 6)) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) := by
    dsimp only [C_step_sc]; ring
  dsimp only [yOut] at hsweep_c
  dsimp only at hstep_c
  split_ifs at hstep_c <;> omega

private theorem taRoundCoreRegionImpl_cost_eq (a C_mc d_mc : ℕ)
    {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun)
    (d : TaRoundData) (xs : List ℕ) :
    let logR := Nat.clog 2 d.R + 1
    let numScales := Nat.clog 2 (40 * d.n) + 1
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    let demScale := M * 2 * d.ellDen
    let powCap := 160 * d.n + 2
    let mcLen := C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc
    let slLen := d.k + numScales * mcLen
    let numTrials := 64 * (a + 1) * logR
    let tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
    let headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
    let ellL := List.ofFn d.ellNum
    let degs := taGraphDegs d.n d.m tailL headL
    let initBest := taClampBest d.n
      (minCutSweep ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
        (tailL, headL, (List.range d.n).map (fun v => v))))
    let env : TaTrialEnv :=
      (((d.n, d.m, d.k, U_mc, upper_int), (costScale, demScale, d.kapNum, d.kapDen, powCap),
        (numScales, mcLen, slLen)),
       ((tailL, headL, ellL, d.embedPosFlat, d.embedNegFlat), (degs.1, degs.2, xs)))
    let s0 : TaTrialState := ((numTrials, 0), initBest, env)
    (taRoundCoreRegionImpl a C_mc d_mc mcReg).plan.cost (d.toFlat, xs) =
      1 + taCopy2Reg.plan.cost (tailL, headL) + 1 + taCopy2Reg.plan.cost (tailL, headL) + 1 +
      taGraphDegsRegion.plan.cost ((d.n, d.m), (tailL, headL)) + 1 + (3 * d.n + 4) + 1 +
      minCutSweepRegion.plan.cost
        ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
         (tailL, headL, (List.range d.n).map (fun v => v))) + 1 +
      (2 * d.R.log2 + 6) + 1 + (2 * (40 * d.n).log2 + 6) + 1 +
      (powNatRegion d_mc).plan.cost (11 * logR) + 1 +
      (BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).plan.cost 0 + 1 +
      (taTrialLoopRegion mcReg).plan.cost s0 + 4 + 1 := by
  intro logR numScales M U_mc upper_int costScale demScale powCap mcLen slLen numTrials
    tailL headL ellL degs initBest env s0
  have hR_eq : 2 * (2 + d.n + d.m + d.k + d.U) + 128 = d.R := by unfold TaRoundData.R; omega
  dsimp only [taRoundCoreRegionImpl, TaRoundData.toFlat]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, ceilLogRegion, VerifiedRegion.ofBound_cost, ceilLogWork,
    Coordinates.read, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hR_eq]
  change (((((((((((((((((((((1 + taCopy2Reg.plan.cost _) + 1) + taCopy2Reg.plan.cost _) + 1) +
    taGraphDegsRegion.plan.cost _) + 1) + (3 * d.n + 4)) + 1) + minCutSweepRegion.plan.cost _) +
    1) + (2 * d.R.log2 + 6)) + 1) + (2 * (40 * d.n).log2 + 6)) + 1) +
    (powNatRegion d_mc).plan.cost _) + 1) +
    (BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).plan.cost 0) + 1) +
    (taTrialLoopRegion mcReg).plan.cost s0) + 4) + 1) = _
  ring

/-- Per-outer-trial near-linear cost bound inside `taRoundCoreRegionImpl`. -/
private theorem taTrialStep_cost_bound (C_mc0 d_mc0 C_mcc0 d_mcc0 C_mcm0 d_mcm0 : ℕ)
    {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun)
    (hMC_cost : ∀ (x : MinCostInput) (w : List ℕ),
      mcReg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), w) ≤
        C_mcc0 * (PublicInput.size x + w.length + 1) * (logScale x) ^ d_mcc0)
    (hMC_met : ∀ (x : MinCostInput) (w : List ℕ),
      inputMetric (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), w)) ≤
        C_mcm0 * (inputMetric (Code.encode (Value := ℕ) (PublicInput.encode x)) +
          inputMetric w + PublicInput.R x + 2) ^ d_mcm0)
    (d : TaRoundData) (hd : d.Valid) (xs : List ℕ)
    (hdr : ℕ × ℕ) (cur : TaBestCut) :
    let C_mc := C_mc0 + 1
    let d_mc := d_mc0
    let C_mcc := C_mcc0 + 1
    let d_mcc := d_mcc0
    let C_mcm := C_mcm0 + 1
    let d_mcm := d_mcm0 + 1
    let C_in := C_mc * 60 * 11 ^ d_mc + 10
    let d_in := d_mc + 21
    let C_sc := 16 * C_mcm * C_in ^ d_mcm + 16
    let d_sc := d_mcm * d_in + 12
    let C_step_sc := 600 + 250 * (C_sc.log2 + d_sc + 6) +
      200 * C_mc * 11 ^ d_mc + 60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc)
    let logR := Nat.clog 2 d.R + 1
    let numScales := Nat.clog 2 (40 * d.n) + 1
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    let demScale := M * 2 * d.ellDen
    let powCap := 160 * d.n + 2
    let mcLen := C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc
    let slLen := d.k + numScales * mcLen
    let tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
    let headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
    let ellL := List.ofFn d.ellNum
    let degs := taGraphDegs d.n d.m tailL headL
    let env : TaTrialEnv :=
      (((d.n, d.m, d.k, U_mc, upper_int), (costScale, demScale, d.kapNum, d.kapDen, powCap),
        (numScales, mcLen, slLen)),
       ((tailL, headL, ellL, d.embedPosFlat, d.embedNegFlat), (degs.1, degs.2, xs)))
    (taTrialStepRegion mcReg).plan.cost (hdr, cur, env) ≤
      (2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
  intro C_mc d_mc C_mcc d_mcc C_mcm d_mcm C_in d_in C_sc d_sc C_step_sc
    logR numScales M U_mc upper_int costScale demScale powCap mcLen slLen
    tailL headL ellL degs env
  have hpar := taRoundData_param_poly d hd
  have hnumSc_le := hpar.2.1
  have hn2 := hd.n_ge_two; have hk1 := hd.k_pos
  have hlogR1 : 1 ≤ logR := by omega
  have hdegs_len := taGraphDegs_spec d
  have hep_len : d.embedPosFlat.length = d.n * d.k := by unfold TaRoundData.embedPosFlat; simp
  have hen_len : d.embedNegFlat.length = d.n * d.k := by unfold TaRoundData.embedNegFlat; simp
  have hscale_loop_cost : ∀ (ξ : Fin d.k → Bool) (baseOff : ℕ) (c0 : TaBestCut),
      let xiBits := (List.ofFn ξ).map (fun b => if b then 1 else 0)
      let tr := taPrepTrial ((d.n, d.k, demScale),
        (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits))
      let scEnv : TaScaleEnv :=
        (((d.n, d.m, U_mc, upper_int, costScale), (d.kapNum, d.kapDen, powCap, mcLen, baseOff)),
         (tailL, headL, ellL, tr, xs))
      (taScaleLoopRegion mcReg).plan.cost ((numScales, 0, 1), c0, scEnv) ≤
        numScales * (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) + 1 := by
    intro ξ baseOff c0 xiBits tr scEnv
    have hch : ∀ (t j : ℕ) (c : TaBestCut), t + j = numScales →
        Countdown.charge taScaleFlag (taScaleStep mcRun) (taScaleStepRegion mcReg).plan.cost t
          ((t, j, 2 ^ j), c, scEnv) ≤
          t * (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) + 1 := by
      intro t
      induction t with
      | zero => intro j c _; simp [Countdown.charge]
      | succ t ih =>
        intro j c hsum
        simp only [Countdown.charge, taScaleFlag, ↓reduceIte]
        have hj : j ≤ Nat.clog 2 (40 * d.n) := by omega
        have hstep1 : (taScaleStepRegion mcReg).plan.cost ((t + 1, j, 2 ^ j), c, scEnv) ≤
            C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) :=
          taScaleStep_cost_bound C_mc0 d_mc0 C_mcc0 d_mcc0 C_mcm0 d_mcm0 mcReg
            hMC_cost hMC_met d hd xs ξ baseOff (t + 1) j c hj
        have hpow_cap : taMin (2 * 2 ^ j) powCap = 2 ^ (j + 1) := by
          have h80 := taPow2_le_80n d.n hn2 hj
          rw [taMin_eq, min_eq_left (by dsimp only [powCap]; omega), pow_succ']
        have hnxt : taScaleStep mcRun ((t + 1, j, 2 ^ j), c, scEnv) =
            ((t, j + 1, 2 ^ (j + 1)), (taScaleStep mcRun ((t + 1, j, 2 ^ j), c, scEnv)).2.1,
             scEnv) := by
          apply Prod.ext
          · change (t + 1 - 1, j + 1, taMin (2 * 2 ^ j) powCap) = (t, j + 1, 2 ^ (j + 1))
            rw [hpow_cap]; simp
          · exact Prod.ext rfl rfl
        rw [hnxt]
        have hrec := ih (j + 1) (taScaleStep mcRun ((t + 1, j, 2 ^ j), c, scEnv)).2.1 (by omega)
        have hdist : (t + 1) * (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) + 1 =
            (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) +
            (t * (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) + 1) := by ring
        omega
    exact hch numScales 0 c0 (by omega)
  set xiBits := roundSliceBits (hdr.2 * slLen) d.k xs
  let ξ : Fin d.k → Bool := fun i => decide (xs.getD (hdr.2 * slLen + i.val) 0 ≠ 0)
  have hxi_eq : xiBits = (List.ofFn ξ).map (fun b => if b then 1 else 0) := by
    apply List.ext_getElem (by simp [xiBits, roundSliceBits])
    intro i hi1 hi2
    have hilt : i < d.k := by simpa [xiBits, roundSliceBits] using hi1
    simp only [xiBits, roundSliceBits, List.getElem_map, List.getElem_range, List.getElem_ofFn, ξ]
    by_cases hz : xs.getD (hdr.2 * slLen + i) 0 = 0 <;> simp
  have hcp4 := taCopy4Reg_cost (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2)
  have hprep := taPrepTrialRegion_cost
    ((d.n, d.k, demScale), (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits))
  have hsc_c := hscale_loop_cost ξ (hdr.2 * slLen + d.k) cur
  dsimp only at hcp4 hprep
  rw [hep_len, hen_len, hdegs_len.1, hdegs_len.2.1] at hcp4
  have hstep_eq : (taTrialStepRegion mcReg).plan.cost (hdr, cur, env) =
      1 + (3 * d.k + 4) + 1 +
      taCopy4Reg.plan.cost (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2) + 1 +
      taPrepTrialRegion.plan.cost
        ((d.n, d.k, demScale), (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits)) + 1 +
      (taScaleLoopRegion mcReg).plan.cost
        ((numScales, 0, 1), cur,
         (((d.n, d.m, U_mc, upper_int, costScale),
           (d.kapNum, d.kapDen, powCap, mcLen, hdr.2 * slLen + d.k)),
          (tailL, headL, ellL,
           taPrepTrial ((d.n, d.k, demScale),
             (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2, xiBits)), xs))) + 1 := by
    dsimp only [taTrialStepRegion, env]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    have hsl : (List.range d.k).map (taSliceWord ((hdr.2 * slLen, d.k), xs)) = xiBits := rfl
    change ((((((((1 + (3 * d.k + 4)) + 1) + taCopy4Reg.plan.cost _) + 1) +
      taPrepTrialRegion.plan.cost _) + 1) + (taScaleLoopRegion mcReg).plan.cost _) + 1) = _
    rw [hsl]
  rw [hstep_eq]
  rw [hxi_eq] at hprep ⊢
  have hsc_fin : numScales * (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) + 1 ≤
      (2 * C_step_sc + 10) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
    have h1 : numScales * (C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) + 3) ≤
        (2 * logR) * ((C_step_sc + 3) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1)) := by
      apply Nat.mul_le_mul hnumSc_le
      have hpos : 1 ≤ (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hlogR1)
      have hdist : (C_step_sc + 3) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) =
          C_step_sc * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1) +
          3 * ((d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1)) := by ring
      omega
    have h2 : (2 * logR) * ((C_step_sc + 3) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 1)) =
        (2 * C_step_sc + 6) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 2) := by
      rw [pow_succ]; ring
    have h3 : (2 * C_step_sc + 6) * (d.n + d.m + 1) * logR ^ (d_mcc + d_mc + 2) ≤
        (2 * C_step_sc + 6) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
      have hk2 : d.n + d.m + 1 ≤ (d.n + d.m + 1) * (d.k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      calc _ ≤ (2 * C_step_sc + 6) * ((d.n + d.m + 1) * (d.k + 1)) * logR ^ (d_mcc + d_mc + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk2)
        _ = _ := by ring
    have h4 : 1 ≤ 4 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
      have hp : 1 ≤ (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlogR1)
      have heq : 4 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) =
          4 * ((d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2)) := by ring
      omega
    have hd1 : (2 * C_step_sc + 10) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) =
        (2 * C_step_sc + 6) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) +
        4 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by ring
    omega
  have hlin_tr : 1 + (3 * d.k + 4) + 1 +
      (7 * (d.n * d.k + d.n * d.k + d.n + d.n) + 35) + 1 +
      (18 * d.n + 4 * (d.n * d.k) + 40) + 1 + 1 ≤
      140 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
    have hnk : d.n * d.k ≤ (d.n + d.m + 1) * (d.k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hn : d.n ≤ (d.n + d.m + 1) * (d.k + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < d.k + 1))
    have hk : d.k ≤ (d.n + d.m + 1) * (d.k + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0 < d.n + d.m + 1))
    have h1 : 1 ≤ (d.n + d.m + 1) * (d.k + 1) := Nat.mul_pos (by omega) (by omega)
    have h140 : 1 + (3 * d.k + 4) + 1 + (7 * (d.n * d.k + d.n * d.k + d.n + d.n) + 35) + 1 +
        (18 * d.n + 4 * (d.n * d.k) + 40) + 1 + 1 ≤ 140 * ((d.n + d.m + 1) * (d.k + 1)) := by
      omega
    rw [Nat.mul_assoc 140]
    exact h140.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hlogR1))
  have hd1 : (2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) =
      140 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) +
      (2 * C_step_sc + 10) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by ring
  dsimp only at hsc_c
  omega

/-- Full near-linear Word-RAM cost bound for `taRoundCoreRegionImpl`. -/
private theorem taRoundCore_cost_bound (a C_mc0 d_mc0 C_mcc0 d_mcc0 C_mcm0 d_mcm0 : ℕ)
    {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun)
    (hMC_cost : ∀ (x : MinCostInput) (w : List ℕ),
      mcReg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), w) ≤
        C_mcc0 * (PublicInput.size x + w.length + 1) * (logScale x) ^ d_mcc0)
    (hMC_met : ∀ (x : MinCostInput) (w : List ℕ),
      inputMetric (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), w)) ≤
        C_mcm0 * (inputMetric (Code.encode (Value := ℕ) (PublicInput.encode x)) +
          inputMetric w + PublicInput.R x + 2) ^ d_mcm0)
    (d : TaRoundData) (hd : d.Valid) (xs : List ℕ) :
    let C_mc := C_mc0 + 1
    let d_mc := d_mc0
    let C_mcc := C_mcc0 + 1
    let d_mcc := d_mcc0
    let C_mcm := C_mcm0 + 1
    let d_mcm := d_mcm0 + 1
    let C_in := C_mc * 60 * 11 ^ d_mc + 10
    let d_in := d_mc + 21
    let C_sc := 16 * C_mcm * C_in ^ d_mcm + 16
    let d_sc := d_mcm * d_in + 12
    let C_step_sc := 600 + 250 * (C_sc.log2 + d_sc + 6) +
      200 * C_mc * 11 ^ d_mc + 60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc)
    let d_cost := max (d_mcc + d_mc + 3) 3
    let C_cost := 5000 + 20 * d_mc + 64 * (a + 1) * (2 * C_step_sc + 160)
    (taRoundCoreRegionImpl a C_mc d_mc mcReg).plan.cost (d.toFlat, xs) ≤
      C_cost * (d.n + d.m + 1) * (d.k + 1) * (Nat.clog 2 d.R + 1) ^ d_cost := by
  intro C_mc d_mc C_mcc d_mcc C_mcm d_mcm C_in d_in C_sc d_sc C_step_sc d_cost C_cost
  have hpar := taRoundData_param_poly d hd
  have hnumSc_le := hpar.2.1
  set logR := Nat.clog 2 d.R + 1
  have hlogR1 : 1 ≤ logR := by omega
  set numScales := Nat.clog 2 (40 * d.n) + 1
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set costScale := M * d.n * d.embedDen
  set demScale := M * 2 * d.ellDen
  set powCap := 160 * d.n + 2
  set mcLen := C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc
  set slLen := d.k + numScales * mcLen
  set numTrials := 64 * (a + 1) * logR
  set tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
  set headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
  set ellL := List.ofFn d.ellNum
  set degs := taGraphDegs d.n d.m tailL headL
  have htail_len : tailL.length = d.m := by simp [tailL]
  have hhead_len : headL.length = d.m := by simp [headL]
  have hlog2n : (2 * d.n).log2 ≤ logR := by
    have h1 : 2 * d.n ≤ d.R := by unfold TaRoundData.R; omega
    have h2 : d.R ≤ 2 ^ Nat.clog 2 d.R := Nat.le_pow_clog (by decide) d.R
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (h1.trans h2)).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
      |>.trans (by omega)
  set env : TaTrialEnv :=
    (((d.n, d.m, d.k, U_mc, upper_int), (costScale, demScale, d.kapNum, d.kapDen, powCap),
      (numScales, mcLen, slLen)),
     ((tailL, headL, ellL, d.embedPosFlat, d.embedNegFlat), (degs.1, degs.2, xs)))
  have htrial_step_cost : ∀ s : TaTrialState, s.2.2 = env →
      (taTrialStepRegion mcReg).plan.cost s ≤
        (2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
    intro s hse
    rcases s with ⟨hdr, cur, env'⟩
    dsimp only at hse; subst hse
    exact taTrialStep_cost_bound C_mc0 d_mc0 C_mcc0 d_mcc0 C_mcm0 d_mcm0 mcReg
      hMC_cost hMC_met d hd xs hdr cur
  -- Sum outer trial loop cost over `numTrials = 64 * (a + 1) * logR` + pre/post setup!
  set initBest := taClampBest d.n
    (minCutSweep ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
      (tailL, headL, (List.range d.n).map (fun v => v))))
  set s0 : TaTrialState := ((numTrials, 0), initBest, env)
  have hloop_c : (taTrialLoopRegion mcReg).plan.cost s0 ≤
      numTrials * ((2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) *
        logR ^ (d_mcc + d_mc + 2) + 3) + 1 := by
    have hch : ∀ (t : ℕ) (s : TaTrialState), s.2.2 = env →
        Countdown.charge taTrialFlag (taTrialStep mcRun) (taTrialStepRegion mcReg).plan.cost t s ≤
          t * ((2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) *
            logR ^ (d_mcc + d_mc + 2) + 3) + 1 := by
      intro t
      induction t with
      | zero => intro s _; simp [Countdown.charge]
      | succ t ih =>
        intro s hse
        simp only [Countdown.charge, taTrialFlag, ↓reduceIte]
        have h1 := htrial_step_cost s hse
        have h2 := ih (taTrialStep mcRun s) hse
        have hdist : (t + 1) * ((2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) *
            logR ^ (d_mcc + d_mc + 2) + 3) + 1 =
            ((2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) *
              logR ^ (d_mcc + d_mc + 2) + 3) +
            (t * ((2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) *
              logR ^ (d_mcc + d_mc + 2) + 3) + 1) := by ring
        omega
    exact hch numTrials s0 rfl
  -- Combine pre-loop (`taCopy2Reg × 2`, `taGraphDegsRegion`, `taIdScoreReg`, `minCutSweepRegion`,
  -- `ceilLogRegion × 2`, `powNatRegion`, `tableRegion`) + `hloop_c` + post-loop (`taEmptyPairReg`).
  have hcp2 := taCopy2Reg_cost (tailL, headL)
  have hdg := taGraphDegsRegion_cost ((d.n, d.m), (tailL, headL))
  have hsw0 := minCutSweepRegion_cost
    ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
     (tailL, headL, (List.range d.n).map (fun v => v)))
  have hpow_c := powNatRegion_cost_le d_mc (11 * logR)
  dsimp only at hcp2 hdg hsw0
  rw [htail_len, hhead_len] at hcp2
  have htot_eq : (taRoundCoreRegionImpl a C_mc d_mc mcReg).plan.cost (d.toFlat, xs) =
      1 + taCopy2Reg.plan.cost (tailL, headL) + 1 + taCopy2Reg.plan.cost (tailL, headL) + 1 +
      taGraphDegsRegion.plan.cost ((d.n, d.m), (tailL, headL)) + 1 + (3 * d.n + 4) + 1 +
      minCutSweepRegion.plan.cost
        ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
         (tailL, headL, (List.range d.n).map (fun v => v))) + 1 +
      (2 * d.R.log2 + 6) + 1 + (2 * (40 * d.n).log2 + 6) + 1 +
      (powNatRegion d_mc).plan.cost (11 * logR) + 1 +
      (BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).plan.cost 0 + 1 +
      (taTrialLoopRegion mcReg).plan.cost s0 + 4 + 1 :=
    taRoundCoreRegionImpl_cost_eq a C_mc d_mc mcReg d xs
  rw [htot_eq]
  have htab : (BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).plan.cost 0 ≤ 30 := by
    simp [BlockFlow.MaxFlow.Public.Write.table_cost]
  have hRlog : d.R.log2 ≤ logR := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (Nat.le_pow_clog (by decide) d.R)).trans_eq
      (Nat.log_pow (by decide : 1 < 2) _) |>.trans (by omega)
  have h40log : (40 * d.n).log2 ≤ 2 * logR := by
    rw [Nat.log2_eq_log_two]
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) (40 * d.n)
    exact (Nat.log_mono_right h1).trans_eq (Nat.log_pow (by decide : 1 < 2) _) |>.trans (by omega)
  have hnlog : d.n.log2 ≤ logR := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (by omega : d.n ≤ 2 * d.n)).trans
      (by rw [← Nat.log2_eq_log_two]; exact hlog2n)
  have hsw0_le : minCutSweepRegion.plan.cost
      ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
       (tailL, headL, (List.range d.n).map (fun v => v))) ≤
      200 * (d.n + d.m + 1) * logR := by
    have h1 : (d.n.log2 + 1) * (11 * d.n + 20) ≤ 40 * (d.n + d.m + 1) * logR := by
      calc (d.n.log2 + 1) * (11 * d.n + 20)
          ≤ (2 * logR) * (20 * (d.n + d.m + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 40 * (d.n + d.m + 1) * logR := by ring
    have h2 : ((2 * d.n).log2 + 1) * (11 * (d.n + d.m) + 20) ≤ 40 * (d.n + d.m + 1) * logR := by
      calc ((2 * d.n).log2 + 1) * (11 * (d.n + d.m) + 20)
          ≤ (2 * logR) * (20 * (d.n + d.m + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 40 * (d.n + d.m + 1) * logR := by ring
    have h3 : 36 * d.n + 10 * d.m + 90 ≤ 90 * (d.n + d.m + 1) * logR :=
      (by omega : 36 * d.n + 10 * d.m + 90 ≤ 90 * (d.n + d.m + 1)).trans
        (Nat.le_mul_of_pos_right _ hlogR1)
    have h200 : 200 * (d.n + d.m + 1) * logR =
        40 * (d.n + d.m + 1) * logR + 40 * (d.n + d.m + 1) * logR +
        90 * (d.n + d.m + 1) * logR + 30 * (d.n + d.m + 1) * logR := by ring
    omega
  have hpow_d : logR ^ (d_mcc + d_mc + 2) ≤ logR ^ d_cost :=
    Nat.pow_le_pow_right hlogR1 (by dsimp only [d_cost]; omega)
  have hpow_1 : logR ≤ logR ^ d_cost :=
    le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hlogR1 (by dsimp only [d_cost]; omega))
  have hpow_ge1 : 1 ≤ logR ^ d_cost := Nat.one_le_pow _ _ hlogR1
  have hloop_fin : (taTrialLoopRegion mcReg).plan.cost s0 ≤
      (64 * (a + 1) * (2 * C_step_sc + 160)) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
    have h1 : numTrials * ((2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) *
        logR ^ (d_mcc + d_mc + 2) + 3) + 1 ≤
        (64 * (a + 1) * logR) * ((2 * C_step_sc + 159) * (d.n + d.m + 1) * (d.k + 1) *
          logR ^ (d_mcc + d_mc + 2)) + 1 := by
      have h3 : 3 ≤ 9 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by
        have hp : 1 ≤ (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlogR1)
        have heq : 9 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) =
            9 * ((d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2)) := by ring
        omega
      have hd : (2 * C_step_sc + 159) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) =
          (2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) +
          9 * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) := by ring
      have hm := Nat.mul_le_mul_left numTrials (by omega :
        (2 * C_step_sc + 150) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2) + 3 ≤
        (2 * C_step_sc + 159) * (d.n + d.m + 1) * (d.k + 1) * logR ^ (d_mcc + d_mc + 2))
      dsimp only [numTrials] at hm ⊢
      omega
    have h2 : (64 * (a + 1) * logR) * ((2 * C_step_sc + 159) * (d.n + d.m + 1) * (d.k + 1) *
        logR ^ (d_mcc + d_mc + 2)) =
        (64 * (a + 1) * (2 * C_step_sc + 159)) * (d.n + d.m + 1) * (d.k + 1) *
          logR ^ (d_mcc + d_mc + 3) := by rw [pow_succ]; ring
    have hpow3 : logR ^ (d_mcc + d_mc + 3) ≤ logR ^ d_cost :=
      Nat.pow_le_pow_right hlogR1 (by dsimp only [d_cost]; omega)
    have h1_le : 1 ≤ 64 * (a + 1) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
      have hp1 : 1 ≤ (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hpow_ge1
      have hp2 : 1 ≤ 64 * (a + 1) := by omega
      have heq : 64 * (a + 1) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost =
          (64 * (a + 1)) * ((d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost) := by ring
      rw [heq]; exact Nat.mul_pos hp2 hp1
    have hmul3 := Nat.mul_le_mul_left
      ((64 * (a + 1) * (2 * C_step_sc + 159)) * (d.n + d.m + 1) * (d.k + 1)) hpow3
    have hdist : (64 * (a + 1) * (2 * C_step_sc + 160)) * (d.n + d.m + 1) * (d.k + 1) *
        logR ^ d_cost =
        (64 * (a + 1) * (2 * C_step_sc + 159)) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost +
        64 * (a + 1) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by ring
    omega
  have hpre_fin : 1 + taCopy2Reg.plan.cost (tailL, headL) + 1 +
      taCopy2Reg.plan.cost (tailL, headL) + 1 +
      taGraphDegsRegion.plan.cost ((d.n, d.m), (tailL, headL)) + 1 + (3 * d.n + 4) + 1 +
      minCutSweepRegion.plan.cost
        ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
         (tailL, headL, (List.range d.n).map (fun v => v))) + 1 +
      (2 * d.R.log2 + 6) + 1 + (2 * (40 * d.n).log2 + 6) + 1 +
      (powNatRegion d_mc).plan.cost (11 * logR) + 1 +
      (BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).plan.cost 0 + 1 + 4 + 1 ≤
      (5000 + 20 * d_mc) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
    have hnm_k : d.n + d.m + 1 ≤ (d.n + d.m + 1) * (d.k + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hlog_nmk : logR ≤ (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
      have h1 : 1 ≤ (d.n + d.m + 1) * (d.k + 1) := Nat.mul_pos (by omega) (by omega)
      calc logR = 1 * logR := (Nat.one_mul _).symm
        _ ≤ ((d.n + d.m + 1) * (d.k + 1)) * logR ^ d_cost := Nat.mul_le_mul h1 hpow_1
        _ = (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by ring
    have hsw_nmk : 200 * (d.n + d.m + 1) * logR ≤
        200 * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
      calc 200 * (d.n + d.m + 1) * logR
          ≤ 200 * ((d.n + d.m + 1) * (d.k + 1)) * logR ^ d_cost :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 200 hnm_k) hpow_1
        _ = 200 * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by ring
    have h1_nmk : 1 ≤ (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ d.n + d.m + 1)
        (by omega : 1 ≤ d.k + 1)) hpow_ge1
    have hnm_full : d.n + d.m + 1 ≤ (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost :=
      hnm_k.trans (Nat.le_mul_of_pos_right _ hpow_ge1)
    have hdmc_full : 2 * d_mc ≤ 20 * d_mc * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
      calc 2 * d_mc ≤ 20 * d_mc := by omega
        _ ≤ (20 * d_mc) * ((d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost) :=
            Nat.le_mul_of_pos_right _ h1_nmk
        _ = 20 * d_mc * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by ring
    have hd1 : (5000 + 20 * d_mc) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost =
        5000 * ((d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost) +
        20 * d_mc * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by ring
    have h200r : 200 * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost =
        200 * ((d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost) := by ring
    omega
  have hd_fin : C_cost * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost =
      (5000 + 20 * d_mc) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost +
      (64 * (a + 1) * (2 * C_step_sc + 160)) * (d.n + d.m + 1) * (d.k + 1) * logR ^ d_cost := by
    dsimp only [C_cost]; ring
  set L := (taTrialLoopRegion mcReg).plan.cost s0
  set P := 1 + taCopy2Reg.plan.cost (tailL, headL) + 1 +
      taCopy2Reg.plan.cost (tailL, headL) + 1 +
      taGraphDegsRegion.plan.cost ((d.n, d.m), (tailL, headL)) + 1 + (3 * d.n + 4) + 1 +
      minCutSweepRegion.plan.cost
        ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
         (tailL, headL, (List.range d.n).map (fun v => v))) + 1 +
      (2 * d.R.log2 + 6) + 1 + (2 * (40 * d.n).log2 + 6) + 1 +
      (powNatRegion d_mc).plan.cost (11 * logR) + 1 +
      (BlockFlow.MaxFlow.Public.Write.tableRegion [C_mc, a]).plan.cost 0 + 1
  have hrearr : P + L + 4 + 1 = (P + 4 + 1) + L := by omega
  change P + L + 4 + 1 ≤ _
  rw [hrearr, hd_fin]
  exact Nat.add_le_add hpre_fin hloop_fin

/-! ### Section 5c: Monte Carlo Risk Bound & Reusable `taRoundCoreRegion` -/

/-- Best-cut loop invariant for `TaBestCut`. -/
private def TaBestInv (d : TaRoundData) (hd : d.Valid) (b : TaBestCut) : Prop :=
  let π := unifProbMeasure d.n (by have := hd.n_ge_two; omega)
  let G := d.toDigraph
  let S : Finset (Fin d.n) := Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)
  (b.1.1 = 0 ∨ b.1.1 = 1) ∧
  b.2.length = d.n ∧
  (b.1.1 = 1 →
    1 / (327680 * d.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    b.1.2 = (G.outBoundary S).card)

private theorem taClampBest_inv (d : TaRoundData) (hd : d.Valid)
    (out : MinCutSweepOut) (hlen : out.2.length = d.n)
    (hok : out.1.1 = 1 →
      let π := unifProbMeasure d.n (by have := hd.n_ge_two; omega)
      let G := d.toDigraph
      let S : Finset (Fin d.n) := Finset.univ.filter fun v => out.2.getD v.val (0, 0) = (1, 0)
      1 / (327680 * d.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      out.1.2 = (G.outBoundary S).card) :
    TaBestInv d hd (taClampBest d.n out) ∧
    (out.1.1 = 1 → (taClampBest d.n out).1.1 = 1 ∧ (taClampBest d.n out).1.2 = out.1.2) := by
  have hle_n : out.1.1 = 1 → out.1.2 ≤ d.n := fun h1 => by
    have hcard := (hok h1).2
    rw [hcard]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d.n)
  unfold TaBestInv taClampBest
  refine ⟨⟨by split_ifs <;> simp, hlen, fun h1 => ?_⟩, fun h1 => ?_⟩
  · dsimp only at h1 ⊢
    have hcond : out.1.1 = 1 ∧ out.1.2 ≤ d.n := by
      by_contra hc; rw [if_neg hc] at h1; exact absurd h1 (by decide)
    refine ⟨(hok hcond.1).1, ?_⟩
    rw [if_pos hcond]
    exact (hok hcond.1).2
  · have hcond : out.1.1 = 1 ∧ out.1.2 ≤ d.n := ⟨h1, hle_n h1⟩
    simp [hcond]

private theorem taBestUpdate_inv (d : TaRoundData) (hd : d.Valid)
    (cur cand : TaBestCut) (hcur : TaBestInv d hd cur) (hcand : TaBestInv d hd cand) :
    TaBestInv d hd (taBestUpdate cur cand) ∧
    (cur.1.1 = 1 → (taBestUpdate cur cand).1.1 = 1 ∧ (taBestUpdate cur cand).1.2 ≤ cur.1.2) ∧
    (cand.1.1 = 1 → (taBestUpdate cur cand).1.1 = 1 ∧ (taBestUpdate cur cand).1.2 ≤ cand.1.2) := by
  unfold taBestUpdate
  by_cases h1 : cand.1.1 = 0
  · rw [if_pos h1]; exact ⟨hcur, fun hc => ⟨hc, le_rfl⟩, fun hc => by omega⟩
  · rw [if_neg h1]
    have hc1 : cand.1.1 = 1 := by rcases hcand.1 with h | h <;> omega
    by_cases h2 : cur.1.1 = 0
    · rw [if_pos h2]; exact ⟨hcand, fun hc => by omega, fun _ => ⟨hc1, le_rfl⟩⟩
    · rw [if_neg h2]
      have hu1 : cur.1.1 = 1 := by rcases hcur.1 with h | h <;> omega
      by_cases h3 : cand.1.2 < cur.1.2
      · rw [if_pos h3]; exact ⟨hcand, fun _ => ⟨hc1, by omega⟩, fun _ => ⟨hc1, le_rfl⟩⟩
      · rw [if_neg h3]; exact ⟨hcur, fun _ => ⟨hu1, le_rfl⟩, fun _ => ⟨hu1, by omega⟩⟩

/-- The initial cut from `minCutSweep` on `score_id = [0, 1, ..., n-1]` ALWAYS succeeds with
`found = 1` and `bestCut ≤ d.n`. -/
private theorem taInitBest_spec (d : TaRoundData) (hd : d.Valid) :
    let tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
    let headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
    let initSw := minCutSweep ((d.n, d.m, d.n, d.kapDen, 327680 * d.kapNum),
      (tailL, headL, (List.range d.n).map (fun v => v)))
    let initBest := taClampBest d.n initSw
    TaBestInv d hd initBest ∧ initBest.1.1 = 1 ∧ initBest.1.2 ≤ d.n := by
  intro tailL headL initSw initBest
  have hn2 := hd.n_ge_two
  have hkapD_pos : 0 < d.kapDen := hd.kapDen_pos
  have hkapN_pos : 0 < d.kapNum := by have := hd.kapDen_le_kapNum; omega
  have hratio : (d.kapDen : ℝ) / ((327680 * d.kapNum : ℕ) : ℝ) = 1 / (327680 * d.kappaReal) := by
    unfold TaRoundData.kappaReal
    have hD : (d.kapDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.kapDen ≠ 0)
    have hN : (d.kapNum : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.kapNum ≠ 0)
    push_cast; field_simp [hD, hN]
  have hsc_le : ∀ v : Fin d.n, ((List.range d.n).map (fun v => v)).getD v.val 0 ≤ d.n := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    omega
  have hsw := minCutSweep_spec hn2 d.toDigraph (Smax := d.n) (balNum := d.kapDen)
    (balDen := 327680 * d.kapNum) (by omega) ((List.range d.n).map (fun v => v)) hsc_le
  have hcl := taClampBest_inv d hd initSw hsw.1 (fun h1 => by
    have := hsw.2.1 h1; rwa [hratio] at this)
  -- Test `t = ((d.n / 2 - 1 : ℕ) : ℝ)` so `S_t = {v | v.val ≤ d.n / 2 - 1}` has card `d.n / 2`.
  let t0 : ℝ := ((d.n / 2 - 1 : ℕ) : ℝ)
  set S0 : Finset (Fin d.n) := Finset.univ.filter fun v =>
    (((List.range d.n).map (fun v => v)).getD v.val 0 : ℝ) ≤ t0
  have hS0_eq : S0 = Finset.univ.filter fun v : Fin d.n => v.val < d.n / 2 := by
    ext v; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    dsimp only [t0]; norm_cast; omega
  have hS0_card : S0.card = d.n / 2 := by
    rw [hS0_eq]
    refine (Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_).trans (Finset.card_range (d.n / 2))
    · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro r hr; have hr' := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
  have hS0c_card : S0ᶜ.card = d.n - d.n / 2 := by
    have := Finset.card_add_card_compl S0; simp only [Fintype.card_fin] at this; omega
  set π := unifProbMeasure d.n (by omega)
  have hbal0 : (1 / 3 : ℝ) ≤ min (π.measure S0) (π.measure S0ᶜ) := by
    have hn_pos : (0 : ℝ) < (d.n : ℝ) := by exact_mod_cast (by omega : 0 < d.n)
    have hm1 : π.measure S0 = (S0.card : ℝ) / (d.n : ℝ) := by
      unfold ProbMeasure.measure; dsimp only [π, unifProbMeasure]
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hm2 : π.measure S0ᶜ = (S0ᶜ.card : ℝ) / (d.n : ℝ) := by
      unfold ProbMeasure.measure; dsimp only [π, unifProbMeasure]
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hm1, hm2, hS0_card, hS0c_card]
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hn_pos]
      have : 1 * d.n ≤ d.n / 2 * 3 := by omega
      exact_mod_cast this
    · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hn_pos]
      have : 1 * d.n ≤ (d.n - d.n / 2) * 3 := by omega
      exact_mod_cast this
  have hkap1 : (1 : ℝ) ≤ d.kappaReal := TaRoundData.Valid.kappaReal_ge_one d hd
  have hthr_le : (d.kapDen : ℝ) / ((327680 * d.kapNum : ℕ) : ℝ) ≤ 1 / 3 := by
    rw [hratio]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hok0 := hsw.2.2 t0 (lt_of_lt_of_le (by norm_num) hbal0) (hthr_le.trans hbal0)
  obtain ⟨hf1, hfeq⟩ := hcl.2 hok0.1
  have hle_n : initSw.1.2 ≤ d.n := by
    have hcard := (hsw.2.1 hok0.1).2
    change initSw.1.2 = _ at hcard
    rw [hcard]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d.n)
  exact ⟨hcl.1, hf1, hfeq.symm ▸ hle_n⟩

/-- Helper: if integer scores `score ≤ Smax` match `f * scale` (`0 < scale`) and threshold `t`
gives a balanced cut of `f` with `|∂⁺ S_t| ≤ B_cut`, then `minCutSweep` succeeds with
`out.1.1 = 1` and `out.1.2 ≤ B_cut`. -/
private theorem ta_sweep_capture {n m : ℕ} (hn : 2 ≤ n) (G : DSDigraph n m)
    {Smax balNum balDen : ℕ} (hbalDen : 1 ≤ balDen)
    (score : List ℕ) (hscore : ∀ v : Fin n, score.getD v.val 0 ≤ Smax)
    (f : Fin n → ℝ) {scale : ℝ} (hscale : 0 < scale)
    (hmatch : ∀ v : Fin n, (score.getD v.val 0 : ℝ) / scale = f v)
    {t γ B_cut : ℝ} (hγ_pos : 0 < γ) (hbal_cmp : (balNum : ℝ) / (balDen : ℝ) ≤ γ)
    (hbal_t : γ ≤ min ((unifProbMeasure n (by omega)).measure
        (Finset.univ.filter fun v : Fin n => f v ≤ t))
      ((unifProbMeasure n (by omega)).measure
        (Finset.univ.filter fun v : Fin n => f v ≤ t)ᶜ))
    (hcut_t : ((G.outBoundary (Finset.univ.filter fun v : Fin n => f v ≤ t)).card : ℝ) ≤ B_cut) :
    let out := minCutSweep ((n, m, Smax, balNum, balDen),
      (List.ofFn (fun e => (G.tail e).val), List.ofFn (fun e => (G.head e).val), score))
    out.1.1 = 1 ∧ (out.1.2 : ℝ) ≤ B_cut := by
  classical
  intro out
  have hsw := minCutSweep_spec hn G (Smax := Smax) (balNum := balNum) (balDen := balDen)
    hbalDen score hscore
  let t' : ℝ := t * scale
  have hSt_eq : (Finset.univ.filter fun v : Fin n => (score.getD v.val 0 : ℝ) ≤ t') =
      (Finset.univ.filter fun v : Fin n => f v ≤ t) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t']
    rw [← div_le_iff₀ hscale, hmatch v]
  have hpos_t : 0 < min ((unifProbMeasure n (by omega)).measure
        (Finset.univ.filter fun v : Fin n => (score.getD v.val 0 : ℝ) ≤ t'))
      ((unifProbMeasure n (by omega)).measure
        (Finset.univ.filter fun v : Fin n => (score.getD v.val 0 : ℝ) ≤ t')ᶜ) := by
    rw [hSt_eq]; exact lt_of_lt_of_le hγ_pos hbal_t
  have hbal_t' : (balNum : ℝ) / (balDen : ℝ) ≤
      min ((unifProbMeasure n (by omega)).measure
        (Finset.univ.filter fun v : Fin n => (score.getD v.val 0 : ℝ) ≤ t'))
      ((unifProbMeasure n (by omega)).measure
        (Finset.univ.filter fun v : Fin n => (score.getD v.val 0 : ℝ) ≤ t')ᶜ) := by
    rw [hSt_eq]; exact hbal_cmp.trans hbal_t
  obtain ⟨hf1, hcard_le⟩ := hsw.2.2 t' hpos_t hbal_t'
  rw [hSt_eq] at hcard_le
  refine ⟨hf1, ?_⟩
  have heq := (hsw.2.1 hf1).2
  change out.1.2 = _ at heq
  rw [heq]
  exact (Nat.cast_le.mpr hcard_le).trans hcut_t

/-- Helper: on a good `(ξ, y)` pair at scale `j`, the clipped dual potential `h` satisfies
`h ∈ [-1, 1]`, `1 / (16 √κ) ≤ ∑ π v g v h v`, and `∑ viol ≤ 7 / (8000 √κ deltaDen)`. -/
private theorem ta_single_scale_dual_bounds (d : TaRoundData) (hd : d.Valid)
    {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n))
    (ξ : Fin d.k → Bool)
    (hTa_lo : 1 / (8 * Real.sqrt d.kappaReal) ≤
      TaFunc d.toSimpleGraph (unifProbMeasure d.n (by have := hd.n_ge_two; omega))
        d.ellReal (1 / (2 : ℝ) ^ j) (fun v => roundRadDot ξ (d.toEmbedding v)))
    (hQ_le : (∑ v : Fin d.n, (unifProbMeasure d.n (by have := hd.n_ge_two; omega)) v *
      (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40)
    (y : Output) (hy : MinCostInput.acceptsDual (taMinCostInput d hd ξ hj) y) :
    let π := unifProbMeasure d.n (by have := hd.n_ge_two; omega)
    let g : Fin d.n → ℝ := fun v => roundRadDot ξ (d.toEmbedding v)
    let mc := taMinCostInput d hd ξ hj
    let p0 : ℝ := y.price (⟨d.n, by change d.n < d.n + 1; omega⟩ : Fin mc.1.n)
    let h : Fin d.n → ℝ := fun v =>
      max (-1) (min 1 (y.price (⟨v.val, by change v.val < d.n + 1; omega⟩ : Fin mc.1.n) - p0))
    let viol : Fin mc.1.m → ℝ := fun e =>
      max 0 (y.price (mc.1.head e) - y.price (mc.1.tail e) - (mc.1.cost e : ℝ) / mc.1.U)
    (∀ v : Fin d.n, -1 ≤ h v ∧ h v ≤ 1) ∧
    1 / (16 * Real.sqrt d.kappaReal) ≤ ∑ v : Fin d.n, π v * g v * h v ∧
    ∑ e : Fin mc.1.m, viol e ≤ 7 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ)) := by
  intro π g mc p0 h viol
  have hn2 := hd.n_ge_two; have heD1 := hd.embedDen_pos; have hlD1 := hd.ellDen_pos
  have hkap1 : (1 : ℝ) ≤ d.kappaReal := TaRoundData.Valid.kappaReal_ge_one d hd
  have hsqk_ge1 : (1 : ℝ) ≤ Real.sqrt d.kappaReal := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hkap1
  have hsqk_le_k : Real.sqrt d.kappaReal ≤ d.kappaReal := by
    have h1 : (Real.sqrt d.kappaReal) ^ 2 = d.kappaReal := Real.sq_sqrt (by linarith)
    nlinarith
  have hkap_le_num : d.kappaReal ≤ (d.kapNum : ℝ) := by
    unfold TaRoundData.kappaReal
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd.kapDen_pos)
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  have hG_inst := taMinCostInput_isGrounded d hd ξ hj
  have hQ_nn : 0 ≤ ∑ v : Fin d.n, π v * (g v) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  have hL1_le_7 : ∑ v : Fin d.n, π v * |g v| ≤ 7 := by
    have hcs : (∑ v : Fin d.n, π v * |g v|) ^ 2 ≤ ∑ v : Fin d.n, π v * (g v) ^ 2 := by
      have h1 : ∑ v : Fin d.n, π v * |g v| =
          ∑ v : Fin d.n, Real.sqrt (π v) * (Real.sqrt (π v) * |g v|) := by
        apply Finset.sum_congr rfl; intro v _
        rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
      rw [h1]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : Fin d.n => Real.sqrt (π v)) (fun v : Fin d.n => Real.sqrt (π v) * |g v|)
      have h3 : (∑ v : Fin d.n, (Real.sqrt (π v)) ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt (le_of_lt (π.pos _))]; exact π.sum_eq_one
      have h4 : (∑ v : Fin d.n, (Real.sqrt (π v) * |g v|) ^ 2) =
          ∑ v : Fin d.n, π v * (g v) ^ 2 := by
        apply Finset.sum_congr rfl; intro v _
        rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs]
      rw [h3, one_mul, h4] at h2; exact h2
    have hsq49 : (∑ v : Fin d.n, π v * |g v|) ^ 2 ≤ 7 ^ 2 := by linarith
    have hnn : 0 ≤ ∑ v : Fin d.n, π v * |g v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _)
    nlinarith
  have hUcap_ge : (8000 * (d.kapNum + 1) * d.deltaDen : ℝ) + 7 ≤
      (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) := by
    have hnat : 8000 * (d.kapNum + 1) * d.deltaDen + 7 ≤
        taUCapInt d.m d.k d.U d.kapNum d.deltaDen := by
      unfold taUCapInt; omega
    exact_mod_cast hnat
  have hU_ge : ∑ v : Fin d.n, π v * |g v| ≤ (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) := by
    have hnn : (0 : ℝ) ≤ 8000 * (d.kapNum + 1) * d.deltaDen := by positivity
    linarith [hL1_le_7, hUcap_ge, hnn]
  have hta := minCostInput_acceptsDual_to_Ta_approx π (TaRoundData.Valid.ellReal_nonneg d hd)
    (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ j) g
    (by unfold taUCapInt; positivity) hU_ge mc hG_inst y hy
  have hB_ge4 : 4 ≤ taBBase d.n d.embedDen d.ellDen := by
    unfold taBBase; have : 1 ≤ d.embedDen * d.ellDen := Nat.mul_pos heD1 hlD1; nlinarith
  have hM_ge_k : 8000 * (d.kapNum + 1) * d.deltaDen ≤ M := by dsimp only [M, taMScale]; omega
  have hU_ge_32k : (32000 * (d.kapNum + 1) * d.deltaDen : ℝ) ≤ (U_mc : ℝ) := by
    have hnat : 32000 * (d.kapNum + 1) * d.deltaDen ≤ U_mc := by
      change 32000 * (d.kapNum + 1) * d.deltaDen ≤ M * taBBase d.n d.embedDen d.ellDen
      calc 32000 * (d.kapNum + 1) * d.deltaDen
          = (8000 * (d.kapNum + 1) * d.deltaDen) * 4 := by ring
        _ ≤ M * taBBase d.n d.embedDen d.ellDen := Nat.mul_le_mul hM_ge_k hB_ge4
    exact_mod_cast hnat
  have hU_posR : (0 : ℝ) < (U_mc : ℝ) := by
    have : (1 : ℝ) ≤ (d.deltaDen : ℝ) := by exact_mod_cast hd.deltaDen_pos
    have : (1 : ℝ) ≤ ((d.kapNum + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d.kapNum + 1)
    nlinarith
  have heps_le : mc.1.ε ≤ 1 / 4 := by
    change ((U_mc / 4 : ℕ) : ℝ) / (U_mc : ℝ) ≤ 1 / 4
    rw [div_le_div_iff₀ hU_posR (by norm_num : (0 : ℝ) < 4)]
    have : (U_mc / 4) * 4 ≤ 1 * U_mc := by omega
    exact_mod_cast this
  have hdel_le : mc.1.δ ≤ 1 / (32 * Real.sqrt d.kappaReal) := by
    have hdel_eq : mc.1.δ = (1 : ℝ) / (U_mc : ℝ) := by
      change ((1 : ℕ) : ℝ) / (U_mc : ℝ) = (1 : ℝ) / (U_mc : ℝ)
      rw [Nat.cast_one]
    rw [hdel_eq]
    apply one_div_le_one_div_of_le (by positivity)
    have hdel1 : (1 : ℝ) ≤ (d.deltaDen : ℝ) := by exact_mod_cast hd.deltaDen_pos
    have hkn : Real.sqrt d.kappaReal ≤ ((d.kapNum : ℝ) + 1) := by linarith
    have h32 : 32 * Real.sqrt d.kappaReal ≤ 32000 * ((d.kapNum : ℝ) + 1) * (d.deltaDen : ℝ) := by
      nlinarith
    linarith
  set γ₀ : ℝ := 1 / (16 * Real.sqrt d.kappaReal)
  have hγ₀_pos : 0 < γ₀ := by positivity
  have hval_lo : γ₀ ≤ ∑ v : Fin d.n, π v * g v * h v := by
    have h1 := hta.2.2.1
    have h1pe_pos : 0 < 1 + mc.1.ε := by
      have : 0 ≤ mc.1.ε := div_nonneg (Nat.cast_nonneg _) (le_of_lt hU_posR); linarith
    have hnum : 3 / (32 * Real.sqrt d.kappaReal) ≤
        TaFunc d.toSimpleGraph π d.ellReal (1 / (2 : ℝ) ^ j) g - mc.1.δ := by
      have h4 : 1 / (8 * Real.sqrt d.kappaReal) - 1 / (32 * Real.sqrt d.kappaReal) =
          3 / (32 * Real.sqrt d.kappaReal) := by
        have : Real.sqrt d.kappaReal ≠ 0 := by positivity
        field_simp [this]; ring
      linarith
    have hfrac : γ₀ ≤ (TaFunc d.toSimpleGraph π d.ellReal (1 / (2 : ℝ) ^ j) g - mc.1.δ) /
        (1 + mc.1.ε) := by
      rw [le_div_iff₀ h1pe_pos]
      have h5 : γ₀ * (1 + mc.1.ε) ≤ γ₀ * (5 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ₀_pos)
      have h6 : γ₀ * (5 / 4) ≤ 3 / (32 * Real.sqrt d.kappaReal) := by
        dsimp only [γ₀]
        have : Real.sqrt d.kappaReal ≠ 0 := by positivity
        field_simp [this]; norm_num
      linarith
    exact hfrac.trans h1
  have hdual_nn : 0 ≤ minCostDual mc y.price := by
    have hweak := hta.1
    have hacc := hy.2.2.2.2
    have h1pe_pos : 0 < 1 + mc.1.ε := by
      have : 0 ≤ mc.1.ε := div_nonneg (Nat.cast_nonneg _) (le_of_lt hU_posR); linarith
    have hgt : mc.1.δ < TaFunc d.toSimpleGraph π d.ellReal (1 / (2 : ℝ) ^ j) g := by
      have : 1 / (32 * Real.sqrt d.kappaReal) < 1 / (8 * Real.sqrt d.kappaReal) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        have : 0 < Real.sqrt d.kappaReal := by positivity
        linarith
      linarith
    nlinarith
  have hviol_sum : ∑ e : Fin mc.1.m, viol e ≤
      7 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ)) := by
    have hv1 := hta.2.2.2.2 hdual_nn
    have hden_ge : 8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ) ≤
        (taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) - ∑ v : Fin d.n, π v * |g v| := by
      have hdel_pos : (0 : ℝ) < (d.deltaDen : ℝ) := by exact_mod_cast hd.deltaDen_pos
      have hkn : Real.sqrt d.kappaReal ≤ (d.kapNum : ℝ) + 1 := by linarith
      have : 8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ) ≤
          8000 * ((d.kapNum : ℝ) + 1) * (d.deltaDen : ℝ) := by nlinarith
      linarith
    have hden_pos : 0 < 8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ) := by
      have : (0 : ℝ) < (d.deltaDen : ℝ) := by exact_mod_cast hd.deltaDen_pos
      positivity
    have hsum_nn : 0 ≤ ∑ e : Fin mc.1.m, viol e :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    rw [le_div_iff₀ hden_pos, mul_comm]
    have hmul : (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ)) * ∑ e : Fin mc.1.m, viol e ≤
        ((taUCapInt d.m d.k d.U d.kapNum d.deltaDen : ℝ) - ∑ v : Fin d.n, π v * |g v|) *
          ∑ e : Fin mc.1.m, viol e :=
      mul_le_mul_of_nonneg_right hden_ge hsum_nn
    linarith
  exact ⟨hta.2.1, hval_lo, hviol_sum⟩

/-- On a good `(ξ, y)` pair at the good dyadic scale `j`, either `swP`, `swM`, or `initBest`
achieves out-boundary size `≤ 18000 * max β 1 * √κ * ∑ ℓ + 2 * δ`! -/
private theorem ta_single_scale_good_cut (d : TaRoundData) (hd : d.Valid)
    {β : ℝ} (hβ : 0 < β) {j : ℕ} (hj : j ≤ Nat.clog 2 (40 * d.n))
    (h2j_le : (2 : ℝ) ^ j ≤ 40 * max β 1)
    (ξ : Fin d.k → Bool)
    (hTa_lo : 1 / (8 * Real.sqrt d.kappaReal) ≤
      TaFunc d.toSimpleGraph (unifProbMeasure d.n (by have := hd.n_ge_two; omega))
        d.ellReal (1 / (2 : ℝ) ^ j) (fun v => roundRadDot ξ (d.toEmbedding v)))
    (hQ_le : (∑ v : Fin d.n, (unifProbMeasure d.n (by have := hd.n_ge_two; omega)) v *
      (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40)
    (y : Output) (hy : MinCostInput.acceptsDual (taMinCostInput d hd ξ hj) y) :
    let M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
    let U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
    let costScale := M * d.n * d.embedDen
    let tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
    let headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
    let ellL := List.ofFn d.ellNum
    let sc := taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ j), (tailL, headL, ellL), y)
    let swP := minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum), (tailL, headL, sc.2.1))
    let swM := minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum), (tailL, headL, sc.2.2))
    let B_cut : ℝ := 18000 * max β 1 * Real.sqrt d.kappaReal * (∑ v : Fin d.n, d.ellReal v) +
      2 * d.deltaReal
    (swP.1.1 = 1 ∧ (swP.1.2 : ℝ) ≤ B_cut) ∨
    (swM.1.1 = 1 ∧ (swM.1.2 : ℝ) ≤ B_cut) ∨
    (d.n : ℝ) ≤ B_cut := by
  intro M U_mc costScale tailL headL ellL sc swP swM B_cut
  have hn2 := hd.n_ge_two
  have hkap1 : (1 : ℝ) ≤ d.kappaReal := TaRoundData.Valid.kappaReal_ge_one d hd
  set π := unifProbMeasure d.n (by omega)
  set g : Fin d.n → ℝ := fun v => roundRadDot ξ (d.toEmbedding v)
  set mc := taMinCostInput d hd ξ hj
  set γ₀ : ℝ := 1 / (16 * Real.sqrt d.kappaReal)
  have hγ₀_pos : 0 < γ₀ := by positivity
  set p0 : ℝ := y.price (⟨d.n, by change d.n < d.n + 1; omega⟩ : Fin mc.1.n)
  set h : Fin d.n → ℝ := fun v =>
    max (-1) (min 1 (y.price (⟨v.val, by change v.val < d.n + 1; omega⟩ : Fin mc.1.n) - p0))
  set viol : Fin mc.1.m → ℝ := fun e =>
    max 0 (y.price (mc.1.head e) - y.price (mc.1.tail e) - (mc.1.cost e : ℝ) / mc.1.U)
  obtain ⟨hh_box, hval_lo, hviol_sum⟩ := ta_single_scale_dual_bounds d hd hj ξ hTa_lo hQ_le y hy
  -- Apply `taBuildScores_spec` + `Ta_layerCake_outBoundary_cut` + `ta_sweep_capture`!
  have hsc := taBuildScores_spec d hd ξ hj y hy
  set D_y := y.2.1
  set vViolR : Fin d.n → ℝ := fun v =>
    (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => d.tail e = v),
      viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩) +
    (∑ e ∈ Finset.univ.filter (fun e : Fin d.m => d.head e = v),
      viol ⟨e.val, by change e.val < d.m + 2 * d.n; omega⟩)
  set yR : Fin d.n → ℝ := fun v => (2 : ℝ) ^ j * d.ellReal v + vViolR v
  have hg_cent : ∑ v : Fin d.n, π v * g v = 0 := by
    have h1 : ∀ v : Fin d.n, g v =
        ∑ i : Fin d.k, (if ξ i then (1 : ℝ) else -1) * d.toEmbedding v i := fun _ => rfl
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    have h2 : ∑ v : Fin d.n, π v * ((if ξ i then (1 : ℝ) else -1) * d.toEmbedding v i) =
        (if ξ i then (1 : ℝ) else -1) * ∑ v : Fin d.n, π v * d.toEmbedding v i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    rw [h2, hd.embed_centred i, mul_zero]
  have hlc := Ta_layerCake_outBoundary_cut hn2 (TaRoundData.Valid.isBidirected d hd)
    hg_cent hh_box hsc.2.2.1 hsc.2.2.2.1 hγ₀_pos hval_lo
  set Q : ℝ := ∑ v : Fin d.n, π v * (g v) ^ 2
  have hQ_pos : 0 < Q := hlc.1
  -- Show `(4 * √Q / γ₀) * ∑ yR ≤ B_cut` (and hence `(2 * √Q / γ₀) * ∑ yR ≤ B_cut` too!).
  have h4Q_bound : (4 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v ≤ B_cut := by
    have hsqQ_le : Real.sqrt Q ≤ 7 := by
      have : Real.sqrt Q ≤ Real.sqrt 49 := Real.sqrt_le_sqrt (by linarith)
      have h49 : Real.sqrt 49 = 7 := by rw [show (49 : ℝ) = 7 ^ 2 by norm_num]; simp
      linarith
    have hcoef_le : 4 * Real.sqrt Q / γ₀ ≤ 448 * Real.sqrt d.kappaReal := by
      have heq : 4 * Real.sqrt Q / γ₀ = 64 * Real.sqrt Q * Real.sqrt d.kappaReal := by
        dsimp only [γ₀]; field_simp [show Real.sqrt d.kappaReal ≠ 0 by positivity]; ring
      rw [heq]; nlinarith [Real.sqrt_nonneg d.kappaReal]
    have hsum_yR : ∑ v : Fin d.n, yR v ≤
        40 * max β 1 * (∑ v : Fin d.n, d.ellReal v) +
        14 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ)) := by
      have h1 := hsc.2.2.2.2.1
      have hsum_ell_nn : 0 ≤ ∑ v : Fin d.n, d.ellReal v :=
        Finset.sum_nonneg fun v _ => TaRoundData.Valid.ellReal_nonneg d hd v
      have h2 := mul_le_mul_of_nonneg_right h2j_le hsum_ell_nn
      have h3 : 2 * ∑ e : Fin mc.1.m, viol e ≤
          14 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ)) := by
        have h2mul := mul_le_mul_of_nonneg_left hviol_sum (by norm_num : (0 : ℝ) ≤ 2)
        have heq : 2 * (7 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ))) =
            14 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ)) := by ring
        linarith
      linarith
    have hsum_yR_nn : 0 ≤ ∑ v : Fin d.n, yR v := Finset.sum_nonneg fun v _ => hsc.2.2.1 v
    have hdel_le_real : 1 / (d.deltaDen : ℝ) ≤ d.deltaReal := by
      unfold TaRoundData.deltaReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast hd.deltaNum_pos)
        (by exact_mod_cast (Nat.zero_le d.deltaDen))
    have h1 : (4 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v ≤
        (448 * Real.sqrt d.kappaReal) *
          (40 * max β 1 * (∑ v : Fin d.n, d.ellReal v) +
            14 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ))) := by
      calc (4 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v
          ≤ (448 * Real.sqrt d.kappaReal) * ∑ v : Fin d.n, yR v :=
            mul_le_mul_of_nonneg_right hcoef_le hsum_yR_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_yR (by positivity)
    have h2 : (448 * Real.sqrt d.kappaReal) *
        (14 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ))) ≤ 2 * d.deltaReal := by
      have hdel_pos : (0 : ℝ) < (d.deltaDen : ℝ) := by exact_mod_cast hd.deltaDen_pos
      have hsq_ne : Real.sqrt d.kappaReal ≠ 0 := by positivity
      have heq : (448 * Real.sqrt d.kappaReal) *
          (14 / (8000 * Real.sqrt d.kappaReal * (d.deltaDen : ℝ))) =
          (6272 / 8000 : ℝ) * (1 / (d.deltaDen : ℝ)) := by
        field_simp [hsq_ne, ne_of_gt hdel_pos]; ring
      rw [heq]
      have : (6272 / 8000 : ℝ) * (1 / (d.deltaDen : ℝ)) ≤ 2 * (1 / (d.deltaDen : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have h3 : (448 * Real.sqrt d.kappaReal) *
        (40 * max β 1 * ∑ v : Fin d.n, d.ellReal v) ≤
        18000 * max β 1 * Real.sqrt d.kappaReal * ∑ v : Fin d.n, d.ellReal v := by
      have hsum_ell_nn : 0 ≤ ∑ v : Fin d.n, d.ellReal v :=
        Finset.sum_nonneg fun v _ => TaRoundData.Valid.ellReal_nonneg d hd v
      have hmax_nn : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
      have hprod_nn : 0 ≤ max β 1 * Real.sqrt d.kappaReal * ∑ v : Fin d.n, d.ellReal v := by
        positivity
      calc (448 * Real.sqrt d.kappaReal) * (40 * max β 1 * ∑ v : Fin d.n, d.ellReal v)
          = (448 * 40 : ℝ) * (max β 1 * Real.sqrt d.kappaReal * ∑ v : Fin d.n, d.ellReal v) := by
            ring
        _ ≤ 18000 * (max β 1 * Real.sqrt d.kappaReal * ∑ v : Fin d.n, d.ellReal v) :=
            mul_le_mul_of_nonneg_right (by norm_num) hprod_nn
        _ = 18000 * max β 1 * Real.sqrt d.kappaReal * ∑ v : Fin d.n, d.ellReal v := by ring
    dsimp only [B_cut]; linarith only [h1, h2, h3]
  have h2Q_bound : (2 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v ≤ B_cut := by
    have hnn : 0 ≤ (2 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hsc.2.2.1 v)
    have h2 : (4 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v =
        2 * ((2 * Real.sqrt Q / γ₀) * ∑ v : Fin d.n, yR v) := by ring
    linarith only [h4Q_bound, h2, hnn]
  -- Show `1 / (327680 * κ) ≤ γ₀ ^ 2 / (32 * Q)`.
  have hbal_cmp : (d.kapDen : ℝ) / ((327680 * d.kapNum : ℕ) : ℝ) ≤ γ₀ ^ 2 / (32 * Q) := by
    have hratio : (d.kapDen : ℝ) / ((327680 * d.kapNum : ℕ) : ℝ) =
        1 / (327680 * d.kappaReal) := by
      unfold TaRoundData.kappaReal
      have hD : (d.kapDen : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hd.kapDen_pos; omega : d.kapDen ≠ 0)
      have hN : (d.kapNum : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hd.kapDen_pos; have := hd.kapDen_le_kapNum; omega : d.kapNum ≠ 0)
      push_cast; field_simp [hD, hN]
    rw [hratio]
    have hγsq : γ₀ ^ 2 = 1 / (256 * d.kappaReal) := by
      dsimp only [γ₀]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith only [hkap1])]; norm_num
    rw [hγsq, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hQ_le' : Q ≤ 40 := hQ_le
    have h1 : 256 * d.kappaReal * (32 * Q) ≤ 256 * d.kappaReal * (32 * 40) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ_le' (by norm_num : (0 : ℝ) ≤ 32))
        (by linarith only [hkap1] : (0 : ℝ) ≤ 256 * d.kappaReal)
    linarith only [h1]
  have hden_pos : (0 : ℝ) < 4 * (D_y : ℝ) * (U_mc : ℝ) := hsc.1
  have hkapN_pos : 1 ≤ 327680 * d.kapNum := by
    have := hd.kapDen_pos; have := hd.kapDen_le_kapNum; omega
  have hswP_def : swP = minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum),
      (List.ofFn (fun e : Fin d.m => (d.toDigraph.tail e).val),
       List.ofFn (fun e : Fin d.m => (d.toDigraph.head e).val), sc.2.1)) := rfl
  have hswM_def : swM = minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum),
      (List.ofFn (fun e : Fin d.m => (d.toDigraph.tail e).val),
       List.ofFn (fun e : Fin d.m => (d.toDigraph.head e).val), sc.2.2)) := rfl
  rcases hlc.2 with ⟨t, hbal_t, hcut_t⟩ | ⟨t, hbal_t, hcut_t⟩ | hn_le
  · -- Case 1: threshold cut of `h01 + y2 / 2` → captured by `swP`!
    left; rw [hswP_def]
    exact ta_sweep_capture hn2 d.toDigraph hkapN_pos sc.2.1 (fun v => (hsc.2.1 v).1)
      (fun v => (h v + 1) / 2 + (yR v / 2) / 2) hden_pos (fun v => (hsc.2.2.2.2.2 v).1)
      (by positivity : (0 : ℝ) < γ₀ ^ 2 / (32 * Q)) hbal_cmp hbal_t (hcut_t.trans h2Q_bound)
  · -- Case 2: threshold cut of `(1 - h01) + y2 / 2` → captured by `swM`!
    right; left; rw [hswM_def]
    exact ta_sweep_capture hn2 d.toDigraph hkapN_pos sc.2.2 (fun v => (hsc.2.1 v).2)
      (fun v => (1 - (h v + 1) / 2) + (yR v / 2) / 2) hden_pos (fun v => (hsc.2.2.2.2.2 v).2)
      (by positivity : (0 : ℝ) < γ₀ ^ 2 / (32 * Q)) hbal_cmp hbal_t (hcut_t.trans h2Q_bound)
  · -- Case 3: `n ≤ (4 * √Q / γ₀) * ∑ yR ≤ B_cut`!
    right; right
    exact hn_le.trans h4Q_bound

/-- Elementary exponential amplification:
`(63 / 64) ^ (64 * (a + 1) * (Nat.clog 2 R + 1)) ≤ 1 / R^a`. -/
private theorem ta_pow_63_div_64_le (a R : ℕ) (hR : 1 ≤ R) :
    ((63 : ℝ) / 64) ^ (64 * (a + 1) * (Nat.clog 2 R + 1)) ≤ 1 / (R : ℝ) ^ a := by
  have hbase : ((63 : ℝ) / 64) ^ 64 ≤ 1 / 2 := by
    have h1 : (63 : ℝ) / 64 ≤ Real.exp (-(1 / 64 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 64 : ℝ)); linarith
    have h2 : ((63 : ℝ) / 64) ^ 64 ≤ (Real.exp (-(1 / 64 : ℝ))) ^ 64 :=
      pow_le_pow_left₀ (by norm_num) h1 64
    have h3 : (Real.exp (-(1 / 64 : ℝ))) ^ 64 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have hexp : 64 * (a + 1) * (Nat.clog 2 R + 1) = 64 * ((a + 1) * (Nat.clog 2 R + 1)) := by ring
  rw [hexp, pow_mul]
  have h1 : (((63 : ℝ) / 64) ^ 64) ^ ((a + 1) * (Nat.clog 2 R + 1)) ≤
      (1 / 2 : ℝ) ^ ((a + 1) * (Nat.clog 2 R + 1)) :=
    pow_le_pow_left₀ (by positivity) hbase _
  have h2 : (1 / 2 : ℝ) ^ ((a + 1) * (Nat.clog 2 R + 1)) ≤
      (1 / 2 : ℝ) ^ (a * Nat.clog 2 R) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
      have : a * Nat.clog 2 R ≤ (a + 1) * (Nat.clog 2 R + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact this)
  have h3 : (1 / 2 : ℝ) ^ (a * Nat.clog 2 R) ≤ 1 / (R : ℝ) ^ a := by
    rw [one_div_pow, Nat.mul_comm a, pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_pow_clog (by decide) R) a
  exact h1.trans (h2.trans h3)

/-- Finite Fubini union bound on a single trial slice of length `slLen` containing a `k`-bit
Rademacher block `[0, k)` and a disjoint `len_j`-bit min-cost block
`[k + off_j, k + off_j + len_j)`:
if `Pr_ξ[badXi ξ] ≤ 31 / 32` and `∀ ξ, Pr_w[badMc ξ w] ≤ 1 / 64`, then
`tapeFraction slLen badSlice ≤ 63 / 64`. -/
private theorem ta_tapeFraction_fubini_slice (k off_j len_j slLen : ℕ)
    (hlen : k + off_j + len_j ≤ slLen)
    (badXi : (Fin k → Bool) → Prop) [DecidablePred badXi]
    (hbadXi : ((Finset.univ.filter badXi).card : ℝ) / (2 : ℝ) ^ k ≤ 31 / 32)
    (badMc : (Fin k → Bool) → List Bool → Prop)
    (hbadMc : ∀ ξ : Fin k → Bool, (tapeFraction len_j (badMc ξ) : ℝ) ≤ 1 / 64) :
    let badSlice : List Bool → Prop := fun sl =>
      badXi (fun i => sl.getD i.val false) ∨
      badMc (fun i => sl.getD i.val false) ((sl.drop (k + off_j)).take len_j)
    (tapeFraction slLen badSlice : ℝ) ≤ 63 / 64 := by
  classical
  intro badSlice
  have htf_bool : ∀ (M : ℕ) (P : List Bool → Prop),
      (tapeFraction M P : ℝ) =
        ((Finset.univ.filter fun f : Fin M → Bool => P (List.ofFn f)).card : ℝ) / (2 : ℝ) ^ M := by
    intro M P
    unfold tapeFraction; push_cast; congr 2
    let eM : (Fin M → Fin 2) ≃ (Fin M → Bool) := Equiv.piCongrRight fun _ => finTwoEquiv
    have hmap : ∀ bits : Fin M → Fin 2,
        List.map finTwoEquiv (List.ofFn bits) = List.ofFn (eM bits) := by
      intro bits; rw [List.map_ofFn]; rfl
    refine Finset.card_bij (fun bits _ => eM bits) ?_ ?_ ?_
    · intro bits hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rwa [← hmap bits]
    · intro b1 _ b2 _ h; exact eM.injective h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨eM.symm f, ?_, eM.apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmap, eM.apply_symm_apply]
      exact hf
  let rest : ℕ := slLen - k - len_j
  have hsum_len : k + len_j + rest = slLen := by omega
  let toIdx : Fin k ⊕ Fin len_j ⊕ Fin rest ≃ Fin slLen :=
    { toFun := fun
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr (Sum.inl j) => ⟨k + off_j + j.val, by omega⟩
        | Sum.inr (Sum.inr r) =>
          if h : r.val < off_j then ⟨k + r.val, by omega⟩
          else ⟨k + len_j + r.val, by omega⟩
      invFun := fun idx =>
        if h1 : idx.val < k then Sum.inl ⟨idx.val, h1⟩
        else if h2 : idx.val < k + off_j then Sum.inr (Sum.inr ⟨idx.val - k, by omega⟩)
        else if h3 : idx.val < k + off_j + len_j then
          Sum.inr (Sum.inl ⟨idx.val - (k + off_j), by omega⟩)
        else Sum.inr (Sum.inr ⟨idx.val - k - len_j, by omega⟩)
      left_inv := fun s => by
        rcases s with i | (j | r)
        · simp [i.isLt]
        · have h1 : ¬ (k + off_j + j.val < k) := by omega
          have h2 : ¬ (k + off_j + j.val < k + off_j) := by omega
          have h3 : k + off_j + j.val < k + off_j + len_j := by omega
          simp [h1, h2, h3]
        · by_cases hr : r.val < off_j
          · dsimp only; rw [dif_pos hr]
            have h1 : ¬ (k + r.val < k) := by omega
            have h2 : k + r.val < k + off_j := by omega
            simp [h1, h2]
          · dsimp only; rw [dif_neg hr]
            have h1 : ¬ (k + len_j + r.val < k) := by omega
            have h2 : ¬ (k + len_j + r.val < k + off_j) := by omega
            have h3 : ¬ (k + len_j + r.val < k + off_j + len_j) := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            congr 2; apply Fin.ext; dsimp only; omega
      right_inv := fun idx => by
        by_cases h1 : idx.val < k
        · simp [h1]
        · by_cases h2 : idx.val < k + off_j
          · dsimp only; simp only [h1, h2, ↓reduceDIte]
            rw [dif_pos (by omega)]; apply Fin.ext; dsimp only; omega
          · by_cases h3 : idx.val < k + off_j + len_j
            · dsimp only; simp only [h1, h2, h3, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
            · dsimp only; simp only [h1, h2, h3, ↓reduceDIte]
              rw [dif_neg (by omega)]; apply Fin.ext; dsimp only; omega }
  let eBits : (Fin slLen → Bool) ≃ (Fin k → Bool) × (Fin len_j → Bool) × (Fin rest → Bool) :=
    { toFun := fun b =>
        (fun i => b (toIdx (Sum.inl i)),
         fun j => b (toIdx (Sum.inr (Sum.inl j))),
         fun r => b (toIdx (Sum.inr (Sum.inr r))))
      invFun := fun p idx =>
        match toIdx.symm idx with
        | Sum.inl i => p.1 i
        | Sum.inr (Sum.inl j) => p.2.1 j
        | Sum.inr (Sum.inr r) => p.2.2 r
      left_inv := fun b => funext fun idx => by
        dsimp only
        cases h : toIdx.symm idx with
        | inl i =>
          have h0 := toIdx.apply_symm_apply idx; rw [h] at h0; dsimp only; rw [h0]
        | inr s =>
          cases s with
          | inl j =>
            have h0 := toIdx.apply_symm_apply idx; rw [h] at h0; dsimp only; rw [h0]
          | inr r =>
            have h0 := toIdx.apply_symm_apply idx; rw [h] at h0; dsimp only; rw [h0]
      right_inv := fun ⟨p1, p2, p3⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun r => ?_))
        · simp [toIdx.symm_apply_apply]
        · simp [toIdx.symm_apply_apply]
        · simp [toIdx.symm_apply_apply] }
  have hxi_ext : ∀ b : Fin slLen → Bool,
      (fun i : Fin k => (List.ofFn b).getD i.val false) = (eBits b).1 := fun b => funext fun i => by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]; rfl
  have hmc_ext : ∀ b : Fin slLen → Bool,
      (((List.ofFn b).drop (k + off_j)).take len_j) = List.ofFn (eBits b).2.1 := fun b => by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]; rfl
  rw [htf_bool slLen badSlice, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ slLen)]
  have hcard_eq : (Finset.univ.filter fun b : Fin slLen → Bool => badSlice (List.ofFn b)).card =
      (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) × (Fin rest → Bool) =>
        badXi p.1 ∨ badMc p.1 (List.ofFn p.2.1)).card := by
    refine Finset.card_bij (fun b _ => eBits b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, badSlice] at hb ⊢
      rwa [hxi_ext b, hmc_ext b] at hb
    · intro a _ b _ hab; exact eBits.injective hab
    · intro p hp
      refine ⟨eBits.symm p, ?_, eBits.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, badSlice] at hp ⊢
      rw [hxi_ext, hmc_ext, eBits.apply_symm_apply]; exact hp
  have hcard_le : (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badXi p.1 ∨ badMc p.1 (List.ofFn p.2.1)).card ≤
      (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) × (Fin rest → Bool) =>
        badXi p.1).card +
      (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) × (Fin rest → Bool) =>
        badMc p.1 (List.ofFn p.2.1)).card := by
    rw [Finset.filter_or]; exact Finset.card_union_le _ _
  have hc1 : (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badXi p.1).card =
      (Finset.univ.filter badXi).card * 2 ^ len_j * 2 ^ rest := by
    have hprod : (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badXi p.1) =
        (Finset.univ.filter badXi) ×ˢ (Finset.univ ×ˢ Finset.univ) := by
      ext ⟨b1, b2, b3⟩; simp
    rw [hprod, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    ring
  have hc2 : ((Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badMc p.1 (List.ofFn p.2.1)).card : ℝ) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ slLen := by
    have hsum : (Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badMc p.1 (List.ofFn p.2.1)).card =
        ∑ b1 : Fin k → Bool,
          (Finset.univ.filter fun b2 : Fin len_j → Bool =>
            badMc b1 (List.ofFn b2)).card * 2 ^ rest := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b1 _
      rw [Fintype.sum_prod_type]
      have hinner : ∀ b2 : Fin len_j → Bool,
          (∑ _b3 : Fin rest → Bool, if badMc b1 (List.ofFn b2) then (1 : ℕ) else 0) =
            (if badMc b1 (List.ofFn b2) then (1 : ℕ) else 0) * 2 ^ rest := fun b2 => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hsum]; push_cast
    have hterm : ∀ b1 : Fin k → Bool,
        ((Finset.univ.filter fun b2 : Fin len_j → Bool =>
          badMc b1 (List.ofFn b2)).card : ℝ) * (2 : ℝ) ^ rest ≤
          (1 / 64 : ℝ) * (2 : ℝ) ^ len_j * (2 : ℝ) ^ rest := fun b1 => by
      have hm := hbadMc b1
      rw [htf_bool len_j (badMc b1)] at hm
      have h1 : ((Finset.univ.filter fun b2 : Fin len_j → Bool =>
          badMc b1 (List.ofFn b2)).card : ℝ) ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ len_j :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ len_j)).mp hm
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rest)
      linarith
    calc ∑ b1 : Fin k → Bool, _
        ≤ ∑ _b1 : Fin k → Bool, (1 / 64 : ℝ) * (2 : ℝ) ^ len_j * (2 : ℝ) ^ rest :=
          Finset.sum_le_sum fun b1 _ => hterm b1
      _ = (2 : ℝ) ^ k * ((1 / 64 : ℝ) * (2 : ℝ) ^ len_j * (2 : ℝ) ^ rest) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ slLen := by
          rw [← hsum_len, pow_add, pow_add]; ring
  have hle_R : ((Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badXi p.1 ∨ badMc p.1 (List.ofFn p.2.1)).card : ℝ) ≤
      ((Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) × (Fin rest → Bool) =>
        badXi p.1).card : ℝ) +
      ((Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) × (Fin rest → Bool) =>
        badMc p.1 (List.ofFn p.2.1)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hc1_le : ((Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badXi p.1).card : ℝ) ≤
      (31 / 32 : ℝ) * (2 : ℝ) ^ slLen := by
    rw [hc1]; push_cast
    have h1 : ((Finset.univ.filter badXi).card : ℝ) ≤ (31 / 32 : ℝ) * (2 : ℝ) ^ k :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hbadXi
    have h2 : ((Finset.univ.filter badXi).card : ℝ) * (2 : ℝ) ^ len_j * (2 : ℝ) ^ rest ≤
        ((31 / 32 : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ len_j * (2 : ℝ) ^ rest :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    rw [← hsum_len, pow_add, pow_add]; linarith
  have hbound : ((Finset.univ.filter fun p : (Fin k → Bool) × (Fin len_j → Bool) ×
        (Fin rest → Bool) => badXi p.1 ∨ badMc p.1 (List.ofFn p.2.1)).card : ℝ) ≤
      63 / 64 * (2 : ℝ) ^ slLen := by linarith
  refine le_trans ?_ hbound
  exact le_of_eq (by exact_mod_cast (by convert hcard_eq))

/-- Single step of `taScaleStep` preserves `TaBestInv` and monotonically decreases `bestCut`. -/
private theorem taScaleStep_inv (mcRun : List ℕ × List ℕ → Output)
    (d : TaRoundData) (hd : d.Valid)
    (rem j pow2j : ℕ) (cur : TaBestCut) (scEnv : TaScaleEnv)
    (hn : scEnv.1.1.1 = d.n) (hm : scEnv.1.1.2.1 = d.m)
    (hkN : scEnv.1.2.1 = d.kapNum) (hkD : scEnv.1.2.2.1 = d.kapDen)
    (ht : scEnv.2.1 = List.ofFn (fun e : Fin d.m => (d.tail e).val))
    (hh : scEnv.2.2.1 = List.ofFn (fun e : Fin d.m => (d.head e).val))
    (hinv : TaBestInv d hd cur) :
    let s' := taScaleStep mcRun ((rem, j, pow2j), cur, scEnv)
    TaBestInv d hd s'.2.1 ∧
    (cur.1.1 = 1 → s'.2.1.1.1 = 1 ∧ s'.2.1.1.2 ≤ cur.1.2) := by
  have hn2 := hd.n_ge_two
  unfold taScaleStep; dsimp only
  split_ifs
  · set yOut := mcRun (taEmitMinCostStream
      (((scEnv.1.1.1, scEnv.1.1.2.1, scEnv.1.1.2.2.1, scEnv.1.1.2.2.2.1),
        scEnv.1.1.2.2.2.2, pow2j),
       (scEnv.2.1, scEnv.2.2.1, scEnv.2.2.2.1), scEnv.2.2.2.2.1),
      roundSliceBits (scEnv.1.2.2.2.2.2 + j * scEnv.1.2.2.2.2.1)
        scEnv.1.2.2.2.2.1 scEnv.2.2.2.2.2)
    set sc := taBuildScores
      ((scEnv.1.1.1, scEnv.1.1.2.1, scEnv.1.1.2.2.1, scEnv.1.1.2.2.2.2, pow2j),
       (scEnv.2.1, scEnv.2.2.1, scEnv.2.2.2.1), yOut)
    have hsc_le : ∀ v : Fin d.n, sc.2.1.getD v.val 0 ≤ sc.1 ∧ sc.2.2.getD v.val 0 ≤ sc.1 := by
      intro v
      have haux : ∀ r : ℕ, r ≤ d.n → ∀ w : ℕ, w < r →
          sc.2.1.getD w 0 ≤ (List.range r).foldl (taSmaxStep (d.n, sc.2.1, sc.2.2)) 0 ∧
          sc.2.2.getD w 0 ≤ (List.range r).foldl (taSmaxStep (d.n, sc.2.1, sc.2.2)) 0 := by
        intro r; induction r with
        | zero => intro _ w hw; omega
        | succ r ihr =>
          intro hr w hw
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          unfold taSmaxStep; rw [taMax_eq, taMax_eq]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
          · obtain ⟨a1, a2⟩ := ihr (by omega) w hlt
            exact ⟨a1.trans (le_max_left _ _), a2.trans (le_max_left _ _)⟩
          · exact ⟨(le_max_left _ _).trans (le_max_right _ _),
              (le_max_right _ _).trans (le_max_right _ _)⟩
      have hSmax_eq : sc.1 = (List.range d.n).foldl (taSmaxStep (d.n, sc.2.1, sc.2.2)) 0 := by
        dsimp only [sc, taBuildScores]; rw [hn]
      rw [hSmax_eq]; exact haux d.n le_rfl v.val v.isLt
    have hkapN_pos : 1 ≤ 327680 * d.kapNum := by
      have := hd.kapDen_pos; have := hd.kapDen_le_kapNum; omega
    have hratio : (d.kapDen : ℝ) / ((327680 * d.kapNum : ℕ) : ℝ) =
        1 / (327680 * d.kappaReal) := by
      unfold TaRoundData.kappaReal
      have hD : (d.kapDen : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hd.kapDen_pos; omega : d.kapDen ≠ 0)
      have hN' : (d.kapNum : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hd.kapDen_pos; have := hd.kapDen_le_kapNum; omega : d.kapNum ≠ 0)
      push_cast; field_simp [hD, hN']
    have hswP := minCutSweep_spec hn2 d.toDigraph (Smax := sc.1) (balNum := d.kapDen)
      (balDen := 327680 * d.kapNum) hkapN_pos sc.2.1 (fun v => (hsc_le v).1)
    have hswM := minCutSweep_spec hn2 d.toDigraph (Smax := sc.1) (balNum := d.kapDen)
      (balDen := 327680 * d.kapNum) hkapN_pos sc.2.2 (fun v => (hsc_le v).2)
    rw [hn, hm, hkN, hkD, ht, hh]
    have hclP := (taClampBest_inv d hd _ hswP.1 fun h1 => by
      have := hswP.2.1 h1; rwa [hratio] at this).1
    have hclM := (taClampBest_inv d hd _ hswM.1 fun h1 => by
      have := hswM.2.1 h1; rwa [hratio] at this).1
    have hu1 := taBestUpdate_inv d hd cur _ hinv hclP
    have hu2 := taBestUpdate_inv d hd _ _ hu1.1 hclM
    exact ⟨hu2.1, fun h1 =>
      let ⟨ha1, ha2⟩ := hu1.2.1 h1
      let ⟨hb1, hb2⟩ := hu2.2.1 ha1
      ⟨hb1, hb2.trans ha2⟩⟩
  · exact ⟨hinv, fun h1 => ⟨h1, le_rfl⟩⟩

/-- Inner `taScaleLoop` preserves `TaBestInv` and monotonically decreases `bestCut`. -/
private theorem taScaleLoop_inv (mcRun : List ℕ × List ℕ → Output)
    (d : TaRoundData) (hd : d.Valid)
    (rem j pow2j : ℕ) (cur : TaBestCut) (scEnv : TaScaleEnv)
    (hn : scEnv.1.1.1 = d.n) (hm : scEnv.1.1.2.1 = d.m)
    (hkN : scEnv.1.2.1 = d.kapNum) (hkD : scEnv.1.2.2.1 = d.kapDen)
    (ht : scEnv.2.1 = List.ofFn (fun e : Fin d.m => (d.tail e).val))
    (hh : scEnv.2.2.1 = List.ofFn (fun e : Fin d.m => (d.head e).val))
    (hinv : TaBestInv d hd cur) :
    let fin := Countdown.run taScaleFlag (taScaleStep mcRun) rem ((rem, j, pow2j), cur, scEnv)
    TaBestInv d hd fin.2.1 ∧
    (cur.1.1 = 1 → fin.2.1.1.1 = 1 ∧ fin.2.1.1.2 ≤ cur.1.2) := by
  induction rem generalizing j pow2j cur with
  | zero => exact ⟨hinv, fun h1 => ⟨h1, le_rfl⟩⟩
  | succ rem ih =>
    simp only [Countdown.run, taScaleFlag, ↓reduceIte]
    have hst := taScaleStep_inv mcRun d hd (rem + 1) j pow2j cur scEnv hn hm hkN hkD ht hh hinv
    have hs_eq : taScaleStep mcRun ((rem + 1, j, pow2j), cur, scEnv) =
        ((rem, j + 1, taMin (2 * pow2j) scEnv.1.2.2.2.1),
         (taScaleStep mcRun ((rem + 1, j, pow2j), cur, scEnv)).2.1, scEnv) := by
      unfold taScaleStep; dsimp only; split_ifs <;> rfl
    rw [hs_eq]
    have htail := ih (j + 1) (taMin (2 * pow2j) scEnv.1.2.2.2.1) _ hst.1
    exact ⟨htail.1, fun h1 =>
      let ⟨ha1, ha2⟩ := hst.2 h1
      let ⟨hb1, hb2⟩ := htail.2 ha1
      ⟨hb1, hb2.trans ha2⟩⟩

/-- Outer `taTrialLoop` preserves `TaBestInv` and monotonically decreases `bestCut`. -/
private theorem taTrialLoop_inv (mcRun : List ℕ × List ℕ → Output)
    (d : TaRoundData) (hd : d.Valid)
    (rem r : ℕ) (cur : TaBestCut) (env : TaTrialEnv)
    (hn : env.1.1.1 = d.n) (hm : env.1.1.2.1 = d.m)
    (hkN : env.1.2.1.2.2.1 = d.kapNum) (hkD : env.1.2.1.2.2.2.1 = d.kapDen)
    (ht : env.2.1.1 = List.ofFn (fun e : Fin d.m => (d.tail e).val))
    (hh : env.2.1.2.1 = List.ofFn (fun e : Fin d.m => (d.head e).val))
    (hinv : TaBestInv d hd cur) :
    let fin := Countdown.run taTrialFlag (taTrialStep mcRun) rem ((rem, r), cur, env)
    TaBestInv d hd fin.2.1 ∧
    (cur.1.1 = 1 → fin.2.1.1.1 = 1 ∧ fin.2.1.1.2 ≤ cur.1.2) := by
  induction rem generalizing r cur with
  | zero => exact ⟨hinv, fun h1 => ⟨h1, le_rfl⟩⟩
  | succ rem ih =>
    simp only [Countdown.run, taTrialFlag, ↓reduceIte]
    have hsc := taScaleLoop_inv mcRun d hd env.1.2.2.1 0 1 cur
      (((env.1.1.1, env.1.1.2.1, env.1.1.2.2.2.1, env.1.1.2.2.2.2, env.1.2.1.1),
        (env.1.2.1.2.2.1, env.1.2.1.2.2.2.1, env.1.2.1.2.2.2.2, env.1.2.2.2.1,
         r * env.1.2.2.2.2 + env.1.1.2.2.1)),
       (env.2.1.1, env.2.1.2.1, env.2.1.2.2.1,
        taPrepTrial ((env.1.1.1, env.1.1.2.2.1, env.1.2.1.2.1),
          (env.2.1.2.2.2.1, env.2.1.2.2.2.2, env.2.2.1, env.2.2.2.1,
           roundSliceBits (r * env.1.2.2.2.2) env.1.1.2.2.1 env.2.2.2.2)),
        env.2.2.2.2))
      hn hm hkN hkD ht hh hinv
    have htr_eq : taTrialStep mcRun ((rem + 1, r), cur, env) =
        ((rem, r + 1), (taTrialStep mcRun ((rem + 1, r), cur, env)).2.1, env) := by
      unfold taTrialStep; rfl
    rw [htr_eq]
    have hst1 : TaBestInv d hd (taTrialStep mcRun ((rem + 1, r), cur, env)).2.1 := hsc.1
    have htail := ih (r + 1) _ hst1
    exact ⟨htail.1, fun h1 =>
      let ⟨ha1, ha2⟩ := hsc.2 h1
      let ⟨hb1, hb2⟩ := htail.2 ha1
      ⟨hb1, hb2.trans ha2⟩⟩

/-- Any balanced cut `S` of a bidirected graph yields a `(1 - θ)`-balanced component vertex
separator `Z = G.outBoundary S` of size `|∂⁺ S|`. -/
private theorem ta_hasComponentSeparator_of_outBoundary {n m : ℕ}
    {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) (S : Finset (Fin n)) {B θ : ℝ}
    (hbal : θ ≤ min (π.measure S) (π.measure Sᶜ))
    (hcard : ((G.outBoundary S).card : ℝ) ≤ B) :
    HasComponentSeparator Γ π B (1 - θ) := by
  classical
  refine ⟨G.outBoundary S, hcard, fun c => ?_⟩
  obtain ⟨⟨v0, hv0⟩, rfl⟩ := Quot.exists_rep c
  have hno_cross : ∀ u ∈ S, ∀ w ∉ S, w ∉ G.outBoundary S → ¬ Γ.Adj u w := by
    intro u hu w hw hnot hadj
    obtain ⟨e, ht, hh⟩ := hbi.exists_arc u w hadj
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw, e, ht ▸ hu, hh⟩)
  have hwalk_same : ∀ {u w : {x : Fin n // x ∉ G.outBoundary S}},
      (Γ.induce {x : Fin n | x ∉ G.outBoundary S}).Reachable u w →
      (u.val ∈ S ↔ w.val ∈ S) := by
    intro u w hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have hab' : Γ.Adj a.val b.val := hab
      have hstep : a.val ∈ S ↔ b.val ∈ S := by
        constructor
        · intro ha; by_contra hb; exact hno_cross a.val ha b.val hb b.property hab'
        · intro hb; by_contra ha; exact hno_cross b.val hb a.val ha a.property hab'.symm
      exact hstep.trans ih
  have hcompl : π.measure S + π.measure Sᶜ = 1 := by
    unfold ProbMeasure.measure
    rw [Finset.sum_add_sum_compl, π.sum_eq_one]
  have hmk_eq : Quot.mk (Γ.induce {v : Fin n | v ∉ G.outBoundary S}).Reachable ⟨v0, hv0⟩ =
      SimpleGraph.connectedComponentMk _ ⟨v0, hv0⟩ := rfl
  rw [hmk_eq]
  by_cases hv0S : v0 ∈ S
  · have hsub : compVerts Γ (G.outBoundary S)
        (SimpleGraph.connectedComponentMk _ ⟨v0, hv0⟩) ⊆ S := by
      intro w hw
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨hwZ, hmk⟩ := hw
      have hreach : (Γ.induce {x : Fin n | x ∉ G.outBoundary S}).Reachable
          ⟨v0, hv0⟩ ⟨w, hwZ⟩ := SimpleGraph.ConnectedComponent.exact hmk.symm
      exact (hwalk_same hreach).mp hv0S
    have hm_le : π.measure (compVerts Γ (G.outBoundary S)
        (SimpleGraph.connectedComponentMk _ ⟨v0, hv0⟩)) ≤ π.measure S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => le_of_lt (π.pos v)
    have hθ_le : θ ≤ π.measure Sᶜ := hbal.trans (min_le_right _ _)
    linarith
  · have hsub : compVerts Γ (G.outBoundary S)
        (SimpleGraph.connectedComponentMk _ ⟨v0, hv0⟩) ⊆ Sᶜ := by
      intro w hw
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨hwZ, hmk⟩ := hw
      have hreach : (Γ.induce {x : Fin n | x ∉ G.outBoundary S}).Reachable
          ⟨v0, hv0⟩ ⟨w, hwZ⟩ := SimpleGraph.ConnectedComponent.exact hmk.symm
      exact Finset.mem_compl.mpr fun hwS => hv0S ((hwalk_same hreach).mpr hwS)
    have hm_le : π.measure (compVerts Γ (G.outBoundary S)
        (SimpleGraph.connectedComponentMk _ ⟨v0, hv0⟩)) ≤ π.measure Sᶜ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => le_of_lt (π.pos v)
    have hθ_le : θ ≤ π.measure S := hbal.trans (min_le_left _ _)
    linarith

/-- On EVERY valid input and EVERY tape `xs : List ℕ`, `taRoundCoreFn` ALWAYS returns flag `1`! -/
private theorem taRoundCore_always_found (a C_mc d_mc : ℕ)
    (mcRun : List ℕ × List ℕ → Output)
    (d : TaRoundData) (hd : d.Valid) (xs : List ℕ) :
    (taRoundCoreFn a C_mc d_mc mcRun (d.toFlat, xs)).1 = 1 := by
  unfold taRoundCoreFn; dsimp only [Countdown.output, taTrialRem, TaRoundData.toFlat]
  have hinit := taInitBest_spec d hd
  have hloop := taTrialLoop_inv mcRun d hd
    (64 * (a + 1) * (Nat.clog 2 (2 * (2 + d.n + d.m + d.k + d.U) + 128) + 1)) 0 _
    (((d.n, d.m, d.k, taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen,
       taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen),
      (taMScale d.n d.m d.k d.U d.kapNum d.deltaDen * d.n * d.embedDen,
       taMScale d.n d.m d.k d.U d.kapNum d.deltaDen * 2 * d.ellDen,
       d.kapNum, d.kapDen, 160 * d.n + 2),
      (Nat.clog 2 (40 * d.n) + 1,
       C_mc * 60 * (d.n + d.m + 1) *
         (11 * (Nat.clog 2 (2 * (2 + d.n + d.m + d.k + d.U) + 128) + 1)) ^ d_mc,
       d.k + (Nat.clog 2 (40 * d.n) + 1) *
         (C_mc * 60 * (d.n + d.m + 1) *
           (11 * (Nat.clog 2 (2 * (2 + d.n + d.m + d.k + d.U) + 128) + 1)) ^ d_mc))),
     ((List.ofFn (fun e => (d.tail e).val), List.ofFn (fun e => (d.head e).val),
       List.ofFn d.ellNum, d.embedPosFlat, d.embedNegFlat),
      ((taGraphDegs d.n d.m (List.ofFn (fun e => (d.tail e).val))
          (List.ofFn (fun e => (d.head e).val))).1,
       (taGraphDegs d.n d.m (List.ofFn (fun e => (d.tail e).val))
          (List.ofFn (fun e => (d.head e).val))).2, xs)))
    rfl rfl rfl rfl rfl rfl hinit.1
  exact (hloop.2 hinit.2.1).1

/-- Full Monte Carlo risk bound for `taRoundCoreFn` for ANY `β > 0` admitting a weak-diameter
`β`-separating decomposition at scale `1 / 10`. -/
private theorem taRoundCore_risk_bound (a C_mc0 d_mc0 : ℕ)
    (mcRun : List ℕ × List ℕ → Output)
    (hMC_sound : ∀ (x : MinCostInput) (w : List ℕ),
      (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), w)).1 = 1 →
        MinCostInput.acceptsDual x (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), w)))
    (hMC_risk : ∀ (x : MinCostInput) (N : ℕ),
      C_mc0 * PublicInput.size x * (logScale x) ^ d_mc0 ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ 2 ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)).1 = 1)
    (d : TaRoundData) (hd : d.Valid)
    {β : ℝ} (hβ : 0 < β)
    (hsep : HasWeakDiamSeparatingDecomp d.toSimpleGraph d.ellReal (1 / 10) β)
    (N : ℕ)
    (hN : 64 * (a + 1) * (1 + 120 * (C_mc0 + 1) * 11 ^ d_mc0) *
      ((d.n + d.m + 1) * (d.k + 1)) * (Nat.clog 2 d.R + 1) ^ (d_mc0 + 2) ≤ N) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (d.R : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        TaRoundInput.AcceptsCut ⟨d, hd⟩
          (18000 * max β 1 * Real.sqrt d.kappaReal * (∑ v : Fin d.n, d.ellReal v) +
            2 * d.deltaReal)
          (taRoundCoreFn a (C_mc0 + 1) d_mc0 mcRun
            (d.toFlat, bs.map fun b => if b then 1 else 0)) := by
  classical
  set C_mc := C_mc0 + 1
  set d_mc := d_mc0
  have hpar := taRoundData_param_poly d hd
  have hR128 := hpar.1
  have hnumSc_le := hpar.2.1
  have hn2 := hd.n_ge_two; have hk1 := hd.k_pos
  set logR := Nat.clog 2 d.R + 1
  have hlogR1 : 1 ≤ logR := by omega
  set numScales := Nat.clog 2 (40 * d.n) + 1
  set M := taMScale d.n d.m d.k d.U d.kapNum d.deltaDen
  set U_mc := taUMc d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set upper_int := taUpperInt d.n d.m d.k d.U d.embedDen d.ellDen d.kapNum d.deltaDen
  set costScale := M * d.n * d.embedDen
  set demScale := M * 2 * d.ellDen
  set powCap := 160 * d.n + 2
  set mcLen := C_mc * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc
  set slLen := d.k + numScales * mcLen
  set numTrials := 64 * (a + 1) * logR
  set tailL := List.ofFn (fun e : Fin d.m => (d.tail e).val)
  set headL := List.ofFn (fun e : Fin d.m => (d.head e).val)
  set ellL := List.ofFn d.ellNum
  set degs := taGraphDegs d.n d.m tailL headL
  set B_cut : ℝ := 18000 * max β 1 * Real.sqrt d.kappaReal * (∑ v : Fin d.n, d.ellReal v) +
    2 * d.deltaReal
  have htot_tape : numTrials * slLen ≤ N := by
    have hsl_le : slLen ≤ (1 + 120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) *
        logR ^ (d_mc + 1) := by
      have hk_le : d.k ≤ ((d.n + d.m + 1) * (d.k + 1)) * logR ^ (d_mc + 1) :=
        (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0 < d.n + d.m + 1))).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hlogR1))
      have hns_mc : numScales * mcLen ≤
          (120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) * logR ^ (d_mc + 1) := by
        have hnm_k : d.n + d.m + 1 ≤ (d.n + d.m + 1) * (d.k + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        calc numScales * mcLen
            ≤ (2 * logR) * (C_mc * 60 * ((d.n + d.m + 1) * (d.k + 1)) * (11 * logR) ^ d_mc) :=
              Nat.mul_le_mul hnumSc_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnm_k))
          _ = (120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) * logR ^ (d_mc + 1) := by
              rw [Nat.mul_pow, pow_succ]; ring
      have hd1 : (1 + 120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) *
          logR ^ (d_mc + 1) =
          ((d.n + d.m + 1) * (d.k + 1)) * logR ^ (d_mc + 1) +
          (120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) * logR ^ (d_mc + 1) := by ring
      dsimp only [slLen]; omega
    calc numTrials * slLen
        ≤ (64 * (a + 1) * logR) * ((1 + 120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) *
            logR ^ (d_mc + 1)) := Nat.mul_le_mul_left _ hsl_le
      _ = 64 * (a + 1) * (1 + 120 * C_mc * 11 ^ d_mc) * ((d.n + d.m + 1) * (d.k + 1)) *
            logR ^ (d_mc + 2) := by rw [pow_succ]; ring
      _ ≤ N := hN
  -- Helper converting `TaBestInv d hd fin ∧ fin.1.1 = 1 ∧ (fin.1.2 : ℝ) ≤ B_cut` into `AcceptsCut`.
  have haccept_of_best : ∀ b : TaBestCut,
      TaBestInv d hd b → b.1.1 = 1 → (b.1.2 : ℝ) ≤ B_cut →
      TaRoundInput.AcceptsCut ⟨d, hd⟩ B_cut (b.1.1, 1, b.2, []) := by
    intro b hinv hf1 hcut_le
    obtain ⟨hbal, hcard⟩ := hinv.2.2 hf1
    have hcard_le : ((d.toDigraph.outBoundary
        (Finset.univ.filter fun v : Fin d.n => b.2.getD v.val (0, 0) = (1, 0))).card : ℝ) ≤
        B_cut := by
      rw [← hcard]; exact hcut_le
    refine ⟨hf1, hinv.2.1, hbal, hcard_le,
      ta_hasComponentSeparator_of_outBoundary (TaRoundData.Valid.isBidirected d hd)
        (unifProbMeasure d.n (by omega)) _ hbal hcard_le⟩
  -- Split via `dyadic_scale_exists_or_trivial`!
  have hdyad := dyadic_scale_exists_or_trivial hn2 d.toSimpleGraph
    (TaRoundData.Valid.kappaReal_ge_one d hd) (TaRoundData.Valid.ellReal_nonneg d hd) hβ hsep
  rcases hdyad with hn_triv | ⟨jstar, β', hjstar, hβ'_pos, hsep', h2j_eq, h2j_le⟩
  · -- Case 1: Trivial separator (`n ≤ 5 * max β 1 * √κ * ∑ ℓ ≤ B_cut`), so `bad = False`!
    refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
    · have h0 : (tapeFraction N (fun _ => False) : ℝ) = 0 := by
        unfold tapeFraction; simp
      rw [h0]; positivity
    · unfold taRoundCoreFn; dsimp only [Countdown.output, taTrialRem, TaRoundData.toFlat]
      have hR_eq : 2 * (2 + d.n + d.m + d.k + d.U) + 128 = d.R := by unfold TaRoundData.R; omega
      simp only [hR_eq]
      have hinit := taInitBest_spec d hd
      set xs0 : List ℕ := bs.map fun b => if b then 1 else 0
      let env0 : TaTrialEnv :=
        (((d.n, d.m, d.k, U_mc, upper_int), (costScale, demScale, d.kapNum, d.kapDen, powCap),
          (numScales, mcLen, slLen)),
         ((tailL, headL, ellL, d.embedPosFlat, d.embedNegFlat), (degs.1, degs.2, xs0)))
      have hloop := taTrialLoop_inv mcRun d hd numTrials 0 _ env0
        rfl rfl rfl rfl rfl rfl hinit.1
      obtain ⟨hf1, hle⟩ := hloop.2 hinit.2.1
      have hle_B : (d.n : ℝ) ≤ B_cut := by
        have hsum_nn : 0 ≤ ∑ v : Fin d.n, d.ellReal v :=
          Finset.sum_nonneg fun v _ => TaRoundData.Valid.ellReal_nonneg d hd v
        have hdel_nn : 0 ≤ d.deltaReal := by unfold TaRoundData.deltaReal; positivity
        have hprod_nn : 0 ≤ max β 1 * Real.sqrt d.kappaReal * ∑ v : Fin d.n, d.ellReal v := by
          have : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
          positivity
        dsimp only [B_cut]; linarith
      exact haccept_of_best _ hloop.1 hf1
        ((Nat.cast_le.mpr (hle.trans hinit.2.2)).trans hle_B)
  · -- Case 2: Genuine dyadic scale `jstar ≤ Nat.clog 2 (40 * d.n)` with `1/2^jstar ≤ 1/(20 β')`!
    set π := unifProbMeasure d.n (by omega)
    have hf_lip : ∀ u v : Fin d.n, d.toSimpleGraph.Adj u v →
        Real.sqrt (sqDist d.toEmbedding u v) ≤ (d.ellReal u + d.ellReal v) / 2 := by
      intro u v huv
      obtain ⟨e0, ht0, hh0⟩ := huv.2.1
      have h := hd.ell_lip e0
      rwa [ht0, hh0] at h
    have hrad := ta_rademacher_good_prob π (TaRoundData.Valid.kappaReal_ge_one d hd)
      hd.embed_norm_lo hd.embed_norm_hi hd.embed_kappa (TaRoundData.Valid.ellReal_nonneg d hd)
      hf_lip hβ'_pos hsep'
    set a_star : ℝ := 1 / (20 * β')
    have h2j_le_a : 1 / (2 : ℝ) ^ jstar ≤ a_star := h2j_eq
    let badXi : (Fin d.k → Bool) → Prop := fun ξ =>
      ¬ (1 / (8 * Real.sqrt d.kappaReal) ≤
          TaFunc d.toSimpleGraph π d.ellReal (1 / (2 : ℝ) ^ jstar)
            (fun v => roundRadDot ξ (d.toEmbedding v)) ∧
        (∑ v : Fin d.n, π v * (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40)
    have hbadXi_prob : ((Finset.univ.filter badXi).card : ℝ) / (2 : ℝ) ^ d.k ≤ 31 / 32 := by
      let Good := Finset.univ.filter fun ξ : Fin d.k → Bool =>
        1 / (8 * Real.sqrt d.kappaReal) ≤
          TaFunc d.toSimpleGraph π d.ellReal a_star (fun v => roundRadDot ξ (d.toEmbedding v)) ∧
        (∑ v : Fin d.n, π v * (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40
      have hsub : Finset.univ.filter badXi ⊆
          Finset.univ.filter (fun ξ : Fin d.k → Bool =>
            ¬ (1 / (8 * Real.sqrt d.kappaReal) ≤
              TaFunc d.toSimpleGraph π d.ellReal a_star (fun v => roundRadDot ξ (d.toEmbedding v)) ∧
              (∑ v : Fin d.n, π v * (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40)) := by
        intro ξ hξ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, badXi] at hξ ⊢
        intro ⟨hTa_a, hQ⟩
        have hmono := TaFunc_mono_scale d.toSimpleGraph π (TaRoundData.Valid.ellReal_nonneg d hd)
          (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ jstar) h2j_le_a
          (fun v => roundRadDot ξ (d.toEmbedding v))
        exact hξ ⟨hTa_a.trans hmono, hQ⟩
      have hcomp : (Finset.univ.filter badXi).card + Good.card ≤ 2 ^ d.k := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin d.k → Bool)))
          (fun ξ => 1 / (8 * Real.sqrt d.kappaReal) ≤
            TaFunc d.toSimpleGraph π d.ellReal a_star (fun v => roundRadDot ξ (d.toEmbedding v)) ∧
            (∑ v : Fin d.n, π v * (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40)
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
        have hle := Finset.card_le_card hsub
        dsimp only [Good]; omega
      have hcompR : ((Finset.univ.filter badXi).card : ℝ) + (Good.card : ℝ) ≤ (2 : ℝ) ^ d.k := by
        exact_mod_cast hcomp
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ d.k := by positivity
      have hsum1 : ((Finset.univ.filter badXi).card : ℝ) / (2 : ℝ) ^ d.k +
          (Good.card : ℝ) / (2 : ℝ) ^ d.k ≤ 1 := by
        rw [← add_div, div_le_one h2pos]; exact hcompR
      linarith
    -- For each `ξ`, extract `badMc ξ` from `hMC_risk` at `taMinCostInput d hd ξ hjstar`.
    have hmc_exists : ∀ ξ : Fin d.k → Bool,
        ∃ badM : List Bool → Prop,
          (tapeFraction mcLen badM : ℝ) ≤ 1 / 64 ∧
          ∀ w : List Bool, w.length = mcLen → ¬ badM w →
            (mcRun (Code.encode (Value := ℕ) (PublicInput.encode (taMinCostInput d hd ξ hjstar)),
              w.map fun b => if b then 1 else 0)).1 = 1 := fun ξ => by
      have hsz := taMinCostInput_size_R_bounds d hd ξ hjstar
      have hneed : C_mc0 * PublicInput.size (taMinCostInput d hd ξ hjstar) *
          (logScale (taMinCostInput d hd ξ hjstar)) ^ d_mc0 ≤ mcLen := by
        dsimp only [mcLen, C_mc, d_mc]
        calc C_mc0 * PublicInput.size (taMinCostInput d hd ξ hjstar) *
              (logScale (taMinCostInput d hd ξ hjstar)) ^ d_mc0
            ≤ (C_mc0 + 1) * (60 * (d.n + d.m + 1)) * (11 * logR) ^ d_mc0 :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsz.1) (Nat.pow_le_pow_left hsz.2.2.2 _)
          _ = (C_mc0 + 1) * 60 * (d.n + d.m + 1) * (11 * logR) ^ d_mc0 := by ring
      obtain ⟨badM, hfracM, hokM⟩ := hMC_risk (taMinCostInput d hd ξ hjstar) mcLen hneed
      refine ⟨badM, hfracM.trans ?_, hokM⟩
      have hR800 : (800 : ℝ) ≤ (PublicInput.R (taMinCostInput d hd ξ hjstar) : ℝ) := by
        exact_mod_cast hsz.2.1
      have hsq : (64 : ℝ) ≤ (PublicInput.R (taMinCostInput d hd ξ hjstar) : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) hsq
    choose badMc hbadMc_prob hbadMc_ok using hmc_exists
    -- Combine on a single slice of length `slLen` via `ta_tapeFraction_fubini_slice`.
    let badSlice : List Bool → Prop := fun sl =>
      badXi (fun i => sl.getD i.val false) ∨
      badMc (fun i => sl.getD i.val false) ((sl.drop (d.k + jstar * mcLen)).take mcLen)
    have hlen_slice : d.k + jstar * mcLen + mcLen ≤ slLen := by
      have h1 : (jstar + 1) * mcLen ≤ numScales * mcLen :=
        Nat.mul_le_mul_right mcLen (by dsimp only [numScales]; omega)
      have h2 : jstar * mcLen + mcLen = (jstar + 1) * mcLen := by ring
      dsimp only [slLen]; omega
    have hbadSlice_prob : (tapeFraction slLen badSlice : ℝ) ≤ 63 / 64 :=
      ta_tapeFraction_fubini_slice d.k (jstar * mcLen) mcLen slLen hlen_slice
        badXi hbadXi_prob badMc hbadMc_prob
    -- Amplify across `numTrials` independent disjoint slices!
    let badAll : List Bool → Prop := fun bs =>
      ∀ r < numTrials, badSlice ((bs.drop (r * slLen)).take slLen)
    have hbadAll_prob : (tapeFraction N badAll : ℝ) ≤ 1 / (d.R : ℝ) ^ a := by
      rw [tapeFraction_indep_all_fail numTrials slLen N htot_tape badSlice]
      have htf_nn : (0 : ℝ) ≤ (tapeFraction slLen badSlice : ℝ) := by
        unfold tapeFraction; positivity
      exact (pow_le_pow_left₀ htf_nn hbadSlice_prob numTrials).trans
        (ta_pow_63_div_64_le a d.R (by omega))
    -- Inner scale loop hits `jstar` cleanly when `ξ` and `mcBits` are good!
    have hscale_hit : ∀ (ξ : Fin d.k → Bool) (bitsNat : List ℕ) (baseOff : ℕ),
        ¬ badXi ξ →
        (mcRun (Code.encode (Value := ℕ) (PublicInput.encode (taMinCostInput d hd ξ hjstar)),
          roundSliceBits (baseOff + jstar * mcLen) mcLen bitsNat)).1 = 1 →
        let scEnv : TaScaleEnv :=
          (((d.n, d.m, U_mc, upper_int, costScale),
            (d.kapNum, d.kapDen, powCap, mcLen, baseOff)),
           (tailL, headL, ellL,
            taPrepTrial ((d.n, d.k, demScale),
              (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2,
               (List.ofFn ξ).map fun b => if b then (1 : ℕ) else 0)),
            bitsNat))
        ∀ (rem j : ℕ) (cur : TaBestCut),
          j + rem = numScales → j ≤ jstar →
          TaBestInv d hd cur → cur.1.1 = 1 → cur.1.2 ≤ d.n →
          let fin := Countdown.run taScaleFlag (taScaleStep mcRun) rem ((rem, j, 2 ^ j), cur, scEnv)
          fin.2.1.1.1 = 1 ∧ (fin.2.1.1.2 : ℝ) ≤ B_cut := by
      intro ξ bitsNat baseOff hgoodXi hmc_ok scEnv rem
      have h2pow_le : ∀ i : ℕ, i < numScales → 2 * 2 ^ i ≤ powCap := fun i hi => by
        have hi_le : i ≤ Nat.clog 2 (40 * d.n) := by dsimp only [numScales] at hi; omega
        have h1 : 2 ^ i ≤ 80 * d.n := taPow2_le_80n d.n hn2 hi_le
        dsimp only [powCap]; omega
      induction rem with
      | zero => intro j cur hsum hle; dsimp only [numScales] at hsum; omega
      | succ rem ih =>
        intro j cur hsum hle hinv hf1 hle_n
        simp only [Countdown.run, taScaleFlag, ↓reduceIte]
        have hmin_eq : taMin (2 * 2 ^ j) powCap = 2 ^ (j + 1) := by
          rw [taMin_eq, min_eq_left (h2pow_le j (by omega)), pow_succ']
        have hst_inv := taScaleStep_inv mcRun d hd (rem + 1) j (2 ^ j) cur scEnv
          rfl rfl rfl rfl rfl rfl hinv
        have hs_eq : taScaleStep mcRun ((rem + 1, j, 2 ^ j), cur, scEnv) =
            ((rem, j + 1, 2 ^ (j + 1)),
             (taScaleStep mcRun ((rem + 1, j, 2 ^ j), cur, scEnv)).2.1, scEnv) := by
          unfold taScaleStep; dsimp only [scEnv]; rw [hmin_eq]; split_ifs <;> rfl
        rw [hs_eq]
        rcases eq_or_lt_of_le hle with hjeq | hlt
        · subst j
          -- `j = jstar`! Evaluate `taScaleStep` at `jstar`, use `ta_single_scale_good_cut`!
          have hstep_le :
              ((taScaleStep mcRun ((rem + 1, jstar, 2 ^ jstar), cur, scEnv)).2.1.1.1 = 1 ∧
               ((taScaleStep mcRun ((rem + 1, jstar, 2 ^ jstar), cur, scEnv)).2.1.1.2 : ℝ) ≤
                 B_cut) := by
            have hemit := taEmitMinCostStream_eq d hd ξ hjstar
            unfold taScaleStep; dsimp only [scEnv]
            have hemit' : taEmitMinCostStream
                (((d.n, d.m, U_mc, upper_int), costScale, 2 ^ jstar),
                 (tailL, headL, ellL),
                 taPrepTrial ((d.n, d.k, demScale),
                   (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2,
                    (List.ofFn ξ).map fun b => if b then (1 : ℕ) else 0))) =
                Code.encode (Value := ℕ)
                  (PublicInput.encode (taMinCostInput d hd ξ hjstar)) := hemit
            rw [hemit']
            set yOut := mcRun (Code.encode (Value := ℕ)
              (PublicInput.encode (taMinCostInput d hd ξ hjstar)),
              roundSliceBits (baseOff + jstar * mcLen) mcLen bitsNat)
            rw [if_pos hmc_ok]
            have hy_dual : MinCostInput.acceptsDual (taMinCostInput d hd ξ hjstar) yOut :=
              hMC_sound (taMinCostInput d hd ξ hjstar) _ hmc_ok
            have hgood : 1 / (8 * Real.sqrt d.kappaReal) ≤
                TaFunc d.toSimpleGraph π d.ellReal (1 / (2 : ℝ) ^ jstar)
                  (fun v => roundRadDot ξ (d.toEmbedding v)) ∧
                (∑ v : Fin d.n, π v * (roundRadDot ξ (d.toEmbedding v)) ^ 2) ≤ 40 := by
              by_contra hc; exact hgoodXi hc
            have hcut := ta_single_scale_good_cut d hd hβ hjstar h2j_le ξ
              hgood.1 hgood.2 yOut hy_dual
            set sc := taBuildScores ((d.n, d.m, U_mc, costScale, 2 ^ jstar),
              (tailL, headL, ellL), yOut)
            set swP := minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum),
              (tailL, headL, sc.2.1))
            set swM := minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum),
              (tailL, headL, sc.2.2))
            have hkapN_pos : 1 ≤ 327680 * d.kapNum := by
              have := hd.kapDen_pos; have := hd.kapDen_le_kapNum; omega
            have hsc_spec := taBuildScores_spec d hd ξ hjstar yOut hy_dual
            have hswP := minCutSweep_spec hn2 d.toDigraph (Smax := sc.1) (balNum := d.kapDen)
              (balDen := 327680 * d.kapNum) hkapN_pos sc.2.1 (fun v => (hsc_spec.2.1 v).1)
            have hswM := minCutSweep_spec hn2 d.toDigraph (Smax := sc.1) (balNum := d.kapDen)
              (balDen := 327680 * d.kapNum) hkapN_pos sc.2.2 (fun v => (hsc_spec.2.1 v).2)
            have hratio : (d.kapDen : ℝ) / ((327680 * d.kapNum : ℕ) : ℝ) =
                1 / (327680 * d.kappaReal) := by
              unfold TaRoundData.kappaReal
              have hD : (d.kapDen : ℝ) ≠ 0 := by
                exact_mod_cast (by have := hd.kapDen_pos; omega : d.kapDen ≠ 0)
              have hN' : (d.kapNum : ℝ) ≠ 0 := by
                have hkN_ne : d.kapNum ≠ 0 := by
                  have := hd.kapDen_pos; have := hd.kapDen_le_kapNum; omega
                exact_mod_cast hkN_ne
              push_cast; field_simp [hD, hN']
            have hswP_def : swP = minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum),
                (List.ofFn (fun e : Fin d.m => (d.toDigraph.tail e).val),
                 List.ofFn (fun e : Fin d.m => (d.toDigraph.head e).val), sc.2.1)) := rfl
            have hswM_def : swM = minCutSweep ((d.n, d.m, sc.1, d.kapDen, 327680 * d.kapNum),
                (List.ofFn (fun e : Fin d.m => (d.toDigraph.tail e).val),
                 List.ofFn (fun e : Fin d.m => (d.toDigraph.head e).val), sc.2.2)) := rfl
            have hclP := taClampBest_inv d hd swP (hswP_def ▸ hswP.1) fun h1 => by
              have := hswP.2.1 (hswP_def ▸ h1); rwa [hratio, ← hswP_def] at this
            have hclM := taClampBest_inv d hd swM (hswM_def ▸ hswM.1) fun h1 => by
              have := hswM.2.1 (hswM_def ▸ h1); rwa [hratio, ← hswM_def] at this
            have hu1 := taBestUpdate_inv d hd cur (taClampBest d.n swP) hinv hclP.1
            have hu2 := taBestUpdate_inv d hd (taBestUpdate cur (taClampBest d.n swP))
              (taClampBest d.n swM) hu1.1 hclM.1
            rcases hcut with ⟨hP1, hPcut⟩ | ⟨hM1, hMcut⟩ | hn_cut
            · obtain ⟨hcP1, hcPeq⟩ := hclP.2 hP1
              obtain ⟨ha1, ha2⟩ := hu1.2.2 hcP1
              obtain ⟨hb1, hb2⟩ := hu2.2.1 ha1
              refine ⟨hb1, ?_⟩
              have hnat : (taBestUpdate (taBestUpdate cur (taClampBest d.n swP))
                  (taClampBest d.n swM)).1.2 ≤ swP.1.2 :=
                hb2.trans (ha2.trans (le_of_eq hcPeq))
              exact (Nat.cast_le.mpr hnat).trans hPcut
            · obtain ⟨hcM1, hcMeq⟩ := hclM.2 hM1
              obtain ⟨hb1, hb2⟩ := hu2.2.2 hcM1
              refine ⟨hb1, ?_⟩
              have hnat : (taBestUpdate (taBestUpdate cur (taClampBest d.n swP))
                  (taClampBest d.n swM)).1.2 ≤ swM.1.2 :=
                hb2.trans (le_of_eq hcMeq)
              exact (Nat.cast_le.mpr hnat).trans hMcut
            · obtain ⟨ha1, ha2⟩ := hu1.2.1 hf1
              obtain ⟨hb1, hb2⟩ := hu2.2.1 ha1
              refine ⟨hb1, ?_⟩
              have hnat : (taBestUpdate (taBestUpdate cur (taClampBest d.n swP))
                  (taClampBest d.n swM)).1.2 ≤ d.n :=
                hb2.trans (ha2.trans hle_n)
              exact (Nat.cast_le.mpr hnat).trans hn_cut
          have htail := taScaleLoop_inv mcRun d hd rem (jstar + 1) (2 ^ (jstar + 1)) _ scEnv
            rfl rfl rfl rfl rfl rfl hst_inv.1
          obtain ⟨hb1, hb2⟩ := htail.2 hstep_le.1
          exact ⟨hb1, (Nat.cast_le.mpr hb2).trans hstep_le.2⟩
        · -- `j < jstar`: step once and recurse!
          obtain ⟨ha1, ha2⟩ := hst_inv.2 hf1
          exact ih (j + 1) _ (by omega) (by omega) hst_inv.1 ha1 (ha2.trans hle_n)
    -- Outer trial loop hits any good trial `r0 < numTrials`!
    refine ⟨badAll, hbadAll_prob, fun bs hbs hnotBad => ?_⟩
    have hex_r : ∃ r0 < numTrials, ¬ badSlice ((bs.drop (r0 * slLen)).take slLen) := by
      by_contra hall; push Not at hall; exact hnotBad hall
    obtain ⟨r0, hr0_lt, hr0_good⟩ := hex_r
    set xs : List ℕ := bs.map fun b => if b then 1 else 0
    have hR_eq : 2 * (2 + d.n + d.m + d.k + d.U) + 128 = d.R := by unfold TaRoundData.R; omega
    let env : TaTrialEnv :=
      (((d.n, d.m, d.k, U_mc, upper_int), (costScale, demScale, d.kapNum, d.kapDen, powCap),
        (numScales, mcLen, slLen)),
       ((tailL, headL, ellL, d.embedPosFlat, d.embedNegFlat), (degs.1, degs.2, xs)))
    have htrial_hit : ∀ (rem r : ℕ) (cur : TaBestCut),
        r + rem = numTrials → r ≤ r0 →
        TaBestInv d hd cur → cur.1.1 = 1 → cur.1.2 ≤ d.n →
        let fin := Countdown.run taTrialFlag (taTrialStep mcRun) rem ((rem, r), cur, env)
        TaBestInv d hd fin.2.1 ∧ fin.2.1.1.1 = 1 ∧ (fin.2.1.1.2 : ℝ) ≤ B_cut := by
      intro rem
      induction rem with
      | zero => intro r cur hsum hle; omega
      | succ rem ih =>
        intro r cur hsum hle hinv hf1 hle_n
        simp only [Countdown.run, taTrialFlag, ↓reduceIte]
        have htr_eq : taTrialStep mcRun ((rem + 1, r), cur, env) =
            ((rem, r + 1), (taTrialStep mcRun ((rem + 1, r), cur, env)).2.1, env) := by
          unfold taTrialStep; rfl
        have hstep_inv := taScaleLoop_inv mcRun d hd numScales 0 1 cur
          (((d.n, d.m, U_mc, upper_int, costScale),
            (d.kapNum, d.kapDen, powCap, mcLen, r * slLen + d.k)),
           (tailL, headL, ellL,
            taPrepTrial ((d.n, d.k, demScale),
              (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2,
               roundSliceBits (r * slLen) d.k xs)),
            xs))
          rfl rfl rfl rfl rfl rfl hinv
        have hst1 : TaBestInv d hd (taTrialStep mcRun ((rem + 1, r), cur, env)).2.1 := hstep_inv.1
        rw [htr_eq]
        rcases eq_or_lt_of_le hle with hreq | hlt
        · subst r
          -- `r = r0`: trial `r0` hits `jstar` via `hscale_hit`!
          set sl : List Bool := (bs.drop (r0 * slLen)).take slLen
          have hsl_len : sl.length = slLen := by
            have : r0 * slLen + slLen ≤ bs.length := by
              have h1 : (r0 + 1) * slLen ≤ numTrials * slLen :=
                Nat.mul_le_mul_right slLen (by omega)
              have h2 : r0 * slLen + slLen = (r0 + 1) * slLen := by ring
              omega
            simp [sl]; omega
          let ξ0 : Fin d.k → Bool := fun i => sl.getD i.val false
          let w0 : List Bool := (sl.drop (d.k + jstar * mcLen)).take mcLen
          have hw0_len : w0.length = mcLen := by simp [w0, hsl_len]; omega
          have hgoodXi0 : ¬ badXi ξ0 := fun h => hr0_good (Or.inl h)
          have hgoodMc0 : ¬ badMc ξ0 w0 := fun h => hr0_good (Or.inr h)
          have hxi_slice : roundSliceBits (r0 * slLen) d.k xs =
              (List.ofFn ξ0).map fun b => if b then (1 : ℕ) else 0 := by
            apply List.ext_getElem (by simp [roundSliceBits])
            intro i hi1 hi2
            have hi_lt : i < d.k := by simpa [roundSliceBits] using hi1
            simp only [roundSliceBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
              ξ0, xs]
            have hidx_lt : r0 * slLen + i < bs.length := by
              have h1 : (r0 + 1) * slLen ≤ numTrials * slLen :=
                Nat.mul_le_mul_right slLen (by omega)
              have h2 : r0 * slLen + slLen = (r0 + 1) * slLen := by ring
              have hsl_ge_k : d.k ≤ slLen := by dsimp only [slLen]; omega
              omega
            rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map,
              List.getD_eq_getElem _ _ (by rw [hsl_len]; dsimp only [slLen]; omega)]
            simp only [sl, List.getElem_take, List.getElem_drop]
            cases bs[r0 * slLen + i] <;> rfl
          have hmc_slice : roundSliceBits (r0 * slLen + d.k + jstar * mcLen) mcLen xs =
              w0.map fun b => if b then (1 : ℕ) else 0 := by
            apply List.ext_getElem (by simp [roundSliceBits, hw0_len])
            intro i hi1 hi2
            have hi_lt : i < mcLen := by simpa [roundSliceBits] using hi1
            simp only [roundSliceBits, List.getElem_map, List.getElem_range, w0, xs]
            have hidx_lt : r0 * slLen + d.k + jstar * mcLen + i < bs.length := by
              have h1 : (r0 + 1) * slLen ≤ numTrials * slLen :=
                Nat.mul_le_mul_right slLen (by omega)
              have h2 : r0 * slLen + slLen = (r0 + 1) * slLen := by ring
              omega
            rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map]
            simp only [sl, List.getElem_take, List.getElem_drop]
            have hget : bs[r0 * slLen + (d.k + jstar * mcLen + i)]'(by omega) =
                bs[r0 * slLen + d.k + jstar * mcLen + i]'hidx_lt := by
              congr 1; omega
            rw [hget]
            cases bs[r0 * slLen + d.k + jstar * mcLen + i] <;> rfl
          have hmc_ok0 : (mcRun (Code.encode (Value := ℕ)
                (PublicInput.encode (taMinCostInput d hd ξ0 hjstar)),
              roundSliceBits (r0 * slLen + d.k + jstar * mcLen) mcLen xs)).1 = 1 := by
            rw [hmc_slice]; exact hbadMc_ok ξ0 w0 hw0_len hgoodMc0
          have hhit0 := hscale_hit ξ0 xs (r0 * slLen + d.k) hgoodXi0 hmc_ok0
            numScales 0 cur (by omega) (Nat.zero_le _) hinv hf1 hle_n
          have hstep_eq : (taTrialStep mcRun ((rem + 1, r0), cur, env)).2.1 =
              (Countdown.run taScaleFlag (taScaleStep mcRun) numScales
                ((numScales, 0, 1), cur,
                 (((d.n, d.m, U_mc, upper_int, costScale),
                   (d.kapNum, d.kapDen, powCap, mcLen, r0 * slLen + d.k)),
                  (tailL, headL, ellL,
                   taPrepTrial ((d.n, d.k, demScale),
                     (d.embedPosFlat, d.embedNegFlat, degs.1, degs.2,
                      (List.ofFn ξ0).map fun b => if b then (1 : ℕ) else 0)),
                   xs)))).2.1 := by
            unfold taTrialStep; dsimp only [env, Countdown.output, taScaleRem]
            rw [hxi_slice]
          have htail := taTrialLoop_inv mcRun d hd rem (r0 + 1) _ env rfl rfl rfl rfl rfl rfl hst1
          rw [hstep_eq] at htail
          obtain ⟨hb1, hb2⟩ := htail.2 hhit0.1
          rw [hstep_eq]
          exact ⟨htail.1, hb1, (Nat.cast_le.mpr hb2).trans hhit0.2⟩
        · -- `r < r0`: step once and recurse!
          obtain ⟨ha1, ha2⟩ := hstep_inv.2 hf1
          exact ih (r + 1) _ (by omega) (by omega) hst1 ha1 (ha2.trans hle_n)
    -- Apply `htrial_hit` at `(numTrials, 0, initBest)`!
    unfold taRoundCoreFn; dsimp only [Countdown.output, taTrialRem, TaRoundData.toFlat]
    simp only [hR_eq]
    have hinit := taInitBest_spec d hd
    have hfin := htrial_hit numTrials 0 _ (by omega) (Nat.zero_le _) hinit.1 hinit.2.1 hinit.2.2
    exact haccept_of_best _ hfin.1 hfin.2.1 hfin.2.2

/-- **Reusable compiled `Õ((n + m) · k)` Word-RAM core for parameter-free `T_a(ξ)` rounding**:
instantiates `minCostDualSolverRegion 2` inside `taRoundCoreRegionImpl` and exposes:
- `run (d.toFlat, xs).1 = 1` unconditionally on every valid `d` and every tape `xs`,
- genuine `O((n + m + 1) · (k + 1) · (log R)^d_cost)` Word-RAM time, and
- Monte Carlo risk bound `≤ 1 / d.R ^ a` simultaneously for EVERY `β > 0` admitting a
  weak-diameter `β`-separating decomposition at scale `1 / 10`! -/
theorem taRoundCoreRegion (a : ℕ) :
    ∃ (run : TaRoundFlat × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      ∀ (d : TaRoundData) (hd : d.Valid),
        (∀ xs : List ℕ, (run (d.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (d.toFlat, xs) ≤
            C_cost * (d.n + d.m + 1) * (d.k + 1) * (Nat.clog 2 d.R + 1) ^ d_cost) ∧
        (∀ (β : ℝ) (_hβ : 0 < β)
          (_hsep : HasWeakDiamSeparatingDecomp d.toSimpleGraph d.ellReal (1 / 10) β)
          (N : ℕ),
          C_tape * (d.n + d.m + 1) * (d.k + 1) * (Nat.clog 2 d.R + 1) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (d.R : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              TaRoundInput.AcceptsCut ⟨d, hd⟩
                (18000 * max β 1 * Real.sqrt d.kappaReal * (∑ v : Fin d.n, d.ellReal v) +
                  2 * d.deltaReal)
                (run (d.toFlat, bs.map fun b => if b then 1 else 0))) := by
  obtain ⟨mcRun, mcReg, C_mc0, d_mc0, C_mcc0, d_mcc0, C_mcm0, d_mcm0, hMC⟩ :=
    minCostDualSolverRegion 2
  set C_mc := C_mc0 + 1
  set d_mc := d_mc0
  set C_mcc := C_mcc0 + 1
  set d_mcc := d_mcc0
  set C_mcm := C_mcm0 + 1
  set d_mcm := d_mcm0 + 1
  set C_in := C_mc * 60 * 11 ^ d_mc + 10
  set d_in := d_mc + 21
  set C_sc := 16 * C_mcm * C_in ^ d_mcm + 16
  set d_sc := d_mcm * d_in + 12
  set C_step_sc := 600 + 250 * (C_sc.log2 + d_sc + 6) +
    200 * C_mc * 11 ^ d_mc + 60 * C_mcc * (C_mc + 2) * 11 ^ (d_mcc + d_mc)
  set d_cost := max (d_mcc + d_mc + 3) 3
  set C_cost := 5000 + 20 * d_mc + 64 * (a + 1) * (2 * C_step_sc + 160)
  refine ⟨taRoundCoreFn a C_mc d_mc mcRun, taRoundCoreRegionImpl a C_mc d_mc mcReg,
    64 * (a + 1) * (1 + 120 * C_mc * 11 ^ d_mc), d_mc + 2, C_cost, d_cost, ?_⟩
  intro d hd
  refine ⟨fun xs => taRoundCore_always_found a C_mc d_mc mcRun d hd xs,
    fun xs => taRoundCore_cost_bound a C_mc0 d_mc0 C_mcc0 d_mcc0 C_mcm0 d_mcm0 mcReg
      (fun x w => (hMC x).2.2.1 w) (fun x w => (hMC x).2.2.2.1 w) d hd xs,
    fun β hβ hsep N hN => ?_⟩
  have hN' : 64 * (a + 1) * (1 + 120 * (C_mc0 + 1) * 11 ^ d_mc0) *
      ((d.n + d.m + 1) * (d.k + 1)) * (Nat.clog 2 d.R + 1) ^ (d_mc0 + 2) ≤ N := by
    calc 64 * (a + 1) * (1 + 120 * (C_mc0 + 1) * 11 ^ d_mc0) *
          ((d.n + d.m + 1) * (d.k + 1)) * (Nat.clog 2 d.R + 1) ^ (d_mc0 + 2)
        = (64 * (a + 1) * (1 + 120 * C_mc * 11 ^ d_mc)) * (d.n + d.m + 1) * (d.k + 1) *
            (Nat.clog 2 d.R + 1) ^ (d_mc + 2) := by ring
      _ ≤ N := hN
  exact taRoundCore_risk_bound a C_mc0 d_mc0 mcRun
    (fun x w => (hMC x).1 w) (fun x N' hN' => (hMC x).2.2.2.2 N' hN') d hd hβ hsep N hN'

/-! ## Section 6: Compiled Flat Parser & Public `SolvesNearLinearMC` Theorems -/

/-- Pure flat-stream parser from `Code.encode (Value := ℕ) d.sections` to `TaRoundFlat`. -/
def parseTaRound (raw : List ℕ) : TaRoundFlat :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let embedDen := raw.getD 7 0
  let ellDen := raw.getD 8 0
  let kapNum := raw.getD 9 0
  let kapDen := raw.getD 10 0
  let deltaNum := raw.getD 11 0
  let deltaDen := raw.getD 12 0
  let off2 := 14 + 3 * m
  let off3 := off2 + 1 + 2 * n
  let off4 := off3 + 1 + n * (k + 1)
  let tail := (List.range m).map fun e => raw.getD (14 + 3 * e + 1) 0
  let head := (List.range m).map fun e => raw.getD (14 + 3 * e + 2) 0
  let ellNum := (List.range n).map fun v => raw.getD (off2 + 1 + 2 * v + 1) 0
  let ePos := (List.range (n * k)).map fun idx =>
    raw.getD (off3 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0
  let eNeg := (List.range (n * k)).map fun idx =>
    raw.getD (off4 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0
  (((n, m, k, U, embedDen), (ellDen, kapNum, kapDen, deltaNum, deltaDen)),
   (tail, head, ellNum, ePos, eNeg))

private abbrev TaParseHdr := TaRoundMeta × (ℕ × ℕ × ℕ × ℕ)
private abbrev TaParseState := TaParseHdr × List ℕ

private def taExtractHdr (raw : List ℕ) : TaParseState :=
  let n := raw.getD 3 0; let m := raw.getD 4 0; let k := raw.getD 5 0
  let U := raw.getD 6 0; let embedDen := raw.getD 7 0
  let ellDen := raw.getD 8 0; let kapNum := raw.getD 9 0; let kapDen := raw.getD 10 0
  let deltaNum := raw.getD 11 0; let deltaDen := raw.getD 12 0
  let off2 := 14 + 3 * m
  let off3 := off2 + 1 + 2 * n
  let off4 := off3 + 1 + n * (k + 1)
  ((((n, m, k, U, embedDen), (ellDen, kapNum, kapDen, deltaNum, deltaDen)),
    (n * k, off2, off3, off4)), raw)

private def taPTailWord (p : TaParseState) (e : ℕ) : ℕ := p.2.getD (14 + 3 * e + 1) 0
private def taPHeadWord (p : TaParseState) (e : ℕ) : ℕ := p.2.getD (14 + 3 * e + 2) 0
private def taPEllWord (p : TaParseState) (v : ℕ) : ℕ :=
  p.2.getD (p.1.2.2.1 + 1 + 2 * v + 1) 0
private def taPEPosWord (p : TaParseState) (idx : ℕ) : ℕ :=
  let k := p.1.1.1.2.2.1
  p.2.getD (p.1.2.2.2.1 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0
private def taPENegWord (p : TaParseState) (idx : ℕ) : ℕ :=
  let k := p.1.1.1.2.2.1
  p.2.getD (p.1.2.2.2.2 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0

private def taPMWork (p : TaParseState) : ℕ := 3 * p.1.1.1.2.1 + 4
private def taPNWork (p : TaParseState) : ℕ := 3 * p.1.1.1.1 + 4
private def taPNKWork (p : TaParseState) : ℕ := 3 * p.1.2.1 + 4

private instance : Growth taPMWork := by unfold taPMWork; infer_instance
private instance : Growth taPNWork := by unfold taPNWork; infer_instance
private instance : Growth taPNKWork := by unfold taPNKWork; infer_instance

private noncomputable def taPTailReg :
    VerifiedRegion (fun p : TaParseState => (p, (List.range p.1.1.1.2.1).map (taPTailWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : TaParseState => p.1.1.1.2.1) taPTailWord,
    taPMWork, fill_cost (fun p : TaParseState => p.1.1.1.2.1) taPTailWord)

private noncomputable def taPHeadReg :
    VerifiedRegion (fun p : TaParseState => (p, (List.range p.1.1.1.2.1).map (taPHeadWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : TaParseState => p.1.1.1.2.1) taPHeadWord,
    taPMWork, fill_cost (fun p : TaParseState => p.1.1.1.2.1) taPHeadWord)

private noncomputable def taPEllReg :
    VerifiedRegion (fun p : TaParseState => (p, (List.range p.1.1.1.1).map (taPEllWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : TaParseState => p.1.1.1.1) taPEllWord,
    taPNWork, fill_cost (fun p : TaParseState => p.1.1.1.1) taPEllWord)

private noncomputable def taPEPosReg :
    VerifiedRegion (fun p : TaParseState => (p, (List.range p.1.2.1).map (taPEPosWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : TaParseState => p.1.2.1) taPEPosWord,
    taPNKWork, fill_cost (fun p : TaParseState => p.1.2.1) taPEPosWord)

private noncomputable def taPENegReg :
    VerifiedRegion (fun p : TaParseState => (p, (List.range p.1.2.1).map (taPENegWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : TaParseState => p.1.2.1) taPENegWord,
    taPNKWork, fill_cost (fun p : TaParseState => p.1.2.1) taPENegWord)

/-- Compiled `O((n + m + 1) · (k + 1))` Word-RAM parser for `TaRoundData.sections`. -/
noncomputable def parseTaRoundRegion : VerifiedRegion parseTaRound :=
  (verified_moving_action(taExtractHdr)
    |>.thenDo taPTailReg
    |>.thenDo (taPHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (TaParseState × List ℕ) × List ℕ => (z.1.1, (z.2, z.1.2))))
    |>.thenDo (taPEllReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (TaParseState × List ℕ) × (List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2, z.1.2))))
    |>.thenDo (taPEPosReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (TaParseState × List ℕ) × (List ℕ × List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))
    |>.thenDo (taPENegReg.first (List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (TaParseState × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) =>
        ((z.1.1.1.1,
          (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2, z.1.2)) : TaRoundFlat))))
    |>.congr (fun _ => rfl)

theorem parseTaRoundRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    parseTaRoundRegion.plan.cost raw ≤ 3 * n + 6 * m + 6 * (n * k) + 30 := by
  dsimp only [parseTaRoundRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((1 + (3 * raw.getD 4 0 + 4)) + (3 * raw.getD 4 0 + 4)) + 1) +
    (3 * raw.getD 3 0 + 4)) + 1) +
    (3 * (raw.getD 3 0 * raw.getD 5 0) + 4)) + 1) +
    (3 * (raw.getD 3 0 * raw.getD 5 0) + 4)) + 1) ≤ _
  omega

/-- Exact round-trip correctness: `parseTaRound (Code.encode d.sections) = d.toFlat`. -/
theorem parseTaRound_eq (d : TaRoundData) (hd : d.Valid) :
    parseTaRound (Formalgo.Code.encode (Value := ℕ) d.sections) = d.toFlat := by
  have hk_pos : 0 < d.k := hd.k_pos
  set sec0 : List ℕ := encodeSec
    [[d.n, d.m, d.k, d.U, d.embedDen, d.ellDen, d.kapNum, d.kapDen, d.deltaNum, d.deltaDen]]
  set sec1 : List ℕ := encodeSec (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val])
  set sec2 : List ℕ := encodeSec (List.ofFn fun v : Fin d.n => [d.ellNum v])
  set sec3 : List ℕ := encodeSec
    (List.ofFn fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j)
  set sec4 : List ℕ := encodeSec
    (List.ofFn fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j)
  have hcode : Formalgo.Code.encode (Value := ℕ) d.sections =
      5 :: (sec0 ++ sec1 ++ sec2 ++ sec3 ++ sec4) := by
    rw [code_encode_sections]; unfold TaRoundData.sections
    simp [sec0, sec1, sec2, sec3, sec4, List.append_assoc]
  have hsec0_eq : sec0 = [1, 10, d.n, d.m, d.k, d.U, d.embedDen, d.ellDen,
      d.kapNum, d.kapDen, d.deltaNum, d.deltaDen] := by
    simp [sec0, encodeSec]
  have hl0 : sec0.length = 12 := by rw [hsec0_eq]; rfl
  have hl1 : sec1.length = 1 + 3 * d.m := by
    dsimp only [sec1, encodeSec]
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    omega
  have hl2 : sec2.length = 1 + 2 * d.n := by
    dsimp only [sec2, encodeSec]
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 1) _ (fun _ => rfl)]
    omega
  have hl3 : sec3.length = 1 + d.n * (d.k + 1) := by
    dsimp only [sec3, encodeSec]
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := d.k) _ (fun _ => by simp)]
    omega
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hraw_pref : raw = [5, 1, 10, d.n, d.m, d.k, d.U, d.embedDen, d.ellDen,
      d.kapNum, d.kapDen, d.deltaNum, d.deltaDen] ++ (sec1 ++ sec2 ++ sec3 ++ sec4) := by
    rw [hcode, hsec0_eq]; simp [List.append_assoc]
  have hh3 : raw.getD 3 0 = d.n := by rw [hraw_pref]; rfl
  have hh4 : raw.getD 4 0 = d.m := by rw [hraw_pref]; rfl
  have hh5 : raw.getD 5 0 = d.k := by rw [hraw_pref]; rfl
  have hh6 : raw.getD 6 0 = d.U := by rw [hraw_pref]; rfl
  have hh7 : raw.getD 7 0 = d.embedDen := by rw [hraw_pref]; rfl
  have hh8 : raw.getD 8 0 = d.ellDen := by rw [hraw_pref]; rfl
  have hh9 : raw.getD 9 0 = d.kapNum := by rw [hraw_pref]; rfl
  have hh10 : raw.getD 10 0 = d.kapDen := by rw [hraw_pref]; rfl
  have hh11 : raw.getD 11 0 = d.deltaNum := by rw [hraw_pref]; rfl
  have hh12 : raw.getD 12 0 = d.deltaDen := by rw [hraw_pref]; rfl
  -- Helper: getD into `pref ++ mid ++ tail` at offset `pref.length + i` (`i < mid.length`).
  have hget_mid : ∀ (p mid r : List ℕ) (i : ℕ), i < mid.length →
      (p ++ mid ++ r).getD (p.length + i) 0 = mid.getD i 0 := fun p mid r i hi => by
    rw [List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
  have htail_eq : (List.range d.m).map (fun e => raw.getD (14 + 3 * e + 1) 0) =
      List.ofFn (fun e : Fin d.m => (d.tail e).val) := by
    apply List.ext_getElem (by simp)
    intro e he1 he2
    have he : e < d.m := by simpa using he1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hsplit : raw = ((5 :: sec0) ++ [d.m]) ++
        ((List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val]).flatMap
          (fun r => r.length :: r)) ++ (sec2 ++ sec3 ++ sec4) := by
      rw [hcode]; simp [sec1, encodeSec, List.append_assoc]
    have hidx : 14 + 3 * e + 1 = ((5 :: sec0) ++ [d.m]).length + (e * (2 + 1) + 1 + 0) := by
      simp [hl0]; omega
    rw [hsplit, hidx, hget_mid _ _ _ _ (by
      rw [flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]; omega)]
    rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) ⟨e, he⟩ 0 (by decide)]
    rfl
  have hhead_eq : (List.range d.m).map (fun e => raw.getD (14 + 3 * e + 2) 0) =
      List.ofFn (fun e : Fin d.m => (d.head e).val) := by
    apply List.ext_getElem (by simp)
    intro e he1 he2
    have he : e < d.m := by simpa using he1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hsplit : raw = ((5 :: sec0) ++ [d.m]) ++
        ((List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val]).flatMap
          (fun r => r.length :: r)) ++ (sec2 ++ sec3 ++ sec4) := by
      rw [hcode]; simp [sec1, encodeSec, List.append_assoc]
    have hidx : 14 + 3 * e + 2 = ((5 :: sec0) ++ [d.m]).length + (e * (2 + 1) + 1 + 1) := by
      simp [hl0]; omega
    rw [hsplit, hidx, hget_mid _ _ _ _ (by
      rw [flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]; omega)]
    rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) ⟨e, he⟩ 1 (by decide)]
    rfl
  have hell_eq : (List.range d.n).map (fun v => raw.getD ((14 + 3 * d.m) + 1 + 2 * v + 1) 0) =
      List.ofFn d.ellNum := by
    apply List.ext_getElem (by simp)
    intro v hv1 hv2
    have hv : v < d.n := by simpa using hv1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hsplit : raw = ((5 :: sec0) ++ sec1 ++ [d.n]) ++
        ((List.ofFn fun v' : Fin d.n => [d.ellNum v']).flatMap (fun r => r.length :: r)) ++
        (sec3 ++ sec4) := by
      rw [hcode]; simp [sec2, encodeSec, List.append_assoc]
    have hidx : (14 + 3 * d.m) + 1 + 2 * v + 1 =
        ((5 :: sec0) ++ sec1 ++ [d.n]).length + (v * (1 + 1) + 1 + 0) := by
      simp [hl0, hl1]; omega
    rw [hsplit, hidx, hget_mid _ _ _ _ (by
      rw [flatMap_ofFn_uniform_length (w := 1) _ (fun _ => rfl)]; omega)]
    rw [flatMap_ofFn_uniform_getD (w := 1) _ (fun _ => rfl) ⟨v, hv⟩ 0 (by decide)]
    rfl
  have hepos_eq : (List.range (d.n * d.k)).map
        (fun idx => raw.getD (((14 + 3 * d.m) + 1 + 2 * d.n) + 1 +
          (idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0) = d.embedPosFlat := by
    apply List.ext_getElem (by simp [TaRoundData.embedPosFlat])
    intro idx hi1 hi2
    have hi : idx < d.n * d.k := by simpa using hi1
    have hv : idx / d.k < d.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr hi
    have hj : idx % d.k < d.k := Nat.mod_lt idx hk_pos
    simp only [TaRoundData.embedPosFlat, List.getElem_map, List.getElem_range, hv, hj,
      and_self, ↓reduceDIte]
    have hsplit : raw = ((5 :: sec0) ++ sec1 ++ sec2 ++ [d.n]) ++
        ((List.ofFn fun v' : Fin d.n => List.ofFn fun j' : Fin d.k => d.embedPos v' j').flatMap
          (fun r => r.length :: r)) ++ sec4 := by
      rw [hcode]; simp [sec3, encodeSec, List.append_assoc]
    have hidx : ((14 + 3 * d.m) + 1 + 2 * d.n) + 1 + (idx / d.k) * (d.k + 1) + 1 + idx % d.k =
        ((5 :: sec0) ++ sec1 ++ sec2 ++ [d.n]).length +
          ((idx / d.k) * (d.k + 1) + 1 + idx % d.k) := by
      simp [hl0, hl1, hl2]; omega
    have hlt_len : (idx / d.k) * (d.k + 1) + 1 + idx % d.k < d.n * (d.k + 1) := by
      have h1 : (idx / d.k + 1) * (d.k + 1) ≤ d.n * (d.k + 1) :=
        Nat.mul_le_mul_right (d.k + 1) (by omega)
      have h2 : (idx / d.k) * (d.k + 1) + (d.k + 1) = (idx / d.k + 1) * (d.k + 1) := by ring
      omega
    rw [hsplit, hidx, hget_mid _ _ _ _ (by
      rw [flatMap_ofFn_uniform_length (w := d.k) _ (fun _ => by simp)]; exact hlt_len)]
    rw [flatMap_ofFn_uniform_getD (w := d.k) _ (fun _ => by simp) ⟨idx / d.k, hv⟩ (idx % d.k) hj,
      List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
  have heneg_eq : (List.range (d.n * d.k)).map
        (fun idx => raw.getD ((((14 + 3 * d.m) + 1 + 2 * d.n) + 1 + d.n * (d.k + 1)) + 1 +
          (idx / d.k) * (d.k + 1) + 1 + idx % d.k) 0) = d.embedNegFlat := by
    apply List.ext_getElem (by simp [TaRoundData.embedNegFlat])
    intro idx hi1 hi2
    have hi : idx < d.n * d.k := by simpa using hi1
    have hv : idx / d.k < d.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr hi
    have hj : idx % d.k < d.k := Nat.mod_lt idx hk_pos
    simp only [TaRoundData.embedNegFlat, List.getElem_map, List.getElem_range, hv, hj,
      and_self, ↓reduceDIte]
    have hsplit : raw = ((5 :: sec0) ++ sec1 ++ sec2 ++ sec3 ++ [d.n]) ++
        ((List.ofFn fun v' : Fin d.n => List.ofFn fun j' : Fin d.k => d.embedNeg v' j').flatMap
          (fun r => r.length :: r)) ++ [] := by
      rw [hcode]; simp [sec4, encodeSec, List.append_assoc]
    have hidx : (((14 + 3 * d.m) + 1 + 2 * d.n) + 1 + d.n * (d.k + 1)) + 1 +
          (idx / d.k) * (d.k + 1) + 1 + idx % d.k =
        ((5 :: sec0) ++ sec1 ++ sec2 ++ sec3 ++ [d.n]).length +
          ((idx / d.k) * (d.k + 1) + 1 + idx % d.k) := by
      simp [hl0, hl1, hl2, hl3]; omega
    have hlt_len : (idx / d.k) * (d.k + 1) + 1 + idx % d.k < d.n * (d.k + 1) := by
      have h1 : (idx / d.k + 1) * (d.k + 1) ≤ d.n * (d.k + 1) :=
        Nat.mul_le_mul_right (d.k + 1) (by omega)
      have h2 : (idx / d.k) * (d.k + 1) + (d.k + 1) = (idx / d.k + 1) * (d.k + 1) := by ring
      omega
    rw [hsplit, hidx, hget_mid _ _ _ _ (by
      rw [flatMap_ofFn_uniform_length (w := d.k) _ (fun _ => by simp)]; exact hlt_len)]
    rw [flatMap_ofFn_uniform_getD (w := d.k) _ (fun _ => by simp) ⟨idx / d.k, hv⟩ (idx % d.k) hj,
      List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
  unfold parseTaRound TaRoundData.toFlat
  change (((raw.getD 3 0, raw.getD 4 0, raw.getD 5 0, raw.getD 6 0, raw.getD 7 0),
    (raw.getD 8 0, raw.getD 9 0, raw.getD 10 0, raw.getD 11 0, raw.getD 12 0)),
    ((List.range (raw.getD 4 0)).map fun e => raw.getD (14 + 3 * e + 1) 0,
     (List.range (raw.getD 4 0)).map fun e => raw.getD (14 + 3 * e + 2) 0,
     (List.range (raw.getD 3 0)).map fun v => raw.getD ((14 + 3 * raw.getD 4 0) + 1 + 2 * v + 1) 0,
     (List.range (raw.getD 3 0 * raw.getD 5 0)).map fun idx =>
       raw.getD (((14 + 3 * raw.getD 4 0) + 1 + 2 * raw.getD 3 0) + 1 +
         (idx / raw.getD 5 0) * (raw.getD 5 0 + 1) + 1 + idx % raw.getD 5 0) 0,
     (List.range (raw.getD 3 0 * raw.getD 5 0)).map fun idx =>
       raw.getD ((((14 + 3 * raw.getD 4 0) + 1 + 2 * raw.getD 3 0) + 1 +
         raw.getD 3 0 * (raw.getD 5 0 + 1)) + 1 +
         (idx / raw.getD 5 0) * (raw.getD 5 0 + 1) + 1 + idx % raw.getD 5 0) 0)) = _
  rw [hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10, hh11, hh12,
    htail_eq, hhead_eq, hell_eq, hepos_eq, heneg_eq]

/-- Flat stream length bound for `TaRoundInput`. -/
theorem taRound_encode_len_le (x : TaRoundInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      20 * (PublicInput.size x + 1) := by
  set d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤
    20 * ((d.n + d.m + 1) * (d.k + 1) + 1)
  rw [code_encode_sections]
  unfold TaRoundData.sections encodeSec
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append]
  have h1 := flatMap_ofFn_uniform_length (w := 2)
    (fun e : Fin d.m => [(d.tail e).val, (d.head e).val]) (fun _ => rfl)
  have h2 := flatMap_ofFn_uniform_length (w := 1)
    (fun v : Fin d.n => [d.ellNum v]) (fun _ => rfl)
  have h3 := flatMap_ofFn_uniform_length (w := d.k)
    (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j) (fun _ => by simp)
  have h4 := flatMap_ofFn_uniform_length (w := d.k)
    (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j) (fun _ => by simp)
  nlinarith

/-- Encoding `inputMetric` bound for `TaRoundInput`. -/
theorem taRound_encode_metric_le (x : TaRoundInput) :
    inputMetric (PublicInput.encode x) ≤
      30 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  rcases x with ⟨d, h⟩
  have hlen : (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤
      20 * (PublicInput.size (⟨d, h⟩ : TaRoundInput) + 1) := taRound_encode_len_le ⟨d, h⟩
  have hval : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) d.sections,
      w ≤ PublicInput.R (⟨d, h⟩ : TaRoundInput) := by
    intro w hw
    rw [code_encode_sections] at hw
    unfold TaRoundData.sections encodeSec at hw
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_ofFn] at hw
    have hR : PublicInput.R (⟨d, h⟩ : TaRoundInput) = 128 + 2 * (2 + d.n + d.m + d.k + d.U) := rfl
    have heD := h.embedDen_le; have hlD := h.ellDen_le
    have hkN := h.kapNum_le; have hkD := h.kapDen_le
    have hdN := h.deltaNum_le; have hdD := h.deltaDen_le
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | ⟨_, ⟨e, rfl⟩, he⟩ | rfl | ⟨_, ⟨v, rfl⟩, hv⟩ | rfl | ⟨_, ⟨v, rfl⟩, hp⟩ |
      rfl | ⟨_, ⟨v, rfl⟩, hn'⟩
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
    · omega
    · omega
    · omega
    · omega
    · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl
      · omega
      · have := (d.tail e).isLt; omega
      · have := (d.head e).isLt; omega
    · omega
    · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl
      · omega
      · have := h.ellNum_le v; omega
    · omega
    · simp only [List.length_ofFn, List.mem_ofFn] at hp
      rcases hp with rfl | ⟨j, rfl⟩
      · omega
      · have := h.embedPos_le v j; omega
    · omega
    · simp only [List.length_ofFn, List.mem_ofFn] at hn'
      rcases hn' with rfl | ⟨j, rfl⟩
      · omega
      · have := h.embedNeg_le v j; omega
  have hM : inputMetric (PublicInput.encode (⟨d, h⟩ : TaRoundInput)) ≤
      max (20 * (PublicInput.size (⟨d, h⟩ : TaRoundInput) + 1))
        (PublicInput.R (⟨d, h⟩ : TaRoundInput)) := by
    unfold inputMetric
    have hfold : ∀ (L : List ℕ) (acc M : ℕ), acc ≤ M → (∀ w ∈ L, w ≤ M) → L.foldr max acc ≤ M := by
      intro L; induction L with
      | nil => intro acc M hacc _; exact hacc
      | cons a t ih =>
        intro acc M hacc hall
        simp only [List.foldr_cons]
        exact max_le (hall a (List.mem_cons_self ..))
          (ih acc M hacc fun w hw => hall w (List.mem_cons_of_mem _ hw))
    exact hfold _ _ _ (hlen.trans (le_max_left _ _))
      (fun w hw => (hval w hw).trans (le_max_right _ _))
  refine hM.trans (max_le ?_ ?_)
  · set S := PublicInput.R (⟨d, h⟩ : TaRoundInput) + PublicInput.size (⟨d, h⟩ : TaRoundInput) + 2
    have h1 : PublicInput.size (⟨d, h⟩ : TaRoundInput) + 1 ≤ S := by dsimp only [S]; omega
    have h2 : S ≤ S ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right S (by dsimp only [S]; omega)
    omega
  · set S := PublicInput.R (⟨d, h⟩ : TaRoundInput) + PublicInput.size (⟨d, h⟩ : TaRoundInput) + 2
    have h1 : PublicInput.R (⟨d, h⟩ : TaRoundInput) ≤ S := by dsimp only [S]; omega
    have h2 : S ≤ S ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right S (by dsimp only [S]; omega)
    omega

/-- Monotonicity of `TaRoundInput.AcceptsCut` in the cut-size bound. -/
theorem TaRoundInput.AcceptsCut.mono {x : TaRoundInput} {B₁ B₂ : ℝ} {y : Output}
    (hle : B₁ ≤ B₂) (hacc : TaRoundInput.AcceptsCut x B₁ y) :
    TaRoundInput.AcceptsCut x B₂ y := by
  obtain ⟨h1, hlen, hbal, hcard, Z, hZcard, hZcomp⟩ := hacc
  exact ⟨h1, hlen, hbal, hcard.trans hle, Z, hZcard.trans hle, hZcomp⟩

/-- Any `(α, δ, Δ)`-padded decomposition distribution (`0 < α`, `0 < Δ`) directly yields a
weak-diameter `(2 * α)`-separating decomposition at scale `Δ` (NO connectedness needed!). -/
theorem paddedDecomp_to_separatingDecomp {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ α δ : ℝ} (hΔ : 0 < Δ) (hα : 0 < α)
    (hpad : HasPaddedDecompDist Γ ℓ Δ α δ) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ (2 * α) := by
  classical
  obtain ⟨M, K, p, P, hp_nn, hp_sum, hP_diam, _, hP_exp⟩ := hpad
  refine ⟨M, K, p, P, hp_nn, hp_sum, hP_diam, fun u v hreach => ?_⟩
  set d_uv : ℝ := vertexDist Γ ℓ u v
  have hd_nn : 0 ≤ d_uv := vertexDist_nonneg Γ hℓ u v
  set γ : ℝ := d_uv / Δ
  have hγ_nn : 0 ≤ γ := div_nonneg hd_nn (le_of_lt hΔ)
  by_cases hγ : γ ≤ 1 / (2 * α)
  · -- Small-distance regime `d_uv ≤ Δ / (2 α)`: use `Pr[P u = P v] ≥ exp(-α γ) ≥ 1 - α γ`.
    have hexp := hP_exp u γ hγ_nn hγ
    let A : Finset (Fin M) := Finset.univ.filter fun ω : Fin M =>
      ∀ w : Fin n, Γ.Reachable u w → vertexDist Γ ℓ u w ≤ γ * Δ → P ω w = P ω u
    let B : Finset (Fin M) := Finset.univ.filter fun ω : Fin M => P ω u ≠ P ω v
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro ω hωA hωB
      have hA := (Finset.mem_filter.mp hωA).2
      have hB := (Finset.mem_filter.mp hωB).2
      have hγΔ : γ * Δ = d_uv := div_mul_cancel₀ d_uv (ne_of_gt hΔ)
      exact hB (hA v hreach (le_of_eq hγΔ.symm)).symm
    have hsum_le1 : (∑ ω ∈ A, p ω) + (∑ ω ∈ B, p ω) ≤ 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => hp_nn ω
    have h1m : 1 - α * γ ≤ Real.exp (-α * γ) := by
      have := Real.add_one_le_exp (-α * γ); linarith
    have hB_le : ∑ ω ∈ B, p ω ≤ α * γ := by linarith
    have hα_le : α * γ ≤ (2 * α / Δ) * d_uv := by
      have heq : (2 * α / Δ) * d_uv = 2 * (α * γ) := by
        dsimp only [γ]; field_simp [ne_of_gt hΔ]
      rw [heq]; have : 0 ≤ α * γ := mul_nonneg (le_of_lt hα) hγ_nn; linarith
    exact hB_le.trans hα_le
  · -- Large-distance regime `d_uv > Δ / (2 α)`: `(2 α / Δ) * d_uv > 1 ≥ ∑_{P u ≠ P v} p ω`.
    have hgt : 1 / (2 * α) < γ := not_le.mp hγ
    have h1_lt : 1 < (2 * α / Δ) * d_uv := by
      have h1 : 1 < 2 * α * γ := by
        have hmul := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < 2 * α)
        have heq : 2 * α * (1 / (2 * α)) = 1 := by field_simp [ne_of_gt hα]
        linarith
      have heq : 2 * α * γ = (2 * α / Δ) * d_uv := by
        dsimp only [γ]; field_simp [ne_of_gt hΔ]
      linarith
    have hsum_le : (∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω) ≤ 1 := by
      rw [← hp_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => hp_nn ω
    exact hsum_le.trans (le_of_lt h1_lt)

/-- **Compiled Genuine `Õ((n + m) · k)` Word-RAM Parameter-Free `T_a(ξ)` Rounding
(Weak-Diameter `β`-Separating Decomposition)**:
A SINGLE parameter-free compiled Word-RAM program (independent of `β`!) that on EVERY
`x : TaRoundInput` runs in genuine `Õ((n + m) · k)` Word-RAM time with Monte Carlo failure
probability `≤ R⁻ᵃ`, and simultaneously for EVERY `β > 0` such that `(Γ, d_ℓ)` admits a
weak-diameter `β`-separating decomposition at scale `1 / 10`, returns a
`(1 - 1 / (327680 κ))`-balanced vertex separator of size
`≤ 36000 · max(β, 1) · √κ · ∑_v ℓ(v) + 2 · δ` (with ZERO `√(log m)` factor!). -/
theorem tTaRound_separatingDecomp (a : ℕ) :
    SolvesNearLinearMC TaRoundInput
      (fun x y =>
        y.1 = 1 ∧
        ∀ β : ℝ, 0 < β →
          HasWeakDiamSeparatingDecomp x.1.toSimpleGraph x.1.ellReal (1 / 10) β →
          TaRoundInput.AcceptsCut x
            (36000 * max β 1 * Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v) +
              2 * x.1.deltaReal) y) a := by
  classical
  obtain ⟨coreRun, coreReg, C_t0, d_t0, C_c0, d_c0, hCore⟩ := taRoundCoreRegion a
  let fullRun : List ℕ × List ℕ → Output := fun p => coreRun (parseTaRound p.1, p.2)
  let fullReg : VerifiedRegion fullRun :=
    ((parseTaRoundRegion.first (List ℕ)).thenDo coreReg).congr (fun _ => rfl)
  let C_cost : ℕ := 50 + C_c0
  refine solvesNearLinearMC_of_region fullReg C_t0 d_t0 C_cost d_c0 30 2 3
    (fun x => by
      change 1 ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1)
      exact Nat.mul_pos (by omega) (by omega))
    (fun x => by change 2 ≤ 128 + 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U); omega)
    (fun x => by
      change (x.1.n + x.1.m + 1) * (x.1.k + 1) ≤
        (128 + 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U) + 2) ^ 3
      set R2 := 128 + 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U) + 2
      have h1 : x.1.n + x.1.m + 1 ≤ R2 := by dsimp only [R2]; omega
      have h2 : x.1.k + 1 ≤ R2 := by dsimp only [R2]; omega
      have h3 : 1 ≤ R2 := by dsimp only [R2]; omega
      calc (x.1.n + x.1.m + 1) * (x.1.k + 1)
          ≤ R2 * R2 := Nat.mul_le_mul h1 h2
        _ ≤ R2 * R2 * R2 := Nat.le_mul_of_pos_right _ h3
        _ = R2 ^ 3 := by ring)
    (fun x => by
      have h1 := taRound_encode_len_le x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
          ≤ 20 * (PublicInput.size x + 1) := h1
        _ ≤ 30 * (PublicInput.size x + 1) * 1 := by omega
        _ ≤ 30 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    taRound_encode_metric_le
    (fun x xs => by
      have hparse := parseTaRound_eq x.1 x.2
      have henc : PublicInput.encode x = x.1.sections := rfl
      have hpc := parseTaRoundRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections)
      have hhdr : (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 3 0 = x.1.n ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0 = x.1.m ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 5 0 = x.1.k := by
        have h1 := congrArg (fun f : TaRoundFlat => (f.1.1.1, f.1.1.2.1, f.1.1.2.2.1)) hparse
        simpa only [parseTaRound, TaRoundData.toFlat, Prod.mk.injEq] using h1
      have hcc := (hCore x.1 x.2).2.1 xs
      have hlog1 : 1 ≤ (logScale x) ^ d_c0 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      dsimp only [fullReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
      rw [henc, hparse]
      have hparse_le : parseTaRoundRegion.plan.cost
          (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
          50 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_c0 := by
        have h0 : parseTaRoundRegion.plan.cost
            (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
            50 * ((x.1.n + x.1.m + 1) * (x.1.k + 1) + xs.length + 1) := by
          dsimp only at hpc
          rw [hhdr.1, hhdr.2.1, hhdr.2.2] at hpc
          have hnk : x.1.n * x.1.k ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hn : x.1.n ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < x.1.k + 1))
          have hm : x.1.m ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < x.1.k + 1))
          omega
        exact h0.trans (Nat.le_mul_of_pos_right _ hlog1)
      have hcore_le : coreReg.plan.cost (x.1.toFlat, xs) ≤
          C_c0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_c0 := by
        have hsz : (x.1.n + x.1.m + 1) * (x.1.k + 1) ≤ PublicInput.size x + xs.length + 1 := by
          change (x.1.n + x.1.m + 1) * (x.1.k + 1) ≤
            (x.1.n + x.1.m + 1) * (x.1.k + 1) + xs.length + 1
          omega
        have hlog_eq : Nat.clog 2 x.1.R + 1 = logScale x := rfl
        rw [hlog_eq] at hcc
        calc coreReg.plan.cost (x.1.toFlat, xs)
            ≤ C_c0 * ((x.1.n + x.1.m + 1) * (x.1.k + 1)) * (logScale x) ^ d_c0 := by
              simpa [Nat.mul_assoc] using hcc
          _ ≤ C_c0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_c0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsz)
      have hdist : 50 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_c0 +
          C_c0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_c0 =
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_c0 := by
        dsimp only [C_cost]; ring
      omega)
    (fun x N hN => by
      -- Universal-over-`β` risk bound via a near-infimum witness `β₀ ∈ S_β`!
      let S_β : Set ℝ :=
        {b : ℝ | 0 < b ∧ HasWeakDiamSeparatingDecomp x.1.toSimpleGraph x.1.ellReal (1 / 10) b}
      by_cases hS : S_β.Nonempty
      · have hbdd : BddBelow S_β := ⟨0, fun b hb => le_of_lt hb.1⟩
        set b0 : ℝ := sInf S_β
        have hb0_nn : 0 ≤ b0 := Real.sInf_nonneg fun b hb => le_of_lt hb.1
        set ε : ℝ := max b0 (1 / 2)
        have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
        obtain ⟨β₀, hβ₀_mem, hβ₀_lt⟩ := exists_lt_of_csInf_lt hS (by linarith : b0 < b0 + ε)
        have hneed : C_t0 * (x.1.n + x.1.m + 1) * (x.1.k + 1) *
            (Nat.clog 2 x.1.R + 1) ^ d_t0 ≤ N := by
          have heq : C_t0 * (x.1.n + x.1.m + 1) * (x.1.k + 1) * (Nat.clog 2 x.1.R + 1) ^ d_t0 =
              C_t0 * PublicInput.size x * (logScale x) ^ d_t0 := by
            change _ = C_t0 * ((x.1.n + x.1.m + 1) * (x.1.k + 1)) * (Nat.clog 2 x.1.R + 1) ^ d_t0
            ring
          rw [heq]; exact hN
        obtain ⟨bad, hfrac, hok⟩ := (hCore x.1 x.2).2.2 β₀ hβ₀_mem.1 hβ₀_mem.2 N hneed
        refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
        dsimp only [fullRun]
        have henc : PublicInput.encode x = x.1.sections := rfl
        rw [henc, parseTaRound_eq x.1 x.2]
        have hacc0 := hok bs hbs hnb
        refine ⟨hacc0.1, hacc0.1, fun β hβ hsep => ?_⟩
        have hb0_le_β : b0 ≤ β := csInf_le hbdd ⟨hβ, hsep⟩
        have hmax_le : max β₀ 1 ≤ 2 * max β 1 := by
          refine max_le ?_ ?_
          · by_cases hb_half : b0 ≤ 1 / 2
            · have hε_eq : ε = 1 / 2 := max_eq_right hb_half
              have : (1 : ℝ) ≤ max β 1 := le_max_right _ _
              linarith
            · have hε_eq : ε = b0 := max_eq_left (le_of_not_ge hb_half)
              have : β ≤ max β 1 := le_max_left _ _
              linarith
          · have : (1 : ℝ) ≤ max β 1 := le_max_right _ _
            linarith
        have hsum_nn : 0 ≤ Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v) :=
          mul_nonneg (Real.sqrt_nonneg _)
            (Finset.sum_nonneg fun v _ => TaRoundData.Valid.ellReal_nonneg x.1 x.2 v)
        have hbound_le :
            18000 * max β₀ 1 * Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v) +
              2 * x.1.deltaReal ≤
            36000 * max β 1 * Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v) +
              2 * x.1.deltaReal := by
          have h1 : 18000 * max β₀ 1 *
                (Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v)) ≤
              18000 * (2 * max β 1) *
                (Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) hsum_nn
          linarith
        exact hacc0.mono hbound_le
      · -- Vacuous case (`S_β = ∅`): `bad := False`, flag is unconditionally `1`!
        refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
        · have h0 : (tapeFraction N (fun _ => False) : ℝ) = 0 := by unfold tapeFraction; simp
          rw [h0]; positivity
        · dsimp only [fullRun]
          have henc : PublicInput.encode x = x.1.sections := rfl
          rw [henc, parseTaRound_eq x.1 x.2]
          have h1 := (hCore x.1 x.2).1 (bs.map fun b => if b then 1 else 0)
          exact ⟨h1, h1, fun β hβ hsep => False.elim (hS ⟨β, hβ, hsep⟩)⟩)

/-- Helper: monotonicity of `SolvesNearLinearMC` under weakening of the acceptance predicate. -/
private theorem solvesNearLinearMC_mono {α : Type} [PublicInput α]
    {acc₁ acc₂ : α → Output → Prop} {a : ℕ}
    (himp : ∀ x y, acc₁ x y → acc₂ x y)
    (h : SolvesNearLinearMC α acc₁ a) :
    SolvesNearLinearMC α acc₂ a :=
  h.mono himp

/-- **Compiled Genuine `Õ((n + m) · k)` Word-RAM Parameter-Free `T_a(ξ)` Rounding
(Conroy–Filtser Sparse Cover Corollary)**:
The SAME parameter-free Word-RAM program (independent of `σ` and `τ`!) returns, for EVERY
connected `x : TaRoundInput` whose vertex-weighted metric `(Γ, d_ℓ)` admits a `(σ, τ)`-sparse
cover at scale `1 / 10` (`1 ≤ σ`, `1 ≤ τ`), a `(1 - 1 / (327680 κ))`-balanced vertex separator
of size `≤ 1008000 · σ · log(4 τ) · √κ · ∑_v ℓ(v) + 2 · δ` in genuine `Õ((n + m) · k)` time
with failure probability `≤ R⁻ᵃ`. -/
theorem tTaRound_sparseCover (a : ℕ) :
    SolvesNearLinearMC TaRoundInput
      (fun x y =>
        y.1 = 1 ∧
        ∀ (σ : ℝ) (τ : ℕ), x.1.toSimpleGraph.Connected → 1 ≤ σ → 1 ≤ τ →
          HasSparseCover x.1.toSimpleGraph x.1.ellReal (1 / 10) σ τ →
          TaRoundInput.AcceptsCut x
            (1008000 * σ * Real.log (4 * (τ : ℝ)) * Real.sqrt x.1.kappaReal *
              (∑ v : Fin x.1.n, x.1.ellReal v) + 2 * x.1.deltaReal) y) a := by
  refine solvesNearLinearMC_mono (fun x y h => ⟨h.1, fun σ τ hconn hσ hτ hcov => ?_⟩)
    (tTaRound_separatingDecomp a)
  have hsep := sparseCover_to_separatingDecomp hconn (TaRoundData.Valid.ellReal_nonneg x.1 x.2)
    (by norm_num : (0 : ℝ) < 1 / 10) hσ hτ hcov
  have hlog4 : (1 : ℝ) ≤ Real.log (4 * (τ : ℝ)) := by
    have h4 : Real.exp 1 ≤ 4 * (τ : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hτR : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * (τ : ℝ)) := Real.log_le_log (Real.exp_pos 1) h4
  have hβ_ge1 : (1 : ℝ) ≤ 28 * σ * Real.log (4 * (τ : ℝ)) := by nlinarith
  have hacc := h.2 (28 * σ * Real.log (4 * (τ : ℝ))) (by linarith) hsep
  have hmax : max (28 * σ * Real.log (4 * (τ : ℝ))) 1 = 28 * σ * Real.log (4 * (τ : ℝ)) :=
    max_eq_left hβ_ge1
  refine hacc.mono (le_of_eq ?_)
  rw [hmax]; ring

/-- **Compiled Genuine `Õ((n + m) · k)` Word-RAM Parameter-Free `T_a(ξ)` Rounding
(`(α, δ, 1/10)`-Padded Decomposition Corollary)**:
The SAME parameter-free Word-RAM program (independent of `α` and `δ_pad`!) returns, for EVERY
`x : TaRoundInput` whose vertex-weighted metric `(Γ, d_ℓ)` admits an `(α, δ_pad, 1/10)`-padded
decomposition (`0 < α`), a `(1 - 1 / (327680 κ))`-balanced vertex separator of size
`≤ 72000 · max(α, 1) · √κ · ∑_v ℓ(v) + 2 · δ` in genuine `Õ((n + m) · k)` time with failure
probability `≤ R⁻ᵃ`. -/
theorem tTaRound_paddedDecomp (a : ℕ) :
    SolvesNearLinearMC TaRoundInput
      (fun x y =>
        y.1 = 1 ∧
        ∀ (α δ_pad : ℝ), 0 < α →
          HasPaddedDecompDist x.1.toSimpleGraph x.1.ellReal (1 / 10) α δ_pad →
          TaRoundInput.AcceptsCut x
            (72000 * max α 1 * Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v) +
              2 * x.1.deltaReal) y) a := by
  refine solvesNearLinearMC_mono (fun x y h => ⟨h.1, fun α δ_pad hα hpad => ?_⟩)
    (tTaRound_separatingDecomp a)
  have hsep := paddedDecomp_to_separatingDecomp (TaRoundData.Valid.ellReal_nonneg x.1 x.2)
    (by norm_num : (0 : ℝ) < 1 / 10) hα hpad
  have hacc := h.2 (2 * α) (by linarith) hsep
  have hmax : max (2 * α) 1 ≤ 2 * max α 1 := by
    refine max_le ?_ ?_
    · have : α ≤ max α 1 := le_max_left _ _; linarith
    · have : (1 : ℝ) ≤ max α 1 := le_max_right _ _; linarith
  have hsum_nn : 0 ≤ Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun v _ => TaRoundData.Valid.ellReal_nonneg x.1 x.2 v)
  refine hacc.mono ?_
  have h1 : 36000 * max (2 * α) 1 * (Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v)) ≤
      36000 * (2 * max α 1) * (Real.sqrt x.1.kappaReal * (∑ v : Fin x.1.n, x.1.ellReal v)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num)) hsum_nn
  linarith

end BlockFlow.Word.DirectedSpectral
