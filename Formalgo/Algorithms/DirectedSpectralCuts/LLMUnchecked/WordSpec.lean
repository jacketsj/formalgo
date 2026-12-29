import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Cut
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Optimization
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallEntropy
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Rounding

set_option linter.all false

/-!
# Directed Spectral Cuts on the Word RAM: Public Specifications

Clean, human-auditable public word-RAM statements for *Almost-Linear Time Convex Flows
and Directed Spectral Cuts* (spectral rounding, spectral optimization, near-linear directed
spectral cuts, balanced expansion comparison, directed edge conductance, and hereditary
reweighted-eigenvalue transfer), built directly on the transdichotomous word-RAM
machine model of `Formalgo.Algorithms.BlockConvexFlow.WordSpec`
(`tdWordRAM [.less, .add, .sub, .mul, .div]`, logarithmic word width `O(log R)`, fair
random bits, uniform `TDAlgorithm` per risk exponent `a`).

## Public Problem Families
1. **`TSpectralRound a`** (spectral rounding): given a mixed-capacity directed cut instance
   `(G, π, c, κ, δ)` and a centred nonzero `k`-dimensional rational embedding `f`, returns a cut
   `S` in `Õ((n + m) · k)` word-RAM time with
   `min(π(S), π(Sᶜ)) ≥ 1 / (65536 κ)` and
   `expansion G π c S ≤ 896 √(embedCost G c (normalize f) · M_{c/π} · Ξ_π(Γ_c)) + 64 δ`.
2. **`TSpectralSolve a`** (spectral optimization): given `(G, π, c, κ, ε, δ)`, returns a rational
   estimate `γHat` and a centred nonzero rational embedding `fTilde` in `Õ((n + m) / ε⁷)` word-RAM
   time whose normalization `f` is `(8 κ / (ε / 32))`-balanced and satisfies
   `embedCost G c f ≤ γHat ≤ (1 + ε) γ_κ(G, π, c) + δ`.
3. **`TDirectedSpectralCut a`** (near-linear directed spectral cut): given `(G, π, c, κ, δ)`,
   returns a cut `S` in genuine near-linear `Õ(n + m)` word-RAM time with
   `min(π(S), π(Sᶜ)) ≥ 1 / (cutBalanceConst · κ)` and
   `expansion G π c S ≤ cutExpansionConst · √(γ_κ(G, π, c) · M_{c/π} · Ξ_π(Γ_c)) +
     cutExpansionConst · δ`.

## Direct Mathematical Corollaries
- `tDirectedSpectralCut_vs_balancedExpansion`: at `κ = 1/α`, compares against
  `√(balancedExpansion α · M_{c/π} · Ξ_π(Γ_c))`.
- `tDirectedSpectralCut_edgeConductance`: for directed edge conductance,
  `Ξ_π(Γ_c) = 1/2 + ln 2 = O(1)` and `M_{c/π} ≤ 1`, yielding `O(√(balancedExpansion α))` with
  no `log(1 / φ⃗)` loss.
- `tDirectedSpectralCut_undirected_of_hereditary_lambda2Star`:
  transfers any hereditary undirected reweighted-eigenvalue upper bound `λ₂*(Γ[U], μ) ≤ λ`
  directly to a constant-fraction balanced vertex separator.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Word

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Monte Carlo Near-Linear Word-RAM Solvability -/

/-- Monte Carlo output specification: outside the exceptional bit-string set `bad`,
the program must output flag `1` and satisfy `accepts t.input y`. -/
def outcomeMC {α : Type} (r : α → ℕ) (accepts : α → Output → Prop)
    (bad : Trial α r → Prop) : IOSpec (Trial α r) Output where
  valid t y := ¬ bad t → y.1 = 1 ∧ accepts t.input y

/-- Uniform near-linear Monte Carlo portable-IR solvability: for risk exponent `a`,
one portable `AlgoIR` program with a `Certificate` runs within `time.eval` on every trial and
outputs flag `1` with an accepted answer outside an exceptional set of probability at most
`R⁻ᵃ`. -/
def SolvesNearLinearMC (α : Type) [PublicInput α] (accepts : α → Output → Prop) (a : ℕ) : Prop :=
  ∃ (time bits : Budget) (bad : Trial α bits.eval → Prop)
    (run : List ℕ × List ℕ → Output) (pSol : Formalgo.Lib.IR.Prog)
    (solBudget : List ℕ × List ℕ → ℕ),
    Nonempty (MachineKit.Portable.Certificate pSol ⟨fun z y => y = run z⟩ solBudget) ∧
    (∀ x : α, bits.eval x ≤ time.eval x) ∧
    (∀ x : α, failureProbability bad x ≤ 1 / (PublicInput.R x : ℚ) ^ a) ∧
    (∀ t : Trial α bits.eval, ¬ bad t →
      let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)
      y.1 = 1 ∧ accepts t.input y) ∧
    (∀ t : Trial α bits.eval,
      solBudget (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val) ≤ time.eval t.input)

/-- Every Las Vegas near-linear solver (`SolvesNearLinear`) implies Monte Carlo solvability
(`SolvesNearLinearMC`). -/
theorem SolvesNearLinear.toMC {α : Type} [PublicInput α] {accepts : α → Output → Prop} {a : ℕ}
    (h : SolvesNearLinear α accepts a) :
    SolvesNearLinearMC α accepts a := by
  obtain ⟨time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, hsol, hhalt⟩ := h
  refine ⟨time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, ?_, hhalt⟩
  intro t hnotbad
  rcases hsol t with hok | ⟨_, hbad⟩
  · exact hok
  · exact absurd hbad hnotbad

/-- Post-composition monotonicity for `SolvesNearLinearMC`. -/
theorem SolvesNearLinearMC.mono {α : Type} [PublicInput α]
    {accepts accepts' : α → Output → Prop} {a : ℕ}
    (himp : ∀ x y, accepts x y → accepts' x y)
    (h : SolvesNearLinearMC α accepts a) :
    SolvesNearLinearMC α accepts' a := by
  obtain ⟨time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, hsol, hhalt⟩ := h
  refine ⟨time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, fun t hnotbad => ?_, hhalt⟩
  obtain ⟨hflag, hacc⟩ := hsol t hnotbad
  exact ⟨hflag, himp t.input _ hacc⟩

/-! ## Output Decoders and Embedding Normalization -/

/-- Decode a vertex cut `S ⊆ Fin n` from the first output list `y.2.2.1`:
vertex `v` belongs to `S` iff entry `v` equals `(1, 0)`. -/
def Output.cutSet {n : ℕ} (y : Output) : Finset (Fin n) :=
  Finset.univ.filter fun v => y.2.2.1.getD v.val (0, 0) = (1, 0)

/-- Rational spectral estimate `γHat` stored at index `0` of `y.2.2.1` over `y.2.1`. -/
noncomputable def Output.gammaHat (y : Output) : ℝ :=
  readNumber y.2.1 (y.2.2.1.getD 0 (0, 0))

/-- Returned embedding dimension `k`, stored as `(y.2.2.1.getD 1 (0, 0)).1`. -/
def Output.embedDim (y : Output) : ℕ :=
  (y.2.2.1.getD 1 (0, 0)).1

/-- Row-major rational embedding `f : Fin n → Fin k → ℝ` decoded from `y.2.2.2` over `y.2.1`. -/
noncomputable def Output.embedding {n k : ℕ} (y : Output) : Fin n → Fin k → ℝ :=
  fun v j => readNumber y.2.1 (y.2.2.2.getD (v.val * k + j.val) (0, 0))

/-- Normalize an embedding `f : Fin n → Fin k → ℝ` by `‖f‖_π = √(normSq π f)`. -/
noncomputable def normalizeEmbed {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) :
    Fin n → Fin k → ℝ :=
  fun v j => f v j / Real.sqrt (normSq π f)

theorem isCentred_normalizeEmbed {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hcent : IsCentred π f) :
    IsCentred π (normalizeEmbed π f) := by
  intro j
  unfold normalizeEmbed
  have h1 : ∑ v : Fin n, π v * (f v j / Real.sqrt (normSq π f)) =
      (∑ v : Fin n, π v * f v j) / Real.sqrt (normSq π f) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [h1, hcent j, zero_div]

theorem vecNormSq_normalizeEmbed {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hpos : 0 < normSq π f) (v : Fin n) :
    vecNormSq (normalizeEmbed π f v) = vecNormSq (f v) / normSq π f := by
  unfold vecNormSq normalizeEmbed
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]

theorem normSq_normalizeEmbed {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hpos : 0 < normSq π f) :
    normSq π (normalizeEmbed π f) = 1 := by
  unfold normSq
  have h1 : ∑ v : Fin n, π v * vecNormSq (normalizeEmbed π f v) =
      (∑ v : Fin n, π v * vecNormSq (f v)) / normSq π f := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [vecNormSq_normalizeEmbed π hpos v]
    ring
  rw [h1]
  exact div_self (ne_of_gt hpos)

theorem sqDist_normalizeEmbed {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hpos : 0 < normSq π f) (u v : Fin n) :
    sqDist (normalizeEmbed π f) u v = sqDist f u v / normSq π f := by
  unfold sqDist normalizeEmbed
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_div, div_pow, Real.sq_sqrt (le_of_lt hpos)]

theorem embedCost_normalizeEmbed {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {f : Fin n → Fin k → ℝ} (hpos : 0 < normSq π f) :
    embedCost G c (normalizeEmbed π f) = embedCost G c f / normSq π f := by
  apply le_antisymm
  · apply embedCost_le
    intro x hx
    have hsum : ∑ e : Fin m, x e * sqDist (normalizeEmbed π f) (G.tail e) (G.head e) =
        (∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e)) / normSq π f := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      rw [sqDist_normalizeEmbed π hpos]
      ring
    rw [hsum]
    exact div_le_div_of_nonneg_right (le_embedCost G c f hx) (le_of_lt hpos)
  · rw [div_le_iff₀ hpos]
    apply embedCost_le
    intro x hx
    have hsum : ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) =
        (∑ e : Fin m, x e * sqDist (normalizeEmbed π f) (G.tail e) (G.head e)) * normSq π f := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [sqDist_normalizeEmbed π hpos, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpos)]
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (le_embedCost G c (normalizeEmbed π f) hx) (le_of_lt hpos)

theorem isBalanced_normalizeEmbed {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    {κ : ℝ} (hcent : IsCentred π f) (hpos : 0 < normSq π f)
    (hlen : ∀ v : Fin n, vecNormSq (f v) / normSq π f ≤ κ) :
    IsBalanced π κ (normalizeEmbed π f) :=
  ⟨⟨isCentred_normalizeEmbed π hcent, normSq_normalizeEmbed π hpos⟩,
    fun v => (vecNormSq_normalizeEmbed π hpos v).symm ▸ hlen v⟩

/-! ## Small Helper Lemmas on `gammaKappa` / `gammaInfty` -/

private theorem gammaKappa_nonneg {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (κ : ℝ) :
    0 ≤ gammaKappa G π c κ := by
  unfold gammaKappa
  by_cases hne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c f }.Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨f, _, rfl⟩
    exact embedCost_nonneg G c f
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem gammaInfty_nonneg {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) :
    0 ≤ gammaInfty G π c := by
  unfold gammaInfty
  by_cases hne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsUnitEmbedding π f ∧ r = embedCost G c f }.Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨f, _, rfl⟩
    exact embedCost_nonneg G c f
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private theorem capacities_ext {n m : ℕ} {G : Digraph n m} {c₁ c₂ : Capacities G}
    (hV : c₁.cV = c₂.cV) (hE : c₁.cE = c₂.cE) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [Capacities.mk.injEq]
  exact ⟨hV, hE⟩

/-! ## Input Family 1: `DirectedSpectralData` and `SpectralSolveInput` -/

/-- Rational input data for a mixed-capacity directed spectral optimization problem
`(G, π, c, κ, ε, δ)`.
- `piNum v ∈ [1, U²]` defines `π(v) = piNum v / ∑ u, piNum u`.
- `cVNum v ∈ [0, U²]`: `0` represents `∞`, and `r > 0` represents `r / U`.
- `cENum e ∈ [0, U²]`: `0` represents `∞`, and `r > 0` represents `r / U`.
- `kappaNum = 0` represents `κ = ∞` (unbalanced); otherwise `κ = kappaNum / kappaDen ≥ 1`.
- `ε = eps / U` and `δ = delta / U`. -/
structure DirectedSpectralData where
  n : ℕ
  m : ℕ
  U : ℕ
  eps : ℕ
  delta : ℕ
  kappaNum : ℕ
  kappaDen : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  piNum : Fin n → ℕ
  cVNum : Fin n → ℕ
  cENum : Fin m → ℕ

namespace DirectedSpectralData
variable (d : DirectedSpectralData)

/-- Underlying directed multigraph `G`. -/
def toDigraph : Digraph d.n d.m := ⟨d.tail, d.head⟩

/-- Total unnormalized vertex weight `∑_v piNum v`. -/
def piTotal : ℕ := ∑ v : Fin d.n, d.piNum v

/-- Relative accuracy `ε = eps / U`. -/
noncomputable def ε : ℝ := (d.eps : ℝ) / d.U

/-- Additive accuracy `δ = delta / U`. -/
noncomputable def δ : ℝ := (d.delta : ℝ) / d.U

/-- Finite balance ratio `κ = kappaNum / kappaDen` (used when `kappaNum ≠ 0`). -/
noncomputable def κ : ℝ := (d.kappaNum : ℝ) / d.kappaDen

/-- Public scale `R ≥ 4`, linear in `n, m, U`. -/
def R : ℕ := 2 * (2 + d.n + d.m + d.U)

/-- Validity predicate for `DirectedSpectralData`. -/
structure Valid : Prop where
  n_ge_two : 2 ≤ d.n
  U_pos : 1 ≤ d.U
  eps_pos : 1 ≤ d.eps
  eps_le : d.eps ≤ d.U
  delta_pos : 1 ≤ d.delta
  delta_le : d.delta ≤ d.U
  kappaDen_pos : 1 ≤ d.kappaDen
  kappaDen_le : d.kappaDen ≤ d.U
  kappaNum_le : d.kappaNum ≤ d.U ^ 2
  kappa_ge_one : d.kappaNum ≠ 0 → d.kappaDen ≤ d.kappaNum
  pi_pos : ∀ v, 1 ≤ d.piNum v
  pi_le : ∀ v, d.piNum v ≤ d.U ^ 2
  cV_le : ∀ v, d.cVNum v ≤ d.U ^ 2
  cE_le : ∀ e, d.cENum e ≤ d.U ^ 2
  arc_finite : ∀ e, d.cVNum (d.head e) ≠ 0 ∨ d.cENum e ≠ 0
  kappa_feasible : d.kappaNum ≠ 0 →
    ∀ v : Fin d.n, (d.piNum v : ℝ) / (d.piTotal : ℝ) ≤ d.κ / (1 + d.κ)

theorem Valid.piTotal_pos {d : DirectedSpectralData} (h : d.Valid) : 0 < d.piTotal := by
  have hn : 0 < d.n := by have := h.n_ge_two; omega
  have hv0 : (⟨0, hn⟩ : Fin d.n) ∈ (Finset.univ : Finset (Fin d.n)) := Finset.mem_univ _
  have h1 : d.piNum ⟨0, hn⟩ ≤ d.piTotal :=
    Finset.single_le_sum (f := d.piNum) (fun _ _ => Nat.zero_le _) hv0
  exact lt_of_lt_of_le (h.pi_pos ⟨0, hn⟩) h1

theorem Valid.U_pos_real {d : DirectedSpectralData} (h : d.Valid) : (0 : ℝ) < d.U := by
  exact_mod_cast h.U_pos

theorem Valid.eps_pos_real {d : DirectedSpectralData} (h : d.Valid) : 0 < d.ε :=
  div_pos (by exact_mod_cast h.eps_pos) h.U_pos_real

theorem Valid.delta_pos_real {d : DirectedSpectralData} (h : d.Valid) : 0 < d.δ :=
  div_pos (by exact_mod_cast h.delta_pos) h.U_pos_real

/-- Normalized probability measure `π(v) = piNum v / ∑ u, piNum u`. -/
noncomputable def toMeasure (h : d.Valid) : ProbMeasure d.n where
  weight v := (d.piNum v : ℝ) / (d.piTotal : ℝ)
  pos v := div_pos (by exact_mod_cast h.pi_pos v) (by exact_mod_cast h.piTotal_pos)
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hcast : (∑ v : Fin d.n, (d.piNum v : ℝ)) = (d.piTotal : ℝ) := by
      unfold piTotal
      push_cast
      rfl
    rw [hcast]
    exact div_self (ne_of_gt (by exact_mod_cast h.piTotal_pos : (0 : ℝ) < d.piTotal))

/-- Vertex and arc capacities `c : V ∪ E → (0, ∞]`. -/
noncomputable def toCapacities (h : d.Valid) : Capacities d.toDigraph where
  cV v := if d.cVNum v = 0 then none else some ((d.cVNum v : ℝ) / d.U)
  cE e := if d.cENum e = 0 then none else some ((d.cENum e : ℝ) / d.U)
  cV_pos v := by
    split_ifs with h0
    · trivial
    · exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) h.U_pos_real
  cE_pos e := by
    split_ifs with h0
    · trivial
    · exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) h.U_pos_real
  arc_finite e := by
    rcases h.arc_finite e with hv | he
    · exact Or.inr (by simp [toDigraph, hv])
    · exact Or.inl (by simp [he])

/-- Effective finite balance bound: `d.κ` if `kappaNum ≠ 0`, else `d.piTotal` (which bounds
`1 / π(v)` for every vertex `v`). -/
noncomputable def effKappa : ℝ :=
  if d.kappaNum = 0 then (d.piTotal : ℝ) else d.κ

theorem Valid.effKappa_ge_one {d : DirectedSpectralData} (h : d.Valid) : 1 ≤ d.effKappa := by
  unfold effKappa
  split_ifs with h0
  · exact_mod_cast h.piTotal_pos
  · unfold κ
    rw [one_le_div (by exact_mod_cast h.kappaDen_pos : (0 : ℝ) < d.kappaDen)]
    exact_mod_cast h.kappa_ge_one h0

/-- Target optimization value: `γ_∞(G, π, c)` if `kappaNum = 0`, else `γ_κ(G, π, c)`. -/
noncomputable def targetGamma (h : d.Valid) : ℝ :=
  if d.kappaNum = 0 then
    gammaInfty d.toDigraph (d.toMeasure h) (d.toCapacities h)
  else
    gammaKappa d.toDigraph (d.toMeasure h) (d.toCapacities h) d.κ

theorem Valid.targetGamma_nonneg {d : DirectedSpectralData} (h : d.Valid) :
    0 ≤ d.targetGamma h := by
  unfold targetGamma
  split_ifs
  · exact gammaInfty_nonneg _ _ _
  · exact gammaKappa_nonneg _ _ _ _

/-- Pure table encoding into `List (List (List ℕ))`: header, arc table, vertex table. -/
def sections : List (List (List ℕ)) :=
  [[[d.n, d.m, d.U, d.eps, d.delta, d.kappaNum, d.kappaDen]],
   List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cENum e],
   List.ofFn fun v => [d.piNum v, d.cVNum v]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, U, eps, delta, kN, kD, t, hd, piN, cVN, cEN⟩
    ⟨n', m', U', eps', delta', kN', kD', t', hd', piN', cVN', cEN'⟩ h
  simp only [sections, List.cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, he, hv⟩ := h
  have he := List.ofFn_injective he
  have hv := List.ofFn_injective hv
  have ht : t = t' := funext fun e => Fin.ext (by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hhd : hd = hd' := funext fun e => Fin.ext (by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.2.1)
  have hcE : cEN = cEN' := funext fun e => by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  have hpi : piN = piN' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.1
  have hcV : cVN = cVN' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.2
  subst ht hhd hcE hpi hcV
  rfl

/-- Canonical minimal valid witness (`n = 2, m = 0, U = 1, κ = 1`). -/
def emptyData : DirectedSpectralData :=
  ⟨2, 0, 1, 1, 1, 1, 1, Fin.elim0, Fin.elim0, fun _ => 1, fun _ => 1, Fin.elim0⟩

theorem emptyData_valid : emptyData.Valid where
  n_ge_two := le_rfl
  U_pos := le_rfl
  eps_pos := le_rfl
  eps_le := le_rfl
  delta_pos := le_rfl
  delta_le := le_rfl
  kappaDen_pos := le_rfl
  kappaDen_le := le_rfl
  kappaNum_le := by decide
  kappa_ge_one _ := le_rfl
  pi_pos _ := le_rfl
  pi_le _ := by simp [emptyData]
  cV_le _ := by simp [emptyData]
  cE_le e := Fin.elim0 e
  arc_finite e := Fin.elim0 e
  kappa_feasible _ _ := by
    have htot : emptyData.piTotal = 2 := by decide
    have hkap : emptyData.κ = 1 := by simp [κ, emptyData]
    rw [htot, hkap]
    simp only [emptyData]
    norm_num

end DirectedSpectralData

/-- Valid inputs for spectral optimization (`TSpectralSolve`), with size
`(n + m + 1) · (U / eps + 1)⁷`. -/
abbrev SpectralSolveInput := {d : DirectedSpectralData // d.Valid}

noncomputable instance : PublicInput SpectralSolveInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (DirectedSpectralData.sections_injective h)
  witness := ⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩
  R x := x.1.R
  size x := (x.1.n + x.1.m + 1) * (x.1.U / x.1.eps + 1) ^ 7

/-- Acceptance predicate for spectral optimization (`TSpectralSolve`): returns a rational estimate
`γHat` and a centred nonzero rational embedding `fTilde` whose normalization `f` is
`(8 κ_eff / (ε / 32))`-balanced with `embedCost G c f ≤ γHat ≤ (1 + ε) γ + δ`. -/
def SpectralSolveInput.accepts (x : SpectralSolveInput) (y : Output) : Prop :=
  let d := x.1
  let h := x.2
  let G := d.toDigraph
  let π := d.toMeasure h
  let c := d.toCapacities h
  let k := Output.embedDim y
  let fTilde : Fin d.n → Fin k → ℝ := Output.embedding y
  let f : Fin d.n → Fin k → ℝ := normalizeEmbed π fTilde
  0 < y.2.1 ∧ 2 ≤ y.2.2.1.length ∧ 1 ≤ k ∧ y.2.2.2.length = d.n * k ∧
    IsCentred π fTilde ∧ 0 < normSq π fTilde ∧
    IsBalanced π (8 * d.effKappa / (d.ε / 32)) f ∧
    embedCost G c f ≤ Output.gammaHat y ∧
    Output.gammaHat y ≤ (1 + d.ε) * d.targetGamma h + d.δ

/-- **Spectral optimization (`TSpectralSolve`)**: computes a `(1 + ε)`-approximate estimate of
`γ_κ(G, π, c)` together with a witnessing `(8 κ / (ε / 32))`-balanced embedding in
`Õ((n + m) / ε⁷)` Monte Carlo word-RAM time. -/
def TSpectralSolve (a : ℕ) : Prop :=
  SolvesNearLinearMC SpectralSolveInput SpectralSolveInput.accepts a

/-! ## Input Family 2: `DirectedCutData` and `DirectedCutInput` -/

/-- Rational input data for near-linear directed spectral cuts (`TDirectedSpectralCut`): identical
to `DirectedSpectralData` without an `ε` parameter (running internally at constant `ε = 1/2`),
yielding genuine near-linear `Õ(n + m)` word-RAM time. -/
structure DirectedCutData where
  n : ℕ
  m : ℕ
  U : ℕ
  delta : ℕ
  kappaNum : ℕ
  kappaDen : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  piNum : Fin n → ℕ
  cVNum : Fin n → ℕ
  cENum : Fin m → ℕ

namespace DirectedCutData
variable (d : DirectedCutData)

/-- Underlying directed multigraph `G`. -/
def toDigraph : Digraph d.n d.m := ⟨d.tail, d.head⟩

/-- Total unnormalized vertex weight `∑_v piNum v`. -/
def piTotal : ℕ := ∑ v : Fin d.n, d.piNum v

/-- Additive accuracy `δ = delta / U`. -/
noncomputable def δ : ℝ := (d.delta : ℝ) / d.U

/-- Finite balance ratio `κ = kappaNum / kappaDen` (used when `kappaNum ≠ 0`). -/
noncomputable def κ : ℝ := (d.kappaNum : ℝ) / d.kappaDen

/-- Public scale `R ≥ 4`, linear in `n, m, U`. -/
def R : ℕ := 2 * (2 + d.n + d.m + d.U)

/-- Lift a `DirectedCutData` to `DirectedSpectralData` with accuracy parameter `eps`. -/
def toSpectralData (eps : ℕ) : DirectedSpectralData :=
  ⟨d.n, d.m, d.U, eps, d.delta, d.kappaNum, d.kappaDen,
    d.tail, d.head, d.piNum, d.cVNum, d.cENum⟩

/-- Validity predicate for `DirectedCutData`. -/
structure Valid : Prop where
  n_ge_two : 2 ≤ d.n
  U_pos : 1 ≤ d.U
  delta_pos : 1 ≤ d.delta
  delta_le : d.delta ≤ d.U
  kappaDen_pos : 1 ≤ d.kappaDen
  kappaDen_le : d.kappaDen ≤ d.U
  kappaNum_le : d.kappaNum ≤ d.U ^ 2
  kappa_ge_one : d.kappaNum ≠ 0 → d.kappaDen ≤ d.kappaNum
  pi_pos : ∀ v, 1 ≤ d.piNum v
  pi_le : ∀ v, d.piNum v ≤ d.U ^ 2
  cV_le : ∀ v, d.cVNum v ≤ d.U ^ 2
  cE_le : ∀ e, d.cENum e ≤ d.U ^ 2
  arc_finite : ∀ e, d.cVNum (d.head e) ≠ 0 ∨ d.cENum e ≠ 0
  kappa_feasible : d.kappaNum ≠ 0 →
    ∀ v : Fin d.n, (d.piNum v : ℝ) / (d.piTotal : ℝ) ≤ d.κ / (1 + d.κ)

theorem Valid.toSpectralData_valid {d : DirectedCutData} (h : d.Valid) {eps : ℕ}
    (he1 : 1 ≤ eps) (he2 : eps ≤ d.U) :
    (d.toSpectralData eps).Valid where
  n_ge_two := h.n_ge_two
  U_pos := h.U_pos
  eps_pos := he1
  eps_le := he2
  delta_pos := h.delta_pos
  delta_le := h.delta_le
  kappaDen_pos := h.kappaDen_pos
  kappaDen_le := h.kappaDen_le
  kappaNum_le := h.kappaNum_le
  kappa_ge_one := h.kappa_ge_one
  pi_pos := h.pi_pos
  pi_le := h.pi_le
  cV_le := h.cV_le
  cE_le := h.cE_le
  arc_finite := h.arc_finite
  kappa_feasible := h.kappa_feasible

theorem Valid.piTotal_pos {d : DirectedCutData} (h : d.Valid) : 0 < d.piTotal :=
  (h.toSpectralData_valid h.U_pos le_rfl).piTotal_pos

theorem Valid.U_pos_real {d : DirectedCutData} (h : d.Valid) : (0 : ℝ) < d.U := by
  exact_mod_cast h.U_pos

theorem Valid.delta_pos_real {d : DirectedCutData} (h : d.Valid) : 0 < d.δ :=
  div_pos (by exact_mod_cast h.delta_pos) h.U_pos_real

/-- Normalized probability measure `π(v) = piNum v / ∑ u, piNum u`. -/
noncomputable def toMeasure (h : d.Valid) : ProbMeasure d.n :=
  (d.toSpectralData d.U).toMeasure (h.toSpectralData_valid h.U_pos le_rfl)

/-- Vertex and arc capacities `c : V ∪ E → (0, ∞]`. -/
noncomputable def toCapacities (h : d.Valid) : Capacities d.toDigraph :=
  (d.toSpectralData d.U).toCapacities (h.toSpectralData_valid h.U_pos le_rfl)

/-- Effective finite balance bound: `d.κ` if `kappaNum ≠ 0`, else `d.piTotal`. -/
noncomputable def effKappa : ℝ :=
  if d.kappaNum = 0 then (d.piTotal : ℝ) else d.κ

theorem Valid.effKappa_ge_one {d : DirectedCutData} (h : d.Valid) : 1 ≤ d.effKappa :=
  (h.toSpectralData_valid h.U_pos le_rfl).effKappa_ge_one

/-- Target optimization value: `γ_∞(G, π, c)` if `kappaNum = 0`, else `γ_κ(G, π, c)`. -/
noncomputable def targetGamma (h : d.Valid) : ℝ :=
  if d.kappaNum = 0 then
    gammaInfty d.toDigraph (d.toMeasure h) (d.toCapacities h)
  else
    gammaKappa d.toDigraph (d.toMeasure h) (d.toCapacities h) d.κ

theorem Valid.targetGamma_nonneg {d : DirectedCutData} (h : d.Valid) : 0 ≤ d.targetGamma h := by
  unfold targetGamma
  split_ifs
  · exact gammaInfty_nonneg _ _ _
  · exact gammaKappa_nonneg _ _ _ _

/-- Pure table encoding into `List (List (List ℕ))`: header, arc table, vertex table. -/
def sections : List (List (List ℕ)) :=
  [[[d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen]],
   List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cENum e],
   List.ofFn fun v => [d.piNum v, d.cVNum v]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, U, delta, kN, kD, t, hd, piN, cVN, cEN⟩
    ⟨n', m', U', delta', kN', kD', t', hd', piN', cVN', cEN'⟩ h
  simp only [sections, List.cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, he, hv⟩ := h
  have he := List.ofFn_injective he
  have hv := List.ofFn_injective hv
  have ht : t = t' := funext fun e => Fin.ext (by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hhd : hd = hd' := funext fun e => Fin.ext (by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.2.1)
  have hcE : cEN = cEN' := funext fun e => by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  have hpi : piN = piN' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.1
  have hcV : cVN = cVN' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.2
  subst ht hhd hcE hpi hcV
  rfl

/-- Canonical minimal valid witness (`n = 2, m = 0, U = 1, κ = 1`). -/
def emptyData : DirectedCutData :=
  ⟨2, 0, 1, 1, 1, 1, Fin.elim0, Fin.elim0, fun _ => 1, fun _ => 1, Fin.elim0⟩

theorem emptyData_valid : emptyData.Valid where
  n_ge_two := le_rfl
  U_pos := le_rfl
  delta_pos := le_rfl
  delta_le := le_rfl
  kappaDen_pos := le_rfl
  kappaDen_le := le_rfl
  kappaNum_le := by decide
  kappa_ge_one _ := le_rfl
  pi_pos _ := le_rfl
  pi_le _ := by simp [emptyData]
  cV_le _ := by simp [emptyData]
  cE_le e := Fin.elim0 e
  arc_finite e := Fin.elim0 e
  kappa_feasible _ _ := by
    have htot : emptyData.piTotal = 2 := by decide
    have hkap : emptyData.κ = 1 := by simp [κ, emptyData]
    rw [htot, hkap]
    simp only [emptyData]
    norm_num

end DirectedCutData

/-- Valid inputs for near-linear directed spectral cuts (`TDirectedSpectralCut`), with linear
size `n + m + 1`. -/
abbrev DirectedCutInput := {d : DirectedCutData // d.Valid}

noncomputable instance : PublicInput DirectedCutInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (DirectedCutData.sections_injective h)
  witness := ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩
  R x := x.1.R
  size x := x.1.n + x.1.m + 1

/-- Explicit balance constant for `TDirectedSpectralCut` (`65536 * 512 = 2²⁵`), matching the
composition of `TSpectralSolve` at `ε = 1/2` (`512 κ`-balanced embedding) with `TSpectralRound`
(`1 / (65536 κ')`). -/
def cutBalanceConst : ℝ := 33554432

/-- Explicit expansion constant for `TDirectedSpectralCut` (`2048 > 896 √(3/2) + 64`). -/
def cutExpansionConst : ℝ := 2048

/-- Acceptance predicate for `TDirectedSpectralCut`: returns a cut indicator of
length `n` whose decoded cut `S = Output.cutSet y` satisfies
`min(π(S), π(Sᶜ)) ≥ 1 / (cutBalanceConst · κ_eff)` and
`expansion G π c S ≤ cutExpansionConst · √(γ · M_{c/π} · Ξ_π(Γ_c)) + cutExpansionConst · δ`. -/
def DirectedCutInput.accepts (x : DirectedCutInput) (y : Output) : Prop :=
  let d := x.1
  let h := x.2
  let G := d.toDigraph
  let π := d.toMeasure h
  let c := d.toCapacities h
  let S : Finset (Fin d.n) := Output.cutSet y
  y.2.2.1.length = d.n ∧
    1 / (cutBalanceConst * d.effKappa) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    expansion G π c S ≤
      cutExpansionConst * Real.sqrt (d.targetGamma h * capRatioMax G π c *
        ballEntropyProfile π (shadowGraph G c)) + cutExpansionConst * d.δ

/-- **Near-linear directed spectral cut (`TDirectedSpectralCut`)**: finds a balanced directed cut
competing with `√(γ_κ(G, π, c) · M_{c/π} · Ξ_π(Γ_c))` in genuine near-linear `Õ(n + m)` Monte
Carlo word-RAM time. -/
def TDirectedSpectralCut (a : ℕ) : Prop :=
  SolvesNearLinearMC DirectedCutInput DirectedCutInput.accepts a

/-! ## Input Family 3: `SpectralRoundData` and `SpectralRoundInput` -/

/-- Rational input data for spectral rounding (`TSpectralRound`): a directed cut instance
`(G, π, c, κ, δ)` together with a `k`-dimensional rational embedding
`f v j = (embedPos v j - embedNeg v j) / embedDen`. -/
structure SpectralRoundData extends DirectedCutData where
  k : ℕ
  embedDen : ℕ
  embedPos : Fin n → Fin k → ℕ
  embedNeg : Fin n → Fin k → ℕ

namespace SpectralRoundData
variable (d : SpectralRoundData)

/-- Public scale `R ≥ 4`, linear in `n, m, k, U`. -/
def R : ℕ := 2 * (2 + d.n + d.m + d.k + d.U)

/-- Real-valued embedding `f v j = (embedPos v j - embedNeg v j) / embedDen`. -/
noncomputable def toEmbedding : Fin d.n → Fin d.k → ℝ :=
  fun v j => ((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ)) / d.embedDen

/-- Validity predicate for `SpectralRoundData`. -/
structure Valid : Prop where
  base : d.toDirectedCutData.Valid
  k_pos : 1 ≤ d.k
  k_le : d.k ≤ d.U
  embedDen_pos : 1 ≤ d.embedDen
  embedDen_le : d.embedDen ≤ d.U
  embedPos_le : ∀ v j, d.embedPos v j ≤ d.U ^ 2
  embedNeg_le : ∀ v j, d.embedNeg v j ≤ d.U ^ 2
  centred_int : ∀ j : Fin d.k,
    ∑ v : Fin d.n, (d.piNum v : ℤ) * ((d.embedPos v j : ℤ) - (d.embedNeg v j : ℤ)) = 0
  nonzero : 0 < normSq (d.toDirectedCutData.toMeasure base) d.toEmbedding
  balanced : ∀ v : Fin d.n,
    vecNormSq (d.toEmbedding v) /
        normSq (d.toDirectedCutData.toMeasure base) d.toEmbedding ≤
      d.toDirectedCutData.effKappa

theorem Valid.isCentred {d : SpectralRoundData} (h : d.Valid) :
    IsCentred (d.toDirectedCutData.toMeasure h.base) d.toEmbedding := by
  intro j
  have hcast :
      (∑ v : Fin d.n,
        (d.piNum v : ℝ) * ((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ))) = 0 := by
    have hz := congrArg (Int.cast (R := ℝ)) (h.centred_int j)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub] using hz
  have hsum :
      ∑ v : Fin d.n, (d.toDirectedCutData.toMeasure h.base) v * d.toEmbedding v j =
        (∑ v : Fin d.n, (d.piNum v : ℝ) * ((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ))) /
          ((d.toDirectedCutData.piTotal : ℝ) * d.embedDen) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    change ((d.piNum v : ℝ) / (d.toDirectedCutData.piTotal : ℝ)) *
        (((d.embedPos v j : ℝ) - (d.embedNeg v j : ℝ)) / d.embedDen) = _
    ring
  rw [hsum, hcast, zero_div]

/-- Pure table encoding into `List (List (List ℕ))`: base sections followed by `(k, embedDen)`
and the positive/negative numerator matrices. -/
def sections : List (List (List ℕ)) :=
  d.toDirectedCutData.sections ++
    [[[d.k, d.embedDen]],
     List.ofFn fun v => List.ofFn fun j => d.embedPos v j,
     List.ofFn fun v => List.ofFn fun j => d.embedNeg v j]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨b, k, den, pos, neg⟩ ⟨b', k', den', pos', neg'⟩ h
  have hlen : b.sections.length = b'.sections.length := rfl
  obtain ⟨hb_sec, hrest⟩ := List.append_inj h hlen
  have hb : b = b' := DirectedCutData.sections_injective hb_sec
  subst hb
  simp only [List.cons.injEq, and_true] at hrest
  obtain ⟨⟨rfl, rfl⟩, hpos, hneg⟩ := hrest
  have hpos_v := List.ofFn_injective hpos
  have hneg_v := List.ofFn_injective hneg
  have hpos_eq : pos = pos' := funext fun v => List.ofFn_injective (congrFun hpos_v v)
  have hneg_eq : neg = neg' := funext fun v => List.ofFn_injective (congrFun hneg_v v)
  subst hpos_eq hneg_eq
  rfl

/-- Canonical minimal valid witness (`n = 2, m = 0, k = 1`, embedding `f(0) = 1, f(1) = -1`). -/
def emptyData : SpectralRoundData where
  toDirectedCutData := DirectedCutData.emptyData
  k := 1
  embedDen := 1
  embedPos v _ := if v.val = 0 then 1 else 0
  embedNeg v _ := if v.val = 0 then 0 else 1

private theorem emptyData_normSq :
    normSq (emptyData.toDirectedCutData.toMeasure DirectedCutData.emptyData_valid)
      emptyData.toEmbedding = 1 := by
  unfold normSq vecNormSq toEmbedding
  dsimp only [DirectedCutData.toMeasure, DirectedSpectralData.toMeasure,
    DirectedSpectralData.piTotal, emptyData, DirectedCutData.emptyData,
    DirectedCutData.toSpectralData]
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  norm_num

theorem emptyData_valid : emptyData.Valid where
  base := DirectedCutData.emptyData_valid
  k_pos := le_rfl
  k_le := le_rfl
  embedDen_pos := le_rfl
  embedDen_le := le_rfl
  embedPos_le v _ := by dsimp only [emptyData]; split_ifs <;> decide
  embedNeg_le v _ := by dsimp only [emptyData]; split_ifs <;> decide
  centred_int j := by
    fin_cases j
    decide
  nonzero := by
    rw [emptyData_normSq]
    norm_num
  balanced v := by
    have hvec : vecNormSq (emptyData.toEmbedding v) = 1 := by
      unfold vecNormSq toEmbedding
      dsimp only [emptyData]
      erw [Fin.sum_univ_one]
      fin_cases v <;> norm_num
    have heff : emptyData.toDirectedCutData.effKappa = 1 := by
      simp [DirectedCutData.effKappa, DirectedCutData.κ, emptyData, DirectedCutData.emptyData]
    rw [emptyData_normSq, hvec, heff]
    norm_num

end SpectralRoundData

/-- Valid inputs for spectral rounding (`TSpectralRound`), with size `(n + m + 1) · (k + 1)`. -/
abbrev SpectralRoundInput := {d : SpectralRoundData // d.Valid}

noncomputable instance : PublicInput SpectralRoundInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (SpectralRoundData.sections_injective h)
  witness := ⟨SpectralRoundData.emptyData, SpectralRoundData.emptyData_valid⟩
  R x := x.1.R
  size x := (x.1.n + x.1.m + 1) * (x.1.k + 1)

/-- Acceptance predicate for spectral rounding (`TSpectralRound`): returns a cut indicator of
length `n` whose decoded cut `S = Output.cutSet y` satisfies
`1 / (65536 κ_eff) ≤ min(π(S), π(Sᶜ))` and
`expansion G π c S ≤ 896 √(embedCost G c (normalize f) · M_{c/π} · Ξ_π(Γ_c)) + 64 δ`. -/
def SpectralRoundInput.accepts (x : SpectralRoundInput) (y : Output) : Prop :=
  let d := x.1
  let h := x.2
  let G := d.toDirectedCutData.toDigraph
  let π := d.toDirectedCutData.toMeasure h.base
  let c := d.toDirectedCutData.toCapacities h.base
  let f := normalizeEmbed π d.toEmbedding
  let S : Finset (Fin d.n) := Output.cutSet y
  y.2.2.1.length = d.n ∧
    1 / (65536 * d.toDirectedCutData.effKappa) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    expansion G π c S ≤
      896 * Real.sqrt (embedCost G c f * capRatioMax G π c *
        ballEntropyProfile π (shadowGraph G c)) + 64 * d.toDirectedCutData.δ

/-- **Spectral rounding (`TSpectralRound`)**: rounds any centred `k`-dimensional rational
embedding into a balanced directed cut in `Õ((n + m) · k)` Monte Carlo word-RAM time. -/
def TSpectralRound (a : ℕ) : Prop :=
  SolvesNearLinearMC SpectralRoundInput SpectralRoundInput.accepts a

/-! ## Direct Mathematical Corollaries of `TDirectedSpectralCut` -/

/-- **Balanced expansion comparison (pointwise)**: when `κ = 1/α` (`0 < α`) and an `α`-balanced
cut exists, any output accepted by `DirectedCutInput.accepts` has balance `≥ α / cutBalanceConst`
and expansion `≤ 2 · cutExpansionConst · √(balancedExpansion α · M_{c/π} · Ξ_π(Γ_c)) +
cutExpansionConst · δ`. -/
theorem DirectedCutInput.accepts_vs_balancedExpansion (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) {α : ℝ} (hα : 0 < α)
    (hk : x.1.kappaNum ≠ 0) (hκα : x.1.κ = 1 / α)
    (hex : ∃ S₀ : Finset (Fin x.1.n),
      α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let c := x.1.toCapacities x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤
        2 * cutExpansionConst *
          Real.sqrt (balancedExpansion α G π c * capRatioMax G π c *
            ballEntropyProfile π (shadowGraph G c)) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨_, hbal, hexp⟩ := hacc
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set c := x.1.toCapacities x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have heff : x.1.effKappa = 1 / α := by simp [DirectedCutData.effKappa, hk, hκα]
  have htar : x.1.targetGamma x.2 = gammaKappa G π c (1 / α) := by
    simp [DirectedCutData.targetGamma, hk, hκα, G, π, c]
  rw [heff] at hbal
  rw [htar] at hexp
  constructor
  · have hrew : 1 / (cutBalanceConst * (1 / α)) = α / cutBalanceConst := by
      have hc0 : cutBalanceConst ≠ 0 := by norm_num [cutBalanceConst]
      field_simp [hc0, ne_of_gt hα]
    linarith
  · have hgam := gammaKappa_le_four_balancedExpansion G π c hα hex
    have hM_nn : 0 ≤ capRatioMax G π c := capRatioMax_nonneg G π c
    have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G c) :=
      le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π (shadowGraph G c)))
    have hprod :
        gammaKappa G π c (1 / α) * capRatioMax G π c *
            ballEntropyProfile π (shadowGraph G c) ≤
          4 * (balancedExpansion α G π c * capRatioMax G π c *
            ballEntropyProfile π (shadowGraph G c)) := by
      have h1 : gammaKappa G π c (1 / α) * capRatioMax G π c ≤
          (4 * balancedExpansion α G π c) * capRatioMax G π c :=
        mul_le_mul_of_nonneg_right hgam hM_nn
      have h2 := mul_le_mul_of_nonneg_right h1 hXi_nn
      linarith
    have hsqrt :
        Real.sqrt (gammaKappa G π c (1 / α) * capRatioMax G π c *
            ballEntropyProfile π (shadowGraph G c)) ≤
          2 * Real.sqrt (balancedExpansion α G π c * capRatioMax G π c *
            ballEntropyProfile π (shadowGraph G c)) := by
      calc
        Real.sqrt (gammaKappa G π c (1 / α) * capRatioMax G π c *
              ballEntropyProfile π (shadowGraph G c))
            ≤ Real.sqrt (4 * (balancedExpansion α G π c * capRatioMax G π c *
                ballEntropyProfile π (shadowGraph G c))) := Real.sqrt_le_sqrt hprod
        _ = 2 * Real.sqrt (balancedExpansion α G π c * capRatioMax G π c *
              ballEntropyProfile π (shadowGraph G c)) := sqrt_four_mul _
    have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
    nlinarith

/-- **Balanced expansion comparison (`tDirectedSpectralCut_vs_balancedExpansion`)**: word-RAM
comparison against `balancedExpansion α` for `TDirectedSpectralCut`. -/
theorem tDirectedSpectralCut_vs_balancedExpansion (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {α : ℝ}, 0 < α → x.1.kappaNum ≠ 0 → x.1.κ = 1 / α →
        (∃ S₀ : Finset (Fin x.1.n),
          α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) →
        α / cutBalanceConst ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          expansion x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (Output.cutSet y) ≤
            2 * cutExpansionConst *
              Real.sqrt (balancedExpansion α x.1.toDigraph (x.1.toMeasure x.2)
                (x.1.toCapacities x.2) *
                capRatioMax x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) *
                ballEntropyProfile (x.1.toMeasure x.2)
                  (shadowGraph x.1.toDigraph (x.1.toCapacities x.2))) +
              cutExpansionConst * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_α} hα hk hκα hex =>
    DirectedCutInput.accepts_vs_balancedExpansion x y hacc hα hk hκα hex⟩)

/-- **Directed edge conductance (pointwise)**: when `(π, c)` is a directed edge
conductance instance (`c_V = ∞`, `c_E = ω / vol_ω`, `π = d_ω / vol_ω`), we have
`Ξ_π(Γ_c) = 1/2 + ln 2 = O(1)` and `M_{c/π} ≤ 1`, giving `O(√(balancedExpansion α))` with
no `log(1 / φ⃗)` factor. -/
theorem DirectedCutInput.accepts_edgeConductance (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {ω : Fin x.1.m → ℝ} (hω : ∀ e, 0 < ω e)
    (hdeg : ∀ v, 0 < weightedDeg x.1.toDigraph ω v)
    (hπ : x.1.toMeasure x.2 =
      edgeMeasure x.1.toDigraph ω (by have := x.2.n_ge_two; omega) hdeg)
    (hc : x.1.toCapacities x.2 =
      edgeCapacities x.1.toDigraph ω (by have := x.2.n_ge_two; omega) hω hdeg)
    {α : ℝ} (hα : 0 < α) (hk : x.1.kappaNum ≠ 0) (hκα : x.1.κ = 1 / α)
    (hex : ∃ S₀ : Finset (Fin x.1.n),
      α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let c := x.1.toCapacities x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedEdgeConductance G ω S ≤
        2 * cutExpansionConst *
          Real.sqrt (balancedExpansion α G π c * (1 / 2 + Real.log 2)) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  have hn0 : 0 < x.1.n := by have := x.2.n_ge_two; omega
  obtain ⟨hbal, hexp⟩ :=
    DirectedCutInput.accepts_vs_balancedExpansion x y hacc hα hk hκα hex
  refine ⟨hbal, ?_⟩
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set c := x.1.toCapacities x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hexp_eq : expansion G π c S = directedEdgeConductance G ω S := by
    rw [hπ, hc]
    exact expansion_edgeCapacities G ω hn0 hω hdeg S
  have hM_le : capRatioMax G π c ≤ 1 := by
    rw [hπ, hc]
    exact capRatioMax_edgeCapacities_le_one G ω hn0 hω hdeg
  have hXi_eq : ballEntropyProfile π (shadowGraph G c) = 1 / 2 + Real.log 2 := by
    rw [hπ, hc]
    exact ballEntropyProfile_shadowGraph_edgeCapacities G ω hn0 hω hdeg
  have hbal_nn : 0 ≤ balancedExpansion α G π c := by
    obtain ⟨S₀, hS₀, hS₀c⟩ := hex
    unfold balancedExpansion
    refine le_csInf ⟨expansion G π c S₀, S₀, hS₀, hS₀c, rfl⟩ ?_
    rintro r ⟨S', _, _, rfl⟩
    exact expansion_nonneg G π c S'
  have hXi_nn : 0 ≤ (1 / 2 + Real.log 2 : ℝ) := by
    rw [← hXi_eq]
    exact le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π _))
  rw [hexp_eq, hXi_eq] at hexp
  have hsqrt :
      Real.sqrt (balancedExpansion α G π c * capRatioMax G π c * (1 / 2 + Real.log 2)) ≤
        Real.sqrt (balancedExpansion α G π c * (1 / 2 + Real.log 2)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hbal_nn hM_le) hXi_nn)
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  nlinarith

/-- **Directed edge conductance (`tDirectedSpectralCut_edgeConductance`)**: word-RAM version for
directed edge conductance (`O(√(balancedExpansion α))` with constant factor, no `log(1 / φ⃗)`). -/
theorem tDirectedSpectralCut_edgeConductance (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {ω : Fin x.1.m → ℝ} (hω : ∀ e, 0 < ω e)
        (hdeg : ∀ v, 0 < weightedDeg x.1.toDigraph ω v),
        x.1.toMeasure x.2 =
          edgeMeasure x.1.toDigraph ω (by have := x.2.n_ge_two; omega) hdeg →
        x.1.toCapacities x.2 =
          edgeCapacities x.1.toDigraph ω (by have := x.2.n_ge_two; omega) hω hdeg →
        ∀ {α : ℝ}, 0 < α → x.1.kappaNum ≠ 0 → x.1.κ = 1 / α →
          (∃ S₀ : Finset (Fin x.1.n),
            α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) →
          α / cutBalanceConst ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedEdgeConductance x.1.toDigraph ω (Output.cutSet y) ≤
              2 * cutExpansionConst *
                Real.sqrt (balancedExpansion α x.1.toDigraph (x.1.toMeasure x.2)
                  (x.1.toCapacities x.2) * (1 / 2 + Real.log 2)) +
                cutExpansionConst * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_ω} hω hdeg hπ hc {_α} hα hk hκα hex =>
    DirectedCutInput.accepts_edgeConductance x y hacc hω hdeg hπ hc hα hk hκα hex⟩)

/-- **Corollary (Undirected Hereditary `λ₂*` Transfer, pointwise)**: for a bidirected simple
graph `Γ` with vertex capacities `c_V = π, c_E = ∞`, `max_v π(v) ≤ 1/2`, and `κ = 5/3`,
any hereditary reweighted-eigenvalue upper bound `λ₂*(Γ[U], μ) ≤ lam` implies
`γ_{5/3}(G, π, c) ≤ 4 · lam` (via unbalanced-to-balanced transfer and `γ_∞ = 2 λ₂*`), so every
output accepted by `DirectedCutInput.accepts` is a constant-fraction balanced vertex separator with
`min(π(S), π(Sᶜ)) ≥ 3 / (5 · cutBalanceConst)` and
`directedVertexExpansion G π S ≤ 2 · cutExpansionConst · √(lam · Ξ_π(Γ_c)) +
cutExpansionConst · δ`. -/
theorem DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hpi : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 2)
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ lam) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2 * cutExpansionConst *
          Real.sqrt (lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨_, hbal, hexp⟩ := hacc
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have heff : x.1.effKappa = 5 / 3 := by simp [DirectedCutData.effKappa, hk, hκ]
  have htar : x.1.targetGamma x.2 = gammaKappa G π (vertexCapacities G π) (5 / 3) := by
    simp [DirectedCutData.targetGamma, hk, hκ, hc, G, π]
  rw [heff] at hbal
  rw [htar] at hexp
  constructor
  · have hrew : 1 / (cutBalanceConst * (5 / 3 : ℝ)) = 3 / (5 * cutBalanceConst) := by
      unfold cutBalanceConst
      norm_num
    linarith
  · -- Step 1: Transfer hereditary `λ₂* ≤ lam` to `γ_{5/3}(G, π, vertexCapacities G π) ≤ 4 lam`.
    have hhered_gam : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
        (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
        gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
          (vertexCostCapacities _
            (fun i => π (ι i) * μ i / π (ι i))
            (fun i => div_pos (mul_pos (π.pos (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ 2 * lam := by
      intro k ι μ hμ
      have hcap_eq :
          vertexCostCapacities (bidirectedDigraph (Γ.comap ι))
            (fun i => π (ι i) * μ i / π (ι i))
            (fun i => div_pos (mul_pos (π.pos (ι i)) (μ.pos i)) (π.pos (ι i))) =
          vertexCapacities (bidirectedDigraph (Γ.comap ι)) μ := by
        apply capacities_ext
        · funext i
          simp only [vertexCostCapacities, vertexCapacities]
          congr 1
          exact mul_div_cancel_left₀ _ (ne_of_gt (π.pos (ι i)))
        · rfl
      rw [hcap_eq,
        gammaInfty_eq_two_lambda2Star (isBidirectedOf_bidirectedDigraph (Γ.comap ι)) μ]
      linarith [hhered k ι μ hμ]
    have hgam_le : gammaKappa G π (vertexCapacities G π) (5 / 3) ≤ 4 * lam := by
      have htr := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi π.pos
        (by linarith : 0 ≤ 2 * lam) hhered_gam
      change gammaKappa G π (vertexCapacities G π) (5 / 3) ≤ 2 * (2 * lam) at htr
      linarith
    -- Step 2: Combine with `M_{c/π} ≤ 1` and `expansion_vertexCapacities`.
    have hM_le : capRatioMax G π (vertexCapacities G π) ≤ 1 :=
      capRatioMax_vertexCapacities_le_one G π
    have hM_nn : 0 ≤ capRatioMax G π (vertexCapacities G π) :=
      capRatioMax_nonneg G π (vertexCapacities G π)
    have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) :=
      le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π _))
    have hprod :
        gammaKappa G π (vertexCapacities G π) (5 / 3) *
            capRatioMax G π (vertexCapacities G π) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
          4 * (lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
      have h1 : gammaKappa G π (vertexCapacities G π) (5 / 3) *
          capRatioMax G π (vertexCapacities G π) ≤ 4 * lam := by
        calc
          gammaKappa G π (vertexCapacities G π) (5 / 3) *
              capRatioMax G π (vertexCapacities G π)
              ≤ (4 * lam) * capRatioMax G π (vertexCapacities G π) :=
                mul_le_mul_of_nonneg_right hgam_le hM_nn
          _ ≤ 4 * lam := mul_le_of_le_one_right (by linarith) hM_le
      have h2 := mul_le_mul_of_nonneg_right h1 hXi_nn
      linarith
    have hsqrt :
        Real.sqrt (gammaKappa G π (vertexCapacities G π) (5 / 3) *
            capRatioMax G π (vertexCapacities G π) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
          2 * Real.sqrt (lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
      calc
        Real.sqrt (gammaKappa G π (vertexCapacities G π) (5 / 3) *
              capRatioMax G π (vertexCapacities G π) *
              ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
            ≤ Real.sqrt (4 * (lam * ballEntropyProfile π
                (shadowGraph G (vertexCapacities G π)))) := Real.sqrt_le_sqrt hprod
        _ = 2 * Real.sqrt (lam * ballEntropyProfile π
              (shadowGraph G (vertexCapacities G π))) := sqrt_four_mul _
    have hexp' : directedVertexExpansion G π S ≤
        cutExpansionConst *
          Real.sqrt (gammaKappa G π (vertexCapacities G π) (5 / 3) *
            capRatioMax G π (vertexCapacities G π) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
          cutExpansionConst * x.1.δ := by
      rw [← expansion_vertexCapacities G π S]
      rw [hc] at hexp
      exact hexp
    have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
    nlinarith

/-- **Corollary (`tDirectedSpectralCut_undirected_of_hereditary_lambda2Star`)**:
word-RAM bridge from any formalized hereditary `lambda2Star` upper bound (e.g., bounded-genus
or minor-free bounds in `eigen-formal`) directly to a constant-fraction balanced vertex
separator in `Õ(n + m)` time. -/
theorem tDirectedSpectralCut_undirected_of_hereditary_lambda2Star (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {lam : ℝ}, 0 ≤ lam →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤ lam) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2 * cutExpansionConst *
                Real.sqrt (lam * ballEntropyProfile (x.1.toMeasure x.2)
                  (shadowGraph x.1.toDigraph
                    (vertexCapacities x.1.toDigraph (x.1.toMeasure x.2)))) +
                cutExpansionConst * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_Γ} hbi hc hpi hk hκ {_lam} hlam hhered =>
    DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
      x y hacc hbi hc hpi hk hκ hlam hhered⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Word
