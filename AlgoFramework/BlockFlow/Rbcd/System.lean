import BlockFlow.Gen.Breg

/-!
# The regularized saddle system and one step of the block method (paper §4–§5), task R1

Abstract and flow-free. Prices are indexed by `Fin p`. Primal coordinates `Fin N` are
grouped into blocks `Fin q` by `blk`. The data:
* `M : Fin N → Fin p → ℝ` with absolute column sums `≤ 1`;
* `g : Fin p → ℝ`, `µ ∈ (0, 1]`;
* `F : (Fin N → ℝ) → Fin N → ℝ`, block-local (coordinate `c` of `F r` reads only the
  block of `c`) and monotone on the domain `Dom = {r | ∀ c, lo c < r c}` (`lo < 0`).

The system is paper Eq. (5):
`g + Mᵀ r + µ H(v) = 0` (price rows) and `F(r) − M v + µ H(r) = 0` (primal rows).

Definitions only (PLAN D10). Existence of solutions of Eq. (5) and Eq. (6) is proved for
the concrete system in the P layer; theorems here take them as hypotheses.

Frozen (manager-written).
-/

namespace BlockFlow.Rbcd

open BlockFlow Finset

/-- The abstract regularized saddle system of paper §4. -/
structure SaddleSystem where
  N : ℕ
  p : ℕ
  q : ℕ
  blk : Fin N → Fin q
  M : Fin N → Fin p → ℝ
  g : Fin p → ℝ
  mu : ℝ
  F : (Fin N → ℝ) → Fin N → ℝ
  lo : Fin N → ℝ
  mu_pos : 0 < mu
  mu_le_one : mu ≤ 1
  col_sum : ∀ j, ∑ c, |M c j| ≤ 1
  lo_neg : ∀ c, lo c < 0
  F_local : ∀ r r' c, (∀ c', blk c' = blk c → r c' = r' c') → F r c = F r' c
  F_mono : ∀ r r', (∀ c, lo c < r c) → (∀ c, lo c < r' c) →
    0 ≤ ∑ c, (F r c - F r' c) * (r c - r' c)

namespace SaddleSystem

variable (S : SaddleSystem)

/-- The open domain `{r | ∀ c, lo c < r c}`. -/
def Dom (r : Fin S.N → ℝ) : Prop := ∀ c, S.lo c < r c

/-- `Mᵀ r`. -/
def MT (r : Fin S.N → ℝ) (j : Fin S.p) : ℝ := ∑ c, S.M c j * r c

/-- `M v`. -/
def Mv (v : Fin S.p → ℝ) (c : Fin S.N) : ℝ := ∑ j, S.M c j * v j

/-- Paper Eq. (5), price rows: `g + Mᵀ r + µ H(v)`. -/
noncomputable def priceResidual (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) : ℝ :=
  S.g j + S.MT r j + S.mu * H (v j)

/-- Paper Eq. (5), primal rows: `F(r) − M v + µ H(r)`. -/
noncomputable def primalResidual (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N) : ℝ :=
  S.F r c - S.Mv v c + S.mu * H (r c)

/-- A solution of paper Eq. (5) in the domain. -/
def IsSolution (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : Prop :=
  S.Dom r ∧ (∀ j, S.priceResidual r v j = 0) ∧ ∀ c, S.primalResidual r v c = 0

/-- `m_ij = ‖(M_i)_{:j}‖₁`: the part of column `j` in block `i`. -/
def mBlock (i : Fin S.q) (j : Fin S.p) : ℝ := ∑ c with S.blk c = i, |S.M c j|

/-- `a_j = 1 + |v_j|`. -/
def aCoef (v : Fin S.p → ℝ) (j : Fin S.p) : ℝ := 1 + |v j|

/-- `b_i = dim(r_i) + ‖r_i‖₁`. -/
def bCoef (r : Fin S.N → ℝ) (i : Fin S.q) : ℝ :=
  ((univ.filter fun c => S.blk c = i).card : ℝ) + ∑ c with S.blk c = i, |r c|

/-- Price rate `P_j = 200 (a_j + |g_j| + Σ_i m_ij b_i)` (paper §5). -/
def priceRate (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) : ℝ :=
  200 * (S.aCoef v j + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i)

/-- Block rate `R_i = 200 (b_i + ‖F_i(0)‖₁ + Σ_j m_ij a_j)` (paper §5). -/
def blockRate (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) : ℝ :=
  200 * (S.bCoef r i + (∑ c with S.blk c = i, |S.F 0 c|) + ∑ j, S.mBlock i j * S.aCoef v j)

/-- Total rate `W₀ = Σ_j P_j + Σ_i R_i`. -/
def totalRate (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : ℝ :=
  ∑ j, S.priceRate r v j + ∑ i, S.blockRate r v i

/-- The predicted price, `H(v̂_j) = H(v_j) − (g_j + (Mᵀr)_j + µH(v_j)) / P_j`. -/
noncomputable def predict (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) : ℝ :=
  Hinv (H (v j) - S.priceResidual r v j / S.priceRate r v j)

/-- Price step `j`: set `v_j ← v̂_j`. -/
noncomputable def priceStep (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  (r, Function.update v j (S.predict r v j))

/-- `r'` is an exact block-`i` response to state `(r, v)` (paper Eq. (6)): it agrees with
`r` off block `i`, lies in the domain, and on block `i`
`H(r'_c) + F(r')_c / R_i = H(r_c) + ((M v̂)_c − µ H(r_c)) / R_i`. -/
def IsBlockResponse (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q)
    (r' : Fin S.N → ℝ) : Prop :=
  S.Dom r' ∧ (∀ c, S.blk c ≠ i → r' c = r c) ∧
    ∀ c, S.blk c = i →
      H (r' c) + S.F r' c / S.blockRate r v i =
        H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / S.blockRate r v i

/-- `r'` is an `ω`-inexact block-`i` response: as above but Eq. (6) holds up to `ω` in
each coordinate of the block. -/
def IsApproxBlockResponse (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) (ω : ℝ)
    (r' : Fin S.N → ℝ) : Prop :=
  S.Dom r' ∧ (∀ c, S.blk c ≠ i → r' c = r c) ∧
    ∀ c, S.blk c = i →
      |(H (r' c) + S.F r' c / S.blockRate r v i) -
        (H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / S.blockRate r v i)| ≤ ω

/-- Block step `i` with response `r'`: set `r ← r'` and correct the prices,
`H(v) ← H(v) − M_iᵀ Δ_i / R_i` with `Δ = r' − r` (supported on block `i`). -/
noncomputable def blockStep (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q)
    (r' : Fin S.N → ℝ) : (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  (r', fun j => Hinv (H (v j) - (∑ c, S.M c j * (r' c - r c)) / S.blockRate r v i))

/-- The Lyapunov function `E = D(v*, v) + D(r*, r)` of paper §5.1. -/
noncomputable def lyap (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ) (r : Fin S.N → ℝ)
    (v : Fin S.p → ℝ) : ℝ :=
  D vs v + D rs r

end SaddleSystem

end BlockFlow.Rbcd
