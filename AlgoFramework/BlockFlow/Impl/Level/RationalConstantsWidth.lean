import BlockFlow.Impl.Level.Constants
import BlockFlow.Spec.RationalFixedBound

/-!
# Bit width of the public level constants

All numerical parameters are explicit rational expressions of
constant arithmetic depth in the positive public round, depth and
layer counts. A conservative linear bit envelope covers them and
the intermediate expressions used to compute them.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen

/-- Common bit envelope for the integer inputs and fixed constants. -/
def constantInputBits (T D L : ℕ) : ℕ :=
  Nat.clog 2 T + Nat.clog 2 D + Nat.clog 2 L + 12

/-- Width of every computed public rational, including intermediate
arithmetic expressions. -/
def constantBits (T D L : ℕ) : ℕ :=
  10000000 * (constantInputBits T D L + 1)

-- Sketch: Maximum is one of its checked operands. Widen both
-- operands to the sum of their two bit bounds.
private theorem widthMax {a b : ℚ} {k l : ℕ} (ha : RatWidth k a) (hb : RatWidth l b) :
    RatWidth (k+l) (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb.mono (by omega)
  · rw [max_eq_left h]; exact ha.mono (by omega)

/-- Public constants share the bit envelope. -/
structure Constants.Bound (bits : ℕ) (c : Constants ℚ) : Prop where
  phi : RatWidth bits c.φ
  eps : RatWidth bits c.ε
  roundQ : RatWidth bits c.roundQ
  repairQ : RatWidth bits c.repairQ

-- Sketch: Each fixed expression is a composition of the proved
-- rational operation width bounds. Integer counts fit the sum of
-- their ceiling logarithms, and the expression has fixed depth.
theorem rationalConstants_width (T D L : ℕ) :
    (rationalConstants T D L).Bound (constantBits T D L) := by
  let k := constantInputBits T D L
  have hnat (a : ℕ) (h : Nat.clog 2 a + 1 ≤ k) : RatWidth k (a : ℚ) :=
    (RatWidth.ofNat (Nat.le_pow_clog (by decide : 1 < 2) a)).mono h
  have hT := hnat T (by unfold k constantInputBits; omega)
  have hD := hnat D (by unfold k constantInputBits; omega)
  have hL := hnat L (by unfold k constantInputBits; omega)
  have hsmall (a : ℕ) (h : a ≤ 208) : RatWidth k (a : ℚ) :=
    (RatWidth.ofNat (h.trans (by decide : 208 ≤ 2^8))).mono (by unfold k constantInputBits; omega)
  have h1 : RatWidth k (1:ℚ) := hsmall 1 (by decide)
  have h2 : RatWidth k (2:ℚ) := hsmall 2 (by decide)
  have h4 : RatWidth k (4:ℚ) := hsmall 4 (by decide)
  have h13 : RatWidth k (13:ℚ) := hsmall 13 (by decide)
  have h14 : RatWidth k (14:ℚ) := hsmall 14 (by decide)
  have h16 : RatWidth k (16:ℚ) := hsmall 16 (by decide)
  have h18 : RatWidth k (18:ℚ) := hsmall 18 (by decide)
  have h24 : RatWidth k (24:ℚ) := hsmall 24 (by decide)
  have h26 : RatWidth k (26:ℚ) := hsmall 26 (by decide)
  have h208 : RatWidth k (208:ℚ) := hsmall 208 le_rfl
  let φ : ℚ := 1 / (208 * ((D : ℚ) + 1) * T)
  let ε : ℚ := 1 / (18 * (T : ℚ) ^ 2)
  let γ := ε*φ/2
  let K : ℚ := 4*T+1
  let mixCost := 2+(1+24*φ)*(2*T/φ)
  let α := max 1 ((D:ℚ)*mixCost)
  let β := max 1 (2*(D:ℚ)*K)
  let βRound := max 1 ((14*φ+γ)*(2*(D:ℚ)*K+2))
  let βRepair := max 1 (2*(T:ℚ)+(26*φ*T+13*φ+γ)*(2*(D:ℚ)*K+2))
  have hφ' := h1.div ((h208.mul (hD.add h1)).mul hT)
  have hφ : RatWidth (48*(k+1)) φ := hφ'.mono (by omega)
  have hε' := h1.div (h18.mul (hT.mul hT))
  have hε : RatWidth (48*(k+1)) ε := by
    unfold ε; rw [pow_two]; exact hε'.mono (by omega)
  have hγ' := (hε.mul hφ).div h2
  have hγ : RatWidth (512*(k+1)) γ := hγ'.mono (by omega)
  have hK' := (h4.mul hT).add h1
  have hK : RatWidth (16*(k+1)) K := hK'.mono (by omega)
  have hmix' := h2.add ((h1.add (h24.mul hφ)).mul ((h2.mul hT).div hφ))
  have hmix : RatWidth (2048*(k+1)) mixCost := hmix'.mono (by omega)
  have hα' := widthMax h1 (hD.mul hmix)
  have hα : RatWidth (8192*(k+1)) α := hα'.mono (by omega)
  have hβ' := widthMax h1 ((h2.mul hD).mul hK)
  have hβ : RatWidth (128*(k+1)) β := hβ'.mono (by omega)
  have hround' := widthMax h1 (((h14.mul hφ).add hγ).mul (((h2.mul hD).mul hK).add h2))
  have hround : RatWidth (4096*(k+1)) βRound := hround'.mono (by omega)
  have hrepair' := widthMax h1 ((h2.mul hT).add
    (((((h26.mul hφ).mul hT).add (h13.mul hφ)).add hγ).mul (((h2.mul hD).mul hK).add h2)))
  have hrepair : RatWidth (16384*(k+1)) βRepair := hrepair'.mono (by omega)
  have hquality (b : ℚ) (hb : RatWidth (16384*(k+1)) b) :
      RatWidth (constantBits T D L) (1+(1+2*b+2*γ)*(16*(L:ℚ)^2*α*β+1)/γ) := by
    rw [pow_two]
    have h := h1.add ((((h1.add (h2.mul hb)).add (h2.mul hγ)).mul
      ((((h16.mul (hL.mul hL)).mul hα).mul hβ).add h1)).div hγ)
    exact h.mono (by change _ ≤ 10000000*(k+1); omega)
  change Constants.Bound (constantBits T D L)
    ⟨φ,ε,_,_⟩
  exact ⟨hφ.mono (by change _ ≤ 10000000*(k+1); omega),
    hε.mono (by change _ ≤ 10000000*(k+1); omega),
    hquality βRound (hround.mono (by omega)),hquality βRepair hrepair⟩

-- Sketch: The four actual scalar injections return the bounded
-- public constants proved above.
theorem constantsM_bound (T D L : ℕ) :
    WidthBounded (constantBits T D L) (constantsM (V := ℚ) T D L)
      (Constants.Bound (constantBits T D L)) := by
  unfold constantsM
  let c := rationalConstants T D L
  have hc := rationalConstants_width T D L
  refine (widthBounded_ask _ (.const c.φ) hc.phi rfl).bind fun φ hφ => ?_
  refine (widthBounded_ask _ (.const c.ε) hc.eps rfl).bind fun ε hε => ?_
  refine (widthBounded_ask _ (.const c.roundQ) hc.roundQ rfl).bind fun q hr => ?_
  refine (widthBounded_ask _ (.const c.repairQ) hc.repairQ rfl).bind fun r hrep => ?_
  subst φ; subst ε; subst q; subst r
  exact RatBounded.pure hc

end BlockFlow.Impl.Level
