import BlockFlow.Impl.CMGPrep.RationalWeightsBound
import BlockFlow.Impl.CMGGame.Weights
import BlockFlow.Impl.Level.Node

/-!
# Width of prepared game data and balance tests

The degree arrays retain the original shared grid. The one public
threshold division is a fixed-depth scalar expression. Every later
balance test sums only masked original-grid entries and compares
against the cached threshold.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.CMGPrep

variable {n m D M : ℕ}

/-- Uniform width for the prepared degree fields and balance test. -/
def preparedBits (D n m M T : ℕ) : ℕ :=
  4*(gridWidth D (weightsMass n m M)+Nat.clog 2 (6*T)+2)+1

/-- Prepared game fields retain their shared-grid and width facts. -/
structure Prepared.Bound (D M m T : ℕ) (p : Prepared ℚ n) : Prop where
  weights : p.weights.Bound D M m
  zero : p.zero = 0
  threshold : RatWidth (preparedBits D n m M T) p.threshold

-- Sketch: The prepared weight scan is already bounded.
-- Division by the fixed natural threshold denominator has
-- constant arithmetic depth; the per-vertex positivity tests
-- use only the existing checked degrees and zero.
theorem prepareWeights_bound (G : Digraph n m) (c : Fin m → ℚ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (T : ℕ) (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) :
    WidthBounded (preparedBits D n m M T) (prepareWeights G c P parent T)
      (Prepared.Bound D M m T) := by
  let A := gridWidth D (weightsMass n m M)+Nat.clog 2 (6*T)+2
  let W := preparedBits D n m M T
  have hW : W = 4*A+1 := rfl
  have hgw : gridWidth D (weightsMass n m M) ≤ A := by unfold A; omega
  unfold prepareWeights
  refine ((weightsM_bound G c P parent hc hD).widen (hgw.trans (by omega : A ≤ W))).bind
    fun w hw => ?_
  have hz := gridWidth_of (GridBound.zero D (weightsMass n m M)) hD
  refine (widthBounded_ask W (.const 0) (hz.mono (hgw.trans (by omega))) rfl).bind fun z hz' => ?_
  subst z
  have ht : RatWidth A ((6*T:ℕ):ℚ) :=
    (RatWidth.ofNat (Nat.le_pow_clog (by decide : 1 < 2) (6*T))).mono (by unfold A; omega)
  have hh : ((6 : ℚ)*T) = ((6*T:ℕ):ℚ) := by push_cast; ring
  refine (widthBounded_ask W (.const (6*T)) (by rw [hh]; exact ht.mono (by omega)) rfl).bind
    fun den hden => ?_
  subst den
  have hd : RatWidth A (6*T:ℚ) := hh ▸ ht
  refine (fixedDiv ((gridWidth_of hw.total hD).mono hgw) hd (show A ≤ W by omega)).bind
    fun threshold hth => ?_
  have hdeg : degreeMass m M ≤ weightsMass n m M := by
    unfold weightsMass; exact Nat.le_mul_of_pos_left _ (by omega)
  have htest (v : Fin n) : WidthBounded W (do
    let b ← Method.ask (R := OpRet ℚ) (.le (w.actual v) 0)
    pure !b) (fun _ => True) :=
    (fixedLe ((gridWidth_of ((hw.actual v).mono dvd_rfl hdeg) hD).mono (hgw.trans (by omega)))
      (hz.mono (hgw.trans (by omega))) le_rfl).bind fun _ _ => RatBounded.pure trivial
  exact (RatBounded.gather trivial htest).bind fun pos _ =>
    RatBounded.pure ⟨hw,rfl,hth⟩

-- Sketch: A bounded common-grid sum of masked degrees yields
-- the removed volume, which is compared with the prepared width.
theorem balancedM_trace (p : Prepared ℚ n) (removed : Fin n → Bool)
    (hp : p.Bound D M m T) (hD : 0 < D) :
    RatWidthTrace (preparedBits D n m M T) (balancedM p removed) := by
  unfold balancedM
  rw [hp.zero]
  have ha (v : Fin n) : GridBound D (degreeMass m M)
      (if removed v then p.weights.actual v else 0) := by
    split
    · exact hp.weights.actual v
    · exact GridBound.zero _ _
  have hmass : n*degreeMass m M ≤ weightsMass n m M := by
    unfold weightsMass; exact Nat.mul_le_mul_right _ (by omega)
  have hw : gridWidth D (weightsMass n m M) ≤ preparedBits D n m M T := by unfold preparedBits; omega
  have h := (gridSum (List.finRange n) _ ha hD).widen
    ((gridWidth_le le_rfl (by simpa using hmass)).trans hw)
  refine h.1.bind h.2 fun mass hm => ?_
  exact ratWidthTrace_ask _ (.le p.threshold mass) ⟨hp.threshold,
    (gridWidth_of (hm.mono dvd_rfl (by simpa using hmass)) hD).mono hw⟩

end BlockFlow.Impl.CMGGame

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.CMGPrep

variable {n m D M : ℕ}

-- Sketch: The zero-weight branch reuses the same bounded degree
-- scan and compares its total with integral zero.
theorem zeroWeightM_trace (G : Digraph n m) (c : Fin m → ℚ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) :
    RatWidthTrace (gridWidth D (weightsMass n m M)) (zeroWeightM G c P parent) := by
  unfold zeroWeightM
  have h := weightsM_bound G c P parent hc hD
  refine h.1.bind h.2 fun w hw => ?_
  have hz := gridWidth_of (GridBound.zero D (weightsMass n m M)) hD
  refine (ratWidthTrace_ask _ (.const 0) hz).atValue rfl ?_
  exact ratWidthTrace_ask _ (.le w.total 0) ⟨gridWidth_of hw.total hD,hz⟩

end BlockFlow.Impl.Level
