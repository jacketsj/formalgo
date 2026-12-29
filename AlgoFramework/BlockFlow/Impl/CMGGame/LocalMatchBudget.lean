import BlockFlow.Impl.CMGPrep.MatchingWordsExact
import BlockFlow.Impl.CMGPrep.RationalMatchingBound
import BlockFlow.Impl.Projection.GuardedHistoryExact

/-! The shared game guard covers the physical restricted matching
scale and every canonical record's retained words. The raw flow
uses the reciprocal magnitude cap from the actual positive parameter. -/

namespace BlockFlow.Impl.CMGPrep
open Engine Engine.RationalWords Engine.FixedGrid BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Projection BlockFlow.Impl.Shortcut

-- Sketch: Canonical numerator magnitude and denominator are
-- exactly the fields bounded by RatWidth.
theorem guard_encode {C w : Nat} {a : ℚ} (h : RatWidth w a) (hc : 2^w≤C) : Guard.within C (encode a) :=
  Guard.within_of_fits ⟨by rw [encode_magnitude]; exact h.1.le,h.2.le⟩ hc

-- Sketch: The positive numerator is at least one, so the reciprocal
-- of twelve times the parameter has magnitude at most its denominator.
theorem rawScale_abs {φ : ℚ} (hφ : 0<φ) : |rawScale φ|≤φ.den := by
  have hden : (0:ℚ)<φ.den := by positivity
  have hnum : (0:ℚ)<φ.num := by
    have he := φ.num_div_den
    rw [← he] at hφ
    exact (div_pos_iff_of_pos_right hden).mp hφ
  have hu : 0<φ.num := by exact_mod_cast hnum
  have hnum' : (1:ℚ)≤φ.num := by exact_mod_cast (show 1≤φ.num by omega)
  rw [rawScale,abs_of_pos (by positivity),div_le_iff₀ (by positivity : 0<12*φ)]
  have he := φ.num_div_den
  have h : (φ.den:ℚ)*φ=φ.num := calc
    _ = (φ.den:ℚ)*((φ.num:ℚ)/φ.den) := congrArg ((φ.den:ℚ)*·) he.symm
    _ = φ.num := by field_simp
  rw [show (φ.den:ℚ)*(12*φ)=12*((φ.den:ℚ)*φ) by ring,h]
  linarith

-- Sketch: Masking only zeros coordinates and multiplication by
-- the shared reciprocal grows magnitudes by at most φ.den.
theorem rawFlow_abs {n m M : Nat} (G : Digraph n m) (φ : ℚ)
    (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool)
    (hφ : 0<φ) (hf : ∀ e, |f e|≤M) :
    ∀ e, |RawFlowWordLink.rawFlow G φ f blocked e|≤M*φ.den := by
  intro e
  rw [RawFlowWordLink.rawFlow,abs_mul]
  have hmask : |RawFlowWordLink.masked G f blocked e|≤M := by
    unfold RawFlowWordLink.masked
    split
    · simp
    · exact hf _
  simpa [Nat.cast_mul,mul_comm] using mul_le_mul (rawScale_abs hφ) hmask (abs_nonneg _) (by positivity : (0:ℚ)≤φ.den)

-- Sketch: The scale tape's constants and computed values have
-- the fixed-depth bound already included in matchingWidth.
theorem scale_in_guard {k b : Nat} {φ : ℚ} (hφ : RatWidth k φ) (hb : rawScaleBits k≤b) :
    RawScaleWord.scale (RawScaleWord.output (2^b,encode φ))=(1,encode (rawScale φ)) := by
  have h12 : RatWidth 4 (12:ℚ) := by unfold RatWidth; decide
  have hk : k≤b := by unfold rawScaleBits at hb; omega
  have h4 : 4≤b := by unfold rawScaleBits at hb; omega
  have h1 : 1≤b := by omega
  have hprod : RatWidth b (12*φ) := (h12.mul hφ).mono (by unfold rawScaleBits at hb; omega)
  exact RawScaleWord.scale_exact _ _ (guard_encode (hφ.mono hk) le_rfl)
    (guard_encode (h12.mono h4) le_rfl) (guard_encode (RatWidth.one.mono h1) le_rfl)
    (guard_encode hprod le_rfl) (guard_encode ((rawScale_width hφ).mono hb) le_rfl)

-- Sketch: Both canonical signed numerator parts are bounded by
-- their total magnitude; the endpoint IDs are smaller than n.
theorem record_guard {n D M b : Nat} (hD : 0<D) (hw : gridWidth D M≤b)
    (hn : n≤2^b) (e : Projection.Edge ℚ n) (he : GridBound D M e.amount) :
    HistoryReplay.clip (2^b) (ReplayWords.edgeWords e)=ReplayWords.edgeWords e := by
  have hf := guard_encode ((gridWidth_of he hD).mono hw) (le_refl (2^b))
  have hC : Guard.cap (2^b)=2^b := max_eq_right Nat.one_le_two_pow
  rw [Guard.within,hC] at hf
  apply HistoryWords.clip_const _ _ (e.tail.isLt.le.trans hn) (e.head.isLt.le.trans hn)
  unfold magnitude at hf
  exact ⟨by omega,by omega,hf.2⟩

end BlockFlow.Impl.CMGPrep
