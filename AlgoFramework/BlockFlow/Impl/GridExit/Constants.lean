import BlockFlow.Impl.GridExit.Range

/-!
# D12: rational constants issued by bracket search

The opaque scalar comparison uses rational midpoint constants.
Their normalized numerators and denominators remain inside
the integer endpoint magnitude and common denominator bounds.
An arbitrary comparison reply still selects a subinterval.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec

/-- Normalization of a rational midpoint does not enlarge its
numerator or denominator beyond the supplied integer pair. -/
-- Sketch: The reduced numerator divides the original numerator
-- and the reduced denominator divides the positive denominator.
theorem rationalMidpoint_range (mid : ℤ) (μ : ℕ) (hμ : 0 < μ) :
    (((mid : ℚ) / (μ : ℚ)).num).natAbs ≤ mid.natAbs ∧
      ((mid : ℚ) / (μ : ℚ)).den ≤ μ := by
  have hμz : (μ : ℤ) ≠ 0 := by exact_mod_cast hμ.ne'
  have he : (mid : ℚ) / (μ : ℚ) = Rat.divInt mid (μ : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
  rw [he]
  constructor
  · by_cases hmid : mid = 0
    · subst mid
      simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd mid hμz) hmid
  · exact Nat.le_of_dvd hμ (Int.natCast_dvd_natCast.mp (Rat.den_dvd mid (μ : ℤ)))

/-- The integer midpoint computation forms a sum of at most
twice the endpoint bound, then returns a midpoint within it. -/
-- Sketch: The sum uses the triangle inequality; the midpoint is
-- between the two endpoints.
theorem floorMid_words (lo hi C : ℤ) (ho : lo ≤ hi)
    (hlo : |lo| ≤ C) (hhi : |hi| ≤ C) :
    |lo + hi| ≤ 2 * C ∧ |(lo + hi) / 2| ≤ C := by
  have hs := abs_add_le lo hi
  obtain ⟨hl, hh⟩ := floorMid_range ho
  obtain ⟨hl0, hl1⟩ := abs_le.mp hlo
  obtain ⟨hh0, hh1⟩ := abs_le.mp hhi
  exact ⟨by omega, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- A fee counting only rational constant requests that exceed
the numerator or denominator bound. -/
def constantOverflowFee {V : Type} (C D : ℕ) : OpQ V → ℕ
  | .const c => if c.num.natAbs ≤ C ∧ c.den ≤ D then 0 else 1
  | _ => 0

/-- The midpoint constant request incurs zero overflow fee when
the integer midpoint and denominator fit the advertised bounds. -/
-- Sketch: Normalize the midpoint rational, using rationalMidpoint_range.
theorem constantOverflowFee_midpoint {V : Type} (C D μ : ℕ) (mid : ℤ)
    (hμ : 0 < μ) (hμD : μ ≤ D) (hm : mid.natAbs ≤ C) :
    constantOverflowFee (V := V) C D (.const ((mid : ℚ) / (μ : ℚ))) = 0 := by
  obtain ⟨hn, hd⟩ := rationalMidpoint_range mid μ hμ
  simp [constantOverflowFee, hn.trans hm, hd.trans hμD]

/-- On every scalar reply path all issued rational constants
have bounded numerator and denominator, with zero overflow fee. -/
-- Sketch: The current endpoints and midpoint stay in the bracket;
-- the normalized constant is bounded and both recursive branches
-- preserve the same endpoint bound.
theorem floorPlanM_constants {V : Type} (μ : ℕ) (x : V) (k : ℕ)
    (lo hi : ℤ) (C D : ℕ) (hμ : 0 < μ) (hμD : μ ≤ D)
    (ho : lo ≤ hi) (hlo : |lo| ≤ (C : ℤ)) (hhi : |hi| ≤ (C : ℤ)) :
    (floorPlanM μ x k lo hi).Within (constantOverflowFee C D) 0 := by
  induction k generalizing lo hi with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    let mid := (lo + hi) / 2
    have hm : |mid| ≤ (C : ℤ) := (floorMid_words lo hi C ho hlo hhi).2
    have hm' : mid.natAbs ≤ C := by
      rw [Int.abs_eq_natAbs] at hm
      exact_mod_cast hm
    have hq := constantOverflowFee_midpoint (V := V) C D μ mid hμ hμD hm'
    obtain ⟨hmlo, hmhi⟩ := floorMid_range ho
    simp only [floorPlanM, Charged.pay_value]
    have hask := Method.within_ask (R := OpRet V)
      (.const ((mid : ℚ) / (μ : ℚ))) (constantOverflowFee C D)
    rw [hq] at hask
    refine hask.bind (m := 0) ?_
    intro z
    have hcompare : (Method.ask (R := OpRet V) (.le z x)).Within
        (constantOverflowFee C D) 0 := Method.within_ask _ _
    refine hcompare.bind (m := 0) ?_
    intro below
    cases below
    · exact (ih lo mid hmlo hlo hm).bind (m := 0) (fun _ => Method.within_pure _ _)
    · exact (ih mid hi hmhi hm hhi).bind (m := 0) (fun _ => Method.within_pure _ _)

/-- A symmetric common-grid floor issues only constants whose
normalized numerator fits the radius and denominator fits the grid. -/
-- Sketch: Apply the bracket bound to its symmetric endpoints.
theorem roundScalarM_constants {V : Type} (r : RoundSettings) (x : V)
    (hμ : 0 < r.denom) :
    (roundScalarM r x).Within (constantOverflowFee r.radius r.denom) 0 := by
  exact floorPlanM_constants r.denom x r.steps (-(r.radius : ℤ)) (r.radius : ℤ)
    r.radius r.denom hμ le_rfl (by omega) (by simp) (by simp)

end BlockFlow.Impl.GridExit
