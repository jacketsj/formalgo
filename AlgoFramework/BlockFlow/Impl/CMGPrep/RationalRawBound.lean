import BlockFlow.Impl.CMGPrep.RationalIncidenceBound
import BlockFlow.Impl.CMGPrep.Raw
import BlockFlow.Gen.RatWidthOps

/-!
# Grid and width of the matching's restricted fair flow

Every raw flow entry is masked or multiplied by the same reciprocal
of the public coefficient (12\phi). The signed incidence scan and
terminal splitting retain that common grid. These bounds hold for
any input fair vector with a common-grid magnitude certificate.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx

variable {n m D M k : ℕ} (G : Digraph n m)

/-- Shared scale in the restricted matching input. -/
def rawScale (φ : ℚ) : ℚ := 1 / (12 * φ)

/-- Its bit bound uses only two fixed arithmetic operations. -/
def rawScaleBits (k : ℕ) : ℕ := 4*k+24

-- Sketch: Multiplication by twelve and inversion of that product
-- have constant arithmetic depth.
theorem rawScale_width {φ : ℚ} (hφ : RatWidth k φ) : RatWidth (rawScaleBits k) (rawScale φ) := by
  have h12 : RatWidth 4 (12 : ℚ) := by unfold RatWidth; decide
  have hm := h12.mul hφ
  have hd := RatWidth.one.div hm
  exact hd.mono (by unfold rawScaleBits; omega)

-- Sketch: Each masked edge is zero or the product of two inputs,
-- with the same product grid for all edges.
theorem rawEdge_bound (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool)
    {scale : ℚ} (hs : RatWidth k scale) (hf : ∀ e, GridBound D M (f e))
    (hD : 0 < D) (e : Fin m) :
    WidthBounded (max k (gridWidth D M)) (rawEdge G f blocked scale 0 e)
      (GridBound (scale.den*D) (2^k*M)) := by
  unfold rawEdge
  split
  · exact RatBounded.pure (GridBound.zero _ _)
  · have hw := gridWidth_of (hf (x4e_oEdge n m e)) hD
    refine (widthBounded_ask _ (.mul scale (f (x4e_oEdge n m e)))
      ⟨hs.mono (le_max_left ..),hw.mono (le_max_right ..)⟩ rfl).mono ?_
    intro x hx
    subst x
    exact (show GridBound scale.den (2^k) scale from ⟨dvd_rfl,hs.abs_le⟩).mul
      (hf _)

/-- Common grid of the entire restricted flow. -/
def rawGrid (D : ℕ) (φ : ℚ) : ℕ := (rawScale φ).den * D

/-- Magnitude allowance for the entire restricted flow. -/
def rawMass (k M : ℕ) : ℕ := 2^(rawScaleBits k)*M

-- Sketch: Evaluate the three constants and two fixed scale
-- expressions, then apply the checked raw-edge gather.
theorem rawFlowM_bound (φ : ℚ) (hφ : RatWidth k φ) (f : Fin (m+(n+(n+n))) → ℚ)
    (blocked : Fin n → Bool) (hf : ∀ e, GridBound D M (f e)) (hD : 0 < D) :
    WidthBounded (max (rawScaleBits k) (gridWidth D M)) (rawFlowM G φ f blocked)
      (fun out => ∀ e, GridBound (rawGrid D φ) (rawMass k M) (out e)) := by
  unfold rawFlowM
  let W := max (rawScaleBits k) (gridWidth D M)
  have hw : rawScaleBits k ≤ W := le_max_left ..
  have hz : RatWidth W 0 := (show RatWidth 1 (0 : ℚ) by unfold RatWidth; decide).mono (by
    unfold rawScaleBits at hw; omega)
  have h1 := RatWidth.one.mono (show 1 ≤ W by unfold rawScaleBits at hw; omega)
  have h12 : RatWidth 4 (12 : ℚ) := by unfold RatWidth; decide
  refine (widthBounded_ask W (.const 0) hz rfl).bind fun z hz' => ?_
  subst z
  refine (widthBounded_ask W (.const 1) h1 rfl).bind fun o ho => ?_
  subst o
  refine (widthBounded_ask W (.const 12) (h12.mono (by unfold rawScaleBits at hw; omega)) rfl).bind
    fun t ht => ?_
  subst t
  refine (widthBounded_ask W (.mul 12 φ)
    ⟨h12.mono (by unfold rawScaleBits at hw; omega), hφ.mono (by unfold rawScaleBits at hw; omega)⟩ rfl).bind
    fun den hden => ?_
  subst den
  have hd := (h12.mul hφ).mono (show 2*(4+k)+1 ≤ W by unfold rawScaleBits at hw; omega)
  refine (widthBounded_ask W (.div 1 (12*φ)) ⟨h1,hd⟩ rfl).bind fun scale hscale => ?_
  subst scale
  exact RatBounded.gather (by change GridBound _ _ 0; exact GridBound.zero _ _)
    (fun e => rawEdge_bound G f blocked (rawScale_width hφ) hf hD e)

-- Sketch: The sign comparison returns either the signed input
-- as the sink amount, or its negation as the source amount.
theorem imbalanceParts_bound {a : ℚ} (ha : GridBound D M a) (hD : 0 < D) :
    WidthBounded (gridWidth D M) (imbalanceParts (0 : ℚ) a)
      (fun out => GridBound D M out.1 ∧ GridBound D M out.2) := by
  unfold imbalanceParts
  have hw := gridWidth_of ha hD
  have hz := gridWidth_of (GridBound.zero D M) hD
  refine (widthBounded_ask _ (.le 0 a) ⟨hz,hw⟩ rfl).bind fun test _ => ?_
  cases test
  · refine (widthBounded_ask _ (.sub 0 a) ⟨hz,hw⟩ rfl).bind fun x hx => ?_
    subst x
    exact RatBounded.pure ⟨by simpa using ha.neg,GridBound.zero _ _⟩
  · exact RatBounded.pure ⟨GridBound.zero _ _,ha⟩

-- Sketch: The signed incidence scan's bound controls both source
-- and sink arrays, including the zero test and sign reversal.
theorem supplyM_bound (f : Fin m → ℚ) (hf : ∀ e, GridBound D M (f e)) (hD : 0 < D) :
    WidthBounded (gridWidth D (m*(2*M))) (supplyM G f)
      (fun out => (∀ v, GridBound D (m*(2*M)) (out.1 v)) ∧
        (∀ v, GridBound D (m*(2*M)) (out.2 v))) := by
  unfold supplyM
  refine (inflowM_bound G f hf hD).bind fun imb hi => ?_
  refine (widthBounded_ask _ (.const 0) (gridWidth_of (GridBound.zero D (m*(2*M))) hD) rfl).bind
    fun z hz => ?_
  subst z
  refine (RatBounded.gather (post := fun out => GridBound D (m*(2*M)) out.1 ∧
    GridBound D (m*(2*M)) out.2) (by exact ⟨GridBound.zero _ _,GridBound.zero _ _⟩)
    (fun v => imbalanceParts_bound (hi v) hD)).bind fun both hb => ?_
  exact RatBounded.pure ⟨fun v => (hb v).1,fun v => (hb v).2⟩

/-- All three raw arrays share the grid of the reciprocal scale
times the input grid, at this common magnitude allowance. -/
def rawInputMass (m k M : ℕ) : ℕ := (2*m+1)*rawMass k M

-- Sketch: Compose the common-scale multiplication with the
-- bounded incidence and sign split, widening the retained flow
-- to the same terminal mass envelope.
theorem rawM_bound (φ : ℚ) (hφ : RatWidth k φ) (f : Fin (m+(n+(n+n))) → ℚ)
    (blocked : Fin n → Bool) (hf : ∀ e, GridBound D M (f e)) (hD : 0 < D) :
    WidthBounded (max (max (rawScaleBits k) (gridWidth D M))
      (gridWidth (rawGrid D φ) (rawInputMass m k M))) (rawM G φ f blocked)
      (fun out => (∀ e, GridBound (rawGrid D φ) (rawInputMass m k M) (out.flow e)) ∧
        (∀ v, GridBound (rawGrid D φ) (rawInputMass m k M) (out.source v)) ∧
        (∀ v, GridBound (rawGrid D φ) (rawInputMass m k M) (out.sink v))) := by
  unfold rawM
  refine ((rawFlowM_bound G φ hφ f blocked hf hD).widen (le_max_left ..)).bind fun flow hf' => ?_
  let E := rawGrid D φ
  let S := rawMass k M
  have hE : 0 < E := Nat.mul_pos (rawScale φ).den_pos hD
  have hmass : m*(2*S) ≤ rawInputMass m k M := by unfold rawInputMass; dsimp [S]; rw [Nat.add_mul, Nat.one_mul]; rw [← Nat.mul_assoc, Nat.mul_comm m 2]; exact Nat.le_add_right _ _
  have hflow : S ≤ rawInputMass m k M := by unfold rawInputMass; exact Nat.le_mul_of_pos_left _ (by omega)
  refine ((supplyM_bound G flow hf' hE).widen
    ((gridWidth_le (D := E) (E := E) le_rfl hmass).trans (le_max_right ..))).bind fun both hb => ?_
  exact RatBounded.pure ⟨fun e => (hf' e).mono dvd_rfl hflow,
    fun v => (hb.1 v).mono dvd_rfl hmass,fun v => (hb.2 v).mono dvd_rfl hmass⟩

end BlockFlow.Impl.CMGPrep
