import BlockFlow.Impl.Finite.OuterController
import BlockFlow.Impl.Finite.OuterMeterInvariant
import BlockFlow.Impl.Settings.FractionWidth

/-! Physical word bounds for the unreduced exact stage fractions.
These are properties of the actual initialized and updated words;
the abstract StageRep permits other representations of equal
rational values. Stage transitions preserve the bounds on every
continuing reply path, independently of numerical solver success. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.Library BlockFlow.Impl.Settings

namespace StageData
variable {m : ℕ}

/-- Every retained numerator and denominator has the indicated bit bound. -/
def Fits (s : StageData m) (W : ℕ) : Prop :=
  s.tau.Fits W ∧ (∀ e : Fin m, s.flow[e.val].Fits W) ∧ ∀ e : Fin m, s.slack[e.val].Fits W

-- Sketch: Widen the three independent fraction families.
theorem Fits.mono {s : StageData m} {W V : ℕ} (h : s.Fits W) (hv : W ≤ V) : s.Fits V :=
  ⟨h.1.mono hv,fun e => (h.2.1 e).mono hv,fun e => (h.2.2 e).mono hv⟩

/-- The actual starting reciprocal penalties and tau have bounded
unreduced words if their underlying doubled seed values fit. -/
-- Sketch: Each penalty uses the numerator two. The tau denominator
-- adds two to the doubled cost, and multiplies by five.
theorem initial_width (f U : Vector ℤ m) (C2 W : ℕ) (hW : 1 ≤ W)
    (hf : ∀ e : Fin m, NatFits f[e.val].toNat W)
    (hs : ∀ e : Fin m, NatFits (2*U[e.val]-f[e.val]).toNat W)
    (hc : NatFits C2 W) : (initial f U C2).value.Fits (W+5) := by
  have h2 : NatFits 2 1 := by unfold NatFits; decide
  have h5 : NatFits 5 3 := by unfold NatFits; decide
  have hden : NatFits (5*(2+C2)) (W+5) :=
    (h5.mul (h2.add hc)).mono (by omega)
  refine ⟨⟨show NatFits 1 (W+5) from one_le_pow₀ (by decide),hden⟩,?_,?_⟩
  · intro e
    simp only [initial,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    exact ((Fraction.fits_natCast h2).div (Fraction.fits_natCast (hf e))).mono (by omega)
  · intro e
    simp only [initial,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    exact ((Fraction.fits_natCast h2).div (Fraction.fits_natCast (hs e))).mono (by omega)

/-- One penalty halving adds at most one bit to the retained words. -/
-- Sketch: Exact fractions are divided by two, independent of the
-- numerical iterate; the original tau stays retained.
theorem halve_width (s : StageData m) (W : ℕ) (h : s.Fits W) :
    s.halve.value.Fits (W+1) := by
  have ht : (2:Fraction).Fits 1 := Fraction.fits_natCast (by unfold NatFits; decide)
  refine ⟨h.1.mono (by omega),?_,?_⟩
  · intro e
    simp only [halve,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    exact (h.2.1 e).div ht
  · intro e
    simp only [halve,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    exact (h.2.2 e).div ht

/-- Dropping penalties never increases a stage word. -/
-- Sketch: The zero arrays carry denominator one and tau is retained.
theorem drop_width (s : StageData m) (W : ℕ) (h : s.Fits W) : s.drop.value.Fits W := by
  have hz : (0:Fraction).Fits W := Fraction.fits_natCast (Nat.zero_le _)
  exact ⟨h.1,fun e => by simpa [drop] using hz,fun e => by simpa [drop] using hz⟩

/-- One objective doubling adds at most one bit to the stage words. -/
-- Sketch: Only the tau numerator is multiplied by two.
theorem double_width (s : StageData m) (W : ℕ) (h : s.Fits W) : s.double.value.Fits (W+1) := by
  have ht : (2:Fraction).Fits 1 := Fraction.fits_natCast (by unfold NatFits; decide)
  exact ⟨(ht.mul h.1).mono (by omega),fun e => (h.2.1 e).mono (by omega),
    fun e => (h.2.2 e).mono (by omega)⟩

end StageData
end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings

variable (P : Input)

/-- Physical stage width allocated after k actual halvings or doublings. -/
def stageBits (ell : ℕ) : Phase → ℕ
  | .penalty k => 8*ell+k
  | .objective k => 16*ell+k

/-- Width and countdown invariant, independent of mathematical
point correctness and independent of the numerical callback reply. -/
def PhysicalStage (ell : ℕ) (c : P.FiniteCursor) : Prop :=
  c.left ≤ 169*ell ∧ c.stage.Fits (stageBits ell c.phase) ∧
    (match c.phase with
    | .penalty k => k ≤ 8*ell
    | .objective k => k ≤ 12*ell)

/-- Every continuing physical stage's actual words fit at most 28
bits per input scale bit. -/
-- Sketch: Bound the current stage index by its public cap.
theorem physicalStage_width (ell : ℕ) (c : P.FiniteCursor) (h : P.PhysicalStage ell c) :
    c.stage.Fits (28*ell) := by
  apply h.2.1.mono
  have hh := h.2.2
  cases hphase : c.phase <;> simp only [hphase,stageBits] at hh ⊢ <;> omega

/-- Every actual boundary transition preserves the physical stage
invariant on any continuing reply, without numerical premises. -/
-- Sketch: Stage changes use the fixed integer fraction updates
-- and explicitly bounded stage counters already in the controller.
theorem physicalStage_boundary (orig : Euler.Input P.n P.m) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c) :
    continues (P.PhysicalStage b.ell) (P.finiteBoundaryPlan orig b S c).value := by
  rcases c with ⟨phase,left,p,st⟩
  rcases hc with ⟨hl,hw,hphase⟩
  cases phase with
  | penalty k =>
    simp only [finiteBoundaryPlan,finitePenaltyPlan]
    by_cases hk : k < 8*b.ell
    · rw [if_pos hk]
      exact ⟨le_rfl,st.halve_width _ hw,by omega⟩
    · rw [if_neg hk]
      refine ⟨le_rfl,?_,Nat.zero_le _⟩
      apply (st.drop_width _ hw).mono
      change k ≤ 8*b.ell at hphase
      change 8*b.ell+k ≤ 16*b.ell+0
      omega
  | objective k =>
    simp only [finiteBoundaryPlan,finiteObjectivePlan,Charged.thenDo_value]
    cases (P.finiteExitPlan orig b.data b.ell S p st.tau).value with
    | no => trivial
    | yes f => trivial
    | retry =>
      by_cases hk : k < 12*b.ell
      · rw [if_pos hk]
        exact ⟨le_rfl,st.double_width _ hw,by omega⟩
      · rw [if_neg hk]
        trivial

variable {Q : Type} {R : Q → Type}

/-- All replies of any finite refinement preserve the independent
stage invariant on continuing states. -/
-- Sketch: The callback returns only point words; neither the exact
-- stage nor phase is supplied by an untrusted answer.
theorem physicalStage_step (orig : Euler.Input P.n P.m) (b : P.Setup) (S : ℕ)
    (call : P.FiniteRefine R) (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c) :
    (P.finiteStep orig b S call c).Ensures (fun z => continues (P.PhysicalStage b.ell) z.value) := by
  cases hl : c.left with
  | zero =>
    simp only [finiteStep,hl,Method.ensures_pure]
    exact P.physicalStage_boundary orig b S c hc
  | succ r =>
    simp only [finiteStep,hl]
    cases (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none => exact trivial
    | some q =>
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro out
      apply (Method.ensures_pure _ _).mpr
      cases hv : out.value with
      | none => simp [FiniteMeter.prepend,FiniteMeter.map,hv,continues]
      | some p =>
        simp only [FiniteMeter.prepend,FiniteMeter.map,hv,continues,FiniteCursor.advance]
        exact ⟨by change r ≤ 169*b.ell; have h := hc.1; rw [hl] at h; omega,hc.2⟩

end BlockFlow.MaxFlow.Input
