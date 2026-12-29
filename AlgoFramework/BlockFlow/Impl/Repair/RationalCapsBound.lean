import BlockFlow.Impl.CMGGame.RationalAuxCapsBound
import BlockFlow.Impl.CMGPrep.RationalWeightsBound
import BlockFlow.Impl.Repair.Capacities

/-!
# Common capacity width of repair calls

The repair boundary degree scan retains the original grid.
The returned source amount adds this boundary degree to its loss
product, while the remaining two arms use the same checked public
coefficients as the game.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.CMGPrep

variable {n m D M J k : ℕ} {φ ε : ℚ}

-- Sketch: The boundary-degree scan and subsequent bit mask
-- preserve the original denominator and degree magnitude.
theorem outerM_bound (G : Digraph n m) (c : Fin m → ℚ) (parent removed : Fin n → Bool)
    (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) :
    WidthBounded (gridWidth D (degreeMass m M)) (outerM G c parent removed)
      (fun out => ∀ v, GridBound D (degreeMass m M) (out v)) := by
  unfold outerM
  have hM : m*(2*M) ≤ degreeMass m M := by unfold degreeMass; omega
  refine ((degreeM_bound G c (selected G parent removed) hc hD).widen
    (gridWidth_le le_rfl hM)).bind fun d hd => ?_
  refine (widthBounded_ask _ (.const 0)
    (gridWidth_of (GridBound.zero D (degreeMass m M)) hD) rfl).bind fun z hz => ?_
  subst z
  refine RatBounded.pure ?_
  intro v
  change GridBound D (degreeMass m M) (if parent v && !removed v then d v else 0)
  split
  · exact (hd v).mono dvd_rfl hM
  · exact GridBound.zero _ _

-- Sketch: The repair source uses one bounded loss product and
-- adds the checked outside degree on the same auxiliary grid.
theorem repairSource_bound (eps weight outer : ℚ) (parent : Bool)
    (he : GridBound (coeffGrid φ ε) (coeffMass k) eps)
    (hw : GridBound D J weight) (ho : GridBound D J outer)
    (hD : 0 < D) :
    WidthBounded (auxBits D M J k φ ε) (sourceArm eps 0 weight outer parent)
      (AuxBound D M J k φ ε) := by
  unfold sourceArm
  split
  · refine (auxMul_bound (M := M) he hw hD).bind fun loss hloss => ?_
    have ho' : GridBound (auxGrid D φ ε) J outer := ho.mono (dvd_mul_right _ _) le_rfl
    have hm : J+coeffMass k*J ≤ auxMass k M J := by
      unfold auxMass
      rw [show 2*coeffMass k*J = coeffMass k*J+coeffMass k*J by ring]
      omega
    exact (gridAdd ho' hloss (auxGrid_pos hD) hm).mono (fun _ h => h.mono dvd_rfl hm)
  · exact RatBounded.pure (GridBound.zero _ _)

-- Sketch: The checked outer scan gives the repair's source
-- boundary term. Apply the same coefficient prefix and product
-- gathers, then assemble the original and terminal blocks.
theorem repairCaps_bound (G : Digraph n m) (c : Fin m → ℚ) (parent removed : Fin n → Bool)
    (weight : Fin n → ℚ) (hc : ∀ e, GridBound D M (c e))
    (hw : ∀ v, GridBound D (degreeMass m M) (weight v))
    (hφ : RatWidth k φ) (hε : RatWidth k ε) (hD : 0 < D) :
    WidthBounded (auxBits D M (degreeMass m M) k φ ε)
      (repairCaps G c parent removed φ ε weight)
      (fun out => ∀ e, AuxBound D M (degreeMass m M) k φ ε (out e)) := by
  unfold repairCaps
  have hA : D ≤ auxGrid D φ ε := Nat.le_mul_of_pos_right _ (coeffGrid_pos φ ε)
  have hJ : degreeMass m M ≤ auxMass k M (degreeMass m M) := by unfold auxMass; omega
  refine ((outerM_bound G c parent removed hc hD).widen (gridWidth_le hA hJ)).bind fun outer ho => ?_
  refine auxPrefix_bound φ ε hφ hε hD (D := D) (M := M) (J := degreeMass m M)
    (fun zero eps γ sink => do
      let x ← Method.gather (fun v => if parent v then
        (Method.ask (R := OpRet ℚ) (.mul γ (weight v)) : Method (OpRet ℚ) ℚ) else pure zero)
      let sw ← Method.gather (fun v => sourceArm eps zero (weight v) (outer v) (parent v))
      let tw ← Method.gather (fun v => if parent v && !removed v then
        (Method.ask (R := OpRet ℚ) (.mul sink (weight v)) : Method (OpRet ℚ) ℚ) else pure zero)
      pure (assemble G c parent zero ⟨x,sw,tw⟩)) _ ?_
  intro eps γ sink he hg hs
  refine (RatBounded.gather (A := ℚ) (post := AuxBound D M (degreeMass m M) k φ ε) (by exact GridBound.zero _ _)
    (fun v => maskedAuxMul_bound (M := M) (parent v) hg (hw v) hD)).bind fun x hx => ?_
  refine (RatBounded.gather (A := ℚ) (post := AuxBound D M (degreeMass m M) k φ ε) (by exact GridBound.zero _ _)
    (fun v => repairSource_bound (M := M) eps (weight v) (outer v) (parent v)
      he (hw v) (ho v) hD)).bind fun s hsrc => ?_
  refine (RatBounded.gather (A := ℚ) (post := AuxBound D M (degreeMass m M) k φ ε) (by exact GridBound.zero _ _)
    (fun v => maskedAuxMul_bound (M := M) (parent v && !removed v) hs (hw v) hD)).bind fun t ht => ?_
  exact RatBounded.pure (assemble_bound G c parent ⟨x,s,t⟩ hc hx hsrc ht)

end BlockFlow.Impl.Repair
