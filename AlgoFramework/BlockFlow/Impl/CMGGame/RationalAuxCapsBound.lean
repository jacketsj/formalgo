import BlockFlow.Impl.CMGGame.RationalAuxPrefix

/-!
# Width of the round capacity vector

Each terminal arm is a product of one of the shared public
coefficients and the prepared degree, or a sum of two such products.
The original edge block retains the original capacity grid.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m D M J k : ℕ} {φ ε : ℚ}

/-- The common capacity bound for the round and repair arrays. -/
abbrev AuxBound (D M J k : ℕ) (φ ε : ℚ) :=
  GridBound (auxGrid D φ ε) (auxMass k M J)

/-- Width of every auxiliary capacity construction query. -/
def auxBits (D M J k : ℕ) (φ ε : ℚ) : ℕ :=
  gridWidth (auxGrid D φ ε) (auxMass k M J)

-- Sketch: The common product grid has positive denominator.
theorem auxGrid_pos (hD : 0 < D) : 0 < auxGrid D φ ε :=
  Nat.mul_pos hD (coeffGrid_pos φ ε)

-- Sketch: Multiplication by a supplied checked coefficient and
-- degree produces a bounded terminal amount on the auxiliary grid.
theorem auxMul_bound {a b : ℚ} (ha : GridBound (coeffGrid φ ε) (coeffMass k) a)
    (hb : GridBound D J b) (hD : 0 < D) :
    WidthBounded (auxBits D M J k φ ε) (Method.ask (R := OpRet ℚ) (.mul a b))
      (GridBound (auxGrid D φ ε) (coeffMass k*J)) := by
  have hA : 0 < auxGrid D φ ε := auxGrid_pos hD
  have ha' : AuxBound D M J k φ ε a := auxCoeff_bound ha
  have hb' : AuxBound D M J k φ ε b :=
    hb.mono (dvd_mul_right _ _) (by unfold auxMass; omega)
  exact (widthBounded_ask _ (.mul a b) ⟨gridWidth_of ha' hA,gridWidth_of hb' hA⟩ rfl).mono
    fun x hx => hx.symm ▸ auxProduct_bound ha hb

-- Sketch: An inactive mask returns integral zero, otherwise the
-- product of the same checked coefficient and degree.
theorem maskedAuxMul_bound (test : Bool) {a b : ℚ}
    (ha : GridBound (coeffGrid φ ε) (coeffMass k) a) (hb : GridBound D J b) (hD : 0 < D) :
    WidthBounded (auxBits D M J k φ ε)
      (if test then (Method.ask (R := OpRet ℚ) (.mul a b) : Method (OpRet ℚ) ℚ)
        else pure (0 : ℚ)) (AuxBound D M J k φ ε) := by
  split
  · exact (auxMul_bound (M := M) ha hb hD).mono
      (fun _ h => h.mono dvd_rfl (by
        unfold auxMass
        rw [show 2*coeffMass k*J = coeffMass k*J+coeffMass k*J by ring]
        omega))
  · exact RatBounded.pure (GridBound.zero _ _)

-- Sketch: The source coefficient combines a loss product and an
-- optional source product, both on the same auxiliary grid.
theorem sourceArm_bound (eps : ℚ) (weight : ℚ) (parent active right : Bool)
    (hφ : GridBound (coeffGrid φ ε) (coeffMass k) φ)
    (heps : GridBound (coeffGrid φ ε) (coeffMass k) eps) (hw : GridBound D J weight)
    (hD : 0 < D) :
    WidthBounded (auxBits D M J k φ ε) (sourceArm φ eps 0 weight parent active right)
      (AuxBound D M J k φ ε) := by
  unfold sourceArm
  have hmass : coeffMass k*J + coeffMass k*J ≤ auxMass k M J := by
    unfold auxMass
    rw [show 2*coeffMass k*J = coeffMass k*J+coeffMass k*J by ring]
    omega
  split
  · refine (auxMul_bound (M := M) heps hw hD).bind fun loss hloss => ?_
    split
    · refine (auxMul_bound (M := M) hφ hw hD).bind fun source hs => ?_
      exact (gridAdd hs hloss (auxGrid_pos hD) hmass).mono
        (fun _ h => h.mono dvd_rfl hmass)
    · exact RatBounded.pure (hloss.mono dvd_rfl (by omega))
  · exact RatBounded.pure (GridBound.zero _ _)

-- Sketch: The block assembly reads only already checked entries
-- of the original vector or the three auxiliary arms.
theorem assemble_bound (G : Digraph n m) (c : Fin m → ℚ) (parent : Fin n → Bool)
    (a : Arms ℚ n) (hc : ∀ e, GridBound D M (c e))
    (hx : ∀ v, AuxBound D M J k φ ε (a.x v))
    (hs : ∀ v, AuxBound D M J k φ ε (a.source v))
    (ht : ∀ v, AuxBound D M J k φ ε (a.sink v)) :
    ∀ e, AuxBound D M J k φ ε (assemble G c parent 0 a e) := by
  intro e
  refine Fin.addCases (fun j => ?_) (fun j => ?_) e
  · simp only [assemble,Fin.addCases_left]
    split
    · exact auxInput_bound (hc j)
    · exact GridBound.zero _ _
  · refine Fin.addCases (fun v => ?_) (fun j => ?_) j
    · simpa [assemble] using hx v
    · refine Fin.addCases (fun v => ?_) (fun v => ?_) j
      · simpa [assemble] using hs v
      · simpa only [assemble,Fin.addCases_right] using ht v

-- Sketch: Use the shared coefficient prefix, then gather each
-- terminal block using its checked product or source formula.
theorem roundCaps_bound (G : Digraph n m) (c : Fin m → ℚ) (parent active right : Fin n → Bool)
    (weight : Fin n → ℚ) (hc : ∀ e, GridBound D M (c e)) (hw : ∀ v, GridBound D J (weight v))
    (hφ : RatWidth k φ) (hε : RatWidth k ε) (hD : 0 < D) :
    WidthBounded (auxBits D M J k φ ε) (roundCaps G c parent active right φ ε weight)
      (fun out => ∀ e, AuxBound D M J k φ ε (out e)) := by
  unfold roundCaps auxBits
  refine auxPrefix_bound φ ε hφ hε hD (D := D) (M := M) (J := J) (fun zero eps γ sink => do
    let x ← Method.gather (fun v => if parent v then
      (Method.ask (R := OpRet ℚ) (.mul γ (weight v)) : Method (OpRet ℚ) ℚ) else pure zero)
    let sw ← Method.gather (fun v => sourceArm φ eps zero (weight v) (parent v) (active v) (right v))
    let tw ← Method.gather (fun v => if parent v && right v then
      (Method.ask (R := OpRet ℚ) (.mul sink (weight v)) : Method (OpRet ℚ) ℚ) else pure zero)
    pure (assemble G c parent zero ⟨x,sw,tw⟩)) _ ?_
  intro eps γ sink he hg hs
  have hφ' := (coefficient_bounds φ ε hφ hε).1
  refine (RatBounded.gather (A := ℚ) (post := AuxBound D M J k φ ε) (by exact GridBound.zero _ _)
    (fun v => maskedAuxMul_bound (M := M) (parent v) hg (hw v) hD)).bind fun x hx => ?_
  refine (RatBounded.gather (A := ℚ) (post := AuxBound D M J k φ ε) (by exact GridBound.zero _ _)
    (fun v => sourceArm_bound (M := M) eps (weight v) (parent v) (active v) (right v)
      hφ' he (hw v) hD)).bind fun s hsrc => ?_
  refine (RatBounded.gather (A := ℚ) (post := AuxBound D M J k φ ε) (by exact GridBound.zero _ _)
    (fun v => maskedAuxMul_bound (M := M) (parent v && right v) hs (hw v) hD)).bind fun t ht => ?_
  exact RatBounded.pure (assemble_bound G c parent ⟨x,s,t⟩ hc hx hsrc ht)

end BlockFlow.Impl.CMGGame
