import BlockFlow.Impl.CMGGame.RationalAuxScale

/-!
# Width of the common auxiliary setup prefix

Both game and repair capacity gathers start with the same six
scalar requests. The prefix supplies the checked common coefficient
grid to the continuation.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen

variable {D M J k : ℕ}

-- Sketch: Every constant and public coefficient fits the
-- common auxiliary envelope. Follow their exact numerical
-- replies, substituting the common-grid formulas in the continuation.
theorem auxPrefix_bound {X : Type} (φ ε : ℚ) (hφ : RatWidth k φ) (hε : RatWidth k ε)
    (hD : 0 < D) (finish : ℚ → ℚ → ℚ → ℚ → Method (OpRet ℚ) X) (post : X → Prop)
    (hf : ∀ eps γ sink, GridBound (coeffGrid φ ε) (coeffMass k) eps →
      GridBound (coeffGrid φ ε) (coeffMass k) γ →
      GridBound (coeffGrid φ ε) (coeffMass k) sink →
      WidthBounded (gridWidth (auxGrid D φ ε) (auxMass k M J)) (finish 0 eps γ sink) post) :
    WidthBounded (gridWidth (auxGrid D φ ε) (auxMass k M J)) (do
      let zero ← Method.ask (R := OpRet ℚ) (.const 0)
      let two ← Method.ask (R := OpRet ℚ) (.const 2)
      let twelve ← Method.ask (R := OpRet ℚ) (.const 12)
      let eps ← Method.ask (R := OpRet ℚ) (.mul ε φ)
      let γ ← Method.ask (R := OpRet ℚ) (.div eps two)
      let sink ← Method.ask (R := OpRet ℚ) (.mul twelve φ)
      finish zero eps γ sink) post := by
  let A := auxGrid D φ ε
  let K := auxMass k M J
  let W := gridWidth A K
  have hA : 0 < A := Nat.mul_pos hD (coeffGrid_pos φ ε)
  obtain ⟨hp,he,hep,hg,hs⟩ := coefficient_bounds φ ε hφ hε
  have hw (a : ℚ) (ha : GridBound (coeffGrid φ ε) (coeffMass k) a) : RatWidth W a :=
    gridWidth_of (auxCoeff_bound ha) hA
  have hzero := gridWidth_of (GridBound.zero A K) hA
  have hconst (a : ℕ) (ha : a ≤ 12) : RatWidth W (a : ℚ) :=
    gridWidth_of (show GridBound A K (a : ℚ) from ⟨Denom.natCast _ _,by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (show a ≤ K by unfold K auxMass; omega)⟩) hA
  have htwo : RatWidth W (2:ℚ) := hconst 2 (by decide)
  have htwelve : RatWidth W (12:ℚ) := hconst 12 le_rfl
  refine (widthBounded_ask W (.const 0) hzero rfl).bind fun zero hz => ?_
  subst zero
  refine (widthBounded_ask W (.const 2) htwo rfl).bind fun two ht => ?_
  subst two
  refine (widthBounded_ask W (.const 12) htwelve rfl).bind fun twelve ht' => ?_
  subst twelve
  refine (widthBounded_ask W (.mul ε φ) ⟨hw _ he,hw _ hp⟩ rfl).bind fun eps heps => ?_
  subst eps
  refine (widthBounded_ask W (.div (ε*φ) 2) ⟨hw _ hep,htwo⟩ rfl).bind fun γ hγ => ?_
  subst γ
  refine (widthBounded_ask W (.mul 12 φ) ⟨htwelve,hw _ hp⟩ rfl).bind fun sink hsink => ?_
  subst sink
  exact hf _ _ _ hep hg hs

end BlockFlow.Impl.CMGGame
