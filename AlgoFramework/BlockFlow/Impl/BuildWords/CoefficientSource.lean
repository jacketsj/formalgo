import BlockFlow.Impl.BuildWords.CoefficientTapeExact

/-! The unified exact local arithmetic tape obtains its inputs from the
original flow, slack and load coefficient fields. The denominator
alpha*h is shared with the original builder. All other input fields are
literal constants or stored source projections. -/

namespace BlockFlow.Impl.BuildWords.CoefficientTape
open Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m J L K P D W : Nat}
variable (x : IpmIn ℚ n m J L K)

def flowFields (d : ℚ) (e : Fin m) : RatFields :=
  (x.flow e,d,x.yBal (x.head e),x.yBal (x.tail e),x.yCap e,x.coeff e,
    x.yLoad (x.group e),x.cFlow e,1)
def slackFields (d : ℚ) (e : Fin m) : RatFields :=
  (x.slack e,d,x.yCap e,0,0,0,0,x.cSlack e,1)
def loadFields (d : ℚ) (j : Fin J) : RatFields :=
  (x.load j,d,x.yLoad j,0,0,x.tau,x.w j,x.cLoad j,(x.groupSize j : ℚ))

def fields (d : ℚ) (c : Fin (m+(m+J))) : RatFields :=
  match finSumFinEquiv.symm c with
  | .inl e => flowFields x d e
  | .inr r => match finSumFinEquiv.symm r with
    | .inl e => slackFields x d e
    | .inr j => loadFields x d j

private theorem literalWidths (W : Nat) :
    RatWidth (4*W+1) (0 : ℚ) ∧ RatWidth (4*W+1) (1 : ℚ) := by
  have hw : 1 < 2^(4*W+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < 4*W+1)
  exact ⟨by simp [RatWidth,hw],by simp [RatWidth,hw]⟩

theorem fields_width (h : BuildRat.SourceWidth x P D W) (d : ℚ) (hd : RatWidth (4*W+1) d)
    (hgroup : ∀ j, x.groupSize j ≤ 2^W) (c : Fin (m+(m+J))) :
    fieldsWidth (4*W+1) (fields x d c) := by
  obtain ⟨hz,ho⟩ := literalWidths W
  have hw : W ≤ 4*W+1 := by omega
  cases he : finSumFinEquiv.symm c with
  | inl e =>
    intro a ha
    simp [fields,he,flowFields,initialRat,h.coeff_one] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact hd | exact hz | exact ho | exact (h.flow_width e).mono hw |
      exact (h.bal_width _).mono hw | exact (h.cap_price_width e).mono hw |
      exact (h.load_price_width _).mono hw | exact (h.cFlow_width e).mono hw
  | inr r =>
    cases hr : finSumFinEquiv.symm r with
    | inl e =>
      intro a ha
      simp [fields,he,hr,slackFields,initialRat] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hd | exact hz | exact ho | exact (h.slack_width e).mono hw |
        exact (h.cap_price_width e).mono hw | exact (h.cSlack_width e).mono hw
    | inr j =>
      intro a ha
      simp [fields,he,hr,loadFields,initialRat] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hd | exact hz | exact ho | exact (h.load_width j).mono hw |
        exact (h.load_price_width j).mono hw | exact h.tau_width.mono hw |
        exact (h.weight_width j).mono hw | exact (h.cLoad_width j).mono hw |
        exact (RatWidth.ofNat (hgroup j)).mono (by omega)

theorem value_eq (d : ℚ) (c : Fin (m+(m+J))) :
    let z := BuildRat.coefficientVal x d c
    value (fields x d c) = (z.1,z.2.1,z.2.2,|z.1*(z.2.1-z.2.2)|) := by
  cases he : finSumFinEquiv.symm c with
  | inl e => simp [fields,he,flowFields,value,aValue,bValue,kValue,hdValue,hcValue,clValue,atValue,diffValue,prodValue,BuildRat.coefficientVal]
  | inr r =>
    cases hr : finSumFinEquiv.symm r <;>
      simp [fields,he,hr,slackFields,loadFields,value,aValue,bValue,kValue,
        hdValue,hcValue,clValue,atValue,diffValue,prodValue,BuildRat.coefficientVal] <;> ring_nf <;> simp

theorem source_compute_exact {C : Nat} (h : BuildRat.SourceWidth x P D W) (d : ℚ)
    (hd : RatWidth (4*W+1) d) (hgroup : ∀ j, x.groupSize j ≤ 2^W)
    (hc : 2^(tapeWidth (4*W+1)) ≤ C) (c : Fin (m+(m+J))) :
    let z := BuildRat.coefficientVal x d c
    compute (C,encodeFields (fields x d c)) =
      (1,encode z.1,encode z.2.1,encode z.2.2,encode |z.1*(z.2.1-z.2.2)|) := by
  rw [compute_exact (fields_width x h d hd hgroup c) hc,value_eq x d c]

end BlockFlow.Impl.BuildWords.CoefficientTape
