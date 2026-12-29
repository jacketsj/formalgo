import BlockFlow.Impl.BuildWords.CoefficientBatch
import BlockFlow.Impl.BuildWords.CoefficientSource

/-! The batched scratch-register program produces the original indexed
rational coefficients and f0 values in coordinate order. The shared
denominator is retained once, and each row contains only the other
raw source fields. -/

namespace BlockFlow.Impl.BuildWords.CoefficientBatch
open Engine.RationalWords BlockFlow.Gen

variable {n m J L K P D W : Nat}
variable (x : IpmIn ℚ n m J L K)

def rowRaw (f : CoefficientTape.Fields) : Row := (f.1,f.2.2)

def pack (C : Nat) (d : ℚ) : Env :=
  (C,encode d,m+(m+J),List.ofFn (fun c : Fin (m+(m+J)) =>
    rowRaw (CoefficientTape.encodeFields (CoefficientTape.fields x d c))))

private theorem row_read (C : Nat) (d : ℚ) (c : Fin (m+(m+J))) :
    RegisterBatch.header (pack x C d) c.val = rowRaw (CoefficientTape.encodeFields (CoefficientTape.fields x d c)) := by
  simp [RegisterBatch.header,pack,Engine.Coordinates.read,c.isLt]

private theorem combine_eq (d : ℚ) (c : Fin (m+(m+J))) :
    combine (encode d) (rowRaw (CoefficientTape.encodeFields (CoefficientTape.fields x d c))) =
      CoefficientTape.encodeFields (CoefficientTape.fields x d c) := by
  cases he : finSumFinEquiv.symm c with
  | inl e => simp [combine,rowRaw,CoefficientTape.fields,he,CoefficientTape.flowFields,CoefficientTape.encodeFields]
  | inr r => cases hr : finSumFinEquiv.symm r <;> simp [combine,rowRaw,CoefficientTape.fields,he,hr,
    CoefficientTape.slackFields,CoefficientTape.loadFields,CoefficientTape.encodeFields]

private theorem rowResult_eq (C : Nat) (d : ℚ) (c : Fin (m+(m+J))) :
    RegisterBatch.rowResult 10 19 field observe
      (RegisterBatch.allocated (B := CoefficientTape.Result) 10 19 CoefficientTape.instruction (pack x C d)).1 c.val =
    CoefficientTape.compute (C,CoefficientTape.encodeFields (CoefficientTape.fields x d c)) := by
  unfold RegisterBatch.rowResult RegisterBatch.allocated
  dsimp only
  rw [row_read x]
  unfold field
  change observe (Registers.output ((C,10,(List.range 10).map CoefficientTape.instruction),
      (1,(List.range 19).map (fun i => CoefficientTape.register
        (0,combine (encode d) (rowRaw (CoefficientTape.encodeFields (CoefficientTape.fields x d c)))) i)))).2 = _
  rw [combine_eq x]
  rfl

/-- All physical coefficient rows, including their absolute f0
products, equal the source builder's exact rational arithmetic. -/
theorem build_exact {C : Nat} (h : BuildRat.SourceWidth x P D W) (d : ℚ)
    (hd : RatWidth (4*W+1) d) (hgroup : ∀ j, x.groupSize j ≤ 2^W)
    (hc : 2^(CoefficientTape.tapeWidth (4*W+1)) ≤ C) :
    (build (pack x C d)).2.2 = List.ofFn (fun c : Fin (m+(m+J)) =>
      let z := BuildRat.coefficientVal x d c
      (1,encode z.1,encode z.2.1,encode z.2.2,encode |z.1*(z.2.1-z.2.2)|)) := by
  unfold build
  rw [RegisterBatch.build_rows]
  apply List.ext_getElem
  · simp [pack]
  · intro i h₁ h₂
    let c : Fin (m+(m+J)) := ⟨i,by simpa using h₂⟩
    have he := (rowResult_eq x C d c).trans (CoefficientTape.source_compute_exact x h d hd hgroup hc c)
    simpa [pack,c] using he

end BlockFlow.Impl.BuildWords.CoefficientBatch
