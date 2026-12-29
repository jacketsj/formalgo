import BlockFlow.Impl.Finite.StageWords.Controller.SeedPoint

/-! Exact source link for the starting raw primal, signed price
array and two independent reciprocal penalty arrays. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Seed
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings

-- Sketch: Each physical interval reads the original doubled
-- seed or the exact doubled slack. The source initial plan
-- stores those two values on the same half-grid.
theorem primal_source {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 n : ℕ) :
    primal (sourceInput ell H f U C2 n)=(encodePoint (initialPlan n m H f U).value).1 := by
  let x := sourceInput ell H f U C2 n
  rw [initialPlan_value]
  apply List.ext_getElem
  · simp [primal,sourceInput,Seed.m,encodePoint]; omega
  · intro i hi hj
    have ht : i < 3*m := by simpa [primal,sourceInput,Seed.m] using hi
    simp only [primal,List.getElem_map,List.getElem_range,encodePoint,List.getElem_ofFn]
    change primalEntry x i=_
    unfold primalEntry
    change (if i < m then H*flow x i else if i < 2*m then H*slack x (i-m)
      else H*flow x (i-2*m))=_
    by_cases h : i < m
    · rw [if_pos h]
      let e : Fin m := ⟨i,h⟩
      rw [show flow x i=f[e.val].toNat from source_flow ell H f U C2 n e]
      change H*f[e.val].toNat=primalRead _ (Fin.castAdd (m+m) e)
      rw [primalRead,Fin.addCases_left]
      simp
    · rw [if_neg h]
      by_cases h' : i < 2*m
      · rw [if_pos h']
        let e : Fin m := ⟨i-m,by omega⟩
        rw [show slack x (i-m)=(2*U[e.val]-f[e.val]).toNat from source_slack ell H f U C2 n e]
        have he : (⟨i,by omega⟩ : Fin (m+(m+m)))=Fin.natAdd m (Fin.castAdd m e) := by
          apply Fin.ext; simp [e]; omega
        rw [he,primalRead,Fin.addCases_right,Fin.addCases_left]
        simp
      · rw [if_neg h']
        let e : Fin m := ⟨i-2*m,by omega⟩
        rw [show flow x (i-2*m)=f[e.val].toNat from source_flow ell H f U C2 n e]
        have he : (⟨i,by omega⟩ : Fin (m+(m+m)))=Fin.natAdd m (Fin.natAdd m e) := by
          apply Fin.ext; simp [e]; omega
        rw [he,primalRead,Fin.addCases_right,Fin.addCases_right]
        simp

-- Sketch: The source price read always returns the zero pair.
theorem prices_source {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 n : ℕ) :
    prices (sourceInput ell H f U C2 n)=(encodePoint (initialPlan n m H f U).value).2 := by
  rw [initialPlan_value]
  apply List.ext_getElem
  · simp [prices,encodePoint,sourceInput,Seed.n,Seed.m]; omega
  · intro i hi hj
    simp only [prices,List.getElem_replicate,encodePoint,List.getElem_ofFn]
    change (0,0)=priceRead _ _
    refine Fin.addCases ?_ ?_ (⟨i,by simpa [encodePoint] using hj⟩ : Fin (n+(m+m)))
    · intro v; simp [priceRead]
    · intro e
      refine Fin.addCases ?_ ?_ e
      · intro j; simp only [priceRead,Fin.addCases_right,Fin.addCases_left,Vector.getElem_replicate]
      · intro j; simp only [priceRead,Fin.addCases_right,Fin.addCases_left,Vector.getElem_replicate]

-- Sketch: Source fraction division defaults to the same valid
-- pair for a zero denominator and otherwise preserves its
-- unreduced numerator and denominator exactly.
theorem flowPenalty_source {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 n : ℕ) :
    flowPenalty (sourceInput ell H f U C2 n)=(encodeStage (StageData.initial f U C2).value).2.1 := by
  simp only [StageData.initial,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,encodeStage,
    Vector.getElem_ofFn]
  apply List.ext_getElem
  · simp [flowPenalty,sourceInput,Seed.m]
  · intro i hi hj
    let e : Fin m := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    simp only [flowPenalty,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change NatFraction.div (2,1) (flow (sourceInput ell H f U C2 n) e.val,1)=
      ((2:Fraction)/(f[e.val].toNat:Fraction)).words
    rw [source_flow, Fraction.words_div]
    rfl

-- Sketch: The slack interval uses the same raw signed
-- subtraction and unreduced fraction division.
theorem slackPenalty_source {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 n : ℕ) :
    slackPenalty (sourceInput ell H f U C2 n)=(encodeStage (StageData.initial f U C2).value).2.2 := by
  simp only [StageData.initial,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,encodeStage,
    Vector.getElem_ofFn]
  apply List.ext_getElem
  · simp [slackPenalty,sourceInput,Seed.m]
  · intro i hi hj
    let e : Fin m := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    simp only [slackPenalty,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change NatFraction.div (2,1) (slack (sourceInput ell H f U C2 n) e.val,1)=
      ((2:Fraction)/((2*U[e.val]-f[e.val]).toNat:Fraction)).words
    rw [source_slack,Fraction.words_div]
    rfl

/-- Complete primitive seed cursor equality on its original
stored vectors and integer objective data. -/
-- Sketch: Substitute the four actual array links and identical
-- phase, remaining-refinement count, and objective fraction.
theorem source_output (P : BlockFlow.MaxFlow.Input) (ell H : ℕ)
    (f U : Vector ℤ P.redEdges) (C2 : ℕ) :
    output (sourceInput ell H f U C2 P.n)=
      encodeCursor P ⟨.penalty 0,169*ell,(initialPlan P.n P.redEdges H f U).value,
        (StageData.initial f U C2).value⟩ := by
  unfold output encodeCursor
  rw [primal_source,prices_source,flowPenalty_source,slackPenalty_source]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Seed
