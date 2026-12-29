import BlockFlow.Impl.CMGPrep.NaturalWeightsExact
import BlockFlow.Impl.CMGGame.Weights

/-! The source positive bit and balance threshold are exact
observations of the same unsigned degree numerator table. -/
namespace BlockFlow.Impl.CMGPrep.NaturalWeightsWords

open Engine BlockFlow.Spec BlockFlow.Gen NaturalDegree
open BlockFlow.Impl.CMGGame

variable {n m : Nat} (G : Digraph n m)

def actualNum (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) (v : Fin n) :=
  Coordinates.read (output (source G D c P on)).2.1 v.val

def totalNum (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) :=
  (output (source G D c P on)).2.2.2

theorem actual_column (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) :
    List.ofFn (actualNum G D c P on)=(output (source G D c P on)).2.1 := by
  let x := source G D c P on
  have hlen : (output x).2.1.length=n := by
    simp [output,prepare,actual,frame,x,source,NaturalWeightsWords.n]
  apply List.ext_getElem
  · simp [hlen,x]
  · intro i hi hj
    simp [actualNum,Coordinates.read,List.getElem?_eq_getElem hj]

theorem prepared_exact (D T : Nat) (hD : 0<D) (c : Fin m → Nat)
    (P : Fin n → Nat) (on : Fin n → Bool) :
    let z := output (source G D c P on)
    ∃ p : Prepared ℚ n,
      evalRat (prepareWeights G (numValue D ∘ c) P on T)=some p ∧
      (∀ v, numValue D (actualNum G D c P on v)=p.weights.actual v) ∧
      z.2.2.1.map (numValue D)=List.ofFn p.weights.padded ∧
      numValue D (totalNum G D c P on)=p.weights.total ∧
      p.zero=0 ∧ p.threshold=p.weights.total/(6*T:ℚ) ∧
      (∀ v, p.positive v=decide (0<p.weights.actual v)) := by
  obtain ⟨w,hw,ha,hp,ht⟩ := weights_exact G D hD c P on
  let p : Prepared ℚ n :=
    ⟨w,0,w.total/(6*T:ℚ),fun v => decide (0<w.actual v)⟩
  refine ⟨p,?_,?_,hp,ht,rfl,rfl,fun _ => rfl⟩
  · have hpos : evalRat (Method.gather (R := OpRet ℚ) (fun v : Fin n => do
        let nonpos : Bool ← Method.ask (R := OpRet ℚ) (.le (w.actual v) 0)
        pure !nonpos)) = some p.positive := by
      apply evalRat_gather
      intro v
      simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure,p]
      by_cases h : w.actual v ≤ 0
      · simp [h,not_lt.mpr h]
      · simp [h,lt_of_not_ge h]
    unfold prepareWeights
    simp only [evalRat_bind,hw,Option.bind_some,evalRat_ask,replyRat]
    rw [hpos]
    rfl
  · intro v
    exact read_eq ha v

end BlockFlow.Impl.CMGPrep.NaturalWeightsWords
