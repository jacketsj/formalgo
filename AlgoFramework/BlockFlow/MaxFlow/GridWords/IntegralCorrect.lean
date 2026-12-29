import BlockFlow.MaxFlow.GridWords.Integral
import BlockFlow.MaxFlow.GridIntegralPlan
import BlockFlow.Gen.BinaryRounding.Words.LoopCorrect
import BlockFlow.Gen.BinaryRounding.Words.GraphIndependent
import BlockFlow.Gen.GridCertificate.Words.Correct

/-! Exact physical integral recovery after an accepted grid test.
The retained certificate graph and cost arrays represent the
same reduction as the source. The physical binary loop therefore
returns the same original-edge integral vector. -/

namespace BlockFlow.MaxFlow.GridWords.Integral
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.BinaryRounding.Words

variable (P : BlockFlow.MaxFlow.Input)

/-- Raw recovery input from the actual retained certificate
arrays and original edge count. -/
def fromCertificate (b : ℕ) (a : BlockFlow.Gen.GridCertificate.Words.Input) : Input :=
  ((b,P.m),a.1,BlockFlow.Gen.GridCertificate.Words.cost a,BlockFlow.Gen.GridCertificate.Words.flow a)

-- Sketch: The nonnegative natural difference of the stored
-- sign parts is exactly the integer's natural conversion.
theorem entry_toNat (x : List Parts × ℕ) (i : ℕ) :
    entry x i=(integer (Coordinates.read x.1 i)).toNat := by
  unfold entry integer
  generalize Coordinates.read x.1 i=q
  rcases q with ⟨a,b⟩
  change a-b=((a:ℤ)-b).toNat
  by_cases hb : b≤a
  · rw [←Int.natCast_sub hb]
    simp
  · have hn : (a:ℤ)-b≤0 := by omega
    simp [Nat.sub_eq_zero_of_le (by omega : a≤b),Int.toNat_of_nonpos hn]

-- Sketch: The actual original-edge prefix reads one represented
-- final integral signed word and applies its exact natural conversion.
theorem restrict_output {Y : Vector ℤ P.redEdges} {f : List Parts} (h : IntVectorRep f Y) :
    restrictOutput (f,P.m)=List.ofFn (fun e : Fin P.m => (P.restrictPlan Y).value[e.val]) := by
  apply List.ext_getElem
  · simp [restrictOutput]
  · intro i hi hj
    let e : Fin P.m := ⟨i,by simpa using hj⟩
    have he := h.entry (Fin.castAdd (2*P.n+2) e)
    have hr := congrFun (P.restrictPlan_value Y) e
    simp only [restrictOutput,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [entry_toNat]
    change (integer (Coordinates.read f (Fin.castAdd (2*P.n+2) e).val)).toNat=_
    rw [he]
    exact hr.symm

/-- Physical integral recovery agrees with source rounding and
restriction on any represented retained certificate. -/
-- Sketch: The actual prepared CSR is exactly the represented
-- original oriented incidence table; the retained numerator
-- and costs meet the physical bit-loop representation.
theorem certificate_output (b : ℕ) (a : BlockFlow.Gen.GridCertificate.Words.Input)
    (A : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges)
    (ha : BlockFlow.Gen.GridCertificate.Words.Rep a A) :
    output (fromCertificate P b a)=List.ofFn (fun e : Fin P.m =>
      (P.restrictPlan (roundBitsPlan A.graph A.cost b A.flow).value).value[e.val]) := by
  have h : PassRep (loopInput (fromCertificate P b a)).2 A.graph A.cost A.flow := by
    refine ⟨ha.graph,?_,ha.cost,ha.flow⟩
    change ArcRowsWords.output a.1=_
    rw [ha.graph]
  exact restrict_output P (h.bits b)

/-- Replace the retained certificate graph/cost with the
source's own reduced graph/cost construction. The actual
physical original-edge output matches the source integral plan. -/
-- Sketch: Both reduced endpoint tables represent the same
-- original reduction, and both actual cost tables represent
-- its integral reduced cost. Complete binary rounding is
-- invariant under their old enabled masks.
theorem integral_output (b : ℕ) (a : BlockFlow.Gen.GridCertificate.Words.Input)
    (A : BlockFlow.Gen.GridCertificate.Input P.n P.redEdges)
    (ha : BlockFlow.Gen.GridCertificate.Words.Rep a A)
    (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (hg : storedGraph A.graph=P.redGraph) (hc : vectorFn A.cost=P.redCostInt) :
    output (fromCertificate P b a)=List.ofFn (fun e : Fin P.m =>
      (P.gridIntegralPlan orig b A.flow).value[e.val]) := by
  rw [certificate_output P b a A ha]
  have hg' := hg.trans (P.redStoredPlan_graph orig ho).symm
  have hc' : A.cost=P.redCostPlan.value := by
    ext i hi
    exact (congrFun hc ⟨i,hi⟩).trans ((congrFun P.redCostPlan_value ⟨i,hi⟩).symm)
  rw [roundBitsPlan_graph hg',hc']
  rfl

end BlockFlow.MaxFlow.GridWords.Integral
