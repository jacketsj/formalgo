import Engine.Library.EulerWords.Adjustment
import BlockFlow.Gen.BinaryRounding.Words.EulerCorrect
import BlockFlow.Gen.BinaryRounding.EulerPass

/-! Exact integer signed-cost and halving correspondence for the
physical Euler rounding bit. The actual orientation mark array
and old numerator words reproduce the source's global reversal
decision and every adjusted integer quotient. -/

namespace BlockFlow.Gen.BinaryRounding.Words
open Engine Engine.Library Engine.FixedGrid Engine.Library.EulerWords.Adjustment

variable {m : ℕ}

/-- Every physical orientation mark is encoded at its original
edge position. -/
def MarksRep (a : List ℕ) (marks : Euler.Marks m) : Prop :=
  a=List.ofFn (fun e : Fin m => orientCode marks[e.val])

private theorem mark_read {a : List ℕ} {marks : Euler.Marks m} (h : MarksRep a marks) (e : Fin m) :
    Coordinates.read a e.val=orientCode marks[e.val] := by
  unfold MarksRep at h
  rw [h]
  simp [Coordinates.read,e.isLt]

-- Sketch: Reading the retained signed cost and orientation
-- code reproduces the source signed multiplication.
theorem signedTerm_eq {a : List ℕ} {c : List Parts} {marks : Euler.Marks m} {cost : Vector ℤ m}
    (ha : MarksRep a marks) (hc : IntVectorRep c cost) (e : Fin m) :
    integer (term (a,c) e.val)=vectorFn cost e*Euler.signed marks e := by
  unfold term Euler.signed
  rw [mark_read ha e]
  cases h : marks[e.val] with
  | none => simp [orientCode,Euler.markSign]
  | some b =>
    cases b <;> simp [orientCode,Euler.markSign,integer_negate,hc.entry e,vectorFn]

-- Sketch: The actual edge enumeration accumulates the same
-- exact source signed terms.
theorem signedCostFold_eq {a : List ℕ} {c : List Parts} {marks : Euler.Marks m} {cost : Vector ℤ m}
    (ha : MarksRep a marks) (hc : IntVectorRep c cost) (es : List (Fin m)) (s : Parts) :
    integer ((es.map Fin.val).foldl (sumStep (a,c)) s)=
      (signedCostFold cost marks es (integer s)).value := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.foldl_cons,signedCostFold,Charged.thenDo_value]
    rw [ih]
    unfold sumStep
    rw [integer_add,signedTerm_eq ha hc e,signedCostStep_value]

-- Sketch: Replace the actual mark array length by the original
-- edge count and its range by the finite enumeration.
theorem signedCost_eq {a : List ℕ} {c : List Parts} {marks : Euler.Marks m} {cost : Vector ℤ m}
    (ha : MarksRep a marks) (hc : IntVectorRep c cost) :
    integer (total (a,c))=(signedCostPlan cost marks).value := by
  have hl : a.length=m := by unfold MarksRep at ha; simp [ha]
  have hr : (List.finRange m).map Fin.val=List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  unfold total signedCostPlan
  change integer ((List.range a.length).foldl (sumStep (a,c)) (0,0))=_
  rw [hl,←hr]
  exact signedCostFold_eq ha hc _ (0,0)

-- Sketch: Natural sign parts compare exactly to signed zero.
theorem flipWord_eq (s : Parts) :
    flipWord s=(if 0 < integer s then 1 else 0) := by
  unfold flipWord integer
  have h : s.2 < s.1 ↔ 0 < (s.1:ℤ)-s.2 := by omega
  by_cases hb : s.2 < s.1
  · rw [if_pos hb,if_pos (h.mp hb)]
  · rw [if_neg hb,if_neg (fun hh => hb (h.mpr hh))]

-- Sketch: The mark/sign cases select the same source integer
-- adjustment, and the exact signed floor realizes its halving.
theorem halfEntry_eq {N : Vector ℤ m} {marks : Euler.Marks m}
    {a : List ℕ} {f : List Parts} (hm : MarksRep a marks) (hf : IntVectorRep f N) (flip : Bool)
    (e : Fin m) :
    integer (halfEntry (f,a,if flip then 1 else 0) e.val)=adjustedEntry N marks flip e/2 := by
  unfold halfEntry adjustedEntry
  rw [integer_floorParts,mark_read hm e]
  have hone : integer (1,0)=1 := rfl
  cases h : marks[e.val] with
  | none => simp [orientCode,hf.entry e,vectorFn]
  | some b =>
    cases b <;> cases flip <;>
      simp [orientCode,integer_add,integer_sub,hone,hf.entry e,vectorFn]

/-- Exact physical half-array after the chosen source reversal. -/
-- Sketch: Apply the local exact quotient at every original
-- edge coordinate and retain the original allocated length.
theorem halfOutput_rep {N : Vector ℤ m} {marks : Euler.Marks m}
    {a : List ℕ} {f : List Parts} (hm : MarksRep a marks) (hf : IntVectorRep f N) (flip : Bool)
    {A : Vector ℤ m} (hA : ∀ e : Fin m,A[e.val]=adjustedEntry N marks flip e/2) :
    IntVectorRep (halfOutput (f,a,if flip then 1 else 0)) A := by
  refine ⟨(halfOutput_length _).trans hf.length,?_⟩
  intro e
  rw [halfOutput_entry _ _ (hf.length ▸ e.isLt),halfEntry_eq hm hf flip e,←hA e]

end BlockFlow.Gen.BinaryRounding.Words
