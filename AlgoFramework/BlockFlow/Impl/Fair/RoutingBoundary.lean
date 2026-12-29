import BlockFlow.Impl.Fair.RoutingPlan
import BlockFlow.Impl.Fair.WidthWords
import BlockFlow.Impl.Fair.InverseExact

/-!
# Addressing the two capacity columns

The progress row is the only row whose edge indices access the
temporary half-width table. Offset all other indices by m, with
no sorting or removal of repeated edges.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L D w : ℕ} (u : BoxData ℚ m) (c : Fin m → ℚ)

def capacities : Fin (m+m) → ℚ := Fin.addCases (WidthWords.value u) c

def addresses (rows : RowData n m (L+1)) (i : Fin (L+1)) :=
  (Buckets.row rows.edges i).map
    (Fin.cases (Fin.castAdd m) (fun _ : Fin L => Fin.natAdd m) i)

def localCaps (L : ℕ) : Fin (L+1) → Fin m → ℚ :=
  Fin.cases (WidthWords.value u) (fun _ => c)

theorem lookup (rows : RowData n m (L+1)) (i : Fin (L+1)) :
    (addresses rows i).map (capacities u c) =
      (Buckets.row rows.edges i).map (localCaps u c L i) := by
  cases i using Fin.cases <;>
    simp only [addresses,capacities,localCaps,List.map_map,Function.comp_def,
      Fin.cases_zero,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right]

theorem cells (hu : Trace.Box D w u) (hc : Trace.Cells D w c) :
    Trace.Cells (D*2) (w+1) (capacities u c) := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [capacities,Fin.addCases_left,Fin.addCases_right] using WidthWords.cells hu j
  | right j =>
    simpa only [capacities,Fin.addCases_left,Fin.addCases_right] using hc.relax (dvd_mul_right D 2) (Nat.le_succ _) j

-- Sketch: The allocated table implements concatenation for all
-- lengths, including the empty pair.
theorem joined_eq (a b : List Words) : joined (a,b) = a ++ b := by
  unfold joined
  apply List.ext_getElem
  · simp [joined]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    simp only [readPair,Coordinates.read]
    split
    · next h => rw [List.getElem_append_left h,List.getElem?_eq_getElem h]; rfl
    · next h =>
      have hb : i-a.length < b.length := by rw [List.length_append] at hj; omega
      rw [List.getElem_append_right (by omega),List.getElem?_eq_getElem hb]
      rfl

theorem joined_columns :
    joined (List.ofFn (encode ∘ WidthWords.value u),List.ofFn (encode ∘ c)) =
      List.ofFn (encode ∘ capacities u c) := by
  rw [joined_eq,List.ofFn_add (n := m) (m := m) (f := encode ∘ capacities u c)]
  congr 1
  · apply congrArg List.ofFn
    funext i
    change encode (WidthWords.value u i) = encode (capacities u c (Fin.castAdd m i))
    rw [capacities,Fin.addCases_left]
  · simp only [Function.comp_def,capacities,Fin.addCases_right]

end BlockFlow.Impl.Fair.RoutingWords
