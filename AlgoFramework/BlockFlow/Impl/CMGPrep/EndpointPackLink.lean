import Engine.RationalEndpointPack
import BlockFlow.Impl.CMGPrep.EndpointGraphWord

/-! # Link physical graph array preparation to the edge scan

The physical packer reads endpoint indices and canonical weights
from the stored graph arrays. Its selected-degree mode also
reads a selection bit per edge. The resulting table is exactly
the input of the verified endpoint controller.
-/

namespace BlockFlow.Impl.CMGPrep.EndpointCells

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n m : Nat} (G : Digraph n m)

def graphEdges : List (Nat × Nat) :=
  List.ofFn (fun e : Fin m => ((G.tail e).val,(G.head e).val))

def degreeSource (D M : Nat) (c : Fin m → ℚ) (selected : Fin m → Bool) : EndpointPack.Source :=
  (2^(gridWidth D (m*(2*M))),n,m,0,graphEdges G,List.ofFn (encode ∘ c),
    List.ofFn (fun e => if selected e then 1 else 0))

def inflowSource (D M : Nat) (c : Fin m → ℚ) : EndpointPack.Source :=
  (2^(gridWidth D (m*(2*M))),n,m,1,graphEdges G,List.ofFn (encode ∘ c),[])

-- Sketch: At an in-range edge, each physical array lookup
-- selects the source record at that edge. The degree mask and
-- equality of natural endpoint indices implement the same branch.
theorem degreeSource_record (D M : Nat) (c : Fin m → ℚ) (selected : Fin m → Bool) (e : Fin m) :
    EndpointPack.record (degreeSource G D M c selected) e.val =
      pack (degreeRecord G c selected e) := by
  unfold EndpointPack.record EndpointPack.edges EndpointPack.values EndpointPack.masks EndpointPack.mode
    degreeSource graphEdges degreeRecord pack
  simp only [List.getElem?_ofFn, e.isLt, dite_true, Option.getD_some, Function.comp_apply,
    show (0:Nat) ≠ 1 by decide, if_false]
  by_cases h : G.tail e = G.head e
  · simp [h]
    rfl
  · have hv : (G.tail e).val ≠ (G.head e).val := fun he => h (Fin.ext he)
    cases hs : selected e <;> simp [hs,h,hv] <;> rfl

-- Sketch: The inflow mode skips selection and always issues
-- a tail subtraction and a head addition.
theorem inflowSource_record (D M : Nat) (c : Fin m → ℚ) (e : Fin m) :
    EndpointPack.record (inflowSource G D M c) e.val = pack (inflowRecord G c e) := by
  unfold EndpointPack.record EndpointPack.edges EndpointPack.values EndpointPack.mode
    inflowSource graphEdges inflowRecord pack
  simp [List.getElem?_ofFn,e.isLt,Function.comp_apply]

private theorem map_record (entry : Nat → EndpointFold.Record)
    (r : Fin m → Record) (h : ∀ e : Fin m, entry e.val = pack (r e)) :
    (List.range m).map entry = ((List.finRange m).map r).map pack := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have he : i < m := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
    exact h ⟨i,he⟩

-- Sketch: Compare the packed record list pointwise, and
-- recognize the canonical zero-filled vertex table.
theorem degreeSource_pack (D M : Nat) (c : Fin m → ℚ) (selected : Fin m → Bool) :
    EndpointPack.pack (degreeSource G D M c selected) = degreeInput G D M c selected := by
  have h := map_record _ _ (degreeSource_record G D M c selected)
  unfold EndpointPack.pack EndpointPack.finish EndpointPack.compact EndpointPack.vertexCount
    EndpointPack.edgeCount degreeInput input
  simp only [degreeSource,List.length_map,List.length_finRange,List.map_replicate]
  rw [← h]
  rfl

theorem inflowSource_pack (D M : Nat) (c : Fin m → ℚ) :
    EndpointPack.pack (inflowSource G D M c) = inflowInput G D M c := by
  have h := map_record _ _ (inflowSource_record G D M c)
  unfold EndpointPack.pack EndpointPack.finish EndpointPack.compact EndpointPack.vertexCount
    EndpointPack.edgeCount inflowInput input
  simp only [inflowSource,List.length_map,List.length_finRange,List.map_replicate]
  rw [← h]
  rfl

end BlockFlow.Impl.CMGPrep.EndpointCells
