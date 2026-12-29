import Engine.NaturalDegreeWords
import BlockFlow.Impl.CMGPrep.EndpointGraph

/-! The unsigned grid degree scan realizes exactly the
scalar degree method under the fixed grid interpretation.
Its two additions use the same edge order and endpoint
mask, including neutral updates for excluded edges. -/

namespace BlockFlow.Impl.CMGPrep.NaturalDegree

open Engine Engine.NaturalDegreeWords BlockFlow.Spec BlockFlow.Gen

variable {n m : Nat} (G : Digraph n m)

def source (c : Fin m → Nat) (selected : Fin m → Bool) : Input :=
  (n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn c,List.ofFn (fun e => if selected e then 1 else 0))

def numValue (D u : Nat) : ℚ := (u:ℚ)/D

-- Sketch: Reading a missing cell gives zero in both lists.
theorem num_read (D : Nat) (xs : List Nat) (i : Nat) :
    numValue D (Coordinates.read xs i) = EndpointCells.get (xs.map (numValue D)) i := by
  unfold Coordinates.read EndpointCells.get
  rw [List.getElem?_map]
  cases xs[i]? <;> simp [numValue]

-- Sketch: The scalar decoder is additive on a shared grid,
-- and mapping commutes with each indexed endpoint write.
theorem step_exact (D : Nat) (c : Fin m → Nat) (selected : Fin m → Bool) (s : List Nat) (e : Fin m) :
    (step (source G c selected) s e.val).map (numValue D) =
      EndpointCells.applyRecord (s.map (numValue D)) (EndpointCells.degreeRecord G (numValue D ∘ c) selected e) := by
  let q := if selected e && decide (G.tail e ≠ G.head e) then c e else 0
  have hq : (if (G.tail e).val ≠ (G.head e).val ∧ Coordinates.read (Engine.NaturalDegreeWords.selected (source G c selected)) e.val ≠ 0 then Coordinates.read (weights (source G c selected)) e.val else 0)=q := by
    simp [source,Engine.NaturalDegreeWords.selected,weights,Coordinates.read,e.isLt,Fin.val_inj,q]
    cases selected e <;> simp <;> by_cases G.tail e = G.head e <;> simp_all
  let a := s.set (G.tail e).val (Coordinates.read s (G.tail e).val+q)
  have huv : Coordinates.read (ends (source G c selected)) e.val = ((G.tail e).val,(G.head e).val) := by
    simp [ends,source,Coordinates.read,e.isLt]
  unfold step
  dsimp only
  rw [huv,hq]
  change (a.set (G.head e).val (Coordinates.read a (G.head e).val+q)).map (numValue D)=_
  have hvalue : numValue D q = if selected e && decide (G.tail e ≠ G.head e) then numValue D (c e) else 0 := by unfold q; split <;> simp [numValue]
  unfold EndpointCells.applyRecord EndpointCells.firstUpdate EndpointCells.secondUpdate EndpointCells.degreeRecord
  rw [List.map_set]
  have hadd (a b : Nat) : numValue D (a+b)=numValue D a+numValue D b := by simp [numValue,add_div]
  have ha : a.map (numValue D) = EndpointCells.update (s.map (numValue D)) (G.tail e).val 1 (numValue D q) := by
    unfold a EndpointCells.update EndpointCells.changeValue
    rw [List.map_set,hadd,num_read]
    rfl
  rw [hadd,num_read,ha,hvalue]
  simp [EndpointCells.update,EndpointCells.changeValue,Function.comp_apply]

-- Sketch: Induct through the shared original edge order
-- and apply the exact finite scalar fold simulation.
theorem output_exact (D : Nat) (c : Fin m → Nat) (selected : Fin m → Bool) :
    ∃ out, evalRat (degreeM G (numValue D ∘ c) selected)=some out ∧
      (output (source G c selected)).2.map (numValue D)=List.ofFn out := by
  obtain ⟨out,hout,he⟩ := EndpointCells.degreeM_sim G (numValue D ∘ c) selected
  refine ⟨out,hout,?_⟩
  rw [← he]
  have hvals : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have hfold (es : List (Fin m)) (s : List Nat) :
      (es.foldl (fun s e => step (source G c selected) s e.val) s).map (numValue D) =
      (es.map (EndpointCells.degreeRecord G (numValue D ∘ c) selected)).foldl EndpointCells.applyRecord (s.map (numValue D)) := by
    induction es generalizing s with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih,step_exact]
  change ((List.range m).foldl (step (source G c selected)) (seed (source G c selected))).map (numValue D)=_
  rw [← hvals,List.foldl_map,hfold]
  simp [seed,source,Engine.NaturalDegreeWords.n,numValue]

end BlockFlow.Impl.CMGPrep.NaturalDegree
