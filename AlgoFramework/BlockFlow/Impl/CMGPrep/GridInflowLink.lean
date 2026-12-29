import Engine.NaturalGridInflowExact
import BlockFlow.Impl.CMGPrep.EndpointGraph

/-! Exact common-grid interpretation of the physical signed
inflow scan. The two endpoint writes commute with the rational
decoder, including a graph loop whose tail and head coincide. -/

namespace BlockFlow.Impl.CMGPrep.GridInflowLink

open Engine Engine.FixedGrid Engine.RationalWords BlockFlow.Spec

variable {n m : Nat}

def decodeCell (D : Nat) (a : Parts) : ℚ := decode (a,D)

-- Sketch: The rational decoder's real cast is the existing
-- signed common-grid value interpretation.
theorem decode_value (D : Nat) (a : Parts) : ((decodeCell D a : ℚ) : ℝ) = value D a := by
  change ((decode (a,D) : ℚ) : ℝ) = SignedRatio.model (a,D)
  exact model_decode _

theorem decode_add (D : Nat) (a b : Parts) : decodeCell D (FixedGrid.add a b) = decodeCell D a + decodeCell D b := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add,decode_value,decode_value,decode_value,value_add]

theorem decode_sub (D : Nat) (a b : Parts) : decodeCell D (FixedGrid.sub a b) = decodeCell D a - decodeCell D b := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_sub,decode_value,decode_value,decode_value,value_sub]

theorem decode_zero (D : Nat) : decodeCell D (0,0) = 0 := by
  apply Rat.cast_injective (α := ℝ)
  simp [decode_value,value,raw]

-- Sketch: A valid index selects the decoded source cell;
-- the absent index selects the same mathematical zero.
theorem decode_read (D : Nat) (xs : List Parts) (i : Nat) :
    decodeCell D (Coordinates.read xs i) = EndpointCells.get (xs.map (decodeCell D)) i := by
  unfold Coordinates.read EndpointCells.get
  rw [List.getElem?_map]
  cases xs[i]?
  · exact decode_zero D
  · rfl

-- Sketch: Decode the two sequential indexed writes and use
-- exact common-grid addition and subtraction at both endpoints.
theorem exact_step (D : Nat) (x : NaturalGridInflow.Input) (s : List Parts) (i : Nat) :
    (NaturalGridInflow.exactStep x s i).map (decodeCell D) =
      EndpointCells.applyRecord (s.map (decodeCell D))
        ((Coordinates.read (NaturalGridInflow.ends x) i).1,(Coordinates.read (NaturalGridInflow.ends x) i).2,
          2,1,decodeCell D (Coordinates.read (NaturalGridInflow.flow x) i)) := by
  let uv := Coordinates.read (NaturalGridInflow.ends x) i
  let q := Coordinates.read (NaturalGridInflow.flow x) i
  let a := s.set uv.1 (FixedGrid.sub (Coordinates.read s uv.1) q)
  change (a.set uv.2 (FixedGrid.add (Coordinates.read a uv.2) q)).map (decodeCell D) = _
  rw [List.map_set,decode_add,decode_read D a uv.2]
  have he : a.map (decodeCell D) = EndpointCells.update (s.map (decodeCell D)) uv.1 2 (decodeCell D q) := by
    unfold a EndpointCells.update EndpointCells.changeValue
    rw [List.map_set,decode_sub,decode_read]
    rfl
  rw [he]
  rfl

-- Sketch: Decode each incidence prefix in the physical order.
-- The exact endpoint calculation agrees with the represented
-- record fold for the original graph.
theorem output_exact (D C : Nat) (G : Digraph n m) (f : Fin m → Parts) (M : Nat)
    (hf : ∀ e, magnitude (f e) ≤ M) (hc : 2*m*M ≤ C) :
    ∃ out, evalRat (CMGPrep.inflowM G (decodeCell D ∘ f)) = some out ∧
      ((NaturalGridInflow.output (C,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn f)).2.map
        (decodeCell D)) = List.ofFn out := by
  let x : NaturalGridInflow.Input := (C,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn f)
  have hbound : NaturalGridInflow.bounded M (NaturalGridInflow.flow x) := by
    intro a ha
    change a ∈ List.ofFn f at ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    exact hf e
  have hu := NaturalGridInflow.output_exact x M hbound hc
  obtain ⟨out,hout,hs⟩ := EndpointCells.inflowM_sim G (decodeCell D ∘ f)
  refine ⟨out,hout,?_⟩
  change (NaturalGridInflow.output x).2.map (decodeCell D) = _
  rw [hu,←hs]
  have hstep (i : Fin m) (s : List Parts) : (NaturalGridInflow.exactStep x s i.val).map (decodeCell D) =
      EndpointCells.applyRecord (s.map (decodeCell D)) (EndpointCells.inflowRecord G (decodeCell D ∘ f) i) := by
    rw [exact_step]
    simp [x,NaturalGridInflow.ends,NaturalGridInflow.flow,Coordinates.read,i.isLt,EndpointCells.inflowRecord,
      Function.comp_apply]
  have hvals : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hfold (es : List (Fin m)) (s : List Parts) :
      (es.foldl (fun s e => NaturalGridInflow.exactStep x s e.val) s).map (decodeCell D) =
        es.foldl (fun s e => EndpointCells.applyRecord s (EndpointCells.inflowRecord G (decodeCell D ∘ f) e))
          (s.map (decodeCell D)) := by
    induction es generalizing s with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons,List.foldl_cons,ih,hstep]
  change ((List.range m).foldl (NaturalGridInflow.exactStep x) (NaturalGridInflow.seed x)).map (decodeCell D) = _
  rw [← hvals,List.foldl_map,List.foldl_map]
  have hs' : (NaturalGridInflow.seed x).map (decodeCell D) = List.replicate n 0 := by
    simp [NaturalGridInflow.seed,x,NaturalGridInflow.n,decode_zero]
  simpa only [hs'] using hfold (List.finRange m) (NaturalGridInflow.seed x)

end BlockFlow.Impl.CMGPrep.GridInflowLink
