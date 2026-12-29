import Engine.Library.ArcRowsWords.Plan

/-! The raw oriented occurrence table has precisely the order
and direction of the existing represented Euler incidence rows.
Loops retain both original direction records. -/

namespace Engine.Library.ArcRowsWords
open Engine

variable {n m : ℕ}

/-- Primitive occurrence code of an actual directed incidence. -/
def code (a : Euler.Arc m) : ℕ := 2*a.1.val+(if a.2 then 0 else 1)

-- Sketch: The parity bit is exactly the Boolean orientation.
theorem code_edge (a : Euler.Arc m) : edgeId (code a)=a.1.val := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [code,edgeId] <;> omega

-- Sketch: Even occurrence numbers encode the forward role.
theorem code_forward (a : Euler.Arc m) : (code a)%2=0 ↔ a.2=true := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [code] <;> omega

-- Sketch: Flipping the orientation changes just the low bit.
theorem flip_code (a : Euler.Arc m) : flip (code a)=code (Incidence.flip a) := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [code,flip,Incidence.flip] <;> omega

-- Sketch: Both direction IDs lie in the declared two-incidence range.
theorem code_lt (a : Euler.Arc m) : code a<2*m := by
  rcases a with ⟨e,b⟩
  have := e.isLt
  cases b <;> simp [code] <;> omega

/-- Primitive graph view, retaining endpoint roles separately. -/
def sourceInput (x : Euler.Input n m) : Input :=
  NaturalIncidence.Endpoint.finiteInput x.graph.src x.graph.dst

private theorem range_twice (m : ℕ) :
    List.range (2*m) = (List.finRange m).flatMap (fun e => [2*e.val,2*e.val+1]) := by
  have hr : (List.finRange m).map Fin.val=List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  suffices hs : List.range (2*m) = (List.range m).flatMap (fun i => [2*i,2*i+1]) by
    rw [hs,←hr,List.flatMap_map]
  clear hr
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega,List.range_succ,List.range_succ,ih,
      List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil]
    simp [List.append_assoc]

private theorem label_code (x : Euler.Input n m) (a : Euler.Arc m) :
    NaturalIncidence.label (NaturalIncidence.Endpoint.keyInput (sourceInput x)) (code a)=
      (x.graph.tail a).val := by
  have h : code a < 2*m := code_lt a
  rcases a with ⟨e,b⟩
  unfold NaturalIncidence.label NaturalIncidence.Endpoint.keyInput Coordinates.read
  have hi : code (e,b)<((List.range (2*m)).map
      (NaturalIncidence.Endpoint.occurrence (sourceInput x))).length := by simpa using h
  change ((List.map (NaturalIncidence.Endpoint.occurrence (sourceInput x))
    (List.range (2*m)))[code (e,b)]?).getD 0=_
  simp only [List.getElem?_map,List.getElem?_range h,Option.map_some,Option.getD_some]
  unfold NaturalIncidence.Endpoint.occurrence NaturalIncidence.Endpoint.edge
  simp only [code,sourceInput,NaturalIncidence.Endpoint.finiteInput]
  cases b <;> simp [code,Incidence.tail,e.isLt,
    show (2*e.val+1)/2=e.val by omega,show (2*e.val+1)%2=1 by omega]

/-- Exact raw incidence row at every original vertex. -/
-- Sketch: Expand each edge's two consecutive occurrence IDs.
-- The stable filter of occurrence labels is precisely the
-- original two-direction filterMap used by the bucket scatter.
theorem row_source (x : Euler.Input n m) (v : Fin n) :
    NaturalIncidence.row (NaturalIncidence.Endpoint.keyInput (sourceInput x)) v.val=
      (Buckets.row x.rows v).map code := by
  rw [Euler.Input.rows,Buckets.row_build_map]
  unfold NaturalIncidence.row Euler.Input.entries
  rw [show NaturalIncidence.len (NaturalIncidence.Endpoint.keyInput (sourceInput x))=2*m by
      simp [NaturalIncidence.len,NaturalIncidence.Endpoint.keyInput_length,sourceInput,
        NaturalIncidence.Endpoint.finiteInput],
    range_twice,List.filter_flatMap,List.filterMap_flatMap]
  apply List.flatMap_congr
  intro e _
  have h₁ := label_code x (e,true)
  have h₂ := label_code x (e,false)
  change NaturalIncidence.label (NaturalIncidence.Endpoint.keyInput (sourceInput x)) (2*e.val) = _ at h₁
  change NaturalIncidence.label (NaturalIncidence.Endpoint.keyInput (sourceInput x)) (2*e.val+1) = _ at h₂
  simp only [List.filter_cons,List.filter_nil,List.filterMap_cons,List.filterMap_nil,h₁,h₂,
    code,Fin.ext_iff]
  by_cases hl : (x.graph.tail (e,true)).val=v.val <;>
    by_cases hr : (x.graph.tail (e,false)).val=v.val <;> simp [hl,hr]

/-- Exact CSR encoding of both original directed incidence lists,
including loop directions and the stable source order. -/
-- Sketch: The shared occurrence builder has the finite endpoint
-- range property; use its exact row theorem and row_source.
theorem source_output (x : Euler.Input n m) :
    output (sourceInput x)=Segments.encode (List.ofFn
      (fun v : Fin n => (Buckets.row x.rows v).map code)) := by
  unfold output
  have hv : NaturalIncidence.Valid (NaturalIncidence.Endpoint.keyInput (sourceInput x)) :=
    NaturalIncidence.Endpoint.finite_valid _ _
  rw [NaturalIncidence.output_eq _ hv]
  congr 1
  apply List.ext_getElem
  · simp [NaturalIncidence.rows,NaturalIncidence.Endpoint.keyInput,sourceInput,NaturalIncidence.Endpoint.finiteInput]
  · intro i hi hj
    have h : i<n := by simpa using hj
    simp only [NaturalIncidence.rows,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact row_source x ⟨i,h⟩

end Engine.Library.ArcRowsWords
