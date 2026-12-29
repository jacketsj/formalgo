import BlockFlow.Impl.Finite.StageWords.Boundary
import BlockFlow.Impl.Finite.StageWords.Correct
import BlockFlow.Impl.Finite.ReadoutWords.PhysicalExitCorrect

/-! Exact correspondence of the complete physical completed-stage
boundary with the actual represented finite controller. The three
flat slices feed the same directed quotient inputs. Every
continuing cursor and terminal witness has its source encoding. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings
open BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input)

/-- Retained primitive static data and the common outer grid
for one threshold's physical stage controller. -/
def sourceEnv (data : P.ExactGridData) (ell S : ℕ) : Env :=
  ((ArcRowsWords.sourceInput data.graph,data.denom,
    List.ofFn (fun v : Fin P.n => integerParts data.demand[v.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.lower[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.upper[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.cost[e.val])),
    (ell,S,P.s.val,P.m))

def sourceInput (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) : Input :=
  (sourceEnv P b.data b.ell S,encodeCursor P c)

private theorem read_ofFn {A : Type} [Inhabited A] {k : ℕ} (f : Fin k → A) (i : Fin k) :
    Coordinates.read (List.ofFn f) i.val=f i := by simp [Coordinates.read,i.isLt]

-- Sketch: The flat primal numbering starts with the original
-- flow family, then the slack family at its declared offset.
theorem source_flowSlice (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    flowSlice (sourceInput P b S c)=List.ofFn (fun e : Fin P.redEdges => c.point.flow[e.val]) := by
  unfold flowSlice sourceInput
  change (List.range P.redEdges).map (Coordinates.read (List.ofFn (primalRead c.point)))=_
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro i hi hj
    have he : i < P.redEdges := by simpa only [List.length_ofFn] using hj
    let e : Fin P.redEdges := ⟨i,he⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change Coordinates.read (List.ofFn (primalRead c.point)) (Fin.castAdd (P.redEdges+P.redEdges) e).val=_
    rw [read_ofFn]
    change primalRead c.point (Fin.castAdd (P.redEdges+P.redEdges) e)=_
    simp only [primalRead,Fin.addCases_left]
    rfl

-- Sketch: The slack slice reads the next physical interval
-- in the original common primal coordinate numbering.
theorem source_slackSlice (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    slackSlice (sourceInput P b S c)=List.ofFn (fun e : Fin P.redEdges => c.point.slack[e.val]) := by
  unfold slackSlice sourceInput
  change (List.range P.redEdges).map
    (fun i => Coordinates.read (List.ofFn (primalRead c.point)) (P.redEdges+i))=_
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro i hi hj
    have he : i < P.redEdges := by simpa only [List.length_ofFn] using hj
    let e : Fin P.redEdges := ⟨i,he⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change Coordinates.read (List.ofFn (primalRead c.point))
      (Fin.natAdd P.redEdges (Fin.castAdd P.redEdges e)).val=_
    rw [read_ofFn]
    change primalRead c.point (Fin.natAdd P.redEdges (Fin.castAdd P.redEdges e))=_
    simp only [primalRead,Fin.addCases_right,Fin.addCases_left]
    rfl

-- Sketch: The original balance rows are the first physical
-- price interval, with their exact stored signed words.
theorem source_balanceSlice (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    balanceSlice (sourceInput P b S c)=List.ofFn (fun v : Fin P.n => c.point.yBal[v.val]) := by
  unfold balanceSlice sourceInput
  change (List.range P.n).map (Coordinates.read (List.ofFn (priceRead c.point)))=_
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro i hi hj
    have he : i < P.n := by simpa only [List.length_ofFn] using hj
    let v : Fin P.n := ⟨i,he⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change Coordinates.read (List.ofFn (priceRead c.point)) (Fin.castAdd (P.redEdges+P.redEdges) v).val=_
    rw [read_ofFn]
    change priceRead c.point (Fin.castAdd (P.redEdges+P.redEdges) v)=_
    simp only [priceRead,Fin.addCases_left]
    rfl

/-- Physical gathered arrays are exactly the source raw
finite exit input, with no extra read or conversion. -/
-- Sketch: Substitute the three real slices and identical
-- retained exact grid and stage fields.
theorem source_exitInput (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    exitInput (sourceInput P b S c)=PhysicalExit.sourceInput P b.data b.ell S c.point c.stage.tau := by
  unfold exitInput
  rw [source_flowSlice,source_slackSlice,source_balanceSlice]
  rfl

/-- Encode the actual finite controller's completed-stage
reply, retaining the old physical cursor only on termination. -/
def encodeMove (env : Env) (old : P.FiniteCursor) : P.FiniteMove → Result
  | .inl c => (env,0,encodeCursor P c,[])
  | .inr none => (env,1,encodeCursor P old,[])
  | .inr (some none) => (env,2,encodeCursor P old,[])
  | .inr (some (some f)) => (env,3,encodeCursor P old,List.ofFn (fun e : Fin P.m => f[e.val]))

/-- The complete physical completed-stage boundary realizes
the actual represented finite boundary on every source cursor. -/
-- Sketch: The flat penalty transition is exact. On objective
-- stages the primitive exit returns the source reply code
-- and witness. The retry path applies the same public cap and
-- exact double transition to the retained old cursor.
theorem source_output (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor) :
    output (sourceInput P b S c)=encodeMove P (sourceEnv P b.data b.ell S) c
      (P.finiteBoundaryPlan orig b S c).value := by
  rcases c with ⟨phase,left,p,s⟩
  cases phase with
  | penalty k =>
    have hh : (sourceInput P b S ⟨.penalty k,left,p,s⟩).2.1.1=0 := rfl
    rw [output,if_pos hh]
    unfold BlockFlow.MaxFlow.Input.finiteBoundaryPlan
    have h := penalty_output P b.ell k p s
    change (sourceEnv P b.data b.ell S,0,
      Penalty.output (b.ell,encodeCursor P ⟨.penalty k,0,p,s⟩),[])=_
    rw [h]
    unfold BlockFlow.MaxFlow.Input.finitePenaltyPlan
    by_cases hk : k < 8*b.ell <;> simp [hk,encodeMove,Charged.thenDo_value,Charged.pay_value]
  | objective k =>
    let c : P.FiniteCursor := ⟨.objective k,left,p,s⟩
    have hh : ¬ (sourceInput P b S c).2.1.1=0 := by change (1:ℕ)≠0; decide
    rw [output,if_neg hh]
    unfold objectiveOutput
    rw [source_exitInput P b S c]
    have he := PhysicalExit.source_output P F orig ho b.data b.ell S hb.grid p s.tau
    rw [he]
    unfold BlockFlow.MaxFlow.Input.finiteBoundaryPlan BlockFlow.MaxFlow.Input.finiteObjectivePlan
    rw [Charged.thenDo_value]
    cases hy : (P.finiteExitPlan orig b.data b.ell S p s.tau).value with
    | no => rfl
    | yes f => rfl
    | retry =>
      simp only [replyOutput,code,BlockFlow.MaxFlow.GridWords.Decision.replyWords,show (0:ℕ)≠2 by decide,
        show (0:ℕ)≠1 by decide,if_false]
      by_cases hk : k < 12*b.ell
      · have h := double_output P b.ell k p s
        have hm : mayDouble ((0,[]),sourceInput P b S ⟨.objective k,left,p,s⟩) := hk
        rw [if_pos hm]
        simp only [hk,if_true,Charged.thenDo_value,Charged.pay_value,encodeMove]
        change (sourceEnv P b.data b.ell S,0,Double.output (b.ell,
          encodeCursor P ⟨.objective k,0,p,s⟩),[])=_
        rw [h]
      · have hm : ¬mayDouble ((0,[]),sourceInput P b S ⟨.objective k,left,p,s⟩) := hk
        rw [if_neg hm]
        simp only [hk,if_false,Charged.thenDo_value,Charged.pay_value,encodeMove]
        rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
