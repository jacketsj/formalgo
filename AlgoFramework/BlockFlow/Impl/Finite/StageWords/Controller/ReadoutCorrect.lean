import BlockFlow.Impl.Finite.StageWords.Controller.Readout
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameCorrect

/-! Exact physical readout of the accepted original-numbered
solver registers at the actual sparse family. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Readout
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.RationalWords BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.BuildWords.BuilderFrame (range_map_ofFn)

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S a : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    {L : ℕ} (rows : Vector (List (Fin (P.n+P.redEdges))) L)

abbrev X := P.familyInput b S a c q rows

def param := (settingsPlan a (P.familyShape b c L)).value.param

def preparedInput (p : ParameterData) (N : ℕ) (z : Engine.FixedGrid.Storage.Dynamic) : Input :=
  (BuilderRows.sourceInput P b S c q,Segments.encode (Frame.familyRows P rows),Words.encodeParam p,N,z)

def sourceInput (N : ℕ) (z : Engine.FixedGrid.Storage.Dynamic) : Input :=
  preparedInput P b S c q rows (param P b a c (L:=L)) N z

private theorem memberRows : Frame.familyRows P rows=CutEventsWords.sourceMembers (X P b S a c q rows) := rfl

-- Sketch: Both physical split endpoints are those taken from
-- the original vertex and midpoint, in the same half-edge order.
theorem splitInput_eq : (Split.output (BuilderRows.sourceInput P b S c q)).1=
    NaturalIncidence.Endpoint.finiteInput (Point.original (X P b S a c q rows))
      (Point.midpoint (n:=P.n)) := by
  change (P.n+P.redEdges,2*P.redEdges,Split.edgeRows (BuilderRows.sourceInput P b S c q))=_
  rw [Split.source_edges P b S c q]
  unfold NaturalIncidence.Endpoint.finiteInput
  rw [show 2*P.redEdges=P.redEdges+P.redEdges by omega]
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext e
  refine Fin.addCases ?_ ?_ e
  · intro e
    simp only [BlockFlow.MaxFlow.Input.graphInput,BlockFlow.Ipm.PriceRep.splitGraph,Fin.addCases_left]
    unfold Point.original Point.midpoint
    simp only [Fin.val_castAdd,dif_pos e.isLt]
    rfl
  · intro e
    have he : ¬P.redEdges+e.val<P.redEdges := by omega
    simp only [BlockFlow.MaxFlow.Input.graphInput,BlockFlow.Ipm.PriceRep.splitGraph,Fin.addCases_right]
    unfold Point.original Point.midpoint
    simp only [Fin.val_natAdd,dif_neg he,Nat.add_sub_cancel_left]
    rfl

-- Sketch: Read every original head and load numerator in its
-- stored interval; use the verified exact split adjacency and
-- the actual returned solver coordinate arrays.
set_option maxHeartbeats 4000000 in
-- The full packed family and source setting records have fixed but large encodings.
theorem prepare_prepared (p : ParameterData) (N : ℕ) (z : Engine.FixedGrid.Storage.Dynamic) :
    prepare (preparedInput P b S c q rows p N z)=
      ReadoutWords.sourceInput (X P b S a c q rows) q S N
        p.alpha p.h
        (fun i => Coordinates.read z.1 i.val) (fun j => (Coordinates.read z.2.1 j.val).1) := by
  let x := preparedInput P b S c q rows p N z
  have hm : m x=P.redEdges := rfl
  have hn : n x=P.n := rfl
  have hL : Readout.L x=L := by simp [x,preparedInput,Readout.L,Segments.encode,Frame.familyRows]
  have hi : (split x).1=(CutEventsWords.sourceInput (X P b S a c q rows)).2.2 := by
    unfold split CutEventsWords.sourceInput
    dsimp only [x,preparedInput]
    rw [splitInput_eq P b S a c q rows]
  have hnum : (split x).2=List.ofFn q.splitNum := Split.source_nums P b S c q
  have hh : heads x=List.ofFn (fun e : Fin P.redEdges => ((X P b S a c q rows).head e).val) := by
    unfold heads
    rw [hm]
    apply range_map_ofFn
    intro e
    unfold x preparedInput BuilderRows.sourceInput Boundary.sourceInput Boundary.sourceEnv ArcRowsWords.sourceInput
      NaturalIncidence.Endpoint.finiteInput
    simp only [Coordinates.read,List.getElem?_ofFn,dif_pos e.isLt,Option.getD_some,Fin.eta]
    rfl
  have hl : loadDenom x=List.ofFn (fun j : Fin P.redEdges => 4*q.load[j.val]) := by
    unfold loadDenom
    rw [hm]
    apply range_map_ofFn
    intro e
    exact congrArg (fun r : Engine.RationalWords.Words => 4*r.1.1)
      (BuilderRows.source_primal_load P b S c q e)
  have hr : responses x=List.ofFn (fun i : Fin (P.redEdges+(P.redEdges+P.redEdges)) => Coordinates.read z.1 i.val) := by
    unfold responses
    rw [hm,show 3*P.redEdges=P.redEdges+(P.redEdges+P.redEdges) by omega]
    exact range_map_ofFn (fun _ => rfl)
  have hv : priceCoords x=List.ofFn (fun i : Fin (L+P.redEdges) => (Coordinates.read z.2.1 i.val).1) := by
    unfold priceCoords
    rw [hL,hm]
    exact range_map_ofFn (fun _ => rfl)
  change prepare x=_
  unfold prepare ReadoutWords.sourceInput CutEventsWords.sourceInput primalWordsInput
  dsimp only
  rw [hi,hnum,hh,hl,hr,hv,hm,hn,hL]
  have hmem : x.2.1=Segments.encode (CutEventsWords.sourceMembers (X P b S a c q rows)) :=
    congrArg Segments.encode (memberRows P b S a c q rows)
  rw [hmem]
  have hd : (p.alpha*p.h : Fraction).den=
      p.h.den := by
    change 1*p.h.den=_
    simp
  rw [hd]
  simp only [x,preparedInput,Readout.N,h,α,Words.encodeParam,Words.h,Words.alpha,
    BuilderRows.sourceInput,Boundary.sourceInput,Boundary.S,encodePoint,Fraction.words,
    Fraction.ofNat,Fraction.mul,Nat.one_mul]
  rfl

-- Sketch: The prepared theorem applies at the actual source parameter record.
theorem prepare_source (N : ℕ) (z : Engine.FixedGrid.Storage.Dynamic) :
    prepare (sourceInput P b S a c q rows N z)=
      ReadoutWords.sourceInput (X P b S a c q rows) q S N
        (param P b a c (L:=L)).alpha (param P b a c (L:=L)).h
        (fun i => Coordinates.read z.1 i.val) (fun j => (Coordinates.read z.2.1 j.val).1) :=
  prepare_prepared P b S a c q rows _ N z

-- Sketch: The input preparation is exact and the physical
-- sparse update is the previously proved signed array readout.
theorem source_output (N : ℕ) (z : Engine.FixedGrid.Storage.Dynamic)
    (hi : ∀ u e,e∈(X P b S a c q rows).inc u ↔
      (X P b S a c q rows).tail e=u ∨ (X P b S a c q rows).head e=u) :
    output (sourceInput P b S a c q rows N z)=
      encodePoint (updatePlan q (X P b S a c q rows) S N
        (param P b a c (L:=L)).alpha (param P b a c (L:=L)).h
        (fun i => Coordinates.read z.1 i.val) (fun j => (Coordinates.read z.2.1 j.val).1)).value := by
  unfold output
  rw [prepare_source]
  exact readout_encode _ _ hi _ _ _ _ _ _

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Readout
