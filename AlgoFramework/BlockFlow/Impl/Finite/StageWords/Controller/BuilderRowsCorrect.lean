import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRows
import BlockFlow.Impl.Finite.StageWords.BoundaryCorrect
import BlockFlow.Impl.Finite.OuterBuilderLists
import BlockFlow.Impl.BuildWords.BuilderFrameRep

/-! Bridge the actual normalized builder record fields to the
original rational singleton source. This theorem is about the
stored words, and therefore applies before any mathematical
IPM or cut-family quality premise is needed. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
open Engine Engine.Library Engine.FixedGrid Engine.RationalWords
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.BuildWords

variable (P : BlockFlow.MaxFlow.Input)

private theorem read_ofFn {A : Type} [Inhabited A] {k : ℕ}
    (f : Fin k → A) (i : Fin k) : Coordinates.read (List.ofFn f) i.val=f i := by
  simp only [Coordinates.read,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,Fin.eta]

private theorem decode_integer (z : ℤ) (D : ℕ) :
    decode (integerParts z,D)=(z:ℚ)/D := by
  rw [decode_eq]
  change ((integer (integerParts z):ℤ):ℚ)/D=_
  rw [integer_integerParts]

private theorem decode_positive (u D : ℕ) : decode ((u,0),D)=primalRat D u := by
  rw [decode_eq]
  change ((integer (u,0):ℤ):ℚ)/D=_
  simp [integer,primalRat]

private theorem decode_price (p : Parts) (D : ℕ) :
    decode (p,D)=signedRat D p := by
  rw [decode_eq]
  change ((integer p:ℤ):ℚ)/D=_
  simp [integer,signedRat]

-- Sketch: The source fraction is exactly the pair of stored
-- natural words. GCD reduction changes only the encoding.
theorem frac_encoded (f : Fraction) : reduce (frac (encodeFraction f))=encode (fractionRat f) := by
  rw [reduce_eq,decode_eq]
  change encode (((integer (f.num,0):ℤ):ℚ)/f.den)=_
  simp [integer,fractionRat]

def sourceInput (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) : Input :=
  Boundary.sourceInput P b S {c with point:=q}

-- Sketch: Read the source flow/slack/load at its exact
-- three physical interval positions.
theorem source_primal_flow (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (e : Fin P.redEdges) :
    primal (sourceInput P b S c q) e.val=((q.flow[e.val],0),S) := by
  change ((Coordinates.read (List.ofFn (primalRead q))
    (Fin.castAdd (P.redEdges+P.redEdges) e).val,0),S)=_
  rw [read_ofFn,primalRead,Fin.addCases_left]
theorem source_primal_slack (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (e : Fin P.redEdges) :
    primal (sourceInput P b S c q) (P.redEdges+e.val)=((q.slack[e.val],0),S) := by
  change ((Coordinates.read (List.ofFn (primalRead q))
    (Fin.natAdd P.redEdges (Fin.castAdd P.redEdges e)).val,0),S)=_
  rw [read_ofFn,primalRead,Fin.addCases_right,Fin.addCases_left]
theorem source_primal_load (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (e : Fin P.redEdges) :
    primal (sourceInput P b S c q) (2*P.redEdges+e.val)=((q.load[e.val],0),S) := by
  unfold primal
  change ((Coordinates.read (List.ofFn (primalRead q)) (2*P.redEdges+e.val),0),S)=_
  rw [show 2*P.redEdges+e.val=(Fin.natAdd P.redEdges (Fin.natAdd P.redEdges e)).val by simp; omega,
    read_ofFn,primalRead,Fin.addCases_right,Fin.addCases_right]

-- Sketch: The price arrays use the original balance, capacity
-- and load numbering in the source persistent point.
theorem source_price_bal (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (v : Fin P.n) :
    price (sourceInput P b S c q) v.val=(q.yBal[v.val],S) := by
  change (Coordinates.read (List.ofFn (priceRead q)) (Fin.castAdd (P.redEdges+P.redEdges) v).val,S)=_
  rw [read_ofFn,priceRead,Fin.addCases_left]
theorem source_price_cap (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (e : Fin P.redEdges) :
    price (sourceInput P b S c q) (P.n+e.val)=(q.yCap[e.val],S) := by
  change (Coordinates.read (List.ofFn (priceRead q)) (Fin.natAdd P.n (Fin.castAdd P.redEdges e)).val,S)=_
  rw [read_ofFn,priceRead,Fin.addCases_right,Fin.addCases_left]
theorem source_price_load (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (e : Fin P.redEdges) :
    price (sourceInput P b S c q) (P.n+P.redEdges+e.val)=(q.yLoad[e.val],S) := by
  unfold price
  change (Coordinates.read (List.ofFn (priceRead q)) (P.n+P.redEdges+e.val),S)=_
  rw [show P.n+P.redEdges+e.val=(Fin.natAdd P.n (Fin.natAdd P.redEdges e)).val by simp; omega,
    read_ofFn,priceRead,Fin.addCases_right,Fin.addCases_right]

variable (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) {L : ℕ}
    (rows : Vector (List (Fin (P.n+P.redEdges))) L)

-- Sketch: Demand reads the retained integral numerator and
-- denominator; balance price reads the same old grid word.
theorem vertex_source (v : Fin P.n) :
    vertex (sourceInput P b S c q) v.val=BuilderFrame.vertexRecord
      (P.familyInput b S a c q rows) v := by
  unfold vertex rawVertex BuilderFrame.vertexRecord
  rw [source_price_bal P]
  change (reduce (Coordinates.read (List.ofFn (fun v : Fin P.n => integerParts b.data.demand[v.val]))
    v.val,b.data.denom),reduce (q.yBal[v.val],S)) =
    (encode (((vectorFn b.data.demand v:ℤ):ℚ)/b.data.denom),encode (signedRat S q.yBal[v.val]))
  rw [read_ofFn,reduce_eq,reduce_eq,decode_integer,decode_price]
  rfl

/-- The complete normalized edge record is the exact physical
source's builder input, before any coefficient calculation. -/
-- Sketch: Substitute the original stored endpoint/upper
-- records, both primal and penalty intervals, and price word.
theorem edge_source (e : Fin P.redEdges) :
    edge (sourceInput P b S c q) e.val=BuilderFrame.edgeRecord
      (P.familyInput b S a c q rows) e := by
  unfold edge rawEdge BuilderFrame.edgeRecord
  simp only [show Boundary.m (sourceInput P b S c q)=P.redEdges by rfl,
    show Boundary.n (sourceInput P b S c q)=P.n by rfl]
  rw [source_primal_flow P,source_primal_slack P,source_price_cap P]
  have hflow : flowPenalty (sourceInput P b S c q) e.val=frac (encodeFraction c.stage.flow[e.val]) := by
    change frac (Coordinates.read (List.ofFn (fun i : Fin P.redEdges => encodeFraction c.stage.flow[i.val])) e.val)=_
    rw [read_ofFn]
  have hslack : slackPenalty (sourceInput P b S c q) e.val=frac (encodeFraction c.stage.slack[e.val]) := by
    change frac (Coordinates.read (List.ofFn (fun i : Fin P.redEdges => encodeFraction c.stage.slack[i.val])) e.val)=_
    rw [read_ofFn]
  rw [hflow,hslack]
  unfold sourceInput Boundary.sourceInput Boundary.sourceEnv ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
  dsimp only
  rw [read_ofFn,read_ofFn,reduce_eq,reduce_eq,reduce_eq,decode_positive,decode_positive,
    decode_integer,frac_encoded,frac_encoded,reduce_eq,decode_price]
  simp only [Nat.cast_one,div_one]
  rfl

/-- Singleton load records carry one member and the identity
block index and old exact objective weight. -/
-- Sketch: Use the actual singleton size theorem and the
-- source load/price intervals and shared flow penalty.
theorem group_source (e : Fin P.redEdges) :
    group (sourceInput P b S c q) e.val=BuilderFrame.groupRecord
      (P.familyInput b S a c q rows) e := by
  unfold group rawGroup BuilderFrame.groupRecord
  simp only [show Boundary.m (sourceInput P b S c q)=P.redEdges by rfl,
    show Boundary.n (sourceInput P b S c q)=P.n by rfl]
  rw [source_primal_load P,source_price_load P]
  have hflow : flowPenalty (sourceInput P b S c q) e.val=frac (encodeFraction c.stage.flow[e.val]) := by
    change frac (Coordinates.read (List.ofFn (fun i : Fin P.redEdges => encodeFraction c.stage.flow[i.val])) e.val)=_
    rw [read_ofFn]
  rw [hflow]
  unfold sourceInput Boundary.sourceInput Boundary.sourceEnv
  dsimp only
  rw [read_ofFn,reduce_eq,decode_positive,reduce_eq,decode_price,reduce_eq,decode_integer,frac_encoded]
  rw [(P.familyInput_lengths b S a c q rows).2.2]
  simp only [Nat.cast_one,div_one]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
