import Engine.NaturalParentGeometry
import Engine.NaturalParentCutWord
import Engine.NaturalParentEdgesWord

/-! # Retained materialization of a complete packed parent

The global graph and inverse cut memberships, reusable mark/rank
scratch, and active vertex list are all carried through the local
passes. The parent has its own compact geometry and cut CSR. Only
its own marks are cleared before both local outputs are returned.
-/

namespace Engine.NaturalPackedParent

open Engine Engine.Library MachineKit.Control

abbrev Table := List Nat × List Nat
abbrev Scratch := NaturalParentRanks.Scratch
abbrev Local := NaturalParentGeometry.Local
abbrev Static := Nat × Nat × Nat × Table × List Nat × List (Nat × Nat) ×
  List RationalWords.Words × List Nat × Table
abbrev Input := Static × List Nat × Scratch
abbrev EdgeState := Input × Radix.Cursor
abbrev GeometryState := Input × Local
abbrev Output := Input × Local × Table

def n (x : Input) : Nat := x.1.1
def m (x : Input) : Nat := x.1.2.1
def u (x : Input) : Nat := x.1.2.2.1
def incidence (x : Input) : Table := x.1.2.2.2.1
def tails (x : Input) : List Nat := x.1.2.2.2.2.1
def ends (x : Input) : List (Nat × Nat) := x.1.2.2.2.2.2.1
def caps (x : Input) : List RationalWords.Words := x.1.2.2.2.2.2.2.1
def top (x : Input) : List Nat := x.1.2.2.2.2.2.2.2.1
def memberships (x : Input) : Table := x.1.2.2.2.2.2.2.2.2
def vertices (x : Input) : List Nat := x.2.1
def scratch (x : Input) : Scratch := x.2.2

def active (x : Input) : Nat := (vertices x).length
def size (x : Input) : Nat := min (n x) (active x+1)

def markInput (x : Input) : NaturalParentRanks.Input := (vertices x,scratch x)
def marked (x : Input) : Input := (x.1,NaturalParentRanks.mark (markInput x))
def markPlan : Algorithm marked :=
  ((NaturalParentRanks.markPlan.second Static).prepare (fun x : Input => (x.1,markInput x)))

def edgeInput (x : Input) : NaturalParentEdges.Input :=
  (n x,m x+1,vertices x,incidence x,tails x,(scratch x).1)
def edged (x : Input) : EdgeState := (x,(NaturalParentEdges.output (edgeInput x)).2)

abbrev EdgeSaved := Nat × Nat × List (Nat × Nat) × List RationalWords.Words × List Nat × Table × List Nat

def edgePrepare (x : Input) : NaturalParentEdges.Input × EdgeSaved :=
  (edgeInput x,m x,u x,ends x,caps x,top x,memberships x,(scratch x).2)

def edgeFinish (z : NaturalParentEdges.Output × EdgeSaved) : EdgeState :=
  let x := z.1.1
  let a := z.2
  (((x.1,a.1,a.2.1,NaturalParentEdges.csr x,NaturalParentEdges.tails x,
    a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1),NaturalParentEdges.vertices x,
    NaturalParentEdges.marks x,a.2.2.2.2.2.2),z.1.2)

set_option maxHeartbeats 2000000 in
-- The edge pass retains all source records while selecting
-- the active incidence cursor, enabling zero-copy reassembly.
def edgePlan : Algorithm edged :=
  ((NaturalParentEdges.plan.first EdgeSaved).prepare edgePrepare).map edgeFinish

def geoInput (z : EdgeState) : NaturalParentGeometry.Input :=
  (n z.1,m z.1,ends z.1,caps z.1,top z.1,vertices z.1,scratch z.1,z.2)
def geometry (z : EdgeState) : GeometryState := (z.1,NaturalParentGeometry.localData (geoInput z))
abbrev GeoSaved := Nat × Table × List Nat × Table

def geoPrepare (z : EdgeState) : NaturalParentGeometry.Input × GeoSaved :=
  (geoInput z,u z.1,incidence z.1,tails z.1,memberships z.1)

def geoFinish (z : (NaturalParentGeometry.Input × Local) × GeoSaved) : GeometryState :=
  let x := z.1.1
  (((NaturalParentGeometry.n x,NaturalParentGeometry.m x,z.2.1,z.2.2.1,z.2.2.2.1,
    NaturalParentGeometry.ends x,NaturalParentGeometry.capacities x,NaturalParentGeometry.labels x,z.2.2.2.2),
    NaturalParentGeometry.vertices x,NaturalParentGeometry.scratch x),z.1.2)

def geoPlan : Algorithm geometry :=
  ((NaturalParentGeometry.plan.first GeoSaved).prepare geoPrepare).map geoFinish

def cutInput (x : Input) : NaturalParentCuts.Input := (u x,size x,vertices x,memberships x)
def restricted (z : GeometryState) : Output := (z.1,z.2,(NaturalParentCuts.output (cutInput z.1)).2)
abbrev CutSaved := Nat × Nat × Table × List Nat × List (Nat × Nat) × List RationalWords.Words ×
  List Nat × Scratch × Local

def cutPrepare (z : GeometryState) : NaturalParentCuts.Input × CutSaved :=
  (cutInput z.1,n z.1,m z.1,incidence z.1,tails z.1,ends z.1,caps z.1,top z.1,scratch z.1,z.2)

def cutFinish (z : NaturalParentCuts.Output × CutSaved) : Output :=
  let x := z.1.1
  let a := z.2
  (((a.1,a.2.1,NaturalParentCuts.cutCount x,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,
    a.2.2.2.2.2.2.1,NaturalParentCuts.members x),NaturalParentCuts.vertices x,a.2.2.2.2.2.2.2.1),
    a.2.2.2.2.2.2.2.2,z.1.2)

set_option maxHeartbeats 8000000 in
-- Reassemble the retained inverse membership table with the
-- rest of the global graph and the freshly materialized local data.
def cutPlan : Algorithm restricted :=
  ((NaturalParentCuts.fullPlan.first CutSaved).prepare cutPrepare).map cutFinish

def cleared (z : Output) : Output :=
  ((z.1.1,NaturalParentRanks.clear (markInput z.1)),z.2)

def clearPlan : Algorithm cleared :=
  (((NaturalParentRanks.clearPlan.second Static).prepare (fun x : Input => (x.1,markInput x))).first
    (Local × Table))

def output (x : Input) : Output := cleared (restricted (geometry (edged (marked x))))

set_option maxHeartbeats 12000000 in
-- The four local passes and scratch cleanup are retained
-- subregions of one parent materialization.
def plan : Algorithm output := (((markPlan.thenDo edgePlan).thenDo geoPlan).thenDo cutPlan).thenDo clearPlan

end Engine.NaturalPackedParent
