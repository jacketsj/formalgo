import BlockFlow.Impl.Finite.StageWords.Controller.PhysicalReplay
import BlockFlow.Impl.Finite.StageWords.Controller.Action
import BlockFlow.Impl.Finite.StageWords.Controller.Search
import Engine.StructuralWordWork

/-! Exact physical frame storage volumes. Scalar magnitude is
accounted for separately by the numerical cap; copies and
metric scans depend only on the actual number of stored words. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library Formalgo MachineKit.Control Layout BlockFlow.Gen BinaryReplay
open BlockFlow.MaxFlow.Input BlockFlow.Gen.BinaryRounding

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev span {A : Type} [Code A ℕ] (x : A) := (Code.encode (Value:=ℕ) x).length

@[local simp] private theorem span_pair {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    span (a,b)=span a+span b := List.length_append
@[local simp] private theorem span_nat (x : ℕ) : span x=1 := rfl
@[local simp] private theorem span_list {A : Type} [Code A ℕ] [Layout A] [Flat A] (xs : List A) :
    span xs=width (A:=A)*xs.length+1 := by
  change (Code.encode (Value:=ℕ) xs).length=_
  rw [show Code.encode (Value:=ℕ) xs=xs.length::(rows xs).2 from rfl,List.length_cons,length_payload]
@[local simp] private theorem natWidth : width (A:=ℕ)=1 := rfl
@[local simp] private theorem pairWidth : width (A:=ℕ × ℕ)=2 := rfl
@[local simp] private theorem edgeWidth : width (A:=ℕ × ℕ × ℕ)=3 := rfl

@[local simp] private theorem span_config (x : Config) : span x=3 := by rcases x with ⟨a,g,C⟩; rfl

variable (P : BlockFlow.MaxFlow.Input)

def stateSpan (xs : List ℕ) := 26+4*P.n+19*P.redEdges+xs.length

-- Sketch: Geometry, primal and price blocks, both penalty
-- arrays and fixed scalar fields all have exact stored lengths.
theorem boundarySpan (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    span (Boundary.sourceInput P b S c)=21+4*P.n+19*P.redEdges := by
  unfold Boundary.sourceInput Boundary.sourceEnv encodeCursor encodeStage encodePoint encodeFraction ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
  simp only [span_pair,span_nat,span_list,natWidth,pairWidth,List.length_ofFn,Nat.one_mul]
  omega

-- Sketch: Retain the same boundary state, original tape and
-- one read offset; the configuration adds three scalar words.
theorem configuredSpan (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (cfg : Config)
    (xs : List ℕ) (i : ℕ) :
    span (cfg,sourceState P b S c xs i)=stateSpan P xs := by
  unfold sourceState stateSpan
  simp only [span_pair,span_nat,span_list,natWidth,Nat.one_mul,boundarySpan,span_config]
  omega

-- Sketch: The shared public search frame carries the original
-- packed graph, five scalar outputs, configuration and tape.
theorem sharedSpan (cfg : Config) (xs : List ℕ) :
    span (cfg,Search.sourcePublic P cfg.2.1,xs)=13+3*P.m+xs.length := by
  unfold Search.sourcePublic BlockFlow.MaxFlow.Check.graph
  simp only [span_pair,span_nat,span_list,natWidth,edgeWidth,List.length_ofFn,Nat.one_mul,span_config]
  omega

-- Sketch: The physical source's copy charge follows the packed
-- length theorem and the uniform actual copy-plan bound.
theorem configuredClone (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (cfg : Config)
    (xs : List ℕ) (i : ℕ) : ClonePlan.work (cfg,sourceState P b S c xs i)+1 ≤ 8*stateSpan P xs := by
  have h := StructuralWordWork.Bounded.clone (cfg,sourceState P b S c xs i)
  change _ ≤ 8*span (cfg,sourceState P b S c xs i) at h
  rwa [configuredSpan P] at h

-- Sketch: A stage reply adds one scalar tag and the independently
-- encoded natural witness array to its retained configured state.
theorem replySpan (cfg : Config) (x : State) (tag : ℕ) (f : List ℕ) :
    span (cfg,x,tag,f)=span (cfg,x)+f.length+2 := by
  simp only [span_pair,span_nat,span_list,natWidth,Nat.one_mul]
  omega

/-- Every deterministically encoded boundary move, including
its terminal witness, retains bounded geometry. -/
-- Sketch: A continuing move encodes the next cursor. A terminal
-- result encodes the old cursor and at most one original flow.
theorem boundaryReplySpan (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (cfg : Config)
    (xs : List ℕ) (i : ℕ) (z : P.FiniteMove) :
    let r := Boundary.encodeMove P (Boundary.sourceEnv P b.data b.ell S) c z
    span (cfg,(((r.1,r.2.2.1),xs,i),r.2.1,r.2.2.2)) ≤ stateSpan P xs+P.m+2 := by
  rcases z with (d|(_|(_|f)))
  · change span (cfg,sourceState P b S d xs i,0,([]:List ℕ)) ≤ _
    rw [replySpan,configuredSpan P]
    simp
  · change span (cfg,sourceState P b S c xs i,1,([]:List ℕ)) ≤ _
    rw [replySpan,configuredSpan P]
    simp
  · change span (cfg,sourceState P b S c xs i,2,([]:List ℕ)) ≤ _
    rw [replySpan,configuredSpan P]
    simp
  · change span (cfg,sourceState P b S c xs i,3,List.ofFn (fun e : Fin P.m=>f[e.val])) ≤ _
    rw [replySpan,configuredSpan P,List.length_ofFn]

-- Sketch: An arbitrary smaller flat point keeps the same
-- geometry, stage arrays, configuration and retained tape.
theorem smallerPointSpan (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (cfg : Config)
    (xs : List ℕ) (i : ℕ) (p : PointWords)
    (hp : p.1.length ≤ 3*P.redEdges) (hq : p.2.length ≤ P.n+2*P.redEdges) :
    span (cfg,withPoint (sourceState P b S c xs i) p) ≤ stateSpan P xs := by
  have h := configuredSpan P b S c cfg xs i
  rcases p with ⟨pr,prices⟩
  unfold withPoint
  unfold sourceState Boundary.sourceInput encodeCursor encodePoint at h ⊢
  simp only [span_pair,span_nat,span_list,natWidth,pairWidth,Nat.one_mul,List.length_ofFn,span_config] at h ⊢
  dsimp only at hp hq
  omega

-- Sketch: Both numerical outcomes freeze a whole finite vector.
-- Only the continuing flag decrements its fixed scalar counter.
theorem refinedSpan (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (cfg : Config)
    (q : PointData P.n P.redEdges P.redEdges) (xs : List ℕ)
    (z : Option (PointData P.n P.redEdges P.redEdges) × ℕ) :
    span (cfg,afterRefine (sourceRefined P b S c q xs z)) ≤ stateSpan P xs+2 := by
  rcases z with ⟨o,j⟩
  cases o with
  | none =>
    change span (cfg,sourceState P b S {c with point:=q} xs j,1,([]:List ℕ)) ≤ _
    rw [replySpan,configuredSpan P]
    simp
  | some p =>
    change span (cfg,sourceState P b S {c with point:=p,left:=c.left-1} xs j,0,([]:List ℕ)) ≤ _
    rw [replySpan,configuredSpan P]
    simp

/-- The actual configured step preserves a linear represented
storage volume on all reached physical inputs, including its
terminal failures. It includes the optional original witness. -/
-- Sketch: The exact boundary and numerical replay give complete
-- source vectors. A failed singleton trim may shorten only the
-- primal array, so its terminal representation is still smaller.
theorem stepSpan (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (S : ℕ) (cfg : Config)
    (call : ConfiguredRefine) (hcall : RefineCall.RealizesPhysical P (fun y=>call (cfg,y)) F b S cfg.1 cfg.2.1)
    (c : P.FiniteCursor) (hc : P.PhysicalCursor cfg.1 b.ell cfg.2.1 c) (xs : List ℕ) (i : ℕ) :
    span (configuredStep call (cfg,sourceState P b S c xs i)) ≤ stateSpan P xs+P.m+2 := by
  unfold configuredStep step
  dsimp only
  by_cases hl : c.left=0
  · rw [if_pos (show (sourceState P b S c xs i).1.2.1.2.2=0 from hl)]
    unfold boundaryReply
    change span (let r:=Boundary.output (Boundary.sourceInput P b S c);
      (cfg,(((r.1,r.2.2.1),xs,i),r.2.1,r.2.2.2))) ≤ _
    rw [Boundary.source_output P F orig ho b hb S c]
    exact boundaryReplySpan P b S c cfg xs i _
  · rw [if_neg (show (sourceState P b S c xs i).1.2.1.2.2≠0 from hl),activeOutput,
      trim_source P,Trim.source_output]
    cases ht : (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none =>
      simp only [Trim.encodeReply,if_false,show ¬(0:ℕ)=1 by decide]
      rw [replySpan]
      have hp := smallerPointSpan P b S c cfg xs i (([],(encodePoint c.point).2):PointWords)
        (by simp) (by
          change (List.ofFn (priceRead c.point)).length ≤ P.n+2*P.redEdges
          rw [List.length_ofFn]
          omega)
      simp only [List.length_nil]
      omega
    | some q =>
      simp only [Trim.encodeReply,if_pos rfl]
      change span (cfg,afterRefine (call (cfg,sourceState P b S {c with point:=q} xs i))) ≤ _
      have hr := hcall c hc q xs i
      change call (cfg,sourceState P b S {c with point:=q} xs i)=_ at hr
      rw [hr]
      exact (refinedSpan P b S c cfg q xs _).trans (by omega)

-- Sketch: The actual structural meter scans the completed reply
-- and charges its actual represented storage volume.
theorem stepMeasure (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (S : ℕ) (cfg : Config)
    (call : ConfiguredRefine) (hcall : RefineCall.RealizesPhysical P (fun y=>call (cfg,y)) F b S cfg.1 cfg.2.1)
    (c : P.FiniteCursor) (hc : P.PhysicalCursor cfg.1 b.ell cfg.2.1 c) (xs : List ℕ) (i : ℕ) :
    RawMetricPlan.work (configuredStep call (cfg,sourceState P b S c xs i))+1 ≤
      4*(stateSpan P xs+P.m+2) := by
  have h := StructuralWordWork.Bounded.scan (configuredStep call (cfg,sourceState P b S c xs i))
  exact h.trans (Nat.mul_le_mul_left _ (stepSpan P F orig ho b hb S cfg call hcall c hc xs i))

end BlockFlow.Impl.Finite.Outer.StageWords.Controller
