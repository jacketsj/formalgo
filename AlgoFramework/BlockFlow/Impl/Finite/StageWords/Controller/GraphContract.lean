import BlockFlow.Impl.Finite.StageWords.Controller.RefineGuardsCorrect
import BlockFlow.Impl.Finite.OuterGraphWork

/-! Interface of the one graph hierarchy service in the raw
numerical controller. The reply consists of the actual ordered
sparse rows and the exact next indexed digit offset. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library BlockFlow.Impl.Sampling BlockFlow.Impl.Finite.Outer
open BlockFlow.Gen BinaryReplay BlockFlow.MaxFlow.Input BlockFlow.Ipm.Driver

variable (P : BlockFlow.MaxFlow.Input)

/-- Raw graph response, preserving the actual list order of
each cut and the complete returned row table. -/
def graphWords : Option (Family (P.n+P.redEdges)) × ℕ → GraphOutput
  | (none,j) => (0,([],[]),j)
  | (some f,j) => (1,Segments.encode (Frame.familyRows P f.rows),j)

def graphMethod (b : P.Setup) (q : PointData P.n P.redEdges P.redEdges) (S a : ℕ) :=
  P.finiteGraphCall (P.graphInput b) (Method.readVector (P.weightsPlan q S).value) b.ell a

/-- On a checked graph request the actual hierarchy callback
replays exactly the graph's adaptive sign requests. It is free
to choose its own internal arithmetic realization. -/
def GraphCall.Realizes (call : GraphCall) : Prop :=
  ∀ F (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e) b (hb : Setup.Rep P F b)
    S c q (cfg : Config) xs i,
    2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2 →
    (splitGuardPlan q S b.ell).value=true →
    call (graphInput (sourceConfig P b S c q cfg xs i))=
      graphWords P (run xs ((fun z : FiniteMeter _ => z.value) <$> ((graphMethod P b q S cfg.1).link drawRandom)) i)

-- Sketch: The previously established all-reply graph size
-- theorem applies to the exact linked and indexed replay path.
theorem graphReply_within (b : P.Setup) (q : PointData P.n P.redEdges P.redEdges)
    (S a : ℕ) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))
    (hf : (run xs ((graphMethod P b q S a).link drawRandom) i).1.value=some f) :
    P.FamilyWithin b f := by
  have h := (P.finiteGraphCall_work b (Method.readVector (P.weightsPlan q S).value) a).link drawRandom
  have hz := BinaryReplay.sound h ((xs.drop i).map digit)
  change (play ((graphMethod P b q S a).link drawRandom) ((xs.drop i).map digit)).work≤P.graphBill b.ell a ∧
    ∀ f, (play ((graphMethod P b q S a).link drawRandom) ((xs.drop i).map digit)).value=some f → P.FamilyWithin b f at hz
  rw [←run_value xs ((graphMethod P b q S a).link drawRandom) i] at hz
  exact hz.2 f hf

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
