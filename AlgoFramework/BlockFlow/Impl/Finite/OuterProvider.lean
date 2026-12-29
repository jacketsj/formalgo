import BlockFlow.Impl.Finite.OuterFamilyCall
import BlockFlow.Impl.Finite.OuterThreshold
import BlockFlow.Impl.Services.Builder

/-! The finite refinement service joins a newly observed sparse
hierarchy to the concrete numerical retry callback. Fresh graph calls
use the actual finite post-trim split weights, and all subsequent
numerical work uses the observed ordered cut rows. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Sampling BlockFlow.Approx.Level
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Graph provider with retained actual work counters. Its only input
weights are unscaled rationals read from the finite common grid. -/
abbrev FiniteGraphCall (R : Q → Type) :=
  Digraph (P.n+P.redEdges) (P.redEdges+P.redEdges) →
    (Fin (P.redEdges+P.redEdges) → ℚ) → ℕ → ℕ →
    Method R (FiniteMeter (Option (Family (P.n+P.redEdges))))

/-- Conditional graph service law at the public dyadic envelope. -/
def FiniteGraphCall.Correct (call : P.FiniteGraphCall R) (provide : ∀ j, PMF (R j)) : Prop :=
  ∀ G w ell a, 1 ≤ Online.bound ell → P.n+P.redEdges ≤ Online.bound ell →
    P.redEdges+P.redEdges ≤ Online.bound ell →
    (∀ e, 1 ≤ (2:ℚ)^(25*ell)*w e) → (∀ e, (2:ℚ)^(25*ell)*w e ≤ (Online.bound ell:ℚ)+1) →
    Almost ((call G w ell a).interpret provide)
      (fun z => Services.Constructed G (fun e => (w e:ℝ)) (Online.bound ell) (a+1) z.value)
      (ENNReal.ofReal (1/((Online.bound ell:ℝ)+1)^(a+1)))

/-- Actual split graph of the retained reduced endpoints. -/
def graphInput (b : P.Setup) : Digraph (P.n+P.redEdges) (P.redEdges+P.redEdges) :=
  splitGraph (storedGraph b.data.graph)

/-- Materialize each split weight exactly once. The rational
division and structural array write are separately counted. -/
def weightsPlan (q : PointData P.n P.redEdges P.redEdges) (S : ℕ) :
    FiniteMeter (Vector ℚ (P.redEdges+P.redEdges)) :=
  ⟨Vector.ofFn (fun e => primalRat S (q.splitNum e)),⟨8*P.redEdges+1,2*P.redEdges,0⟩⟩

/-- The full refinement call materializes its graph weights, runs
the freshly randomized hierarchy, then prepares and solves the
actual ordered family. A failed graph reply keeps prior work. -/
def providerM (a : ℕ) (graph : P.FiniteGraphCall R) (bit : Method R (Fin 2)) : P.FiniteProvider R :=
  fun _ b S c q => do
    let w := P.weightsPlan q S
    let z ← graph (P.graphInput b) (Method.readVector w.value) b.ell a
    let prep := w.work+z.work
    match z.value with
    | none => pure ⟨none,prep⟩
    | some f =>
      let out ← P.familyM b S a c q f.rows bit
      pure (out.prepend prep)

/-- Uniform sum of the hierarchy error and finite repeated-quarter error. -/
noncomputable def providerRisk (a : ℕ) : ℝ≥0∞ :=
  cutRisk P.decisionScale a +
    ENNReal.ofReal ((1/4:ℝ)^((a+15)*scaleBits P.decisionScale))

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)

/-- The actual split graph and rational weights recover the exact
split system of the finite trimmed point. -/
-- Sketch: The static reduced graph is retained from setup; each
-- finite numerator is the corresponding primal flow/slack coordinate.
theorem graphInput_rep (b : P.Setup) (hb : Setup.Rep P F b)
    (q : PointData P.n P.redEdges P.redEdges) (S : ℕ) :
    P.graphInput b=splitGraph (P.reduced F hcap).G ∧
      (fun e => ((Method.readVector (P.weightsPlan q S).value e : ℚ) : ℝ)) =
        splitWeights (P.reduced F hcap) (q.primal S) := by
  refine ⟨congrArg splitGraph hb.grid.graph,?_⟩
  funext e
  simp only [weightsPlan,Method.readVector,Vector.getElem_ofFn,primalRat_real]
  exact PointData.splitNum_value (I:=P.reduced F hcap) q S e

set_option maxHeartbeats 1000000 in
/-- At a represented live cursor the finite graph inputs satisfy
every required public envelope inequality. -/
-- Sketch: The post-trim invariant supplies the scheduled point
-- range; multiply by the exact public common dyadic scale and
-- transfer each rational comparison through its real cast.
theorem graphInput_envelope (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q) :
    let w := Method.readVector (P.weightsPlan q S).value
    1 ≤ Online.bound b.ell ∧ P.n+P.redEdges ≤ Online.bound b.ell ∧
      P.redEdges+P.redEdges ≤ Online.bound b.ell ∧
      (∀ e, 1 ≤ (2:ℚ)^(25*b.ell)*w e) ∧
      (∀ e, (2:ℚ)^(25*b.ell)*w e ≤ (Online.bound b.ell:ℚ)+1) := by
  intro w
  let d := P.thresholdProblem F hF hcap
  let X := q.model S (d.schedule.stage c.phase) (5*d.schedule.gamma c.left)
  have hx : InRange (P.reduced F hcap) d.R X.X := trimmed_range d hs.1.valid rfl ht.1
  have he := hx.envelope d.data.two_le (P.reduced_graphSize_le F hF hcap)
  have hB : Online.bound b.ell=cutSize d.R := by rw [hb.bits]; rfl
  have hz : (((2:ℚ)^(25*b.ell):ℚ):ℝ)=dyadicScale d.R^25 := by
    rw [dyadicScale_pow,hb.bits]
    push_cast
    rfl
  have hw := (P.graphInput_rep F hcap b hb q S).2
  change (fun e => (w e:ℝ))=splitWeights (P.reduced F hcap) X.X at hw
  have hw' (e : Fin (P.redEdges+P.redEdges)) : (w e:ℝ)=splitWeights (P.reduced F hcap) X.X e := congrFun hw e
  refine ⟨hB.symm ▸ he.base,hB.symm ▸ he.vertices,hB.symm ▸ he.edges,?_,?_⟩
  · intro e
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_one,Rat.cast_mul,hz,hw']
    exact he.lower e
  · intro e
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_mul,hz,hw',hB]
    exact he.upper e

set_option maxHeartbeats 2000000 in
/-- Concrete provider correctness from the graph service and
unbiased binary channel. The graph event and numerical event
are composed conditionally on the actual observed rows. -/
-- Sketch: Apply the graph guarantee at the post-trim envelope.
-- Retain the arbitrary successful family ordering for familyM_almost.
theorem providerM_correct (a g : ℕ) (graph : P.FiniteGraphCall R) (bit : Method R (Fin 2))
    (provide : ∀ j, PMF (R j)) (hg : FiniteGraphCall.Correct P graph provide)
    (hbit : bit.interpret provide=PMF.uniformOfFintype (Fin 2)) :
    FiniteProvider.Correct P hcap a g (P.providerM a graph bit) provide (P.providerRisk a) := by
  intro F hF b hb S hS hW c q r hl hs ht
  let w := P.weightsPlan q S
  let G := P.graphInput b
  obtain ⟨hB,hn,hm,hlo,hhi⟩ := P.graphInput_envelope F hF hcap a g S b hb c q hs ht
  have hgraph := hg G (Method.readVector w.value) b.ell a hB hn hm hlo hhi
  have hrep := P.graphInput_rep F hcap b hb q S
  let d := P.thresholdProblem F hF hcap
  let δ := ENNReal.ofReal ((1/4:ℝ)^((a+15)*b.ell))
  have hδ : P.providerRisk a =
      ENNReal.ofReal (1/((Online.bound b.ell:ℝ)+1)^(a+1)) + δ := by
    unfold providerRisk δ cutRisk
    rw [hb.bits]
    rfl
  rw [hδ]
  change Almost (((graph G (Method.readVector w.value) b.ell a >>= fun z =>
    let prep := w.work+z.work
    match z.value with
    | none => pure ⟨none,prep⟩
    | some f => do
      let out ← P.familyM b S a c q f.rows bit
      pure (out.prepend prep)).interpret provide)) _ _
  rw [Method.interpret_bind]
  apply hgraph.bind
  intro z _ hz
  obtain ⟨cuts,rows,hz,hrow,hgood⟩ := hz
  rw [hz]
  have hcut : P.FamilySparse F hF hcap a S q cuts := by
    unfold FamilySparse
    change CutCoords.SparseGuarantee (splitGraph (P.reduced F hcap).G)
      (splitWeights (P.reduced F hcap) (q.primal S)) cuts _ _
    rw [←hrep.1,←hrep.2]
    unfold G w at hgood
    rw [hb.bits] at hgood
    exact hgood
  have hf := P.familyM_almost F hF hcap a g S b hb c q cuts rows hrow r hl hs ht hS hW hcut
    bit provide hbit
  rw [Method.interpret_bind]
  change Almost (((P.familyM b S a c q rows bit).interpret provide).map
    (FiniteMeter.prepend (w.work+z.work))) _ _
  exact Almost.map _ hf

end BlockFlow.MaxFlow.Input
