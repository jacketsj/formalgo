import BlockFlow.Impl.Finite.OuterSeed
import BlockFlow.Impl.Finite.Serialization.Cast
import BlockFlow.Impl.Layout.Represented
import BlockFlow.Impl.Settings.ParameterPlan

/-! Exact rational field views of the finite point and stage.
The sparse input reads each actual represented word on demand,
using the retained common scale, integral static setup and the
already computed combinatorial layout and cut rows. These views
provide the real-cast representation of the rational input. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.GridBracket Engine.FixedGrid BlockFlow.Impl
open BlockFlow.Impl.Settings

/-- The rational value of a natural primal numerator. -/
def primalRat (S x : ℕ) : ℚ := (x:ℚ)/S

/-- The rational value of a signed price numerator. -/
def signedRat (S : ℕ) (x : Parts) : ℚ := ((x.1:ℚ)-x.2)/S

/-- Cast agrees exactly with the primal grid interpretation. -/
-- Sketch: Cast the two natural words and rational division.
theorem primalRat_real (S x : ℕ) : (primalRat S x:ℝ)=GridBracket.point S x := by simp [primalRat,GridBracket.point]

/-- Cast agrees exactly with the signed price grid interpretation. -/
-- Sketch: Cast the two numerator parts and common denominator.
theorem signedRat_real (S : ℕ) (x : Parts) : (signedRat S x:ℝ)=value S x := by simp [signedRat,value,raw]

/-- Pointwise rational input expected by the sparse builder. -/
def PointData.rational {n m J : ℕ} (p : PointData n m J) (S : ℕ) : IpmPoint ℚ n m J :=
  (fun e => primalRat S p.flow[e.val],fun e => primalRat S p.slack[e.val],
    fun j => primalRat S p.load[j.val],fun v => signedRat S p.yBal[v.val],
    fun e => signedRat S p.yCap[e.val],fun j => signedRat S p.yLoad[j.val])

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.Impl.Layout

open Engine

/-- The real scalar view of a rational static base. -/
noncomputable def Base.real {n m J K : ℕ} (b : Base ℚ n m J K) : Base ℝ n m J K :=
  ⟨b.tail,b.head,b.group,b.block,fun e => b.coeff e,fun j => b.w j,
    fun v => b.demand v,fun e => b.cap e⟩

/-- The real scalar view of the exact rational stage fields. -/
noncomputable def Stage.real {m J : ℕ} (s : Stage ℚ m J) : Stage ℝ m J :=
  ⟨fun e => s.flow e,fun e => s.slack e,fun j => s.load j,s.tau⟩

/-- Pointwise scalar casting of the six sparse point fields. -/
noncomputable def pointReal {n m J : ℕ} (p : IpmPoint ℚ n m J) : IpmPoint ℝ n m J :=
  (fun e => p.1 e,fun e => p.2.1 e,fun j => p.2.2.1 j,
    fun v => p.2.2.2.1 v,fun e => p.2.2.2.2.1 e,fun j => p.2.2.2.2.2 j)

/-- Real casting commutes with the actual sparse frame fill. -/
-- Sketch: Each field of the result is the corresponding shared
-- list or pointwise cast numerical observation.
theorem fill_real {n m J K L : ℕ} (b : Base ℚ n m J K) (t : Index n m J K)
    (s : Stage ℚ m J) (p : IpmPoint ℚ n m J)
    (rows : Vector (List (Fin (n+m))) L) (α h μ : ℚ) :
    (fill b t s p rows α h μ).real = fill b.real t s.real (pointReal p) rows α h μ := rfl

end BlockFlow.Impl.Layout

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer

variable (P : Input)

/-- Rational static data read from the retained integral setup.
Group and block indices are identity, coefficient is exactly one,
and demands use their common retained denominator. -/
def rationalBase (a : P.Setup) : Layout.Base ℚ P.n P.redEdges P.redEdges P.redEdges :=
  ⟨vectorFn a.data.graph.source,vectorFn a.data.graph.target,id,id,fun _ => 1,
    fun e => ((vectorFn a.data.cost e:ℤ):ℚ),
    fun v => ((vectorFn a.data.demand v:ℤ):ℚ)/a.data.denom,fun e => ((vectorFn a.data.upper e:ℤ):ℚ)⟩

/-- Actual rational input borrowed from the finite point, stage,
prepared indices and hierarchy rows. No new matrix or coefficient
family is materialized by this record assembly. -/
def rationalInput {L : ℕ} (a : P.Setup) (t : Layout.Index P.n P.redEdges P.redEdges P.redEdges)
    (p : PointData P.n P.redEdges P.redEdges) (S : ℕ) (st : StageData P.redEdges)
    (rows : Vector (List (Fin (P.n+P.redEdges))) L) (u : ParameterData) :
    IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges :=
  Layout.fill (P.rationalBase a) t st.rational (p.rational S) rows
    u.alpha (fractionRat u.h) (fractionRat u.mu)

variable (F : ℕ) (hcap : ∀ e, 0 < P.cap e)

/-- The real scalar interpretation of the rational static base
agrees with the reduced block instance and cost gradient. -/
-- Sketch: Use the retained checked exact setup at each index;
-- the shifted original demand has zero lower-bound correction.
theorem rationalBase_real (a : P.Setup) (ha : Setup.Rep P F a) :
    (P.rationalBase a).real = Layout.base (P.reduced F hcap) P.decisionWeight := by
  let I := P.reduced F hcap
  have htail : vectorFn a.data.graph.source=I.G.tail := congrArg Digraph.tail ha.grid.graph
  have hhead : vectorFn a.data.graph.target=I.G.head := congrArg Digraph.head ha.grid.graph
  have hcap' : (fun e => ((vectorFn a.data.upper e:ℤ):ℝ))=I.cap := by
    rw [ha.grid.upper]
    funext e
    rw [←P.reduced_upper_int F hcap]
    change _=_-0
    rw [sub_zero]
  have hw : (fun e => ((vectorFn a.data.cost e:ℤ):ℝ))=P.decisionWeight := by
    rw [ha.grid.cost]
    funext e
    exact (P.decisionWeight_int e).symm
  have hμ : (0:ℝ)<2^(100*a.ell) := pow_pos (by norm_num) _
  have hd : (fun v => ((vectorFn a.data.demand v:ℤ):ℝ)/(a.data.denom:ℝ))=I.shiftedDemand := by
    rw [ha.grid.demand,ha.grid.denom]
    funext v
    push_cast
    rw [mul_div_cancel_left₀ _ hμ.ne']
    change (P.demandInt F v:ℝ)=I.demand v-P.redGraph.inflow (fun _ => 0) v
    rw [P.reduced_demand_int F hcap]
    simp [Digraph.inflow]
  simp only [rationalBase,Layout.Base.real,Rat.cast_one,Rat.cast_intCast,Rat.cast_div,Rat.cast_natCast]
  change Layout.Base.mk _ _ _ _ _ _ _ _ = Layout.base I P.decisionWeight
  unfold Layout.base
  rw [Layout.Base.mk.injEq]
  exact ⟨htail,hhead,rfl,rfl,rfl,hw,hd,hcap'⟩

/-- Rational finite-point reads cast to the original mathematical
point and price projections. -/
-- Sketch: Apply the two basic grid interpretation lemmas to the
-- six coordinate families.
theorem rationalPoint_real (p : PointData P.n P.redEdges P.redEdges) (S : ℕ) :
    Layout.pointReal (p.rational S) = Layout.point (P.reduced F hcap) (p.primal S) (p.prices S) := by
  unfold Layout.pointReal PointData.rational Layout.point
  simp only [primalRat_real,signedRat_real]
  rfl

/-- Rational stage reads cast to the exact scheduled stage. -/
-- Sketch: Extract the three penalty-coordinate equalities and
-- the tau equality from the finite stage contract.
theorem rationalStage_real (hF : F ≤ P.capSum) (st : StageData P.redEdges) (phase : Phase)
    (hst : P.StageRep F hF hcap st phase) :
    st.rational.real = Layout.stage (P.reduced F hcap) ((P.thresholdProblem F hF hcap).schedule.stage phase) := by
  let I := P.reduced F hcap
  let s := (P.thresholdProblem F hF hcap).schedule.stage phase
  have hτ := hst.1
  have hp := hst.2
  unfold Layout.Stage.real StageData.rational Layout.stage
  simp only [fractionRat_real]
  change (⟨(fun e : Fin P.redEdges => st.flow[e.val].model),
    (fun e => st.slack[e.val].model), (fun j => st.flow[j.val].model),st.tau.model⟩ :
      Layout.Stage ℝ P.redEdges P.redEdges) =
    ⟨(fun e => s.c (.inl e)),(fun e => s.c (.inr (.inl e))),
      (fun j => s.c (.inr (.inr j))),s.tau⟩
  rw [Layout.Stage.mk.injEq]
  exact ⟨funext (fun e => hp (.inl e)),funext (fun e => hp (.inr (.inl e))),
    funext (fun j => hp (.inr (.inr j))),hτ⟩

/-- The actual rational sparse input's real cast represents the
finite point, exact stage, parameters and actual sparse cut family. -/
-- Sketch: Rewrite real scalar projections through the exact
-- base, stage and point correspondences; the represented static
-- index and sparse row contracts give the remaining layout fields.
theorem rationalInput_rep (hF : F ≤ P.capSum) (a : P.Setup) (ha : Setup.Rep P F a)
    (t : Layout.Index P.n P.redEdges P.redEdges P.redEdges)
    (ht : t=Layout.build (P.reduced F hcap).G.tail (P.reduced F hcap).G.head
      (P.reduced F hcap).group (P.reduced F hcap).block (P.reduced_block_bijective F hcap).2)
    (p : PointData P.n P.redEdges P.redEdges) (S : ℕ) (st : StageData P.redEdges) (phase : Phase)
    (hst : P.StageRep F hF hcap st phase)
    (cuts : List (Finset (Fin (P.n+P.redEdges))))
    (rows : Vector (List (Fin (P.n+P.redEdges))) cuts.length) (hc : Layout.Rows cuts rows)
    (u : ParameterData) :
    (P.rationalInput a t p S st rows u).real.Rep (P.reduced F hcap) (p.primal S) (p.prices S)
      ((P.thresholdProblem F hF hcap).schedule.stage phase) P.decisionWeight cuts
      u.alpha u.h.model u.mu.model := by
  unfold rationalInput
  rw [Layout.fill_real,P.rationalBase_real F hcap a ha,P.rationalPoint_real F hcap,
    P.rationalStage_real F hcap hF st phase hst,ht]
  simp only [fractionRat_real,Rat.cast_natCast]
  exact Layout.frame_rep (P.reduced_block_bijective F hcap) _ _ _ _ hc _ _ _

end BlockFlow.MaxFlow.Input
