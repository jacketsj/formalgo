import BlockFlow.Word.Rounding
import BlockFlow.Word.Eval
import BlockFlow.Word.Controller
import BlockFlow.Impl.Fair.ForestWords.Maximum
import BlockFlow.Impl.Finite.ReadoutWords.Exit
import Engine.Library.ForestWords.Cap
import Engine.Library.ArcRowsWords.Correct
import BlockFlow.Block.Components.Instance
import Engine.Library.ForestWords.Repair
import BlockFlow.Word.Exit.Arith
import BlockFlow.Word.Exit.Cost
import BlockFlow.Impl.Fair.ForestWords.MaximumExact
import BlockFlow.Gen.ForestRoute.Words.CapCorrect
import BlockFlow.Gen.ForestRoute.Words.ResidualCorrect
import BlockFlow.Gen.ForestRoute.Words.RouteCorrect
import BlockFlow.Gen.ForestRoute.Words.RepairCorrect
import BlockFlow.Ipm.Driver.GridRoutePlan
import BlockFlow.Ipm.Nonlinear.Concrete.ExitExact

/-! # WP5: the exit and outward certificate test on words (interface)

`exitRun E` is the source function of one objective-stage exit. It

1. forms the blended flow `cap f / (f + s)` and the anchored vertex prices on
   the exit grid `1 / μ` (one directed quotient each);
2. discovers a *maximum* spanning forest for the weights `min f s`
   (`Impl/Fair/ForestWords/Maximum`), repairs the blend on it and restores the
   lower bounds;
3. accumulates the group loads, calls the evaluator once per block and builds
   the gradient bank on the grid `1 / μ`;
4. forms one correction per edge, adds the block costs and compares the
   outward bound with `δ`;
5. pulls the prices back to the original vertices.

The controller requires acceptance to be sound on every point, so the region
checks what soundness needs: before any evaluator call, that the repaired flow
is balanced and `θ / μ` inside its bounds (so every call is valid and costs at
most `T`); after it, that the computed cost is at most `G / μ`. Live points pass
both checks.

Every scale (`μ`, `α`, `S = 2^b`, the shift cap, the sort cap, `E = 1/η`) is an
input word. The evaluator store is returned unchanged.

Correctness uses the frozen `grid_exit_correct` and `outward_testOK`. The
frozen `exit_eval_error` gives gap errors up to `η / 2`, which is all that
`OutwardCertificateInput.ofApprox` allows, so it leaves no room to round the
floating gradient to words. `guarded_gap_error` (with `exit_cost_le`) is the sharper form used here, for any flow that passes the
checks.

The last section plugs the region into WP2's `BlockExit`. -/

/-! ## Definitions of the exit interface

See `BlockFlow/Word/Exit.lean`. -/

namespace BlockFlow.Word.Exit

open Engine Engine.Library Engine.FixedGrid Engine.GridBracket MachineKit.Control
open Formalgo Formalgo.Lib.IR
open BlockFlow BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.BinaryRounding
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval

/-! ## Words of one call -/

/-- Endpoint table `(n, m, [(tail, head)])`; group of each edge; coefficient
numerators over `α`; capacity numerators over `μ`; lower-bound and shifted
demand numerators over `μ`; the block directory `(offset, count)` and the flat
block members; joined vertex of each original vertex; a zero bank with one cell
per group. -/
abbrev Static := ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List Parts ×
  List (ℕ × ℕ) × List ℕ × List ℕ × List Parts

/-- `μ, α, b, S, W, Z, sortCap, E, U, εNum, δNum, θ, G`. -/
abbrev Params := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Point grid, stage `τ` numerator and denominator, anchor vertex. -/
abbrev Stage := ℕ × ℕ × ℕ × ℕ

/-- Flow and slack numerators and balance prices of the stored point. -/
abbrev Point := List ℕ × List ℕ × List Parts

abbrev Call := Static × Params × Stage × Point

/-- Accept flag, flow numerators, original-vertex price numerators, and their
common denominator. -/
abbrev Reply := ℕ × List Parts × List Parts × ℕ

section Fields
variable (x : Call)
def graph := x.1.1
def group := x.1.2.1
def coeffNum := x.1.2.2.1
def capNum := x.1.2.2.2.1
def lowerNum := x.1.2.2.2.2.1
def demandNum := x.1.2.2.2.2.2.1
def directory := x.1.2.2.2.2.2.2.1
def members := x.1.2.2.2.2.2.2.2.1
def collapse := x.1.2.2.2.2.2.2.2.2.1
def zeros := x.1.2.2.2.2.2.2.2.2.2
def μ := x.2.1.1
def α := x.2.1.2.1
def bits := x.2.1.2.2.1
def S := x.2.1.2.2.2.1
def width := x.2.1.2.2.2.2.1
def Z := x.2.1.2.2.2.2.2.1
def sortCap := x.2.1.2.2.2.2.2.2.1
def Einv := x.2.1.2.2.2.2.2.2.2.1
def U := x.2.1.2.2.2.2.2.2.2.2.1
def εNum := x.2.1.2.2.2.2.2.2.2.2.2.1
def δNum := x.2.1.2.2.2.2.2.2.2.2.2.2.1
def θ := x.2.1.2.2.2.2.2.2.2.2.2.2.2.1
def costCap := x.2.1.2.2.2.2.2.2.2.2.2.2.2.2
def Sg := x.2.2.1.1
def τNum := x.2.2.1.2.1
def τDen := x.2.2.1.2.2.1
def root := x.2.2.1.2.2.2
def flowW := x.2.2.2.1
def slackW := x.2.2.2.2.1
def yBal := x.2.2.2.2.2
def edges := (graph x).2.1
def blockCount := (directory x).length
/-- Groups of block `B`, in evaluator coordinate order. -/
def blockGroups (B : ℕ) : List ℕ :=
  let d := Coordinates.read (directory x) B
  (List.range d.2).map (fun k => Coordinates.read (members x) (d.1 + k))
end Fields

/-! ## Flow and prices -/

/-- `⌊capNum · f / (f + s)⌋`, the blend on the exit grid. -/
def blendW (x : Call) : List Parts :=
  ExitWords.blendOutput (1, (capNum x).map (fun c => (c, 0)), flowW x, slackW x)

/-- `⌊μ τDen (y − y_root) / (Sg τNum)⌋`. -/
def priceW (x : Call) : List Parts :=
  ExitWords.priceOutput ((Sg x, μ x, τNum x, τDen x, root x), yBal x)

/-- Forest weights `min f s` as integer rational words. -/
def weights (x : Call) : List RationalWords.Words :=
  (List.range (edges x)).map (fun e =>
    ((min (Coordinates.read (flowW x) e) (Coordinates.read (slackW x) e), 0), 1))

/-- Parent and postorder arrays of a maximum spanning forest. -/
def forestW (x : Call) : List ℕ × List ℕ :=
  (Impl.Fair.ForestWords.Maximum.output (graph x, weights x, sortCap x)).2

def residualW (x : Call) : List Parts :=
  ForestWords.Residual.output ((graph x, blendW x), demandNum x)

def routeCap (x : Call) : ℕ := ForestWords.Cap.output (blendW x, demandNum x)

/-- Repaired flow of the shifted network. -/
def shiftedW (x : Call) : List Parts :=
  ForestWords.Add.output (blendW x,
    ForestWords.Route.output ((forestW x).2, (graph x, (forestW x).1, routeCap x), residualW x))

/-- Flow with lower bounds restored. -/
def flowOut (x : Call) : List Parts := ForestWords.Add.output (lowerNum x, shiftedW x)

/-! ## The check before the evaluator pass -/

/-- Every shifted flow is at least `θ` inside `[0, cap]`. -/
def marginOK (x : Call) : Bool :=
  (List.range (edges x)).all (fun e =>
    let f := integer (Coordinates.read (shiftedW x) e)
    decide ((θ x : ℤ) ≤ f ∧ f + θ x ≤ Coordinates.read (capNum x) e))

/-- Net inflow of the shifted flow, over `μ`. -/
def balanceW (x : Call) : List Parts :=
  (List.range (edges x)).foldl (fun acc e =>
    let ends := (graph x).2.2.getD e (0, 0)
    let f := Coordinates.read (shiftedW x) e
    let acc := acc.set ends.2 (add (Coordinates.read acc ends.2) f)
    acc.set ends.1 (sub (Coordinates.read acc ends.1) f)) (List.replicate (graph x).1 (0, 0))

def balanceOK (x : Call) : Bool :=
  (List.range (graph x).1).all (fun v =>
    decide (integer (Coordinates.read (balanceW x) v) =
      integer (Coordinates.read (demandNum x) v)))

def feasibleOK (x : Call) : Bool := marginOK x && balanceOK x

/-! ## Loads and the evaluator pass -/

/-- Group loads over `α μ`: one scatter pass over the edges. -/
def loadW (x : Call) : List Parts :=
  (List.range (edges x)).foldl (fun acc e =>
    let g := Coordinates.read (group x) e
    acc.set g (add (Coordinates.read acc g)
      (scale (Coordinates.read (coeffNum x) e) (Coordinates.read (shiftedW x) e)))) (zeros x)

/-- The local point of block `B`. -/
def localPoint (x : Call) (B : ℕ) : List SignedRatio.Ratio :=
  (blockGroups x B).map (fun j => (Coordinates.read (loadW x) j, α x * μ x))

def request (x : Call) (B : ℕ) : Eval.Request :=
  (B, bits x, S x, width x, localPoint x B)

/-- `⌊μ · mantissa · 2^exp / S⌋` with the shift clipped at `Z`. -/
def fixedMag (S μ Z : ℕ) (w : Words) : ℕ :=
  let e := integer w.1
  if 0 ≤ e then μ * w.2 * min (2 ^ e.toNat) Z / S
  else μ * w.2 / (S * min (2 ^ (-e).toNat) Z)

def fixedSigned (S μ Z : ℕ) (w : SignedWords) : Parts :=
  if w.1 = 0 then (fixedMag S μ Z w.2, 0) else (0, fixedMag S μ Z w.2)

variable {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]

def answers (E : Evaluator Store) (s : Store) (x : Call) : List Eval.Answer :=
  (List.range (blockCount x)).map (fun B => (E.run (s, request x B)).2)

/-- Gradient numerators over `μ`, scattered by group. -/
def gradBank (x : Call) (as : List Eval.Answer) : List Parts :=
  (List.range (blockCount x)).foldl (fun bank B =>
    let gs := blockGroups x B
    let a := as.getD B default
    (List.range gs.length).foldl (fun bank k =>
      bank.set (Coordinates.read gs k)
        (fixedSigned (S x) (μ x) (Z x) (a.2.getD k default))) bank) (zeros x)

/-- Sum of the block costs over `μ`. -/
def costSum (x : Call) (as : List Eval.Answer) : ℕ :=
  (as.map (fun a => fixedMag (S x) (μ x) (Z x) a.1)).sum

/-! ## Corrections and the test -/

/-- Larger of two signed words. -/
def smax (a b : Parts) : Parts := if a.1 + b.2 ≤ b.1 + a.2 then b else a

/-- Reduced gradient numerator over `α μ`. -/
def reducedW (x : Call) (grad : List Parts) (e : ℕ) : Parts :=
  let ends := (graph x).2.2.getD e (0, 0)
  sub (scale (Coordinates.read (coeffNum x) e)
      (Coordinates.read grad (Coordinates.read (group x) e)))
    (scale (α x) (sub (Coordinates.read (priceW x) ends.2) (Coordinates.read (priceW x) ends.1)))

/-- Gap correction of edge `e`, numerator over `α μ²`. -/
def gapW (x : Call) (grad : List Parts) (e : ℕ) : Parts :=
  let r := reducedW x grad e
  let f := Coordinates.read (shiftedW x) e
  let s := sub (Coordinates.read (capNum x) e, 0) f
  smax (rawMul r f) (rawMul (r.2, r.1) s)

def gapSum (x : Call) (grad : List Parts) : Parts :=
  (List.range (edges x)).foldl (fun acc e => add acc (gapW x grad e)) (0, 0)

/-- `(1+ε)·(Σ gap + m η/2) − ε·(Σ cost − K η/2) ≤ δ`, cleared of denominators
(`η = 1 / E`, `ε = εNum / U`, `δ = δNum / U`). -/
def testW (x : Call) (gap : Parts) (cost : ℕ) : ℕ :=
  let D : ℤ := (α x : ℤ) * (μ x : ℤ) * (μ x : ℤ)
  let E : ℤ := Einv x
  let gapHi : ℤ := 2 * E * integer gap + (edges x : ℤ) * D
  let costLo : ℤ := 2 * E * (α x : ℤ) * (μ x : ℤ) * (cost : ℤ) - (blockCount x : ℤ) * D
  if ((U x : ℤ) + εNum x) * gapHi - (εNum x : ℤ) * costLo ≤ 2 * (δNum x : ℤ) * E * D
  then 1 else 0

def priceOut (x : Call) : List Parts :=
  (collapse x).map (fun v => Coordinates.read (priceW x) v)

/-- The flag after the evaluator pass. -/
def verdict (E : Evaluator Store) (store : Store) (x : Call) : ℕ :=
  let as := answers E store x
  if costSum x as ≤ costCap x then testW x (gapSum x (gradBank x as)) (costSum x as) else 0

/-- The complete exit. The evaluator is called only on a feasible flow. -/
def exitRun (E : Evaluator Store) (z : Store × Call) : Store × Reply :=
  (z.1, if feasibleOK z.2 then verdict E z.1 z.2 else 0, flowOut z.2, priceOut z.2, μ z.2)

def flag (y : Reply) : ℕ := y.1

/-- Returned flow on edge `e`. -/
noncomputable def flowVal (y : Reply) (e : ℕ) : ℝ := value y.2.2.2 (Coordinates.read y.2.1 e)

/-- Returned price of original vertex `v`. -/
noncomputable def priceVal (y : Reply) (v : ℕ) : ℝ := value y.2.2.2 (Coordinates.read y.2.2.1 v)

/-! ## Premises -/

/-- The block costs of `I` are the evaluator family, in the order of `member`. -/
structure BlockView (I : BlockInstance) (F : Family) where
  count : F.K = I.K
  member : (B : Fin F.K) → Fin (F.width B) → Fin I.J
  injective : ∀ B, Function.Injective (member B)
  covers : ∀ (B : Fin F.K) (j : Fin I.J),
    I.block j = Fin.cast count B ↔ ∃ k, member B k = j
  cost : ∀ (B : Fin F.K) (z : Fin I.J → ℝ),
    I.cost (Fin.cast count B) z = F.cost B (fun k => z (member B k))

/-- The static words represent `I`. -/
structure StaticRep (I : BlockInstance) {F : Family} (V : BlockView I F) (x : Call) : Prop where
  graph : ∃ g : Euler.Input I.n I.m, storedGraph g = I.G ∧ graph x = ArcRowsWords.sourceInput g
  group_length : (group x).length = I.m
  group : ∀ e : Fin I.m, Coordinates.read (Exit.group x) e.val = (I.group e).val
  coeff_length : (coeffNum x).length = I.m
  coeff : ∀ e : Fin I.m, (Coordinates.read (coeffNum x) e.val : ℝ) / α x = I.coeff e
  cap_length : (capNum x).length = I.m
  cap : ∀ e : Fin I.m, (Coordinates.read (capNum x) e.val : ℝ) / μ x = I.upper e - I.lower e
  lower_length : (lowerNum x).length = I.m
  lower : ∀ e : Fin I.m, value (μ x) (Coordinates.read (lowerNum x) e.val) = I.lower e
  demand_length : (demandNum x).length = I.n
  demand : ∀ v : Fin I.n, value (μ x) (Coordinates.read (demandNum x) v.val) = I.shiftedDemand v
  count : blockCount x = F.K
  blocks : ∀ B : Fin F.K, blockGroups x B.val = List.ofFn (fun k => (V.member B k).val)
  collapse : ∀ v ∈ Exit.collapse x, v < I.n
  zeros : Exit.zeros x = List.replicate I.J (0, 0)

/-- The scales are fine enough for the data scale `B = dyadicScale R`. -/
structure ScalesOK (R ε δ κ : ℝ) (W₀ : ℕ) (x : Call) : Prop where
  α_pos : 0 < α x
  grid : dyadicScale R ^ 120 ≤ (μ x : ℝ)
  bits_pos : 1 ≤ bits x
  scale : S x = BlockFlow.Applications.Circuit.Precision.scale (bits x)
  precision : κ * dyadicScale R ^ 161 ≤ 2 ^ bits x
  width_low : W₀ ≤ width x
  width_high : (α x : ℝ) * μ x * dyadicScale R ^ 3 ≤ 2 ^ width x
  shift : 4 * (μ x : ℝ) * dyadicScale R ^ 100 ≤ (Z x : ℝ)
  inv_error : Einv x = 2 ^ exitGridBits R
  U_pos : 0 < U x
  eps : ε = (εNum x : ℝ) / U x
  delta : δ = (δNum x : ℝ) / U x
  margin_low : (μ x : ℝ) ≤ θ x * dyadicScale R ^ 20
  margin_high : (θ x : ℝ) * (2 * dyadicScale R ^ 18) ≤ μ x
  cap_low : 2 * (μ x : ℝ) * dyadicScale R ^ 20 ≤ costCap x
  cap_high : (costCap x : ℝ) ≤ μ x * dyadicScale R ^ 21

/-- The stored point words represent the mathematical state. -/
structure PointRep {I : BlockInstance} (s : IpmState I) (x : Call) : Prop where
  Sg_pos : 0 < Sg x
  tauDen_pos : 0 < τDen x
  tau : s.st.tau = (τNum x : ℝ) / τDen x
  root : Exit.root x < I.n
  flow_length : (flowW x).length = I.m
  slack_length : (slackW x).length = I.m
  price_length : (yBal x).length = I.n
  flow : ∀ e : Fin I.m, I.flowOf s.X e = point (Sg x) (Coordinates.read (flowW x) e.val)
  slack : ∀ e : Fin I.m, I.slackOf s.X e = point (Sg x) (Coordinates.read (slackW x) e.val)
  price : ∀ v : Fin I.n, s.y (.inl v) = value (Sg x) (Coordinates.read (yBal x) v.val)
  sort : ∃ Ws, sortCap x = 2 ^ Ws ∧
    ∀ e : Fin I.m, Coordinates.read (flowW x) e.val + Coordinates.read (slackW x) e.val ≤ 2 ^ Ws

/-- The point words have the lengths of the network. Their values are free. -/
structure Shaped (I : BlockInstance) (x : Call) : Prop where
  root : Exit.root x < I.n
  flow_length : (flowW x).length = I.m
  slack_length : (slackW x).length = I.m
  price_length : (yBal x).length = I.n

/-- What soundness and cost need: the fixed words and any point of the right shape. -/
structure Ready {I : BlockInstance} (d : Problem I) (E : Evaluator Store) (F : Family)
    (V : BlockView I F) (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (x : Call) :
    Prop where
  blocks_le : (I.K : ℝ) ≤ dyadicScale d.R
  eval : Implements E F store κ W₀ T H
  static : StaticRep I V x
  scales : ScalesOK d.R d.ε d.δ κ W₀ x
  shaped : Shaped I x

/-- A live exit call: the frozen active state at the end of objective stage `k`,
its words, and an evaluator for the block costs. -/
structure Live {I : BlockInstance} (d : Problem I) (τ : ℝ) (k : ℕ) (s : IpmState I)
    (E : Evaluator Store) (F : Family) (V : BlockView I F) (κ : ℝ) (W₀ : ℕ)
    (T H : ℕ → ℕ → ℕ) (store : Store) (x : Call) : Prop where
  start : StartTau I d.f0 d.L d.R τ
  active : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s
  blocks_le : (I.K : ℝ) ≤ dyadicScale d.R
  eval : Implements E F store κ W₀ T H
  static : StaticRep I V x
  scales : ScalesOK d.R d.ε d.δ κ W₀ x
  point : PointRep s x

theorem Live.ready {I : BlockInstance} {d : Problem I} {τ : ℝ} {k : ℕ} {s : IpmState I}
    {E : Evaluator Store} {F : Family} {V : BlockView I F} {κ : ℝ} {W₀ : ℕ}
    {T H : ℕ → ℕ → ℕ} {store : Store} {x : Call}
    (h : Live d τ k s E F V κ W₀ T H store x) : Ready d E F V κ W₀ T H store x :=
  ⟨h.blocks_le, h.eval, h.static, h.scales,
    ⟨h.point.root, h.point.flow_length, h.point.slack_length, h.point.price_length⟩⟩

/-- Work of one exit: near-linear array passes plus one evaluator call per block. -/
def exitWork (A : ℕ) (T : ℕ → ℕ → ℕ) (x : Call) : ℕ :=
  A * ((graph x).1 + edges x + (zeros x).length + blockCount x + (collapse x).length + 1) *
      ((sortCap x).log2 + (graph x).1.log2 + (edges x).log2 + (Z x).log2 +
        bits x + width x + 1) +
    blockCount x * T (width x) (bits x)

/-- All words that enter the returned flow and prices are at most `M`. -/
structure Sized (M : ℕ) (x : Call) : Prop where
  cap : ∀ c ∈ capNum x, c ≤ M
  lower : ∀ p ∈ lowerNum x, magnitude p ≤ M
  price : ∀ p ∈ yBal x, p.1 ≤ M ∧ p.2 ≤ M
  grid : μ x ≤ M
  tau : τDen x ≤ M

/-- `a` is an integer multiple of `1 / U`. -/
def OnGrid (U : ℕ) (a : ℝ) : Prop := ∃ j : ℤ, a = (j : ℝ) / U

/-! ## WP2's exit callback -/

/-- A call with the fixed words and an empty point. -/
def baseCall (static : Static) (params : Params) : Call := (static, params, default, default)

/-- The call for a stored point and stage words on the point grid `S`, anchored
at vertex `0`. -/
def mkCall {n m J : ℕ} (static : Static) (params : Params) (S : ℕ)
    (p : PointData n m J) (st : BlockStage m J) : Call :=
  (static, params, (S, st.tau.num, st.tau.den, 0),
    (p.flow.toList, p.slack.toList, p.yBal.toList))

/-- The reply decoded on the solved network (`collapse` is the identity). -/
noncomputable def decodeReply (I : BlockInstance) (y : Reply) : ExitResult I :=
  ⟨fun e => flowVal y e.val, fun v => priceVal y v.val⟩

variable {I : BlockInstance}

/-- The exit callback returning the reply words, charged at the region bound. -/
def blockExitWords (E : Evaluator Store) (store : Store) (static : Static) (params : Params)
    (S A : ℕ) (T : ℕ → ℕ → ℕ) : BlockExit I Reply :=
  fun p st =>
    let x := mkCall static params S p st
    let y := (exitRun E (store, x)).2
    Charged.pay (exitWork A T x) (if flag y = 1 then some y else none)

noncomputable def blockExitOf (E : Evaluator Store) (store : Store) (static : Static)
    (params : Params) (S A : ℕ) (T : ℕ → ℕ → ℕ) : BlockExit I (ExitResult I) :=
  fun p st => (blockExitWords E store static params S A T p st).map (Option.map (decodeReply I))

/-- Everything fixed before the controller runs. -/
structure Fixed (d : Problem I) (E : Evaluator Store) (F : Family) (V : BlockView I F)
    (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (static : Static)
    (params : Params) (S : ℕ) : Prop where
  blocks_le : (I.K : ℝ) ≤ dyadicScale d.R
  eval : Implements E F store κ W₀ T H
  rep : StaticRep I V (baseCall static params)
  scales : ScalesOK d.R d.ε d.δ κ W₀ (baseCall static params)
  grid_pos : 0 < S
  sort : ∃ Ws, sortCap (baseCall static params) = 2 ^ Ws ∧
    2 * (S : ℝ) * dyadicScale d.R ^ 10 ≤ 2 ^ Ws

/-- The certificate, as a predicate on an answer. -/
def Cert (d : Problem I) (out : ExitResult I) : Prop :=
  I.Certified d.ε d.δ out.flow out.price

/-- The certificate, as a predicate on reply words of any `collapse` list. -/
def CertWords (d : Problem I) (static : Static) (params : Params) (y : Reply) : Prop :=
  ∃ p : Fin I.n → ℝ, I.Certified d.ε d.δ (fun e => flowVal y e.val) p ∧
    ∀ i (hi : i < (collapse (baseCall static params)).length),
      ∃ hv : (collapse (baseCall static params))[i] < I.n,
        priceVal y i = p ⟨(collapse (baseCall static params))[i], hv⟩

end BlockFlow.Word.Exit

/-! ## The two estimates used by the exit

`guarded_gap_error` bounds the effect of rounded gradients and costs on any flow
that passes the checks. `exit_cost_le` shows that a live point passes the cost
check: the certificate value is at most `OPT` by weak duality, so the gap bound
of `grid_exit_correct` (applied with `δ` capped at one) bounds the objective. -/

namespace BlockFlow.Word.Exit

open BlockFlow BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Certificate BlockFlow.Gen BlockFlow.Gen.Curvature

private theorem max_gap_sub {r₁ r₂ a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c)
    (hbc : b ≤ c) :
    |max (r₁ * a) (-(r₁ * b)) - max (r₂ * a) (-(r₂ * b))| ≤ |r₁ - r₂| * c := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← sub_mul, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hac (abs_nonneg _)
  · rw [neg_sub_neg, ← sub_mul, abs_mul, abs_of_nonneg hb, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hbc (abs_nonneg _)

/-- Loads of a flow that keeps `B⁻²⁰` from its lower bounds are at least `B⁻²¹`. -/
theorem load_lower {I : BlockInstance} (d : Problem I) (out : ExitResult I)
    (hmargin : Margin (1 / dyadicScale d.R ^ 20) out) (j : Fin I.J) :
    1 / dyadicScale d.R ^ 21 ≤ I.load out.flow j := by
  set B := dyadicScale d.R with hBdef
  have hB := d.data.mono (le_dyadicScale d.R)
  rw [← hBdef] at hB
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hlo : ∀ e, 1 / B ^ 20 ≤ out.flow e - I.lower e := by
    intro e
    linarith [(hmargin e).1]
  obtain ⟨e, he⟩ := I.group_nonempty j
  have hmem : e ∈ Finset.univ.filter (fun e => I.group e = j) := by simp [he]
  have ha : 1 / B ≤ I.coeff e := by
    have h := hB.inv_coeff_le e
    rw [← one_div, div_le_iff₀ (I.coeff_pos e)] at h
    rw [div_le_iff₀ hB0]
    linarith
  have h1 := mul_le_mul ha (hlo e) (by positivity) (I.coeff_pos e).le
  have h2 : (1 / B) * (1 / B ^ 20) = 1 / B ^ 21 := by field_simp
  rw [h2] at h1
  exact h1.trans (Finset.single_le_sum (f := fun e => I.coeff e * (out.flow e - I.lower e))
    (fun e' _ => mul_nonneg (I.coeff_pos e').le
      ((by positivity : (0 : ℝ) ≤ 1 / B ^ 20).trans (hlo e'))) hmem)

/-- Sharper form of `exit_eval_error`, leaving room to round the floating replies
to the grid `1 / μ`. It holds for any flow that passes the checks. -/
theorem guarded_gap_error {I : BlockInstance} (d : Problem I) (out : ExitResult I)
    (hmargin : Margin (1 / dyadicScale d.R ^ 20) out)
    (hC : I.totalCost (I.load out.flow) ≤ dyadicScale d.R ^ 23)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / dyadicScale d.R ^ 160)
    (hM : dyadicScale d.R ^ 120 ≤ M)
    (grad : Fin I.J → ℝ) (cost : Fin I.K → ℝ)
    (hgrad : ∀ j, |grad j - costGrad I.totalCost (I.load out.flow) j| * I.load out.flow j ≤
      η * I.totalCost (I.load out.flow) + I.load out.flow j / M)
    (hcost : ∀ b, |cost b - I.cost b (I.load out.flow)| ≤
      η * I.totalCost (I.load out.flow) + 1 / M) :
    (∀ e, |gapTerm (fun _ => grad) out e - gapTerm (costGrad I.totalCost) out e| ≤
        exitGridError d.R / 4) ∧
      ∀ b, |cost b - I.cost b (I.load out.flow)| ≤ exitGridError d.R / 4 := by
  set B := dyadicScale d.R with hBdef
  have hB := d.data.mono (le_dyadicScale d.R)
  rw [← hBdef] at hB
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hz := load_lower d out hmargin
  rw [← hBdef] at hz
  have hzpos : ∀ j, 0 < I.load out.flow j := fun j =>
    (by positivity : (0 : ℝ) < 1 / B ^ 21).trans_le (hz j)
  have hC0 : 0 ≤ I.totalCost (I.load out.flow) := d.curvature.2.2.1 _ hzpos
  have hM0 : 0 < M := (pow_pos hB0 120).trans_le hM
  have hηC : η * I.totalCost (I.load out.flow) ≤ 1 / B ^ 137 := by
    calc
      _ ≤ (1 / B ^ 160) * B ^ 23 := mul_le_mul hη hC hC0 (by positivity)
      _ = _ := by field_simp
  have hMi : 1 / M ≤ 1 / B ^ 120 := one_div_le_one_div_of_le (by positivity) hM
  have htarget : exitGridError d.R / 4 = 1 / B ^ 100 / 4 := by
    rw [exitGridError_eq, ← hBdef]
  have hsmall : ∀ a : ℕ, 103 ≤ a → 2 * (1 / B ^ a) ≤ 1 / B ^ 100 / 4 := by
    intro a ha
    have h8 : (8 : ℝ) ≤ B ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 3
      norm_num at h
      exact h
    have h1 : 1 / B ^ a ≤ 1 / B ^ 103 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 ha)
    have h2 : 1 / B ^ 103 ≤ 1 / B ^ 100 / 8 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 103 = B ^ 100 * B ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    linarith
  refine ⟨fun e => ?_, fun b => ?_⟩
  · have hj := hz (I.group e)
    have hΔ : |grad (I.group e) - costGrad I.totalCost (I.load out.flow) (I.group e)| ≤
        1 / B ^ 116 + 1 / B ^ 120 := by
      have h := hgrad (I.group e)
      set z := I.load out.flow (I.group e) with hzdef
      have hz0 : 0 < z := hzpos _
      have h1 : |grad (I.group e) - costGrad I.totalCost (I.load out.flow) (I.group e)| ≤
          η * I.totalCost (I.load out.flow) / z + 1 / M := by
        rw [show η * I.totalCost (I.load out.flow) / z + 1 / M =
          (η * I.totalCost (I.load out.flow) + z / M) / z by field_simp,
          le_div_iff₀ hz0]
        exact h
      have h2 : η * I.totalCost (I.load out.flow) / z ≤ 1 / B ^ 116 := by
        rw [div_le_iff₀ hz0]
        refine hηC.trans ?_
        have h3 := mul_le_mul_of_nonneg_left hj (show 0 ≤ 1 / B ^ 116 by positivity)
        have h4 : (1 / B ^ 116) * (1 / B ^ 21) = 1 / B ^ 137 := by field_simp
        rwa [h4] at h3
      exact h1.trans (add_le_add h2 hMi)
    have hf0 : 0 ≤ out.flow e - I.lower e := by
      have := (hmargin e).1
      have h : (0 : ℝ) ≤ 1 / dyadicScale d.R ^ 20 := by rw [← hBdef]; positivity
      linarith
    have hs0 : 0 ≤ I.upper e - out.flow e := by
      have := (hmargin e).2
      have h : (0 : ℝ) ≤ 1 / dyadicScale d.R ^ 20 := by rw [← hBdef]; positivity
      linarith
    have hcap : I.upper e - I.lower e ≤ B := hB.cap_le e
    have h := max_gap_sub
      (r₁ := reducedGrad I (fun _ => grad) out.price out.flow e)
      (r₂ := reducedGrad I (costGrad I.totalCost) out.price out.flow e)
      hf0 hs0 (show out.flow e - I.lower e ≤ B by linarith)
      (show I.upper e - out.flow e ≤ B by linarith)
    have hr : reducedGrad I (fun _ => grad) out.price out.flow e -
        reducedGrad I (costGrad I.totalCost) out.price out.flow e =
        I.coeff e * (grad (I.group e) -
          costGrad I.totalCost (I.load out.flow) (I.group e)) := by
      unfold reducedGrad
      ring
    rw [hr, abs_mul, abs_of_pos (I.coeff_pos e)] at h
    unfold gapTerm
    refine h.trans ?_
    rw [htarget]
    have h1 : I.coeff e * |grad (I.group e) -
        costGrad I.totalCost (I.load out.flow) (I.group e)| * B ≤
        B * (1 / B ^ 116 + 1 / B ^ 120) * B := by
      gcongr
      exact hB.coeff_le e
    refine h1.trans ?_
    have h2 : B * (1 / B ^ 116 + 1 / B ^ 120) * B = 1 / B ^ 114 + 1 / B ^ 118 := by
      field_simp
    have h3 : 1 / B ^ 118 ≤ 1 / B ^ 114 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
    rw [h2]
    linarith [hsmall 114 (by norm_num)]
  · rw [htarget]
    have h1 := (hcost b).trans (add_le_add hηC hMi)
    have h2 : 1 / B ^ 137 ≤ 1 / B ^ 120 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
    linarith [hsmall 120 (by norm_num)]

/-- On a live state the rounded, forest-corrected flow has polynomial cost, so
the cost check passes. -/
theorem exit_cost_le {I : BlockInstance} (d : Problem I) {τ : ℝ}
    (hτ : StartTau I d.f0 d.L d.R τ) {k : ℕ} {s : IpmState I}
    (hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m))
    (hF : ForestRouting.MaxSpanningForest I.G
      (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F) :
    I.totalCost (I.load (input.result F).flow) ≤ dyadicScale d.R ^ 20 := by
  set B := dyadicScale d.R with hBdef
  have hB := d.data.mono (le_dyadicScale d.R)
  rw [← hBdef] at hB
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  let d' : Problem I := { d with
    δ := min d.δ 1
    delta_pos := lt_min d.delta_pos one_pos
    data := { d.data with
      inv_delta_le := by
        rcases le_total d.δ 1 with h | h
        · rw [min_eq_left h]
          exact d.data.inv_delta_le
        · rw [min_eq_right h, inv_one]
          linarith [d.data.two_le] } }
  obtain ⟨hok, _, hgap⟩ := Problem.grid_exit_correct d' (τ := τ) hτ (s := s) hs
    (root := root) input F hF
  set next := input.result F
  change I.objective next.flow -
    certificateValue I (costGrad I.totalCost) next.flow next.price ≤
      I.nu / s.st.tau + min d.δ 1 / 16 at hgap
  have hf0 : I.Feasible d.f0 :=
    ⟨fun e => ⟨(d.feasible.1 e).1.le, (d.feasible.1 e).2.le⟩, d.feasible.2⟩
  have hcert : certificateValue I (costGrad I.totalCost) next.flow next.price ≤ I.OPT := by
    have h := objective_le_of_certificate I (costGrad I.totalCost) next.flow next.price 0
      (I.objective next.flow -
        certificateValue I (costGrad I.totalCost) next.flow next.price)
      le_rfl (le_of_eq (by ring)) hok.1.2 hok.2.1 ⟨d.f0, hf0⟩
    linarith
  have hOPT : I.OPT ≤ B := (I.OPT_le hf0).trans hB.cost_le
  have hτlo : 1 / B ^ 7 ≤ s.st.tau := by
    rw [hs.stage_eq]
    exact chosen_tau_bounds_at d.data hτ (.objective k) hs.valid
      |>.1
  have hτ0 : 0 < s.st.tau := (by positivity : (0 : ℝ) < 1 / B ^ 7).trans_le hτlo
  have hnu : I.nu / s.st.tau ≤ 3 * B ^ 8 := by
    rw [div_le_iff₀ hτ0]
    change 3 * (I.m : ℝ) ≤ 3 * B ^ 8 * s.st.tau
    have h1 := mul_le_mul_of_nonneg_left hτlo (show 0 ≤ 3 * B ^ 8 by positivity)
    have h2 : 3 * B ^ 8 * (1 / B ^ 7) = 3 * B := by field_simp
    rw [h2] at h1
    linarith [hB.edges_le]
  have hδ : min d.δ 1 / 16 ≤ 1 := by
    have := min_le_right d.δ 1
    linarith
  have hbig : B + 3 * B ^ 8 + 1 ≤ B ^ 20 := by
    have h8 : B ≤ B ^ 8 := by
      simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 8 by norm_num)
    have h1 : (1 : ℝ) ≤ B ^ 8 := one_le_pow₀ hB1
    have h5 : (5 : ℝ) ≤ B ^ 12 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 12
      norm_num at h
      linarith
    have h2 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ B ^ 8 by positivity)
    rw [show B ^ 20 = B ^ 12 * B ^ 8 by ring]
    linarith
  change I.objective next.flow ≤ B ^ 20
  linarith

end BlockFlow.Word.Exit

/-! ## What the two checks and the test mean

On any point of the right shape, a passed feasibility check makes the returned
flow strictly feasible and every evaluator call valid; with the cost check, the
word test is exactly `input.upper ≤ δ` for a directed-rounding service `input`.
No state invariant is used. -/

namespace BlockFlow.Word.Exit

open Engine Engine.Library Engine.FixedGrid Engine.GridBracket MachineKit.Control
open Formalgo Formalgo.Lib.IR
open BlockFlow BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.BinaryRounding
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Word.Eval
open Finset

/-! ## The float to grid conversion -/

theorem fixed_close {b μ Z : ℕ} {w : Words} (hw : FloatWords.Valid b w) (hμ : 0 < μ)
    (hZ : 2 * μ ≤ Z)
    (h : fixedMag (BlockFlow.Applications.Circuit.Precision.scale b) μ Z w < μ * Z ∨ FloatWords.real b w < (Z : ℝ)) :
    |(fixedMag (BlockFlow.Applications.Circuit.Precision.scale b) μ Z w : ℝ) / μ - FloatWords.real b w| ≤ 1 / μ := by
  set S := BlockFlow.Applications.Circuit.Precision.scale b with hSdef
  have hS : 0 < S := by rw [hSdef]; unfold BlockFlow.Applications.Circuit.Precision.scale; positivity
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hZ0 : 0 < Z := by omega
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ0
  have hm2 : w.2 < 2 * S := by
    rcases hw with h | h
    · omega
    · exact h.2
  have floor_close : ∀ (a d : ℕ) (v : ℝ), 0 < d → (a : ℝ) / d = μ * v →
      |((a / d : ℕ) : ℝ) / μ - v| ≤ 1 / μ := by
    intro a d v _ hv
    have h1 : ((a / d : ℕ) : ℝ) ≤ μ * v := hv ▸ Nat.cast_div_le
    have h2 : μ * v < ((a / d : ℕ) : ℝ) + 1 := by
      rw [← hv, ← Nat.floor_div_eq_div (K := ℝ) a d]
      exact Nat.lt_floor_add_one _
    rw [show ((a / d : ℕ) : ℝ) / μ - v = (((a / d : ℕ) : ℝ) - μ * v) / μ by field_simp,
      abs_div, abs_of_pos hμR]
    apply div_le_div_of_nonneg_right _ hμR.le
    rw [abs_le]
    constructor <;> linarith
  have hreal : FloatWords.real b w = (w.2 : ℝ) / S * (2 : ℝ) ^ integer w.1 := rfl
  unfold fixedMag
  unfold fixedMag at h
  dsimp only at h ⊢
  split
  next he =>
    rw [if_pos he] at h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le he
    have htn : (integer w.1).toNat = n := by omega
    have hv : FloatWords.real b w = (w.2 : ℝ) / S * (2 : ℝ) ^ n := by
      rw [hreal, hn, zpow_natCast]
    rw [htn] at h ⊢
    by_cases hc : 2 ^ n ≤ Z
    · rw [min_eq_left hc]
      apply floor_close _ _ _ hS
      rw [hv]
      push_cast
      ring
    · rw [min_eq_right (by omega : Z ≤ 2 ^ n)] at h ⊢
      by_cases hm : w.2 = 0
      · rw [hv, hm]
        simp
      · have hSm : S ≤ w.2 := by
          rcases hw with h0 | h0
          · exact absurd h0 hm
          · exact h0.1
        rcases h with h | h
        · refine absurd h (not_lt.mpr ((Nat.le_div_iff_mul_le hS).mpr ?_))
          calc μ * Z * S = μ * S * Z := by ring
            _ ≤ μ * w.2 * Z := by gcongr
        · refine absurd h (not_lt.mpr ?_)
          rw [hv]
          have h1 : (1 : ℝ) ≤ (w.2 : ℝ) / S := by
            rw [le_div_iff₀ hSR, one_mul]
            exact_mod_cast hSm
          have h2 : (Z : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (by omega : Z ≤ 2 ^ n)
          calc (Z : ℝ) = 1 * Z := (one_mul _).symm
            _ ≤ (w.2 : ℝ) / S * (2 : ℝ) ^ n := mul_le_mul h1 h2 hZR.le (by positivity)
  next he =>
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -integer w.1 by omega)
    have htn : (-integer w.1).toNat = n := by omega
    have hv : FloatWords.real b w = (w.2 : ℝ) / S / (2 : ℝ) ^ n := by
      rw [hreal, show integer w.1 = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    rw [htn]
    by_cases hc : 2 ^ n ≤ Z
    · rw [min_eq_left hc]
      apply floor_close _ _ _ (Nat.mul_pos hS (by positivity))
      rw [hv]
      push_cast
      field_simp
    · rw [min_eq_right (by omega : Z ≤ 2 ^ n)]
      have hq : μ * w.2 / (S * Z) = 0 := by
        apply Nat.div_eq_of_lt
        calc μ * w.2 < μ * (2 * S) := Nat.mul_lt_mul_of_pos_left hm2 hμ
          _ = S * (2 * μ) := by ring
          _ ≤ S * Z := Nat.mul_le_mul_left _ hZ
      rw [hq]
      have hmv : (w.2 : ℝ) / S ≤ 2 := by
        rw [div_le_iff₀ hSR]
        exact_mod_cast hm2.le
      have h2 : (Z : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (by omega : Z ≤ 2 ^ n)
      have hv0 : 0 ≤ FloatWords.real b w := by
        rw [hv]
        positivity
      have hvle : FloatWords.real b w ≤ 1 / μ := by
        rw [hv]
        calc (w.2 : ℝ) / S / (2 : ℝ) ^ n ≤ 2 / Z :=
              div_le_div₀ (by norm_num) hmv hZR h2
          _ ≤ 1 / μ := by
            rw [div_le_div_iff₀ hZR hμR]
            have : ((2 * μ : ℕ) : ℝ) ≤ Z := by exact_mod_cast hZ
            push_cast at this
            linarith
      simpa [abs_of_nonneg hv0] using hvle

theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-! ## The returned flow and prices -/

/-- Shifted flow numerator of edge `e`. -/
def sh (x : Call) (e : ℕ) : ℤ := integer (Coordinates.read (shiftedW x) e)

/-- The flow and joined-vertex prices the reply encodes. -/
noncomputable def outOf (I : BlockInstance) (x : Call) : ExitResult I :=
  ⟨fun e => Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val),
    fun v => Engine.FixedGrid.value (μ x) (Coordinates.read (priceW x) v.val)⟩

section

variable {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
  {I : BlockInstance} {d : Problem I} {E : Evaluator Store} {F : Family} {V : BlockView I F}
  {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ} {store : Store} {x : Call}

theorem graph_sizes (hs : StaticRep I V x) : (graph x).1 = I.n ∧ edges x = I.m := by
  obtain ⟨g, _, hg⟩ := hs.graph
  unfold edges
  rw [hg]
  exact ⟨rfl, rfl⟩

theorem graph_ends (hs : StaticRep I V x) (e : Fin I.m) :
    (graph x).2.2.getD e.val (0, 0) = ((I.G.tail e).val, (I.G.head e).val) := by
  obtain ⟨g, hG, hg⟩ := hs.graph
  rw [hg, ← hG]
  change (List.ofFn (fun i => ((g.graph.src i).val, (g.graph.dst i).val))).getD e.val (0, 0) = _
  simp [storedGraph, e.isLt]

theorem B_facts (d : Problem I) :
    2 ≤ dyadicScale d.R ∧ DataBounds I d.f0 d.L d.ε d.δ (dyadicScale d.R) := by
  have h := d.data.mono (le_dyadicScale d.R)
  exact ⟨h.two_le, h⟩

theorem mu_pos (h : Ready d E F V κ W₀ T H store x) : 0 < μ x := by
  have hB := (B_facts d).1
  have h1 : (0 : ℝ) < μ x :=
    (pow_pos (by linarith : (0 : ℝ) < dyadicScale d.R) 120).trans_le h.scales.grid
  exact_mod_cast h1

theorem theta_low (h : Ready d E F V κ W₀ T H store x) :
    1 / dyadicScale d.R ^ 20 ≤ (θ x : ℝ) / μ x := by
  have hB := (B_facts d).1
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos h
  rw [div_le_div_iff₀ (pow_pos (by linarith) _) hμ, one_mul]
  exact h.scales.margin_low

theorem coeff_read (h : Ready d E F V κ W₀ T H store x) (e : Fin I.m) :
    ((Coordinates.read (coeffNum x) e.val : ℕ) : ℝ) / α x = I.coeff e := by
  have h1 := h.static.coeff e
  rwa [read_cast] at h1

theorem cap_read (h : Ready d E F V κ W₀ T H store x) (e : Fin I.m) :
    ((Coordinates.read (capNum x) e.val : ℕ) : ℝ) / μ x = I.upper e - I.lower e := by
  have h1 := h.static.cap e
  rwa [read_cast] at h1

theorem flow_read (h : Ready d E F V κ W₀ T H store x) (e : Fin I.m) :
    Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val) =
      I.lower e + (sh x e.val : ℝ) / μ x := by
  have he : e.val < (lowerNum x).length := by rw [h.static.lower_length]; exact e.isLt
  have hr : Coordinates.read (flowOut x) e.val =
      add (Coordinates.read (lowerNum x) e.val) (Coordinates.read (shiftedW x) e.val) := by
    unfold flowOut ForestWords.Add.output
    rw [read_map_range _ he]
    rfl
  rw [hr, value_add, h.static.lower e, sh, raw_integer]
  rfl

theorem margin_of (h : Ready d E F V κ W₀ T H store x) (hm : marginOK x = true)
    (e : Fin I.m) :
    (θ x : ℤ) ≤ sh x e.val ∧ sh x e.val + θ x ≤ ((Coordinates.read (capNum x) e.val : ℕ) : ℤ) := by
  unfold marginOK at hm
  rw [List.all_eq_true] at hm
  have := hm e.val (by rw [List.mem_range, (graph_sizes h.static).2]; exact e.isLt)
  simpa [sh] using this

theorem flow_margin (h : Ready d E F V κ W₀ T H store x) (hm : marginOK x = true)
    (e : Fin I.m) :
    (θ x : ℝ) / μ x ≤ (sh x e.val : ℝ) / μ x ∧
      (sh x e.val : ℝ) / μ x + (θ x : ℝ) / μ x ≤ I.upper e - I.lower e := by
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos h
  obtain ⟨h1, h2⟩ := margin_of h hm e
  have h1' : (θ x : ℝ) ≤ sh x e.val := by exact_mod_cast h1
  have h2' : (sh x e.val : ℝ) + θ x ≤ ((Coordinates.read (capNum x) e.val : ℕ) : ℝ) := by exact_mod_cast h2
  refine ⟨div_le_div_of_nonneg_right h1' hμ.le, ?_⟩
  have hcap := h.static.cap e
  rw [read_cast] at hcap
  rw [← add_div, ← hcap]
  exact div_le_div_of_nonneg_right h2' hμ.le

theorem out_margin (h : Ready d E F V κ W₀ T H store x) (hm : marginOK x = true) :
    Margin ((θ x : ℝ) / μ x) (outOf I x) := by
  intro e
  have hf := flow_margin h hm e
  change I.lower e + _ ≤ Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val) ∧
    Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val) ≤ _
  rw [flow_read h e]
  constructor <;> linarith [hf.1, hf.2]

theorem balance_read (h : Ready d E F V κ W₀ T H store x) (v : Fin I.n) :
    raw (Coordinates.read (balanceW x) v.val) =
      ∑ e : Fin I.m, ((if I.G.head e = v then (sh x e.val : ℝ) else 0) -
        (if I.G.tail e = v then (sh x e.val : ℝ) else 0)) := by
  have hn := (graph_sizes h.static).1
  have hm := (graph_sizes h.static).2
  let c : ℕ → ℝ := fun e =>
    (if ((graph x).2.2.getD e (0, 0)).2 = v.val then (sh x e : ℝ) else 0) -
      (if ((graph x).2.2.getD e (0, 0)).1 = v.val then (sh x e : ℝ) else 0)
  have hfold := foldl_scatter (fun acc e =>
      let ends := (graph x).2.2.getD e (0, 0)
      let f := Coordinates.read (shiftedW x) e
      let acc := acc.set ends.2 (add (Coordinates.read acc ends.2) f)
      acc.set ends.1 (sub (Coordinates.read acc ends.1) f)) I.n v.val (edges x) c
    (List.replicate (graph x).1 (0, 0)) (by simp [hn])
    (by rw [read_replicate_zero]; exact canonical_zero) (by
      intro acc e _ hl hc
      set ends := (graph x).2.2.getD e (0, 0) with hends
      set f := Coordinates.read (shiftedW x) e with hf
      set acc₁ := acc.set ends.2 (add (Coordinates.read acc ends.2) f) with hacc
      have hv : v.val < acc.length := by rw [hl]; exact v.isLt
      have hv1 : v.val < acc₁.length := by simpa [hacc] using hv
      have r1 : Coordinates.read acc₁ v.val =
          if ends.2 = v.val then add (Coordinates.read acc ends.2) f
          else Coordinates.read acc v.val := read_set _ _ _ _ hv
      have c1 : canonical (Coordinates.read acc₁ v.val) := by
        rw [r1]
        split
        · exact canonical_add _ _
        · exact hc
      have v1 : raw (Coordinates.read acc₁ v.val) =
          raw (Coordinates.read acc v.val) + (if ends.2 = v.val then raw f else 0) := by
        rw [r1]
        split
        next h => rw [raw_add, h]
        next => rw [add_zero]
      have r2 := read_set acc₁ ends.1 v.val (sub (Coordinates.read acc₁ ends.1) f) hv1
      refine ⟨by simp [hacc, hl], ?_, ?_⟩
      · change canonical (Coordinates.read (acc₁.set ends.1 _) v.val)
        rw [r2]
        split
        · exact canonical_sub _ _
        · exact c1
      · change raw (Coordinates.read (acc₁.set ends.1 _) v.val) = _
        rw [r2]
        have hfr : raw f = (sh x e : ℝ) := by rw [sh, raw_integer]
        simp only [c, ← hends, ← hfr]
        split
        next h => rw [raw_sub, h, v1]; ring
        next => rw [v1]; ring)
  unfold balanceW
  rw [hfold.2.2, read_replicate_zero, raw_zero, zero_add, hm,
    ← Fin.sum_univ_eq_sum_range c I.m]
  apply Finset.sum_congr rfl
  intro e _
  simp only [c, graph_ends h.static e, Fin.val_inj]

theorem out_balance (h : Ready d E F V κ W₀ T H store x) (hb : balanceOK x = true)
    (v : Fin I.n) : I.G.inflow (outOf I x).flow v = I.demand v := by
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos h
  have hflow : (outOf I x).flow = I.lower + fun e : Fin I.m => (sh x e.val : ℝ) / μ x := by
    funext e
    exact flow_read h e
  have hsh : I.G.inflow (fun e : Fin I.m => (sh x e.val : ℝ) / μ x) v =
      I.shiftedDemand v := by
    have hbal : raw (Coordinates.read (balanceW x) v.val) =
        raw (Coordinates.read (demandNum x) v.val) := by
      unfold balanceOK at hb
      rw [List.all_eq_true] at hb
      have := hb v.val (by rw [List.mem_range, (graph_sizes h.static).1]; exact v.isLt)
      rw [decide_eq_true_eq] at this
      rw [← raw_integer, ← raw_integer, this]
    rw [← h.static.demand v]
    unfold Engine.FixedGrid.value
    rw [← hbal, balance_read h v]
    unfold Digraph.inflow
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [sub_div]
    split_ifs <;> simp
  rw [hflow, I.G.inflow_add, hsh]
  unfold BlockInstance.shiftedDemand
  ring

theorem out_strict (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true) :
    I.StrictlyFeasible (outOf I x).flow := by
  unfold feasibleOK at hf
  rw [Bool.and_eq_true] at hf
  refine ⟨fun e => ?_, out_balance h hf.2⟩
  have hm := out_margin h hf.1 e
  have h0 : (0 : ℝ) < (θ x : ℝ) / μ x :=
    (by have := (B_facts d).1; positivity : (0 : ℝ) < 1 / dyadicScale d.R ^ 20).trans_le
      (theta_low h)
  constructor <;> linarith [hm.1, hm.2]

theorem out_margin_low (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true) :
    Margin (1 / dyadicScale d.R ^ 20) (outOf I x) := by
  unfold feasibleOK at hf
  rw [Bool.and_eq_true] at hf
  intro e
  have hm := out_margin h hf.1 e
  have := theta_low h
  constructor <;> linarith [hm.1, hm.2]

/-! ## Loads -/

theorem load_read (h : Ready d E F V κ W₀ T H store x) (j : Fin I.J) :
    canonical (Coordinates.read (loadW x) j.val) ∧
      raw (Coordinates.read (loadW x) j.val) =
        (α x : ℝ) * μ x * I.load (outOf I x).flow j := by
  have hm := (graph_sizes h.static).2
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos h
  have hα : (0 : ℝ) < α x := by exact_mod_cast h.scales.α_pos
  let c : ℕ → ℝ := fun e =>
    if Coordinates.read (group x) e = j.val then
      ((Coordinates.read (coeffNum x) e : ℕ) : ℝ) * (sh x e : ℝ) else 0
  have hfold := foldl_scatter (fun acc e =>
      let g := Coordinates.read (group x) e
      acc.set g (add (Coordinates.read acc g)
        (scale (Coordinates.read (coeffNum x) e) (Coordinates.read (shiftedW x) e))))
    I.J j.val (edges x) c (zeros x) (by rw [h.static.zeros]; simp)
    (by rw [h.static.zeros, read_replicate_zero]; exact canonical_zero) (by
      intro acc e _ hl hc
      have hv : j.val < acc.length := by rw [hl]; exact j.isLt
      set g := Coordinates.read (group x) e with hg
      set t := scale (Coordinates.read (coeffNum x) e) (Coordinates.read (shiftedW x) e) with ht
      have r := read_set acc g j.val (add (Coordinates.read acc g) t) hv
      refine ⟨by simp [hl], ?_, ?_⟩
      · change canonical (Coordinates.read (acc.set g _) j.val)
        rw [r]
        split
        · exact canonical_add _ _
        · exact hc
      · change raw (Coordinates.read (acc.set g _) j.val) = _
        rw [r]
        simp only [c, ← hg]
        split
        next hgj => rw [raw_add, ht, raw_scale, hgj, sh, raw_integer]
        next => rw [add_zero])
  unfold loadW
  refine ⟨hfold.2.1, ?_⟩
  rw [hfold.2.2, h.static.zeros, read_replicate_zero, raw_zero, zero_add, hm,
    ← Fin.sum_univ_eq_sum_range c I.m]
  unfold BlockInstance.load
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp only [c, h.static.group e, Fin.val_inj]
  split
  next =>
    have h1 := h.static.coeff e
    rw [read_cast] at h1
    have h2 : (outOf I x).flow e - I.lower e = (sh x e.val : ℝ) / μ x := by
      change Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val) - _ = _
      rw [flow_read h e]
      ring
    rw [h2, ← h1]
    field_simp
  next => rfl

theorem load_upper (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (j : Fin I.J) : I.load (outOf I x).flow j ≤ dyadicScale d.R ^ 3 := by
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  have hs := out_strict h hf
  unfold BlockInstance.load
  have hterm : ∀ e, I.coeff e * ((outOf I x).flow e - I.lower e) ≤
      dyadicScale d.R * dyadicScale d.R := by
    intro e
    refine mul_le_mul (hB.coeff_le e) ?_ (by linarith [(hs.1 e).1]) hB0.le
    have := hB.cap_le e
    unfold BlockInstance.cap at this
    linarith [(hs.1 e).2]
  refine (Finset.sum_le_sum (fun e _ => hterm e)).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (I.m : ℝ) * (dyadicScale d.R * dyadicScale d.R)
      ≤ dyadicScale d.R * (dyadicScale d.R * dyadicScale d.R) :=
        mul_le_mul_of_nonneg_right hB.edges_le (by positivity)
    _ = dyadicScale d.R ^ 3 := by ring

/-! ## The evaluator calls -/

/-- The loads of block `B`, in evaluator order. -/
noncomputable def blockPoint (V : BlockView I F) (x : Call) (B : Fin F.K) :
    Fin (F.width B) → ℝ :=
  fun k => I.load (outOf I x).flow (V.member B k)

/-- The reply for block `B`. -/
def reply (E : Evaluator Store) (store : Store) (x : Call) (B : ℕ) : Eval.Answer :=
  (E.run (store, request x B)).2

/-- The evaluator's contract at the request of block `B`. -/
theorem eval_call (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (B : Fin F.K) :
    E.region.plan.cost (store, request x B.val) ≤ T (width x) (bits x) ∧
      AnswerFits (bits x) (H (width x) (bits x)) (F.width B) (reply E store x B.val) ∧
      ∀ ε : ℝ, ε ≤ 1 → κ ≤ ε * 2 ^ bits x →
        Accurate (bits x) ε (F.cost B) (blockPoint V x B) (reply E store x B.val) := by
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  have hs := out_strict h hf
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos h
  have hα : (0 : ℝ) < α x := by exact_mod_cast h.scales.α_pos
  have hz : blockPoint V x B ∈ posOrthant := fun k =>
    Start.liftStart_pos hs (.inr (.inr (V.member B k)))
  have hrep : Represents (width x) (localPoint x B.val) (blockPoint V x B) := by
    refine ⟨fun k => (Coordinates.read (loadW x) (V.member B k).val, α x * μ x), ?_, ?_, ?_⟩
    · unfold localPoint
      rw [h.static.blocks B, List.map_ofFn]
      rfl
    · intro k
      unfold SignedRatio.model blockPoint
      rw [(load_read h (V.member B k)).2]
      push_cast
      field_simp
    · intro k
      have hload := load_read h (V.member B k)
      have hup := load_upper h hf (V.member B k)
      have hpos : 0 < I.load (outOf I x).flow (V.member B k) := hz k
      have hw := h.scales.width_high
      have hB3 : (1 : ℝ) ≤ dyadicScale d.R ^ 3 := one_le_pow₀ (by linarith)
      constructor
      · have : (magnitude (Coordinates.read (loadW x) (V.member B k).val) : ℝ) ≤
            (2 : ℝ) ^ width x := by
          rw [magnitude_of_canonical hload.1, hload.2, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left hup (by positivity)).trans hw
        exact_mod_cast this
      · have : ((α x * μ x : ℕ) : ℝ) ≤ (2 : ℝ) ^ width x := by
          push_cast
          exact (le_mul_of_one_le_right (by positivity) hB3).trans hw
        exact_mod_cast this
  have hev := h.eval.eval B (bits x) (width x) (blockPoint V x B) (localPoint x B.val)
    h.scales.bits_pos h.scales.width_low hz hrep
  have hreq : (store, (B.val, bits x, BlockFlow.Applications.Circuit.Precision.scale (bits x), width x, localPoint x B.val)) =
      (store, request x B.val) := by
    unfold request
    rw [h.scales.scale]
  dsimp only at hev
  rw [hreq] at hev
  exact hev

theorem eval_facts (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (B : Fin F.K) :
    AnswerFits (bits x) (H (width x) (bits x)) (F.width B) (reply E store x B.val) ∧
      Accurate (bits x) (1 / dyadicScale d.R ^ 161) (F.cost B) (blockPoint V x B)
        (reply E store x B.val) := by
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  obtain ⟨_, hfit, hacc⟩ := eval_call h hf B
  refine ⟨hfit, hacc _ ?_ ?_⟩
  · rw [div_le_one (pow_pos hB0 _)]
    exact one_le_pow₀ (by linarith)
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hB0 _)]
    exact h.scales.precision

/-- The block cost as the grid word sees it. -/
def costW (E : Evaluator Store) (store : Store) (x : Call) (B : ℕ) : ℕ :=
  fixedMag (S x) (μ x) (Z x) (reply E store x B).1

theorem costSum_eq (h : Ready d E F V κ W₀ T H store x) :
    costSum x (answers E store x) = ∑ B : Fin F.K, costW E store x B.val := by
  unfold costSum answers
  rw [List.map_map, sum_range_list, h.static.count,
    ← Fin.sum_univ_eq_sum_range
      ((fun a => fixedMag (S x) (μ x) (Z x) a.1) ∘ fun B => (E.run (store, request x B)).2) F.K]
  rfl

theorem two_mu_le_Z (h : Ready d E F V κ W₀ T H store x) :
    2 * μ x ≤ Z x ∧ 4 * (μ x : ℝ) * dyadicScale d.R ^ 100 ≤ Z x := by
  have hB2 := (B_facts d).1
  refine ⟨?_, h.scales.shift⟩
  have h1 : (1 : ℝ) ≤ dyadicScale d.R ^ 100 := one_le_pow₀ (by linarith)
  have h2 : (2 : ℝ) * μ x ≤ Z x := by
    refine le_trans ?_ h.scales.shift
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 4 * μ x by positivity) h1
    have hμ : (0 : ℝ) ≤ μ x := Nat.cast_nonneg _
    linarith
  exact_mod_cast h2

theorem blockCost_nonneg (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (B : Fin F.K) : 0 ≤ F.cost B (blockPoint V x B) := by
  unfold blockPoint
  rw [← V.cost B]
  exact I.cost_nonneg _ _ (fun j => (Start.liftStart_pos (out_strict h hf) (.inr (.inr j))).le)

theorem totalCost_blocks (V : BlockView I F) (x : Call) :
    I.totalCost (I.load (outOf I x).flow) = ∑ B : Fin F.K, F.cost B (blockPoint V x B) := by
  unfold BlockInstance.totalCost
  rw [← Equiv.sum_comp (finCongr V.count) (fun B => I.cost B (I.load (outOf I x).flow))]
  apply Finset.sum_congr rfl
  intro B _
  exact V.cost B _

theorem cost_real_valid (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (B : Fin F.K) : FloatWords.Valid (bits x) (reply E store x B.val).1 :=
  (eval_facts h hf B).1.1.1

/-- A passed cost check bounds the true cost. -/
theorem cost_of_cap (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (hc : costSum x (answers E store x) ≤ costCap x) :
    I.totalCost (I.load (outOf I x).flow) ≤ dyadicScale d.R ^ 23 ∧
      ∀ B : Fin F.K, |(costW E store x B.val : ℝ) / μ x -
        FloatWords.real (bits x) (reply E store x B.val).1| ≤ 1 / μ x := by
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  have hμn := mu_pos h
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast hμn
  have hμ1 : (1 : ℝ) ≤ μ x := by exact_mod_cast hμn
  have hcapR : (costCap x : ℝ) < (μ x : ℝ) * Z x := by
    refine h.scales.cap_high.trans_lt (mul_lt_mul_of_pos_left ?_ hμ)
    refine lt_of_lt_of_le ?_ h.scales.shift
    have h1 : dyadicScale d.R ^ 21 ≤ dyadicScale d.R ^ 100 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (1 : ℝ) * dyadicScale d.R ^ 100 ≤ 4 * μ x * dyadicScale d.R ^ 100 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : dyadicScale d.R ^ 21 < 1 * dyadicScale d.R ^ 100 := by
      rw [one_mul]
      exact pow_lt_pow_right₀ (by linarith) (by norm_num)
    exact h3.trans_le h2
  have hcapN : costCap x < μ x * Z x := by exact_mod_cast hcapR
  rw [costSum_eq h] at hc
  have hclose : ∀ B : Fin F.K, |(costW E store x B.val : ℝ) / μ x -
      FloatWords.real (bits x) (reply E store x B.val).1| ≤ 1 / μ x := by
    intro B
    have hq : costW E store x B.val ≤ costCap x :=
      (Finset.single_le_sum (f := fun B : Fin F.K => costW E store x B.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)).trans hc
    have hq' : costW E store x B.val < μ x * Z x := hq.trans_lt hcapN
    unfold costW at hq' ⊢
    rw [h.scales.scale] at hq' ⊢
    exact fixed_close (cost_real_valid h hf B) hμn (two_mu_le_Z h).1 (Or.inl hq')
  refine ⟨?_, hclose⟩
  set ε : ℝ := 1 / dyadicScale d.R ^ 161 with hε
  have hεhalf : ε ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact hB2.trans (le_self_pow₀ (by linarith) (by norm_num))
  set C := I.totalCost (I.load (outOf I x).flow) with hC
  have hsum : (1 - ε) * C ≤ (costSum x (answers E store x) : ℝ) / μ x + F.K * (1 / μ x) := by
    rw [hC, totalCost_blocks V x, costSum_eq h, Finset.mul_sum]
    push_cast
    rw [Finset.sum_div]
    have : (F.K : ℝ) * (1 / μ x) = ∑ _B : Fin F.K, 1 / (μ x : ℝ) := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro B _
    have ha := (abs_le.mp (eval_facts h hf B).2.1).1
    have hc' := (abs_le.mp (hclose B)).1
    rw [← hε] at ha
    linarith
  have hK : (F.K : ℝ) * (1 / μ x) ≤ dyadicScale d.R := by
    have h1 : (F.K : ℝ) ≤ dyadicScale d.R := by rw [V.count]; exact h.blocks_le
    have h2 : (1 : ℝ) / μ x ≤ 1 := by rw [div_le_one hμ]; exact hμ1
    have := mul_le_mul h1 h2 (by positivity) hB0.le
    simpa using this
  have hcs : (costSum x (answers E store x) : ℝ) / μ x ≤ dyadicScale d.R ^ 21 := by
    rw [div_le_iff₀ hμ, mul_comm]
    refine le_trans ?_ h.scales.cap_high
    rw [costSum_eq h]
    exact_mod_cast hc
  have hC0 : 0 ≤ C := by
    rw [hC, totalCost_blocks V x]
    exact Finset.sum_nonneg (fun B _ => blockCost_nonneg h hf B)
  have hhalf : C / 2 ≤ (1 - ε) * C := by
    have := mul_le_mul_of_nonneg_right hεhalf hC0
    linarith
  have h21 : dyadicScale d.R ≤ dyadicScale d.R ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
  have h4 : 4 * dyadicScale d.R ^ 21 ≤ dyadicScale d.R ^ 23 := by
    rw [show dyadicScale d.R ^ 23 = dyadicScale d.R ^ 2 * dyadicScale d.R ^ 21 by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hB2]
  linarith

/-! ## The gradient bank -/

theorem blockGroups_length (h : Ready d E F V κ W₀ T H store x) (B : Fin F.K) :
    (blockGroups x B.val).length = F.width B := by
  rw [h.static.blocks B, List.length_ofFn]

theorem blockGroups_read (h : Ready d E F V κ W₀ T H store x) (B : Fin F.K)
    (k : Fin (F.width B)) :
    Coordinates.read (blockGroups x B.val) k.val = (V.member B k).val := by
  rw [h.static.blocks B, read_of_lt _ (by simp), List.getElem_ofFn]

theorem member_block (V : BlockView I F) (B : Fin F.K) (k : Fin (F.width B)) :
    I.block (V.member B k) = Fin.cast V.count B :=
  (V.covers B (V.member B k)).mpr ⟨k, rfl⟩

theorem gradBank_read (h : Ready d E F V κ W₀ T H store x) (B₀ : Fin F.K)
    (k₀ : Fin (F.width B₀)) :
    Coordinates.read (gradBank x (answers E store x)) (V.member B₀ k₀).val =
      fixedSigned (S x) (μ x) (Z x) ((reply E store x B₀.val).2.getD k₀.val default) := by
  set as := answers E store x with has
  let inner : List Parts → ℕ → List Parts := fun bank B =>
    let gs := blockGroups x B
    let a := as.getD B default
    (List.range gs.length).foldl (fun bank k =>
      bank.set (Coordinates.read gs k)
        (fixedSigned (S x) (μ x) (Z x) (a.2.getD k default))) bank
  let val : ℕ → ℕ → Parts := fun B k =>
    fixedSigned (S x) (μ x) (Z x) ((as.getD B default).2.getD k default)
  have main : ∀ N, N ≤ F.K →
      ((List.range N).foldl inner (zeros x)).length = I.J ∧
        ∀ B : Fin F.K, B.val < N → ∀ k : Fin (F.width B),
          Coordinates.read ((List.range N).foldl inner (zeros x)) (V.member B k).val =
            val B.val k.val := by
    intro N
    induction N with
    | zero =>
      intro _
      refine ⟨by rw [h.static.zeros]; simp, fun B hB => absurd hB (by omega)⟩
    | succ N ih =>
      intro hN
      obtain ⟨hl, hv⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set bank := (List.range N).foldl inner (zeros x) with hbank
      let BN : Fin F.K := ⟨N, by omega⟩
      have hlen := blockGroups_length h BN
      have hread : ∀ k (hk : k < F.width BN),
          Coordinates.read (blockGroups x N) k = (V.member BN ⟨k, hk⟩).val :=
        fun k hk => blockGroups_read h BN ⟨k, hk⟩
      have hinj : ∀ k < (blockGroups x N).length, ∀ l < (blockGroups x N).length,
          Coordinates.read (blockGroups x N) k = Coordinates.read (blockGroups x N) l →
            k = l := by
        intro k hk l hl' he
        have hk' : k < F.width BN := hlen ▸ hk
        have hl'' : l < F.width BN := hlen ▸ hl'
        rw [hread k hk', hread l hl''] at he
        exact Fin.mk.inj_iff.mp (V.injective BN (Fin.ext he))
      have hit := foldl_set_hit (fun k => Coordinates.read (blockGroups x N) k)
        (fun k => val N k) bank (blockGroups x N).length hinj
      change (inner bank N).length = I.J ∧ ∀ B : Fin F.K, B.val < N + 1 →
        ∀ k : Fin (F.width B), Coordinates.read (inner bank N) (V.member B k).val = val B.val k.val
      refine ⟨hit.1.trans hl, fun B hB k => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hB with hlt | heq
      · have hne : ∀ l < (blockGroups x N).length,
            Coordinates.read (blockGroups x N) l ≠ (V.member B k).val := by
          intro l hl' he
          have hl'' : l < F.width BN := hlen ▸ hl'
          rw [hread l hl''] at he
          have h1 := member_block V BN ⟨l, hl''⟩
          rw [Fin.ext he, member_block V B k] at h1
          have h2 : B.val = N := congrArg Fin.val h1
          omega
        rw [show inner bank N = (List.range (blockGroups x N).length).foldl
          (fun acc k => acc.set (Coordinates.read (blockGroups x N) k) (val N k)) bank from rfl,
          foldl_set_miss _ _ _ _ _ (by rw [hl]; exact (V.member B k).isLt) hne]
        exact hv B hlt k
      · have hBN : B = BN := Fin.ext heq
        subst hBN
        have hk : k.val < (blockGroups x N).length := by rw [hlen]; exact k.isLt
        have hr := hread k.val k.isLt
        have := hit.2 k.val hk (by
          change Coordinates.read (blockGroups x N) k.val < bank.length
          rw [hr, hl]
          exact (V.member BN ⟨k.val, k.isLt⟩).isLt)
        change Coordinates.read (inner bank N) (Coordinates.read (blockGroups x N) k.val) =
          val N k.val at this
        rw [hr] at this
        exact this
  have hfinal := (main F.K le_rfl).2 B₀ B₀.isLt k₀
  have hbank : gradBank x as = (List.range F.K).foldl inner (zeros x) := by
    unfold gradBank
    rw [h.static.count]
  rw [hbank, hfinal]
  have ha : as.getD B₀.val default = reply E store x B₀.val := by
    have hlt : B₀.val < blockCount x := by rw [h.static.count]; exact B₀.isLt
    rw [has]
    unfold answers
    rw [List.getD_eq_getElem?_getD]
    simp [hlt, reply]
  simp only [val, ha]

/-! ## The block gradient -/

theorem costGrad_block (V : BlockView I F) {L : ℝ} (hc : CurvatureBound L I.totalCost)
    (z : Fin I.J → ℝ) (hz : z ∈ posOrthant) (B : Fin F.K) (k : Fin (F.width B)) :
    costGrad (F.cost B) (fun l => z (V.member B l)) k =
      costGrad I.totalCost z (V.member B k) := by
  set zB : Fin (F.width B) → ℝ := fun l => z (V.member B l) with hzB
  let lin : (Fin (F.width B) → ℝ) →L[ℝ] (Fin I.J → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      ∑ l, if V.member B l = j then ContinuousLinearMap.proj l else 0
  have lin_apply : ∀ w j, lin w j = ∑ l, if V.member B l = j then w l else 0 := by
    intro w j
    simp only [lin, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    split <;> rfl
  have lin_member : ∀ w l, lin w (V.member B l) = w l := by
    intro w l
    rw [lin_apply, Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · exact fun m _ hm => if_neg (fun he => hm (V.injective B he))
    · simp
  have lin_off : ∀ w j, I.block j ≠ Fin.cast V.count B → lin w j = 0 := by
    intro w j hj
    rw [lin_apply]
    exact Finset.sum_eq_zero fun l _ =>
      if_neg (fun he => hj ((V.covers B j).mpr ⟨l, he⟩))
  let g : (Fin (F.width B) → ℝ) → (Fin I.J → ℝ) := fun w => z + lin (w - zB)
  have gz : g zB = z := by simp [g]
  have gm : ∀ w l, g w (V.member B l) = w l := by
    intro w l
    simp [g, lin_member, hzB]
  let rest : ℝ := ∑ B' ∈ Finset.univ.erase (Fin.cast V.count B), I.cost B' z
  have hsplit : ∀ w, F.cost B w = I.totalCost (g w) - rest := by
    intro w
    unfold BlockInstance.totalCost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.cast V.count B)), V.cost B (g w)]
    have h1 : (fun l => g w (V.member B l)) = w := funext (gm w)
    have h2 : ∑ B' ∈ Finset.univ.erase (Fin.cast V.count B), I.cost B' (g w) = rest := by
      apply Finset.sum_congr rfl
      intro B' hB'
      apply I.cost_local
      intro j hj
      have : I.block j ≠ Fin.cast V.count B := hj ▸ (Finset.mem_erase.mp hB').1
      simp [g, lin_off _ _ this]
    rw [h1, h2]
    ring
  have hdiff : DifferentiableAt ℝ I.totalCost z := by
    have hopen : IsOpen (posOrthant (J := I.J)) := by
      have : posOrthant (J := I.J) = Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) := by
        ext y
        simp [posOrthant]
      rw [this]
      exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
    exact (hc.2.1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hz)
  have hg : HasFDerivAt g lin zB := by
    have h1 : HasFDerivAt (fun w => lin (w - zB)) lin zB := by
      have h2 : HasFDerivAt (fun w : Fin (F.width B) → ℝ => w - zB)
          (ContinuousLinearMap.id ℝ (Fin (F.width B) → ℝ)) zB :=
        (hasFDerivAt_id zB).sub_const zB
      have := (lin.hasFDerivAt).comp zB h2
      rwa [ContinuousLinearMap.comp_id] at this
    exact h1.const_add z
  have hcomp : HasFDerivAt (F.cost B) ((fderiv ℝ I.totalCost z).comp lin) zB := by
    have h1 : HasFDerivAt I.totalCost (fderiv ℝ I.totalCost z) (g zB) := by
      rw [gz]
      exact hdiff.hasFDerivAt
    have h2 := (h1.comp zB hg).sub_const rest
    have : F.cost B = fun w => (I.totalCost ∘ g) w - rest := funext hsplit
    rw [this]
    exact h2
  unfold costGrad
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext j
  rw [lin_apply, Pi.single_apply]
  by_cases hj : j = V.member B k
  · rw [if_pos hj, Finset.sum_eq_single k]
    · simp [hj]
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro l _
    split
    next he =>
      have : l ≠ k := fun h => hj (by rw [← he, h])
      simp [Pi.single_eq_of_ne this]
    next => rfl

/-- Each gradient word is the true gradient up to the evaluator and grid errors. -/
theorem grad_close (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (hC : I.totalCost (I.load (outOf I x).flow) ≤ dyadicScale d.R ^ 23) (j : Fin I.J) :
    |raw (Coordinates.read (gradBank x (answers E store x)) j.val) / μ x -
        costGrad I.totalCost (I.load (outOf I x).flow) j| * I.load (outOf I x).flow j ≤
      1 / dyadicScale d.R ^ 161 * I.totalCost (I.load (outOf I x).flow) +
        I.load (outOf I x).flow j / μ x := by
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  have hμn := mu_pos h
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast hμn
  have hμ1 : (1 : ℝ) ≤ μ x := by exact_mod_cast hμn
  have hs := out_strict h hf
  set z := I.load (outOf I x).flow with hzdef
  have hz : z ∈ posOrthant := fun j => Start.liftStart_pos hs (.inr (.inr j))
  set C := I.totalCost z with hCdef
  have hC0 : 0 ≤ C := d.curvature.2.2.1 _ hz
  have hex : ∃ (B : Fin F.K) (k : Fin (F.width B)), V.member B k = j :=
    ⟨Fin.cast V.count.symm (I.block j), (V.covers _ j).mp (by apply Fin.ext; rfl)⟩
  obtain ⟨B, k, rfl⟩ := hex
  rw [gradBank_read h B k]
  have hfits := (eval_facts h hf B).1
  have hacc := (eval_facts h hf B).2.2 k
  set w := (reply E store x B.val).2.getD k.val default with hw
  have hmem : w ∈ (reply E store x B.val).2 := by
    have hlt : k.val < (reply E store x B.val).2.length := by rw [hfits.2.1]; exact k.isLt
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hvalid : FloatWords.Valid (bits x) w.2 := (hfits.2.2 w hmem).2.1
  set ε : ℝ := 1 / dyadicScale d.R ^ 161 with hε
  set g := costGrad I.totalCost z (V.member B k) with hg
  have hgrad : costGrad (F.cost B) (blockPoint V x B) k = g :=
    costGrad_block V d.curvature z hz B k
  have hCB : F.cost B (blockPoint V x B) ≤ C := by
    rw [hCdef, hzdef, totalCost_blocks V x]
    exact Finset.single_le_sum (f := fun B => F.cost B (blockPoint V x B))
      (fun B _ => blockCost_nonneg h hf B) (Finset.mem_univ B)
  have hzj : 0 < z (V.member B k) := hz _
  have hacc' : |signedReal (bits x) w - g| * z (V.member B k) ≤ ε * C := by
    rw [hgrad] at hacc
    exact hacc.trans (mul_le_mul_of_nonneg_left hCB (by positivity))
  have habs : |signedReal (bits x) w| = FloatWords.real (bits x) w.2 := by
    have h0 : 0 ≤ FloatWords.real (bits x) w.2 := by
      unfold FloatWords.real BlockFlow.Applications.Circuit.Precision.decode
      positivity
    unfold signedReal
    split
    · exact abs_of_nonneg h0
    · rw [abs_neg, abs_of_nonneg h0]
  have hsmall : FloatWords.real (bits x) w.2 < (Z x : ℝ) := by
    have hzlo : 1 / dyadicScale d.R ^ 21 ≤ z (V.member B k) :=
      load_lower d (outOf I x) (out_margin_low h hf) _
    have hgz : |g| * z (V.member B k) ≤ 5 * dyadicScale d.R * dyadicScale d.R ^ 23 := by
      have h1 := l1_grad_bound d.curvature z hz
      have h2 := Finset.single_le_sum
        (f := fun j => |z j * costGrad I.totalCost z j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (V.member B k))
      rw [abs_mul, abs_of_pos hzj, ← hg, mul_comm] at h2
      refine h2.trans (h1.trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB.curvature_le (by norm_num)) hC hC0
        (by positivity)
    have hεC : ε * C ≤ dyadicScale d.R ^ 24 := by
      have h1 : ε ≤ 1 := by
        rw [hε, div_le_one (pow_pos hB0 _)]
        exact one_le_pow₀ (by linarith)
      have h2 := mul_le_mul h1 hC hC0 (by norm_num : (0 : ℝ) ≤ 1)
      rw [one_mul] at h2
      exact h2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h24 : 5 * dyadicScale d.R * dyadicScale d.R ^ 23 = 5 * dyadicScale d.R ^ 24 := by ring
    have h1 : |signedReal (bits x) w| * z (V.member B k) ≤ 6 * dyadicScale d.R ^ 24 := by
      have h2 := abs_add_le (signedReal (bits x) w - g) g
      rw [sub_add_cancel] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hzj.le
      rw [add_mul] at h3
      linarith
    rw [habs] at h1
    have h2 : FloatWords.real (bits x) w.2 ≤ 6 * dyadicScale d.R ^ 45 := by
      have h0 : 0 ≤ FloatWords.real (bits x) w.2 := habs ▸ abs_nonneg _
      have h3 := (mul_le_mul_of_nonneg_left hzlo h0).trans h1
      rw [mul_one_div, div_le_iff₀ (pow_pos hB0 21)] at h3
      linarith only [h3, show 6 * dyadicScale d.R ^ 24 * dyadicScale d.R ^ 21 =
        6 * dyadicScale d.R ^ 45 by ring]
    have h3 : 6 * dyadicScale d.R ^ 45 < 4 * dyadicScale d.R ^ 100 := by
      have h4 : dyadicScale d.R ^ 46 ≤ dyadicScale d.R ^ 100 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h5 : 2 * dyadicScale d.R ^ 45 ≤ dyadicScale d.R ^ 46 := by
        rw [show dyadicScale d.R ^ 46 = dyadicScale d.R * dyadicScale d.R ^ 45 by ring]
        exact mul_le_mul_of_nonneg_right hB2 (by positivity)
      have h6 : 0 < dyadicScale d.R ^ 45 := pow_pos hB0 _
      linarith
    have h4 : 4 * dyadicScale d.R ^ 100 ≤ (Z x : ℝ) := by
      refine le_trans ?_ h.scales.shift
      have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * μ x by linarith)
        (show 0 ≤ dyadicScale d.R ^ 100 by positivity)
      linarith
    linarith
  have hfix : |raw (fixedSigned (S x) (μ x) (Z x) w) / μ x - signedReal (bits x) w| ≤
      1 / μ x := by
    have hc := fixed_close hvalid hμn (two_mu_le_Z h).1 (Or.inr hsmall)
    rw [h.scales.scale]
    unfold fixedSigned signedReal
    split
    · simpa [raw] using hc
    · have : ∀ a : ℕ, raw ((0, a) : Parts) / (μ x : ℝ) -
          -FloatWords.real (bits x) w.2 = -((a : ℝ) / μ x - FloatWords.real (bits x) w.2) := by
        intro a
        simp [raw]
        ring
      rw [this, abs_neg]
      exact hc
  have htri := abs_sub_le (raw (fixedSigned (S x) (μ x) (Z x) w) / μ x)
    (signedReal (bits x) w) g
  have h1 := mul_le_mul_of_nonneg_right (htri.trans (add_le_add hfix le_rfl)) hzj.le
  rw [add_mul] at h1
  have h2 : 1 / (μ x : ℝ) * z (V.member B k) = z (V.member B k) / μ x := by ring
  linarith

/-! ## Corrections and the test -/

theorem raw_smax (a b : Parts) : raw (smax a b) = max (raw a) (raw b) := by
  have h : a.1 + b.2 ≤ b.1 + a.2 ↔ raw a ≤ raw b := by
    unfold raw
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  unfold smax
  split
  next h' => rw [max_eq_right (h.mp h')]
  next h' => rw [max_eq_left (le_of_lt (not_le.mp (fun x => h' (h.mpr x))))]

theorem raw_foldl_add (f : ℕ → Parts) (n : ℕ) :
    raw ((List.range n).foldl (fun acc e => add acc (f e)) (0, 0)) =
      ∑ e ∈ range n, raw (f e) := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [raw_add, ih, Finset.sum_range_succ]

/-- The word correction is the gap term of the rounded gradient. -/
theorem gap_read (h : Ready d E F V κ W₀ T H store x) (grad : List Parts) (e : Fin I.m) :
    raw (gapW x grad e.val) / ((α x : ℝ) * μ x * μ x) =
      gapTerm (fun _ j => raw (Coordinates.read grad j.val) / μ x) (outOf I x) e := by
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos h
  have hα : (0 : ℝ) < α x := by exact_mod_cast h.scales.α_pos
  set r := raw (reducedW x grad e.val) with hr
  set f := (sh x e.val : ℝ) with hf
  set c := ((Coordinates.read (capNum x) e.val : ℕ) : ℝ) with hc
  have hg : raw (gapW x grad e.val) = max (r * f) (-r * (c - f)) := by
    unfold gapW
    rw [raw_smax, raw_rawMul, raw_rawMul]
    have h1 : raw ((reducedW x grad e.val).2, (reducedW x grad e.val).1) = -r := by
      rw [hr]
      unfold raw
      ring
    have h2 : raw (Coordinates.read (shiftedW x) e.val) = f := by rw [hf, sh, raw_integer]
    have h3 : raw ((Coordinates.read (capNum x) e.val, 0) : Parts) = c := by simp [raw, hc]
    rw [h1, raw_sub, h2, h3]
  have hred : r / ((α x : ℝ) * μ x) =
      reducedGrad I (fun _ j => raw (Coordinates.read grad j.val) / μ x)
        (outOf I x).price (outOf I x).flow e := by
    rw [hr]
    unfold reducedW reducedGrad Digraph.grad
    dsimp only
    rw [graph_ends h.static e, raw_sub, raw_scale, raw_scale, raw_sub, h.static.group e,
      ← coeff_read h e]
    change _ = _ / _ * _ - (Engine.FixedGrid.value (μ x) (Coordinates.read (priceW x) (I.G.head e).val) -
      Engine.FixedGrid.value (μ x) (Coordinates.read (priceW x) (I.G.tail e).val))
    unfold Engine.FixedGrid.value
    field_simp
  have hflow : (outOf I x).flow e - I.lower e = f / μ x := by
    change Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val) - _ = _
    rw [flow_read h e, hf]
    ring
  have hslack : I.upper e - (outOf I x).flow e = (c - f) / μ x := by
    have h1 : c / μ x = I.upper e - I.lower e := cap_read h e
    rw [sub_div, h1, ← hflow]
    ring
  have hD : (0 : ℝ) < (α x : ℝ) * μ x * μ x := by positivity
  unfold gapTerm
  rw [hg, ← hred, hflow, hslack, ← max_div_div_right hD.le]
  congr 1
  · field_simp
  · field_simp

/-- The word test is the outward test of a directed-rounding service. -/
theorem certificate (h : Ready d E F V κ W₀ T H store x) (hf : feasibleOK x = true)
    (hc : costSum x (answers E store x) ≤ costCap x) :
    ∃ input : OutwardCertificateInput (costGrad I.totalCost) (outOf I x) (exitGridError d.R),
      testW x (gapSum x (gradBank x (answers E store x))) (costSum x (answers E store x)) = 1 ↔
        input.upper d.ε ≤ d.δ := by
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  have hμn := mu_pos h
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast hμn
  have hα : (0 : ℝ) < α x := by exact_mod_cast h.scales.α_pos
  have hU : (0 : ℝ) < U x := by exact_mod_cast h.scales.U_pos
  set as := answers E store x with has
  set grad := gradBank x as with hgrad
  obtain ⟨hC, hcost⟩ := cost_of_cap h hf hc
  let g : Fin I.J → ℝ := fun j => raw (Coordinates.read grad j.val) / μ x
  let cost : Fin I.K → ℝ := fun j => (costW E store x j.val : ℝ) / μ x
  have hbounds := guarded_gap_error d (outOf I x) (out_margin_low h hf) hC
    (η := 1 / dyadicScale d.R ^ 161) (M := μ x) (by positivity)
    (one_div_le_one_div_of_le (pow_pos hB0 _)
      (pow_le_pow_right₀ (by linarith) (by norm_num)))
    h.scales.grid g cost (fun j => grad_close h hf hC j) (by
      intro j
      set B : Fin F.K := Fin.cast V.count.symm j with hBdef
      have hcj : I.cost j (I.load (outOf I x).flow) = F.cost B (blockPoint V x B) := by
        rw [show j = Fin.cast V.count B from Fin.ext rfl]
        exact V.cost B _
      have ha := (eval_facts h hf B).2.1
      have hq := hcost B
      have hjB : j.val = B.val := rfl
      have hle : F.cost B (blockPoint V x B) ≤ I.totalCost (I.load (outOf I x).flow) := by
        rw [totalCost_blocks V x]
        exact Finset.single_le_sum (f := fun B => F.cost B (blockPoint V x B))
          (fun B _ => blockCost_nonneg h hf B) (Finset.mem_univ B)
      have htri := abs_sub_le (cost j) (FloatWords.real (bits x) (reply E store x B.val).1)
        (F.cost B (blockPoint V x B))
      rw [hcj]
      simp only [cost, hjB] at htri ⊢
      have := mul_le_mul_of_nonneg_left hle
        (show 0 ≤ 1 / dyadicScale d.R ^ 161 by positivity)
      linarith)
  have hη0 : 0 ≤ exitGridError d.R := by unfold exitGridError; positivity
  have hhalf : exitGridError d.R / 4 ≤ exitGridError d.R / 2 := by linarith
  let input := OutwardCertificateInput.ofApprox (costGrad I.totalCost) (outOf I x)
    (exitGridError d.R) (fun e => gapTerm (fun _ => g) (outOf I x) e) cost
    (fun e => (hbounds.1 e).trans hhalf) (fun j => (hbounds.2 j).trans hhalf)
  refine ⟨input, ?_⟩
  have hgapSum : ∑ e, gapTerm (fun _ => g) (outOf I x) e =
      raw (gapSum x grad) / ((α x : ℝ) * μ x * μ x) := by
    unfold gapSum
    rw [raw_foldl_add, (graph_sizes h.static).2,
      ← Fin.sum_univ_eq_sum_range (fun e => raw (gapW x grad e)) I.m, Finset.sum_div]
    exact Finset.sum_congr rfl (fun e _ => (gap_read h grad e).symm)
  have hcostSum : ∑ j, cost j = (costSum x as : ℝ) / μ x := by
    rw [has, costSum_eq h]
    push_cast
    rw [Finset.sum_div, ← Equiv.sum_comp (finCongr V.count) cost]
    rfl
  have hK : blockCount x = I.K := by rw [h.static.count, V.count]
  have hη : exitGridError d.R = 1 / (Einv x : ℝ) := by
    rw [h.scales.inv_error]
    unfold exitGridError
    push_cast
    rfl
  have hE : (0 : ℝ) < Einv x := by rw [h.scales.inv_error]; positivity
  have hupper : input.upper d.ε =
      (1 + d.ε) * (raw (gapSum x grad) / ((α x : ℝ) * μ x * μ x) +
          I.m * (1 / (Einv x : ℝ) / 2)) -
        d.ε * ((costSum x as : ℝ) / μ x - I.K * (1 / (Einv x : ℝ) / 2)) := by
    unfold OutwardCertificateInput.upper
    change (1 + d.ε) * (∑ e, (gapTerm (fun _ => g) (outOf I x) e + exitGridError d.R / 2)) -
      d.ε * (∑ j, (cost j - exitGridError d.R / 2)) = _
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hgapSum, hcostSum, hη]
    simp
  unfold testW
  rw [ite_eq_left_iff]
  simp only [zero_ne_one, imp_false, not_not]
  rw [hupper, ← Int.cast_le (R := ℝ)]
  push_cast
  rw [raw_integer, (graph_sizes h.static).2, hK, h.scales.eps, h.scales.delta]
  set G := raw (gapSum x grad)
  set c := (costSum x as : ℝ)
  set a := (α x : ℝ)
  set m := (μ x : ℝ)
  set u := (U x : ℝ)
  set en := (εNum x : ℝ)
  set dn := (δNum x : ℝ)
  set e := (Einv x : ℝ)
  have hP : 0 < u * (2 * e * (a * m * m)) := by positivity
  have key : (1 + en / u) * (G / (a * m * m) + I.m * (1 / e / 2)) -
      en / u * (c / m - I.K * (1 / e / 2)) - dn / u =
      ((u + en) * (2 * e * G + I.m * (a * m * m)) -
        en * (2 * e * a * m * c - I.K * (a * m * m)) - 2 * dn * e * (a * m * m)) /
          (u * (2 * e * (a * m * m))) := by
    field_simp
  constructor
  · intro hle
    rw [← sub_nonpos, key]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP.le
  · intro hle
    rw [← sub_nonpos, key, div_le_iff₀ hP, zero_mul] at hle
    linarith

/-- A passed test on a feasible flow with bounded cost certifies it. -/
theorem certified_of_test (h : Ready d E F V κ W₀ T H store x)
    (hacc : flag (exitRun E (store, x)).2 = 1) :
    I.Certified d.ε d.δ (outOf I x).flow (outOf I x).price := by
  have hacc' : (if feasibleOK x then verdict E store x else 0) = 1 := hacc
  by_cases hf : feasibleOK x = true
  swap
  · rw [if_neg hf] at hacc'
    exact absurd hacc' (by decide)
  rw [if_pos hf] at hacc'
  unfold verdict at hacc'
  dsimp only at hacc'
  split at hacc'
  swap
  · exact absurd hacc' (by decide)
  next hc =>
    obtain ⟨input, hiff⟩ := certificate h hf hc
    have hu := hiff.mp hacc'
    have hη0 : 0 ≤ exitGridError d.R := by unfold exitGridError; positivity
    have hex := (input.bounds hη0 d.eps_pos.le d.eps_le).1.trans hu
    unfold certificateExcess at hex
    refine ⟨out_strict h hf, ?_⟩
    change I.objective (outOf I x).flow ≤ (1 + d.ε) *
      certificateValue I (costGrad I.totalCost) (outOf I x).flow (outOf I x).price + d.δ
    linarith

end

end BlockFlow.Word.Exit

/-! ## On a live point the words compute the rounded forest-corrected exit

The word pipeline is exactly `input.result F` for a grid input `input` of the
state and a maximum spanning forest `F`. So `grid_exit_correct` applies, both
checks pass, and the flag is the outward test. -/

namespace BlockFlow.Word.Exit

open Engine Engine.Library Engine.FixedGrid Engine.GridBracket MachineKit.Control
open Formalgo Formalgo.Lib.IR
open BlockFlow BlockFlow.Impl BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Certificate BlockFlow.Ipm.CenterGap BlockFlow.Ipm.Exit
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting BlockFlow.Spec
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open Finset

theorem integerParts_integer {p : Parts} (h : canonical p) : integerParts (integer p) = p := by
  obtain ⟨a, b⟩ := p
  unfold integerParts integer
  rcases h with h | h
  · change a = 0 at h
    subst h
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · rw [if_neg (by simp; omega)]
      simp
  · change b = 0 at h
    subst h
    simp

theorem maxSpanningForest_div {n m : ℕ} {G : Digraph n m} {w : Fin m → ℝ}
    {F : Finset (Fin m)} (h : MaxSpanningForest G w F) {S : ℝ} (hS : 0 ≤ S) :
    MaxSpanningForest G (fun e => w e / S) F := by
  refine ⟨h.1, h.2.1, fun F' h1 h2 => ?_⟩
  rw [← sum_div, ← sum_div]
  exact div_le_div_of_nonneg_right (h.2.2 F' h1 h2) hS

theorem blendW_eq (x : Call) {m : ℕ} (h : (capNum x).length = m) :
    blendW x = List.ofFn (fun e : Fin m => integerParts
      (integer (Coordinates.read (blendW x) e.val))) := by
  have hl : (blendW x).length = m := by
    simp [blendW, ExitWords.blendOutput, h]
  have hc : ∀ i (hi : i < (blendW x).length), canonical (blendW x)[i] := by
    intro i hi
    unfold blendW ExitWords.blendOutput
    rw [List.getElem_map]
    exact floorParts_canonical _ _
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    rw [List.getElem_ofFn, read_of_lt _ hi, integerParts_integer (hc i hi)]

theorem weightsRat (x : Call) {m : ℕ} (h : edges x = m) :
    weights x = List.ofFn (fun e : Fin m => RationalWords.encode
      ((min (Coordinates.read (flowW x) e.val) (Coordinates.read (slackW x) e.val) : ℕ) : ℚ)) := by
  unfold weights
  rw [h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold RationalWords.encode
    rw [Rat.num_natCast, Rat.den_natCast, MachineKit.Signed.domain_encode]
    simp only [MachineKit.Signed.pos, MachineKit.Signed.neg, Int.toNat_natCast,
      Int.toNat_neg_natCast]

/-- The stored forest is a maximum spanning forest for the integer weights. -/
theorem forest_of {n m : ℕ} (g : Euler.Input n m) (x : Call) (hg : graph x =
    ArcRowsWords.sourceInput g) (he : edges x = m) {Ws : ℕ} (hs : sortCap x = 2 ^ Ws)
    (hw : ∀ e : Fin m, Coordinates.read (flowW x) e.val + Coordinates.read (slackW x) e.val ≤
      2 ^ Ws)
    (hpos : ∀ e : Fin m, 0 < Coordinates.read (flowW x) e.val ∧
      0 < Coordinates.read (slackW x) e.val) :
    ∃ (p : Postorder n m) (F : Finset (Fin m)), p.Rep g F ∧
      MaxSpanningForest (storedGraph g)
        (fun e => ((min (Coordinates.read (flowW x) e.val)
          (Coordinates.read (slackW x) e.val) : ℕ) : ℝ)) F ∧
      forestW x = Gen.ForestRoute.Words.postorderWords p := by
  set c : Fin m → ℚ := fun e =>
    ((min (Coordinates.read (flowW x) e.val) (Coordinates.read (slackW x) e.val) : ℕ) : ℚ) with hc
  have hwidth : ∀ e, RatWidth Ws (c e) := by
    intro e
    have h1 := hw e
    have h2 := hpos e
    have h3 : 1 < 2 ^ Ws := by omega
    have h4 : min (Coordinates.read (flowW x) e.val) (Coordinates.read (slackW x) e.val) <
        2 ^ Ws := by omega
    unfold RatWidth
    change (((min (Coordinates.read (flowW x) e.val)
      (Coordinates.read (slackW x) e.val) : ℕ) : ℚ)).num.natAbs < 2 ^ Ws ∧
      (((min (Coordinates.read (flowW x) e.val)
        (Coordinates.read (slackW x) e.val) : ℕ) : ℚ)).den < 2 ^ Ws
    rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    exact ⟨h4, h3⟩
  set cR : Fin m → ℝ := fun e => (c e : ℝ) with hcR
  have link : RatLink Eq (Impl.Fair.maxForestM g c) (Impl.Fair.maxForestM g cR) := by
    unfold Impl.Fair.maxForestM
    exact (sortPlanM_rat _ _ (fun e f => ratLink_le
      (show ScalarRep (c f) (cR f) from rfl)
      (show ScalarRep (c e) (cR e) from rfl)) _).bind_eq fun _ => RatLink.pure rfl
  obtain ⟨z, hz, hze⟩ := link
  obtain ⟨F, hp, hF⟩ := Impl.Fair.maxForestM_correct g cR
  rw [← hze] at hp
  refine ⟨z.value, F, hp, ?_, ?_⟩
  · have : cR = fun e => ((min (Coordinates.read (flowW x) e.val)
        (Coordinates.read (slackW x) e.val) : ℕ) : ℝ) := by
      funext e
      simp only [cR, c, Rat.cast_natCast]
    rw [this] at hF
    exact hF
  · obtain ⟨z', hz', hout⟩ := Impl.Fair.ForestWords.Maximum.output_source g c hwidth
    have hzz : z' = z := Option.some.inj (hz'.symm.trans hz)
    unfold forestW
    have hin : (graph x, weights x, sortCap x) =
        Impl.Fair.ForestWords.Maximum.sourceInput g c Ws := by
      unfold Impl.Fair.ForestWords.Maximum.sourceInput
      rw [hg, weightsRat x he, hs]
    rw [hin, hout, hzz]

section

variable {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
  {I : BlockInstance} {d : Problem I} {τ : ℝ} {k : ℕ} {s : IpmState I}
  {E : Evaluator Store} {F : Family} {V : BlockView I F}
  {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ} {store : Store} {x : Call}

theorem words_pos (h : Live d τ k s E F V κ W₀ T H store x) (e : Fin I.m) :
    0 < Coordinates.read (flowW x) e.val ∧ 0 < Coordinates.read (slackW x) e.val := by
  have hX := h.active.ipm.2.1
  have key : ∀ n : ℕ, 0 < point (Sg x) n → 0 < n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [point, h0] at hn
    · exact h0
  refine ⟨key _ ?_, key _ ?_⟩
  · rw [← h.point.flow e]
    exact hX (.inl e)
  · rw [← h.point.slack e]
    exact hX (.inr (.inl e))

/-- The words of a live call are a grid input of the state and a maximum
spanning forest. -/
theorem live_exit (h : Live d τ k s E F V κ W₀ T H store x) :
    ∃ (root : Fin I.n) (input : GridExitInput s d.R root) (T₀ : Finset (Fin I.m)),
      MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) T₀ ∧
        input.result T₀ = outOf I x := by
  have hr := h.ready
  have hμn := mu_pos hr
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast hμn
  have hSg : (0 : ℝ) < Sg x := by exact_mod_cast h.point.Sg_pos
  obtain ⟨g, hG, hg⟩ := h.static.graph
  have hm := (graph_sizes h.static).2
  obtain ⟨Ws, hWs, hsum⟩ := h.point.sort
  obtain ⟨p, T₀, hp, hmax, hforest⟩ := forest_of g x hg hm hWs hsum (words_pos h)
  rw [hG] at hmax
  have hT : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) T₀ := by
    have := maxSpanningForest_div hmax hSg.le
    have he : (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) =
        fun e : Fin I.m => ((min (Coordinates.read (flowW x) e.val)
          (Coordinates.read (slackW x) e.val) : ℕ) : ℝ) / Sg x := by
      funext e
      rw [h.point.flow e, h.point.slack e]
      unfold point
      rw [Nat.cast_min, min_div_div_right hSg.le]
    rw [he]
    exact this
  -- the integer vectors
  let M : Vector ℤ I.m := Vector.ofFn (fun e => integer (Coordinates.read (blendW x) e.val))
  let D : Vector ℤ I.n := Vector.ofFn (fun v => integer (Coordinates.read (demandNum x) v.val))
  let L : Vector ℤ I.m := Vector.ofFn (fun e => integer (Coordinates.read (lowerNum x) e.val))
  have hcap : (capNum x).length = I.m := h.static.cap_length
  have hblend : blendW x = List.ofFn (fun e : Fin I.m => integerParts M[e.val]) := by
    refine (blendW_eq x hcap).trans ?_
    congr 1
    funext e
    simp [M]
  have hblendRep : IntVectorRep (blendW x) M := by
    rw [hblend]
    exact IntVectorRep.ofVector M
  have hdemRep : IntVectorRep (demandNum x) D := by
    refine ⟨h.static.demand_length, fun v => ?_⟩
    simp [D, vectorFn]
  have hres : IntVectorRep (residualW x) (residualPlan g M D).value := by
    have henv : residualW x =
        ((List.finRange I.m).map Fin.val).foldl
          (ForestWords.Residual.step (Gen.ForestRoute.Words.residualEnv g M))
          (demandNum x) := by
      have hr : (List.finRange I.m).map Fin.val = List.range I.m := by
        apply List.ext_getElem <;> simp
      have hgm : (graph x).2.1 = I.m := hm
      unfold residualW ForestWords.Residual.output Gen.ForestRoute.Words.residualEnv
      dsimp only
      rw [hr, hgm, hg, hblend]
    rw [henv]
    exact Gen.ForestRoute.Words.residualFold_rep g M (List.finRange I.m) D _ hdemRep
  have hcapb : 2 * absMass (residualPlan g M D).value ≤ (routeCap x : ℤ) :=
    Gen.ForestRoute.Words.actual_cap g hblendRep hdemRep
  have hroute : IntVectorRep
      (ForestWords.Route.output ((forestW x).2, (graph x, (forestW x).1, routeCap x), residualW x))
      (routePlan g p (residualPlan g M D).value).value := by
    let st : RouteState I.n I.m := ⟨(residualPlan g M D).value, Vector.replicate I.m 0⟩
    have hs0 : Gen.ForestRoute.Words.RouteRep
        (residualW x, List.replicate I.m (0, 0)) st := ⟨hres, IntVectorRep.zeros I.m⟩
    have hfold := (Gen.ForestRoute.Words.routeFold_rep g p p.vertices _ st hs0 (routeCap x)
      hcapb).correction
    have hstart : ForestWords.Route.start
        ((forestW x).2, (graph x, (forestW x).1, routeCap x), residualW x) =
          (residualW x, List.replicate I.m (0, 0)) := by
      have hgm : (graph x).2.1 = I.m := hm
      unfold ForestWords.Route.start
      dsimp only
      rw [hgm]
    unfold ForestWords.Route.output ForestWords.Route.run
    rw [hstart, hforest, hg]
    exact hfold
  have hshift : IntVectorRep (shiftedW x) (repairPlan g p M D).value :=
    Gen.ForestRoute.Words.add_output_rep hblendRep hroute
  -- the grid input
  let root : Fin I.n := ⟨Exit.root x, h.point.root⟩
  have hgrid : (1 : ℝ) / μ x ≤ exitGridError d.R := by
    rw [exitGridError_eq]
    have hB := (B_facts d).1
    refine one_div_le_one_div_of_le (pow_pos (by linarith) _) (le_trans ?_ h.scales.grid)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hfloor : ∀ (z : ℤ) (y : ℝ), z = ⌊y * μ x⌋ → |(z : ℝ) / μ x - y| ≤ exitGridError d.R := by
    intro z y hz
    have h1 := Int.floor_le (y * μ x)
    have h2 := Int.lt_floor_add_one (y * μ x)
    rw [← hz] at h1 h2
    refine le_trans ?_ hgrid
    rw [show (z : ℝ) / μ x - y = ((z : ℝ) - y * μ x) / μ x by field_simp,
      abs_div, abs_of_pos hμ]
    apply div_le_div_of_nonneg_right _ hμ.le
    rw [abs_le]
    constructor <;> linarith
  have hτn : 0 < τDen x := h.point.tauDen_pos
  let tau : Fraction := ⟨τNum x, τDen x, hτn⟩
  have htau : tau.model = s.st.tau := by
    rw [h.point.tau]
    rfl
  have hMval : ∀ e : Fin I.m, M[e.val] = integer (Coordinates.read (blendW x) e.val) := by
    intro e
    simp [M]
  have hblendErr : ∀ e : Fin I.m,
      |(M[e.val] : ℝ) / μ x - blend s.X e| ≤ exitGridError d.R := by
    intro e
    apply hfloor
    have hcl : e.val < ((capNum x).map (fun c => ((c, 0) : Parts))).length := by
      rw [List.length_map, hcap]
      exact e.isLt
    have hread : Coordinates.read (blendW x) e.val =
        ExitWords.blendEntry (1, (capNum x).map (fun c => (c, 0)), flowW x, slackW x) e.val := by
      unfold blendW ExitWords.blendOutput
      exact read_map_range _ hcl
    have hU : Coordinates.read ((capNum x).map (fun c => ((c, 0) : Parts))) e.val =
        (Coordinates.read (capNum x) e.val, 0) :=
      read_map _ _ (by rw [hcap]; exact e.isLt)
    rw [hMval, hread]
    unfold ExitWords.blendEntry
    dsimp only
    rw [hU, ExitWords.blendEntry_eq, blendWord_value 1 (Sg x) h.point.Sg_pos]
    congr 1
    unfold blend BlockInstance.cap
    rw [h.point.flow e, h.point.slack e, ← cap_read hr e]
    simp [integer]
    field_simp
  have hpriceRead : ∀ v : Fin I.n, integer (Coordinates.read (priceW x) v.val) =
      ⌊(vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau root) * μ x⌋ := by
    intro v
    have hv : v.val < (yBal x).length := by rw [h.point.price_length]; exact v.isLt
    have hread : Coordinates.read (priceW x) v.val =
        ExitWords.priceEntry ((Sg x, μ x, τNum x, τDen x, Exit.root x), yBal x) v.val := by
      unfold priceW ExitWords.priceOutput
      exact read_map_range _ hv
    rw [hread]
    unfold ExitWords.priceEntry
    dsimp only
    rw [show (τDen x) = tau.den from rfl, show τNum x = tau.num from rfl,
      ExitWords.priceEntry_eq, priceWord_value (μ x) (Sg x) h.point.Sg_pos]
    congr 1
    unfold vertexPrices
    rw [h.point.price v, h.point.price root, htau]
  have hdemand : ∀ v : Fin I.n, (D[v.val] : ℝ) / μ x = I.shiftedDemand v := by
    intro v
    have := h.static.demand v
    unfold Engine.FixedGrid.value at this
    rw [← raw_integer] at this
    simpa [D] using this
  have hlower : ∀ e : Fin I.m, (L[e.val] : ℝ) / μ x = I.lower e := by
    intro e
    have := h.static.lower e
    unfold Engine.FixedGrid.value at this
    rw [← raw_integer] at this
    simpa [L] using this
  let input : GridExitInput s d.R root :=
    { denom := μ x
      denom_pos := hμn
      blendNum := fun e => M[e.val]
      demandNum := fun v => D[v.val]
      lowerNum := fun e => L[e.val]
      priceNum := fun v => integer (Coordinates.read (priceW x) v.val)
      demand_eq := hdemand
      lower_eq := hlower
      blend_error := hblendErr
      price_error := fun v => hfloor _ _ (hpriceRead v) }
  have hbal : ∃ g₀ : Fin I.m → ℝ, I.G.inflow g₀ = I.shiftedDemand := by
    refine ⟨I.flowOf (Start.liftStart I d.f0), ?_⟩
    funext v
    exact Start.liftStart_onSlice d.feasible (.inl v)
  have hnum := gridNumeratorPlan_correct hG hp hT.1 hT.2.1 input M D L rfl rfl rfl hbal
  have hsh : ∀ e : Fin I.m, sh x e.val + L[e.val] = input.flowNum T₀ e := by
    intro e
    have h1 := congrFun hnum e
    unfold gridNumeratorPlan at h1
    simp only [Charged.thenDo_value] at h1
    have h2 := congrFun (addCorrectionPlan_value L (repairPlan g p M D).value) e
    rw [← h1]
    unfold sh
    rw [hshift.entry e]
    exact (h2.trans (add_comm _ _)).symm.trans rfl |>.symm ▸ rfl
  refine ⟨root, input, T₀, hT, ?_⟩
  unfold GridExitInput.result outOf
  congr 1
  · funext e
    change (input.flowNum T₀ e : ℝ) / μ x =
      Engine.FixedGrid.value (μ x) (Coordinates.read (flowOut x) e.val)
    rw [flow_read hr e, ← hlower e, ← hsh e]
    push_cast
    ring
  · funext v
    change ((integer (Coordinates.read (priceW x) v.val) : ℤ) : ℝ) / μ x = _
    rw [raw_integer]
    rfl

/-- On a live call both checks pass, and the flag is the outward test of the
exit that `grid_exit_correct` certifies. -/
theorem live_test (h : Live d τ k s E F V κ W₀ T H store x) :
    ∃ input : OutwardCertificateInput (costGrad I.totalCost) (outOf I x) (exitGridError d.R),
      (flag (exitRun E (store, x)).2 = 1 ↔ input.upper d.ε ≤ d.δ) ∧
        ExitOK (costGrad I.totalCost) d.δ s.st.tau (outOf I x) ∧
        I.objective (outOf I x).flow - certificateValue I (costGrad I.totalCost)
          (outOf I x).flow (outOf I x).price ≤ I.nu / s.st.tau + d.δ / 16 := by
  have hr := h.ready
  obtain ⟨hB2, hB⟩ := B_facts d
  have hB0 : 0 < dyadicScale d.R := by linarith
  have hμn := mu_pos hr
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast hμn
  have hμ1 : (1 : ℝ) ≤ μ x := by exact_mod_cast hμn
  obtain ⟨root, input, T₀, hT, hout⟩ := live_exit h
  obtain ⟨hok, hmargin, hgap⟩ := Problem.grid_exit_correct d h.start h.active input T₀ hT
  rw [hout] at hok hmargin hgap
  have hθ : (θ x : ℝ) / μ x ≤ exitMargin d.R := by
    unfold exitMargin exitScale
    rw [div_le_div_iff₀ hμ (by positivity), one_mul]
    exact h.scales.margin_high
  have hmOK : marginOK x = true := by
    unfold marginOK
    rw [List.all_eq_true]
    intro e he
    rw [List.mem_range, (graph_sizes hr.static).2] at he
    let e' : Fin I.m := ⟨e, he⟩
    have h1 := hmargin e'
    have hf : (outOf I x).flow e' = I.lower e' + (sh x e : ℝ) / μ x := flow_read hr e'
    rw [hf] at h1
    have hcap : ((Coordinates.read (capNum x) e : ℕ) : ℝ) / μ x = I.upper e' - I.lower e' :=
      cap_read hr e'
    have low : (θ x : ℝ) ≤ sh x e := by
      have : (θ x : ℝ) / μ x ≤ (sh x e : ℝ) / μ x := by linarith [h1.1]
      exact (div_le_div_iff_of_pos_right hμ).mp this
    have high : (sh x e : ℝ) + θ x ≤ (Coordinates.read (capNum x) e : ℕ) := by
      have : ((sh x e : ℝ) + θ x) / μ x ≤ ((Coordinates.read (capNum x) e : ℕ) : ℝ) / μ x := by
        rw [add_div, hcap]
        linarith [h1.2]
      exact (div_le_div_iff_of_pos_right hμ).mp this
    rw [decide_eq_true_eq]
    change (θ x : ℤ) ≤ sh x e ∧ sh x e + θ x ≤ (Coordinates.read (capNum x) e : ℕ)
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
  have hbOK : balanceOK x = true := by
    unfold balanceOK
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range, (graph_sizes hr.static).1] at hv
    let v' : Fin I.n := ⟨v, hv⟩
    rw [decide_eq_true_eq]
    apply Int.cast_injective (α := ℝ)
    rw [raw_integer, raw_integer, balance_read hr v']
    have hd := hr.static.demand v'
    unfold Engine.FixedGrid.value at hd
    change raw (Coordinates.read (demandNum x) v) / (μ x : ℝ) = I.shiftedDemand v' at hd
    rw [div_eq_iff hμ.ne'] at hd
    change _ = raw (Coordinates.read (demandNum x) v)
    rw [hd]
    have hbal := hok.1.2 v'
    have hflow : (outOf I x).flow = I.lower + fun e : Fin I.m => (sh x e.val : ℝ) / μ x := by
      funext e
      exact flow_read hr e
    rw [hflow, I.G.inflow_add] at hbal
    have hsh : I.G.inflow (fun e : Fin I.m => (sh x e.val : ℝ) / μ x) v' =
        (∑ e : Fin I.m, ((if I.G.head e = v' then (sh x e.val : ℝ) else 0) -
          (if I.G.tail e = v' then (sh x e.val : ℝ) else 0))) / μ x := by
      unfold Digraph.inflow
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      rw [sub_div]
      split_ifs <;> simp
    rw [hsh] at hbal
    have : (∑ e : Fin I.m, ((if I.G.head e = v' then (sh x e.val : ℝ) else 0) -
        (if I.G.tail e = v' then (sh x e.val : ℝ) else 0))) / μ x = I.shiftedDemand v' := by
      unfold BlockInstance.shiftedDemand
      linarith
    rwa [div_eq_iff hμ.ne'] at this
  have hf : feasibleOK x = true := by
    unfold feasibleOK
    rw [hmOK, hbOK]
    rfl
  have hC : I.totalCost (I.load (outOf I x).flow) ≤ dyadicScale d.R ^ 20 := by
    have := exit_cost_le d h.start h.active input T₀ hT
    rwa [hout] at this
  have hcost : costSum x (answers E store x) ≤ costCap x := by
    set ε : ℝ := 1 / dyadicScale d.R ^ 161 with hε
    have hε1 : ε ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact hB2.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hC0 : 0 ≤ I.totalCost (I.load (outOf I x).flow) := by
      rw [totalCost_blocks V x]
      exact Finset.sum_nonneg (fun B _ => blockCost_nonneg hr hf B)
    have hterm : ∀ B : Fin F.K, (costW E store x B.val : ℝ) / μ x ≤
        (1 + ε) * F.cost B (blockPoint V x B) + 1 / μ x := by
      intro B
      have ha := (abs_le.mp (eval_facts hr hf B).2.1).2
      rw [← hε] at ha
      have hle : F.cost B (blockPoint V x B) ≤ I.totalCost (I.load (outOf I x).flow) := by
        rw [totalCost_blocks V x]
        exact Finset.single_le_sum (f := fun B => F.cost B (blockPoint V x B))
          (fun B _ => blockCost_nonneg hr hf B) (Finset.mem_univ B)
      have h0 := blockCost_nonneg hr hf B
      have hsmall : FloatWords.real (bits x) (reply E store x B.val).1 < (Z x : ℝ) := by
        have h1 : FloatWords.real (bits x) (reply E store x B.val).1 ≤
            2 * dyadicScale d.R ^ 20 := by
          have h2 := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) h0
          linarith [hle.trans hC]
        have h2 : 2 * dyadicScale d.R ^ 20 < 4 * dyadicScale d.R ^ 100 := by
          have h3 : dyadicScale d.R ^ 20 ≤ dyadicScale d.R ^ 100 :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
          have h4 : 0 < dyadicScale d.R ^ 20 := pow_pos hB0 _
          linarith
        have h3 : 4 * dyadicScale d.R ^ 100 ≤ (Z x : ℝ) := by
          refine le_trans ?_ h.scales.shift
          have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * μ x by linarith)
            (show 0 ≤ dyadicScale d.R ^ 100 by positivity)
          linarith
        linarith
      have hc := fixed_close (cost_real_valid hr hf B) hμn (two_mu_le_Z hr).1 (Or.inr hsmall)
      rw [← h.scales.scale] at hc
      have := (abs_le.mp hc).2
      unfold costW
      linarith
    have hsum : (costSum x (answers E store x) : ℝ) / μ x ≤
        (1 + ε) * I.totalCost (I.load (outOf I x).flow) + F.K * (1 / μ x) := by
      rw [costSum_eq hr, totalCost_blocks V x, Finset.mul_sum]
      push_cast
      rw [Finset.sum_div]
      have : (F.K : ℝ) * (1 / μ x) = ∑ _B : Fin F.K, 1 / (μ x : ℝ) := by simp
      rw [this, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun B _ => hterm B)
    have hK : (F.K : ℝ) * (1 / μ x) ≤ dyadicScale d.R := by
      have h1 : (F.K : ℝ) ≤ dyadicScale d.R := by rw [V.count]; exact h.blocks_le
      have h2 : (1 : ℝ) / μ x ≤ 1 := by rw [div_le_one hμ]; exact hμ1
      simpa using mul_le_mul h1 h2 (by positivity) hB0.le
    have h20 : (costSum x (answers E store x) : ℝ) / μ x ≤ 2 * dyadicScale d.R ^ 20 := by
      have h1 : (1 + ε) * I.totalCost (I.load (outOf I x).flow) ≤
          (3 / 2) * dyadicScale d.R ^ 20 :=
        mul_le_mul (by linarith) hC hC0 (by norm_num)
      have h2 : 2 * dyadicScale d.R ≤ dyadicScale d.R ^ 20 := by
        rw [show dyadicScale d.R ^ 20 = dyadicScale d.R ^ 19 * dyadicScale d.R by ring]
        exact mul_le_mul_of_nonneg_right
          (hB2.trans (le_self_pow₀ (by linarith) (by norm_num))) hB0.le
      linarith
    have : (costSum x (answers E store x) : ℝ) ≤ costCap x := by
      refine le_trans ?_ h.scales.cap_low
      rw [div_le_iff₀ hμ] at h20
      linarith
    exact_mod_cast this
  obtain ⟨cert, hiff⟩ := certificate hr hf hcost
  refine ⟨cert, ?_, hok, hgap⟩
  have hflag : flag (exitRun E (store, x)).2 =
      testW x (gapSum x (gradBank x (answers E store x))) (costSum x (answers E store x)) := by
    change (if feasibleOK x then verdict E store x else 0) = _
    rw [if_pos hf]
    unfold verdict
    dsimp only
    rw [if_pos hcost]
  rw [hflag]
  exact hiff

end

end BlockFlow.Word.Exit

/-! ## Fixed words for data on a common grid

With every datum a multiple of `1 / U`, take `α = U`, `μ = U · 2^(120 ℓ)` with
`ℓ = scaleBits R`, `θ = μ / B²⁰` and `G = 2 μ B²⁰`; the other scales only need
to be large enough. -/

namespace BlockFlow.Word.Exit

open Engine Engine.Library Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word.Eval
open Finset

theorem read_flatten {α : Type} [Inhabited α] (L : List (List α)) (B k : ℕ)
    (hB : B < L.length) (hk : k < L[B].length) :
    Coordinates.read L.flatten ((L.take B).flatten.length + k) = L[B][k] := by
  have h : ∀ (L : List (List α)) (B : ℕ) (hB : B < L.length) (hk : k < L[B].length),
      L.flatten[(L.take B).flatten.length + k]? = some (L[B][k]) := by
    intro L
    induction L with
    | nil => intro B hB; simp at hB
    | cons a L ih =>
      intro B hB hk
      cases B with
      | zero =>
        simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add,
          List.flatten_cons, List.getElem_cons_zero] at hk ⊢
        rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      | succ B =>
        simp only [List.getElem_cons_succ] at hk ⊢
        rw [List.take_succ_cons, List.flatten_cons, List.flatten_cons, List.length_append,
          Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact ih B (by simpa using hB) hk
  unfold Coordinates.read
  rw [h L B hB hk]
  rfl

theorem onGrid_word {U t : ℕ} {a : ℝ} (hU : 0 < U) (h : OnGrid U a) :
    ∃ z : ℤ, (z : ℝ) = a * ((U * 2 ^ t : ℕ) : ℝ) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j * 2 ^ t, ?_⟩
  have : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [hj]
  push_cast
  field_simp

theorem onGrid_shifted {I : BlockInstance} {U : ℕ} (hl : ∀ e, OnGrid U (I.lower e))
    (hb : ∀ v, OnGrid U (I.demand v)) (v : Fin I.n) : OnGrid U (I.shiftedDemand v) := by
  have hadd : ∀ a b, OnGrid U a → OnGrid U b → OnGrid U (a - b) := by
    rintro a b ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨j - k, by rw [hj, hk]; push_cast; ring⟩
  have hzero : OnGrid U 0 := ⟨0, by simp⟩
  have hsum : ∀ (t : Finset (Fin I.m)) (f : Fin I.m → ℝ), (∀ e ∈ t, OnGrid U (f e)) →
      OnGrid U (∑ e ∈ t, f e) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hzero
    | insert a t ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      have h1 := h a (mem_insert_self _ _)
      have h2 := ih (fun e he => h e (mem_insert_of_mem he))
      have := hadd _ _ h1 (hadd _ _ hzero h2)
      rwa [zero_sub, sub_neg_eq_add] at this
  refine hadd _ _ (hb v) ?_
  unfold Digraph.inflow
  refine hsum _ _ (fun e _ => ?_)
  refine hadd _ _ ?_ ?_
  · split
    · exact hl e
    · exact hzero
  · split
    · exact hl e
    · exact hzero

theorem exists_words {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    {I : BlockInstance} (d : Problem I) {E : Evaluator Store} {F : Family}
    (V : BlockView I F) {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ} {store : Store}
    (hE : Implements E F store κ W₀ T H)
    (U εn δn : ℕ) (hU : 0 < U) (hε : d.ε = (εn : ℝ) / U) (hδ : d.δ = (δn : ℝ) / U)
    (hl : ∀ e, OnGrid U (I.lower e)) (hu : ∀ e, OnGrid U (I.upper e))
    (hc : ∀ e, OnGrid U (I.coeff e)) (hb : ∀ v, OnGrid U (I.demand v))
    (Ws : ℕ) (cl : List ℕ) (hcl : ∀ v ∈ cl, v < I.n) :
    ∃ (static : Static) (params : Params),
      collapse (baseCall static params) = cl ∧
      sortCap (baseCall static params) = 2 ^ Ws ∧
      StaticRep I V (baseCall static params) ∧
      ScalesOK d.R d.ε d.δ κ W₀ (baseCall static params) := by
  set ℓ := scaleBits d.R with hℓ
  set B := dyadicScale d.R with hBdef
  have hBℓ : B = (2 : ℝ) ^ ℓ := rfl
  have hB2 : 2 ≤ B := by
    have h := d.data.mono (le_dyadicScale d.R)
    exact h.two_le
  have hB0 : 0 < B := by linarith
  have hκ : 0 ≤ κ := le_trans zero_le_one hE.one_le
  set μv := U * 2 ^ (120 * ℓ) with hμv
  have hμ0 : 0 < μv := Nat.mul_pos hU (Nat.two_pow_pos _)
  have hμR : (μv : ℝ) = U * B ^ 120 := by
    rw [hμv, hBℓ, ← pow_mul, Nat.mul_comm ℓ]
    push_cast
    rfl
  have hUR : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hUR0 : (0 : ℝ) < U := by linarith
  have hμR0 : (0 : ℝ) < μv := by exact_mod_cast hμ0
  -- the large enough scales
  have big : ∀ a : ℝ, a ≤ (2 : ℝ) ^ Nat.clog 2 ⌈a⌉₊ := by
    intro a
    refine (Nat.le_ceil a).trans ?_
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈a⌉₊
  set bv := Nat.clog 2 ⌈κ * B ^ 161⌉₊ + 1 with hbv
  set Wv := max W₀ (Nat.clog 2 ⌈(U : ℝ) * μv * B ^ 3⌉₊) with hWv
  set Zv := ⌈4 * (μv : ℝ) * B ^ 100⌉₊ with hZv
  set θv := U * 2 ^ (100 * ℓ) with hθv
  set Gv := 2 * μv * 2 ^ (20 * ℓ) with hGv
  -- the integer data
  have hcap : ∀ e : Fin I.m, ∃ n : ℕ, (n : ℝ) = (I.upper e - I.lower e) * μv := by
    intro e
    obtain ⟨a, ha⟩ := onGrid_word (t := 120 * ℓ) hU (hu e)
    obtain ⟨b, hb'⟩ := onGrid_word (t := 120 * ℓ) hU (hl e)
    have h : ((a - b : ℤ) : ℝ) = (I.upper e - I.lower e) * μv := by
      push_cast [ha, hb']
      rw [hμv]
      push_cast
      ring
    have h0 : (0 : ℝ) ≤ ((a - b : ℤ) : ℝ) := by
      rw [h]
      exact mul_nonneg (by linarith [I.lower_lt_upper e]) hμR0.le
    have h1 : 0 ≤ a - b := by exact_mod_cast h0
    refine ⟨(a - b).toNat, ?_⟩
    rw [← h, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h1]
  have hco : ∀ e : Fin I.m, ∃ n : ℕ, (n : ℝ) = I.coeff e * U := by
    intro e
    obtain ⟨j, hj⟩ := hc e
    have h : (j : ℝ) = I.coeff e * U := by
      rw [hj]
      field_simp
    have h0 : (0 : ℝ) ≤ (j : ℝ) := by
      rw [h]
      exact mul_nonneg (I.coeff_pos e).le hUR0.le
    have h1 : 0 ≤ j := by exact_mod_cast h0
    refine ⟨j.toNat, ?_⟩
    rw [← h, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h1]
  choose capv hcapv using hcap
  choose cov hcov using hco
  choose lov hlov using fun e => onGrid_word (t := 120 * ℓ) hU (hl e)
  choose dev hdev using fun v => onGrid_word (t := 120 * ℓ) hU (onGrid_shifted hl hb v)
  set blocksL : List (List ℕ) :=
    List.ofFn (fun B : Fin F.K => List.ofFn (fun k => (V.member B k).val)) with hbl
  set dir : List (ℕ × ℕ) := List.ofFn (fun B : Fin F.K =>
    ((blocksL.take B.val).flatten.length, F.width B)) with hdir
  let static : Static :=
    (ArcRowsWords.sourceInput (Concrete.graphInput I.G),
      List.ofFn (fun e => (I.group e).val), List.ofFn cov, List.ofFn capv,
      List.ofFn (fun e => integerParts (lov e)), List.ofFn (fun v => integerParts (dev v)),
      dir, blocksL.flatten, cl, List.replicate I.J (0, 0))
  let params : Params :=
    (μv, U, bv, BlockFlow.Applications.Circuit.Precision.scale bv, Wv, Zv, 2 ^ Ws,
      2 ^ exitGridBits d.R, U, εn, δn, θv, Gv)
  have hread : ∀ {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n),
      Coordinates.read (List.ofFn f) i.val = f i := by
    intro α _ n f i
    rw [read_of_lt _ (by simp), List.getElem_ofFn]
  have hword : ∀ z : ℤ, Engine.FixedGrid.value μv (integerParts z) = (z : ℝ) / μv := by
    intro z
    unfold Engine.FixedGrid.value
    rw [← raw_integer, integer_integerParts]
  have hdirlen : dir.length = F.K := by simp [hdir]
  have hblocks : ∀ Bi : Fin F.K, blockGroups (baseCall static params) Bi.val =
      List.ofFn (fun k => (V.member Bi k).val) := by
    intro Bi
    have hd : Coordinates.read dir Bi.val =
        ((blocksL.take Bi.val).flatten.length, F.width Bi) := hread _ Bi
    have hlen : Bi.val < blocksL.length := by simp [hbl]
    have hB' : blocksL[Bi.val] = List.ofFn (fun k => (V.member Bi k).val) := by
      simp [hbl]
    change (List.range (Coordinates.read dir Bi.val).2).map
      (fun k => Coordinates.read blocksL.flatten ((Coordinates.read dir Bi.val).1 + k)) = _
    rw [hd]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < blocksL[Bi.val].length := by
        rw [hB']
        simpa using h2
      rw [List.getElem_map, List.getElem_range, read_flatten blocksL Bi.val i hlen hi]
      simp [hB']
  refine ⟨static, params, rfl, rfl, ?_, ?_⟩
  · refine
      { graph := ⟨Concrete.graphInput I.G, Concrete.graphInput_eq _, rfl⟩
        group_length := ?_
        group := fun e => hread _ e
        coeff_length := ?_
        coeff := fun e => ?_
        cap_length := ?_
        cap := fun e => ?_
        lower_length := ?_
        lower := fun e => ?_
        demand_length := ?_
        demand := fun v => ?_
        count := hdirlen
        blocks := hblocks
        collapse := hcl
        zeros := rfl }
    · exact List.length_ofFn
    · exact List.length_ofFn
    · rw [read_cast]
      change ((Coordinates.read (List.ofFn cov) e.val : ℕ) : ℝ) / (U : ℝ) = I.coeff e
      rw [hread, hcov]
      field_simp
    · exact List.length_ofFn
    · rw [read_cast]
      change ((Coordinates.read (List.ofFn capv) e.val : ℕ) : ℝ) / (μv : ℝ) = _
      rw [hread, hcapv]
      field_simp
    · exact List.length_ofFn
    · change Engine.FixedGrid.value μv (Coordinates.read (List.ofFn (fun e => integerParts (lov e))) e.val) = _
      rw [hread, hword, hlov, ← hμv]
      field_simp
    · exact List.length_ofFn
    · change Engine.FixedGrid.value μv (Coordinates.read (List.ofFn (fun v => integerParts (dev v))) v.val) = _
      rw [hread, hword, hdev, ← hμv]
      field_simp
  · have h20 : (θv : ℝ) * B ^ 20 = μv := by
      rw [hθv, hμR, hBℓ]
      push_cast
      rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      congr 2
      omega
    have hG : (Gv : ℝ) = 2 * μv * B ^ 20 := by
      rw [hGv, hBℓ, ← pow_mul, Nat.mul_comm ℓ]
      push_cast
      rfl
    refine
      { α_pos := hU
        grid := ?_
        bits_pos := Nat.succ_le_succ (Nat.zero_le _)
        scale := rfl
        precision := ?_
        width_low := le_max_left _ _
        width_high := ?_
        shift := Nat.le_ceil _
        inv_error := rfl
        U_pos := hU
        eps := hε
        delta := hδ
        margin_low := h20.ge
        margin_high := ?_
        cap_low := hG.ge
        cap_high := ?_ }
    · change B ^ 120 ≤ (μv : ℝ)
      rw [hμR]
      exact le_mul_of_one_le_left (by positivity) hUR
    · change κ * B ^ 161 ≤ (2 : ℝ) ^ bv
      refine (big _).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    · change (U : ℝ) * μv * B ^ 3 ≤ (2 : ℝ) ^ Wv
      exact (big _).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    · change (θv : ℝ) * (2 * B ^ 18) ≤ μv
      rw [← h20, show B ^ 20 = B ^ 2 * B ^ 18 by ring]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (by positivity)
      exact hB2.trans (le_self_pow₀ (by linarith) (by norm_num))
    · change (Gv : ℝ) ≤ μv * B ^ 21
      rw [hG, show B ^ 21 = B * B ^ 20 by ring,
        show (2 : ℝ) * μv * B ^ 20 = μv * (2 * B ^ 20) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB2 (by positivity))
        (by positivity)

end BlockFlow.Word.Exit

namespace BlockFlow.Word.Exit

open Engine Engine.Library Engine.FixedGrid Engine.GridBracket MachineKit.Control
open Formalgo Formalgo.Lib.IR
open BlockFlow BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.BinaryRounding
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval

variable {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]

/-! ## Correctness -/

section Correct

variable {I : BlockInstance} {d : Problem I} {τ : ℝ} {k : ℕ} {s : IpmState I}
  {E : Evaluator Store} {F : Family} {V : BlockView I F} {κ : ℝ} {W₀ : ℕ}
  {T H : ℕ → ℕ → ℕ} {store : Store} {x : Call}

theorem exit_store (E : Evaluator Store) (z : Store × Call) : (exitRun E z).1 = z.1 := rfl

theorem exit_flag (E : Evaluator Store) (z : Store × Call) :
    flag (exitRun E z).2 = 0 ∨ flag (exitRun E z).2 = 1 := by
  have ht : ∀ g c, testW z.2 g c = 0 ∨ testW z.2 g c = 1 := by
    intro g c
    unfold testW
    dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold flag exitRun verdict
  dsimp only
  split
  · split
    · exact ht _ _
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- Every acceptance returns a certified solution, on live points or not:
strictly feasible, and passing the price certificate. `p` are the prices of the
solved network; the reply lists them at the requested vertices. -/
theorem exit_sound (h : Ready d E F V κ W₀ T H store x)
    (hacc : flag (exitRun E (store, x)).2 = 1) :
    ∃ p : Fin I.n → ℝ,
      I.Certified d.ε d.δ (fun e => flowVal (exitRun E (store, x)).2 e.val) p ∧
      ∀ i (hi : i < (collapse x).length),
        ∃ hv : (collapse x)[i] < I.n,
          priceVal (exitRun E (store, x)).2 i = p ⟨(collapse x)[i], hv⟩ := by
  refine ⟨(outOf I x).price, certified_of_test h hacc, fun i hi => ?_⟩
  have hv : (collapse x)[i] < I.n := h.static.collapse _ (List.getElem_mem hi)
  refine ⟨hv, ?_⟩
  change Engine.FixedGrid.value (μ x) (Coordinates.read (priceOut x) i) =
    Engine.FixedGrid.value (μ x) (Coordinates.read (priceW x) (collapse x)[i])
  unfold priceOut
  rw [read_map _ _ hi, read_of_lt (collapse x) hi]

/-- A rejection supplies the invariant of the doubled stage, with the point kept
and the prices doubled. -/
theorem exit_failure (h : Live d τ k s E F V κ W₀ T H store x)
    (hk : k < (scheduleAt d τ).doublings) (hrej : flag (exitRun E (store, x)).2 = 0) :
    ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective (k + 1))
      (scheduleAt d τ).refinements
      (enterStage (scheduleAt d τ) (.objective (k + 1)) s.X (fun i => 2 * s.y i)) := by
  obtain ⟨input, hiff, hok, hgap⟩ := live_test h
  have hfail : d.δ < input.upper d.ε := by
    rw [← not_le]
    intro hle
    rw [hiff.mpr hle] at hrej
    exact absurd hrej (by decide)
  have htest := Problem.outward_testOK d h.blocks_le (outOf I x)
    (η := exitGridError d.R) (by unfold exitGridError; positivity) le_rfl input
  exact outward_double_inv
    (chosen_schedule_bounds_at d.feasible d.curvature d.edges d.data h.start d.eps_pos
      d.eps_le d.delta_pos)
    (stageFacts_at d.feasible d.curvature d.edges d.data h.start d.eps_pos d.eps_le
      d.delta_pos)
    h.active hk hok hgap htest hfail

/-- At the cap stage the test accepts. -/
theorem exit_accepts_at_cap (h : Live d τ k s E F V κ W₀ T H store x)
    (hk : k = (scheduleAt d τ).doublings) : flag (exitRun E (store, x)).2 = 1 := by
  obtain ⟨input, hiff, hok, hgap⟩ := live_test h
  have htest := Problem.outward_testOK d h.blocks_le (outOf I x)
    (η := exitGridError d.R) (by unfold exitGridError; positivity) le_rfl input
  have hs := h.active
  rw [hk] at hs
  exact hiff.mpr (outward_progress_at_cap
    (chosen_schedule_bounds_at d.feasible d.curvature d.edges d.data h.start d.eps_pos
      d.eps_le d.delta_pos) hs hok hgap htest)

end Correct

/-- Acceptance on the joined network certifies the original one: the lower
bounds are already restored, and prices are pulled back through `collapse`. -/
theorem exit_sound_restored {I₀ : BlockInstance} {f₀ : Fin I₀.m → ℝ}
    (hf₀ : I₀.StrictlyFeasible f₀) {d : Problem (I₀.join f₀)}
    {E : Evaluator Store} {F : Family}
    {V : BlockView (I₀.join f₀) F} {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ} {store : Store}
    {x : Call} (h : Ready d E F V κ W₀ T H store x)
    (hc : collapse x = List.ofFn (fun v : Fin I₀.n => (I₀.G.collapse v).val))
    (hacc : flag (exitRun E (store, x)).2 = 1) :
    I₀.Certified d.ε d.δ (fun e => flowVal (exitRun E (store, x)).2 e.val)
      (fun v => priceVal (exitRun E (store, x)).2 v.val) := by
  obtain ⟨p, hp, hpr⟩ := exit_sound h hacc
  have hr := BlockInstance.restore_certified hf₀
    (o := ⟨fun e => flowVal (exitRun E (store, x)).2 e.val, p⟩) hp
  have hprice : (fun v : Fin I₀.n => priceVal (exitRun E (store, x)).2 v.val) =
      p ∘ I₀.G.collapse := by
    funext v
    have hi : v.val < (collapse x).length := by rw [hc, List.length_ofFn]; exact v.isLt
    obtain ⟨hv, he⟩ := hpr v.val hi
    rw [he]
    apply congrArg p
    apply Fin.ext
    change (collapse x)[v.val] = (I₀.G.collapse v).val
    simp [hc]
  rw [hprice]
  exact hr

/-! ## The region computes `exitRun` -/

theorem map_read_range {α β : Type} [Inhabited α] (f : α → β) (xs : List α) :
    (List.range xs.length).map (fun i => f (Coordinates.read xs i)) = xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi : i < xs.length := by simpa using h
    simp [read_of_lt xs hi]

theorem shiftedS_eq (x : Call) : Region.shiftedS x = shiftedW x := by
  have hb : Region.blendS x = blendW x := by
    unfold Region.blendS Region.capPS blendW
    rw [show (List.range (Region.capC x).length).map
      (Pass.capEntry (Region.capC x)) = (capNum x).map (fun c => (c, 0)) from
        map_read_range (fun c => (c, 0)) (capNum x)]
    rfl
  have hd : Region.demandCopyS x = demandNum x := by
    exact (map_read_range (fun p => p) (demandNum x)).trans (List.map_id' _)
  unfold Region.shiftedS shiftedW Region.corrS Region.routeIn Region.rcapS Region.resS
  rw [hd, hb]
  rfl

theorem fold_flag (P : ℕ → Prop) [DecidablePred P] (n b : ℕ) :
    (List.range n).foldl (fun bad e => if P e then bad else 1) b = 0 ↔
      b = 0 ∧ ∀ e < n, P e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : P n
    · rw [if_pos h, ih]
      refine and_congr_right fun _ => ⟨fun a e he => ?_, fun a e he => a e (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact a e he
      · exact h
    · rw [if_neg h]
      have one : (List.range n).foldl (fun bad e => if P e then bad else 1) 1 = 1 := by
        clear ih h
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.foldl_append, ih]
          simp
      refine ⟨fun c => ?_, fun c => absurd (c.2 n (Nat.lt_succ_self n)) h⟩
      exact absurd c (by omega)

theorem balanceS_eq (x : Call) : Region.accS x = balanceW x := by
  unfold Region.accS balanceW Region.mC Region.graphC
  have h0 : Region.zeroS x = List.replicate (graph x).1 (0, 0) := by
    unfold Region.zeroS Region.nC
    change (List.range (graph x).1).map (fun _ => ((0, 0) : Parts)) = _
    rw [List.map_const', List.length_range]
  rw [h0, shiftedS_eq]
  refine List.foldl_ext _ _ _ (fun acc e _ => ?_)
  unfold Pass.balanceStep
  dsimp only
  simp only [Coordinates.read, List.getD_eq_getElem?_getD]
  rfl

theorem badS_iff (x : Call) : Region.badS x = 0 ↔ feasibleOK x = true := by
  have hm : Region.marginS x = 0 ↔ marginOK x = true := by
    unfold Region.marginS
    rw [show Pass.marginStep (Region.marginIn x) = fun bad e =>
      if (θ x : ℤ) ≤ integer (Coordinates.read (shiftedW x) e) ∧
        integer (Coordinates.read (shiftedW x) e) + θ x ≤ Coordinates.read (capNum x) e
      then bad else 1 from ?_, fold_flag]
    · unfold marginOK Region.mC
      simp only [true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      rfl
    · funext bad e
      unfold Pass.marginStep Region.marginIn
      dsimp only
      rw [shiftedS_eq]
      refine if_congr ?_ rfl rfl
      change θ x + (Coordinates.read (shiftedW x) e).2 ≤ (Coordinates.read (shiftedW x) e).1 ∧
        (Coordinates.read (shiftedW x) e).1 + θ x ≤
          Coordinates.read (capNum x) e + (Coordinates.read (shiftedW x) e).2 ↔ _
      unfold integer
      omega
  have hc : Region.badS x = 0 ↔ Region.marginS x = 0 ∧ balanceOK x = true := by
    unfold Region.badS
    rw [show Pass.compareStep (Region.nC x, Region.accS x, Region.demandC x) = fun bad v =>
      if integer (Coordinates.read (balanceW x) v) = integer (Coordinates.read (demandNum x) v)
      then bad else 1 from ?_, fold_flag]
    · unfold balanceOK Region.nC
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      rfl
    · funext bad v
      unfold Pass.compareStep
      dsimp only
      rw [balanceS_eq]
      refine if_congr ?_ rfl rfl
      change (Coordinates.read (balanceW x) v).1 + (Coordinates.read (demandNum x) v).2 =
        (Coordinates.read (demandNum x) v).1 + (Coordinates.read (balanceW x) v).2 ↔ _
      unfold integer
      omega
  rw [hc, hm]
  unfold feasibleOK
  rw [Bool.and_eq_true]

theorem loadS_eq (x : Call) : Region.loadS x = loadW x := by
  have h0 : Region.loadInit x = zeros x :=
    (map_read_range (fun p => p) (zeros x)).trans (List.map_id' _)
  unfold Region.loadS loadW
  rw [h0]
  refine List.foldl_ext _ _ _ (fun acc e _ => ?_)
  unfold Pass.loadStep
  dsimp only
  rw [shiftedS_eq]
  rfl

theorem request_eq (x : Call) (B : ℕ) : Region.request (Region.envS x) B = request x B := by
  unfold Region.request request localPoint blockGroups
  rw [List.map_map]
  refine congrArg (fun l => (B, bits x, S x, width x, l)) ?_
  refine List.map_congr_left (fun k _ => ?_)
  change (Coordinates.read (Region.loadS x) _, _) = _
  rw [loadS_eq]
  rfl

theorem table_read (Z d : ℕ) :
    let t := (List.range (Pass.add2 (Nat.log2 Z))).foldl (Pass.tableStep (Pass.add2 (Nat.log2 Z), Z))
      ((List.range (Pass.add2 (Nat.log2 Z))).map (Pass.tableEntry (Pass.add2 (Nat.log2 Z), Z)))
    Coordinates.read t (min d (t.length - 1)) = min (2 ^ d) Z := by
  intro t
  set N := Pass.add2 (Nat.log2 Z) with hN
  have hfold : ∀ k, k < N →
      let u := (List.range k).foldl (Pass.tableStep (N, Z))
        ((List.range N).map (Pass.tableEntry (N, Z)))
      u.length = N ∧ ∀ i ≤ k, Coordinates.read u i = min (2 ^ i) Z := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨by simp, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simp only [List.range_zero, List.foldl_nil, pow_zero]
      exact read_map_range _ hk
    | succ k ih =>
      intro hk u
      obtain ⟨hl, hr⟩ := ih (by omega)
      set v := (List.range k).foldl (Pass.tableStep (N, Z))
        ((List.range N).map (Pass.tableEntry (N, Z))) with hv
      have hu : u = v.set (k + 1) (min (2 * Coordinates.read v k) Z) := by
        simp only [u, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hv]
        rfl
      refine ⟨by rw [hu, List.length_set, hl], fun i hi => ?_⟩
      rw [hu, read_set _ _ _ _ (by rw [hl]; omega)]
      split_ifs with h
      · subst h
        rw [hr k le_rfl, pow_succ]
        omega
      · exact hr i (by omega)
  have hN2 : N = Nat.log2 Z + 2 := hN
  have hlast : t.length = N ∧ ∀ i ≤ N - 1, Coordinates.read t i = min (2 ^ i) Z := by
    obtain ⟨hl, hr⟩ := hfold (N - 1) (by omega)
    set v := (List.range (N - 1)).foldl (Pass.tableStep (N, Z))
      ((List.range N).map (Pass.tableEntry (N, Z))) with hv
    have ht : t = v.set (N - 1 + 1) (min (2 * Coordinates.read v (N - 1)) Z) := by
      have : List.range N = List.range (N - 1) ++ [N - 1] := by
        have := List.range_succ (n := N - 1)
        rwa [show (N - 1).succ = N by omega] at this
      change (List.range N).foldl _ _ = _
      conv_lhs => arg 3; rw [this]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hv]
      rfl
    rw [List.set_eq_of_length_le (by omega)] at ht
    rw [ht]
    exact ⟨hl, hr⟩
  obtain ⟨hl, hr⟩ := hlast
  rw [hl, hr _ (Nat.min_le_right _ _)]
  have hbig : Z < 2 ^ (N - 1) := by
    rw [show N - 1 = Nat.log2 Z + 1 by omega]
    exact Nat.lt_log2_self
  rcases le_total d (N - 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right hbig.le,
      min_eq_right (hbig.le.trans (Nat.pow_le_pow_right (by decide) h))]

theorem fixW_eq (x : Call) (w : Words) :
    Pass.fixW (S x) (μ x) (Region.tableS x) w = fixedMag (S x) (μ x) (Z x) w := by
  unfold Pass.fixW fixedMag
  have h := table_read (Z x) ((w.1.1 - w.1.2) + (w.1.2 - w.1.1))
  dsimp only at h ⊢
  rw [show Coordinates.read (Region.tableS x) (min ((w.1.1 - w.1.2) + (w.1.2 - w.1.1))
    ((Region.tableS x).length - 1)) = min (2 ^ ((w.1.1 - w.1.2) + (w.1.2 - w.1.1))) (Z x)
    from h]
  unfold integer
  by_cases hs : w.1.2 ≤ w.1.1
  · rw [if_pos hs, if_pos (by omega),
      show (w.1.1 - w.1.2) + (w.1.2 - w.1.1) = ((w.1.1 : ℤ) - w.1.2).toNat by omega]
  · rw [if_neg hs, if_neg (by omega),
      show (w.1.1 - w.1.2) + (w.1.2 - w.1.1) = (-((w.1.1 : ℤ) - w.1.2)).toNat by omega]

/-- The bank update of one block in the source. -/
def bankStep (x : Call) (as : List Eval.Answer) (bank : List Parts) (B : ℕ) : List Parts :=
  let gs := blockGroups x B
  let a := as.getD B default
  (List.range gs.length).foldl (fun bank k =>
    bank.set (Coordinates.read gs k)
      (fixedSigned (S x) (μ x) (Z x) (a.2.getD k default))) bank

theorem nextBank_eq [Loader Store] [MachineKit.Control.Layout.MetricBound Store] (E : Evaluator Store) (s : Store) (x : Call) (B : ℕ) (bank : List Parts)
    (hB : B < blockCount x) :
    Region.nextBank (Region.envS x) B (Region.answer E s (Region.envS x) B) bank =
      bankStep x (answers E s x) bank B := by
  have ha : (answers E s x).getD B default = Region.answer E s (Region.envS x) B := by
    unfold answers Region.answer
    rw [request_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hB]
    rfl
  have hlen : (blockGroups x B).length = (Coordinates.read (directory x) B).2 := by
    simp [blockGroups]
  unfold bankStep Region.nextBank
  dsimp only
  rw [ha, hlen]
  refine List.foldl_ext _ _ _ (fun b k hk => ?_)
  have hk' : k < (Coordinates.read (directory x) B).2 := List.mem_range.mp hk
  unfold Pass.scatterStep
  dsimp only
  have h1 : Coordinates.read (blockGroups x B) k =
      Coordinates.read (members x) ((Coordinates.read (directory x) B).1 + k) := by
    unfold blockGroups
    exact read_map_range _ hk'
  rw [h1]
  change b.set _ (if _ then (Pass.fixW (S x) (μ x) (Region.tableS x) _, 0)
    else (0, Pass.fixW (S x) (μ x) (Region.tableS x) _)) = _
  rw [fixW_eq]
  unfold fixedSigned
  rw [List.getD_eq_getElem?_getD]
  rfl

theorem loop_values [Loader Store] [MachineKit.Control.Layout.MetricBound Store] (E : Evaluator Store) (s : Store) (x : Call) (k : ℕ) (hk : k ≤ blockCount x) :
    let y := (Region.step E)^[k] (Region.startS x s)
    y.2.2.1 = ((List.range k).map (fun B => fixedMag (S x) (μ x) (Z x)
        (E.run (s, request x B)).2.1)).sum ∧
      y.2.2.2.1 = (List.range k).foldl (bankStep x (answers E s x)) (zeros x) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro y
    obtain ⟨h1, h2⟩ := ih (by omega)
    set z := (Region.step E)^[k] (Region.startS x s) with hz
    have hy : y = Region.step E z := Function.iterate_succ_apply' _ _ _
    obtain ⟨hi, he, hs⟩ := Region.iterate_step E k (Region.startS x s)
    rw [← hz] at hi he hs
    change z.2.1 = 0 + k at hi
    change z.2.2.2.2.1 = Region.envS x at he
    change z.2.2.2.2.2 = s at hs
    rw [Nat.zero_add] at hi
    have hc : y.2.2.1 = z.2.2.1 + Pass.fixW (S x) (μ x) (Region.tableS x)
        (Region.answer E s (Region.envS x) k).1 := by
      rw [hy]
      unfold Region.step
      dsimp only
      rw [hi, he, hs]
      rfl
    have hb : y.2.2.2.1 = Region.nextBank (Region.envS x) k
        (Region.answer E s (Region.envS x) k) z.2.2.2.1 := by
      rw [hy]
      unfold Region.step
      dsimp only
      rw [hi, he, hs]
    constructor
    · rw [hc, h1, fixW_eq, List.range_succ, List.map_append, List.sum_append]
      unfold Region.answer
      rw [request_eq]
      simp
    · rw [hb, h2, nextBank_eq E s x k _ (by omega), List.range_succ, List.foldl_append]
      rfl

theorem testAct_eq (x : Call) (g : Parts) (cost : ℕ) :
    Pass.testAct (g, cost, costCap x, α x, μ x, Einv x, edges x, blockCount x, U x, εNum x,
      δNum x) = if cost ≤ costCap x then testW x g cost else 0 := by
  have key : ∀ (a b : ℕ) (c d : ℤ) [Decidable (c ≤ d)], (a ≤ b ↔ c ≤ d) →
      (if a ≤ b then 1 else 0 : ℕ) = if c ≤ d then 1 else 0 :=
    fun a b c d _ h => if_congr h rfl rfl
  unfold Pass.testAct testW
  dsimp only
  refine if_congr Iff.rfl (key _ _ _ _ ?_) rfl
  unfold integer
  rw [← Int.ofNat_le]
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

theorem flagS_eq [Loader Store] [MachineKit.Control.Layout.MetricBound Store] (E : Evaluator Store) (s : Store) (x : Call) :
    Region.flagS E x s = verdict E s x := by
  have hK : Region.countS x = blockCount x := rfl
  have hend : Region.endS E x s = (Region.step E)^[blockCount x] (Region.startS x s) := rfl
  obtain ⟨hc, hb⟩ := loop_values E s x (blockCount x) le_rfl
  rw [← hend] at hc hb
  have hcost : (Region.endS E x s).2.2.1 = costSum x (answers E s x) := by
    rw [hc]
    unfold costSum answers
    rw [List.map_map]
    rfl
  have hbank : (Region.endS E x s).2.2.2.1 = gradBank x (answers E s x) := hb
  have hgap : Region.gapS E x s = gapSum x (gradBank x (answers E s x)) := by
    unfold Region.gapS gapSum
    refine List.foldl_ext _ _ _ (fun acc e _ => ?_)
    unfold Pass.gapStep Region.gapIn gapW reducedW
    dsimp only
    rw [hbank, shiftedS_eq]
    simp only [Coordinates.read, List.getD_eq_getElem?_getD]
    rfl
  unfold Region.flagS verdict
  rw [hcost, hgap]
  exact testAct_eq x _ _

theorem region_run [Loader Store] [MachineKit.Control.Layout.MetricBound Store] (E : Evaluator Store)
    (z : Store × Call) :
    Region.postF E (Region.fn (Region.checkedRegion E) (Region.preF E z)) = exitRun E z := by
  obtain ⟨s, x⟩ := z
  have hcheck : Region.fn (Region.checkedRegion E) (Region.preF E (s, x)) =
      (if feasibleOK x then verdict E s x else 0,
        (lowerNum x, shiftedW x, collapse x, priceW x, μ x, s)) := by
    rw [Region.pre_eq]
    change (if Region.badS x = 0 then Region.verdictF E (Region.badS x, Region.liveS s x)
      else Region.fn (Region.opq (Region.skipRegion E)) (Region.badS x, Region.liveS s x)) = _
    by_cases h : feasibleOK x = true
    · rw [if_pos ((badS_iff x).mpr h), if_pos h, Region.verdict_eq, flagS_eq, shiftedS_eq]
      rfl
    · rw [if_neg (fun e => h ((badS_iff x).mp e)), if_neg h]
      change (0, (Region.lowerC x, Region.shiftedS x, Region.collapseC x, Region.priceS x,
        Region.μC x, s)) = _
      rw [shiftedS_eq]
      rfl
  rw [hcheck, Region.post_eq]
  unfold exitRun
  dsimp only
  rw [show (List.range (collapse x).length).map (Pass.gatherEntry (collapse x, priceW x)) =
    priceOut x from map_read_range (fun v => Coordinates.read (priceW x) v) (collapse x)]
  rfl

/-! ## Cost and width -/

set_option maxRecDepth 8192 in
-- The composed region nests one term per stage.
/-- One compiled region computes `exitRun E`, with the stated work on every
point of the right shape. The region and `A` are fixed before the input. The two
instances on the evaluator store are needed to compose regions around the
evaluator calls; `CircuitStore` has them. -/
theorem exit_region [Loader Store] [Layout.MetricBound Store] (E : Evaluator Store) :
    ∃ (X : VerifiedRegion (exitRun E)) (A : ℕ),
      ∀ (I : BlockInstance) (d : Problem I)
        (F : Family) (V : BlockView I F) (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ)
        (store : Store) (x : Call), Ready d E F V κ W₀ T H store x →
        X.plan.cost (store, x) ≤ exitWork A T x := by
  refine ⟨(Region.exitRegion E).congr (fun z => region_run E z), 3000, ?_⟩
  intro I d F V κ W₀ T H store x h
  obtain ⟨g, -, hg⟩ := h.static.graph
  obtain ⟨hn, hm⟩ := graph_sizes h.static
  have hK : Region.countS x = F.K := h.static.count
  have hJ : (zeros x).length = I.J := by
    rw [h.static.zeros, List.length_replicate]
  have hwidth : ∑ j ∈ Finset.range (Region.countS x),
      (Coordinates.read (Region.dirC x) j).2 ≤ I.J := by
    rw [hK, ← Fin.sum_univ_eq_sum_range (fun j => (Coordinates.read (Region.dirC x) j).2)]
    have hw : ∀ B : Fin F.K, (Coordinates.read (Region.dirC x) B.val).2 = F.width B := by
      intro B
      rw [← blockGroups_length h B]
      simp [blockGroups, directory, Region.dirC]
    have hinj : Function.Injective (fun p : (B : Fin F.K) × Fin (F.width B) =>
        V.member p.1 p.2) := by
      rintro ⟨B, k⟩ ⟨B', k'⟩ hkk
      have h1 : I.block (V.member B k) = Fin.cast V.count B := (V.covers B _).mpr ⟨k, rfl⟩
      have h2 : I.block (V.member B' k') = Fin.cast V.count B' :=
        (V.covers B' _).mpr ⟨k', rfl⟩
      dsimp only at hkk
      rw [hkk, h2] at h1
      obtain rfl : B' = B := Fin.cast_injective _ h1
      obtain rfl := V.injective B' hkk
      rfl
    have := Fintype.card_le_of_injective _ hinj
    simpa [hw] using this
  have hT : Region.badS x = 0 → ∀ j < Region.countS x,
      E.region.plan.cost (store, Region.request (Region.envS x) j) ≤
        T (width x) (bits x) := by
    intro hb j hj
    rw [request_eq]
    exact (eval_call h ((badS_iff x).mp hb) ⟨j, hK ▸ hj⟩).1
  have hcost := Region.exit_cost_raw E store x (T (width x) (bits x))
    (h.static.cap_length.trans hm.symm) (h.static.demand_length.trans hn.symm)
    (h.shaped.price_length.trans hn.symm) (h.static.lower_length.trans hm.symm) hT
  have hforest := Region.forest_work_le g (Region.forestIn x) hg
    (show (Region.wtsS x).length = I.m by
      simp only [Region.wtsS, List.length_map, List.length_range]
      exact hm)
  change (Region.exitRegion E).plan.cost (store, x) ≤ _
  refine hcost.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  change BlockFlow.Impl.Fair.ForestWords.Maximum.work (Region.forestIn x) +
      (7 * (∑ j ∈ Finset.range (Region.countS x), (Coordinates.read (Region.dirC x) j).2) +
          Region.countS x * 26 + Region.countS x * T (width x) (bits x)) +
      100 * ((graph x).1 + edges x + (zeros x).length + (collapse x).length +
        Nat.log2 (Z x) + 3) ≤ _
  change BlockFlow.Impl.Fair.ForestWords.Maximum.work (Region.forestIn x) ≤
    800 * (I.n + I.m + 1) * (I.n.log2 + I.m.log2 + (sortCap x).log2 + 3) at hforest
  have hK' : blockCount x = F.K := h.static.count
  unfold exitWork
  rw [hn, hm, hJ, hK', hK]
  rw [hK] at hwidth
  set N := I.n + I.m + I.J + F.K + (collapse x).length + 1 with hN
  set M := (sortCap x).log2 + I.n.log2 + I.m.log2 + (Z x).log2 + bits x + width x + 1 with hM
  have h1 : 800 * (I.n + I.m + 1) * (I.n.log2 + I.m.log2 + (sortCap x).log2 + 3) ≤
      800 * N * (3 * M) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hNM : N ≤ N * M := Nat.le_mul_of_pos_right _ (by omega)
  have hMN : M ≤ N * M := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : 800 * N * (3 * M) = 2400 * (N * M) := by ring
  have e2 : 3000 * N * M = 3000 * (N * M) := by ring
  omega

/-- Returned numerators stay polynomial in the input words. -/
theorem exit_width {I : BlockInstance} {d : Problem I} {τ : ℝ} {k : ℕ} {s : IpmState I}
    {E : Evaluator Store} {F : Family} {V : BlockView I F} {κ : ℝ} {W₀ : ℕ}
    {T H : ℕ → ℕ → ℕ} {store : Store} {x : Call} {M : ℕ}
    (h : Live d τ k s E F V κ W₀ T H store x) (hM : Sized M x) :
    let y := (exitRun E (store, x)).2
    y.2.1.length = I.m ∧ y.2.2.1.length = (collapse x).length ∧ y.2.2.2 = μ x ∧
      (∀ p ∈ y.2.1, magnitude p ≤ 2 * M) ∧
      ∀ p ∈ y.2.2.1, magnitude p ≤ 2 * M ^ 3 + 1 := by
  dsimp only
  have hr := h.ready
  have hμ : (0 : ℝ) < μ x := by exact_mod_cast mu_pos hr
  obtain ⟨root, input, T₀, hT, hout⟩ := live_exit h
  obtain ⟨_, hmargin, _⟩ := Problem.grid_exit_correct d h.start h.active input T₀ hT
  rw [hout] at hmargin
  have hflowLen : (flowOut x).length = I.m := by
    simp [flowOut, ForestWords.Add.output, hr.static.lower_length]
  refine ⟨hflowLen, by simp [exitRun, priceOut], rfl, ?_, ?_⟩
  · intro p hp
    change p ∈ flowOut x at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    let e : Fin I.m := ⟨i, hflowLen ▸ hi⟩
    have hread : Coordinates.read (flowOut x) i = (flowOut x)[i] := read_of_lt _ hi
    have hadd : Coordinates.read (flowOut x) i =
        add (Coordinates.read (lowerNum x) i) (Coordinates.read (shiftedW x) i) := by
      unfold flowOut ForestWords.Add.output
      rw [read_map_range _ (by rw [hr.static.lower_length]; exact e.isLt)]
      rfl
    rw [← hread, hadd]
    have hc := canonical_add (Coordinates.read (lowerNum x) i) (Coordinates.read (shiftedW x) i)
    have key : (magnitude (add (Coordinates.read (lowerNum x) i)
        (Coordinates.read (shiftedW x) i)) : ℝ) ≤ 2 * M := by
      rw [magnitude_of_canonical hc, raw_add]
      have hlow : |raw (Coordinates.read (lowerNum x) i)| ≤ M := by
        have hmem : Coordinates.read (lowerNum x) i ∈ lowerNum x := by
          have hl : i < (lowerNum x).length := by rw [hr.static.lower_length]; exact e.isLt
          rw [read_of_lt _ hl]
          exact List.getElem_mem hl
        have h1 := hM.lower _ hmem
        have h2 : |raw (Coordinates.read (lowerNum x) i)| ≤
            (magnitude (Coordinates.read (lowerNum x) i) : ℝ) := by
          unfold raw magnitude
          push_cast
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Coordinates.read (lowerNum x) i).1,
            Nat.cast_nonneg (α := ℝ) (Coordinates.read (lowerNum x) i).2]
        exact h2.trans (by exact_mod_cast h1)
      have hsh : |raw (Coordinates.read (shiftedW x) i)| ≤ M := by
        have h1 := hmargin e
        have hf : (outOf I x).flow e = I.lower e + (sh x i : ℝ) / μ x := flow_read hr e
        rw [hf] at h1
        have hθ : 0 ≤ exitMargin d.R := by
          unfold exitMargin exitScale dyadicScale
          positivity
        have hcap : ((Coordinates.read (capNum x) i : ℕ) : ℝ) / μ x = I.upper e - I.lower e :=
          cap_read hr e
        have h0 : (0 : ℝ) ≤ sh x i := by
          have : (0 : ℝ) / μ x ≤ (sh x i : ℝ) / μ x := by
            rw [zero_div]
            linarith [h1.1]
          exact (div_le_div_iff_of_pos_right hμ).mp this
        have h2 : (sh x i : ℝ) ≤ (Coordinates.read (capNum x) i : ℕ) := by
          have : (sh x i : ℝ) / μ x ≤ ((Coordinates.read (capNum x) i : ℕ) : ℝ) / μ x := by
            rw [hcap]
            linarith [h1.2]
          exact (div_le_div_iff_of_pos_right hμ).mp this
        have h3 : Coordinates.read (capNum x) i ≤ M := by
          apply hM.cap
          have hl : i < (capNum x).length := by rw [hr.static.cap_length]; exact e.isLt
          rw [read_of_lt _ hl]
          exact List.getElem_mem hl
        have h4 : raw (Coordinates.read (shiftedW x) i) = (sh x i : ℝ) := by
          rw [sh, raw_integer]
        rw [h4, abs_of_nonneg h0]
        exact h2.trans (by exact_mod_cast h3)
      have := abs_add_le (raw (Coordinates.read (lowerNum x) i))
        (raw (Coordinates.read (shiftedW x) i))
      linarith
    exact_mod_cast key
  · intro p hp
    change p ∈ priceOut x at hp
    unfold priceOut at hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hvn : v < I.n := hr.static.collapse v hv
    have hlen : v < (yBal x).length := by rw [hr.shaped.price_length]; exact hvn
    have hread : Coordinates.read (priceW x) v =
        ExitWords.priceEntry ((Sg x, μ x, τNum x, τDen x, Exit.root x), yBal x) v := by
      unfold priceW ExitWords.priceOutput
      exact read_map_range _ hlen
    rw [hread]
    unfold ExitWords.priceEntry
    dsimp only
    have hpart : ∀ u < (yBal x).length, |integer (Coordinates.read (yBal x) u)| ≤ (M : ℤ) := by
      intro u hu
      have hmem : Coordinates.read (yBal x) u ∈ yBal x := by
        rw [read_of_lt _ hu]
        exact List.getElem_mem hu
      obtain ⟨h1, h2⟩ := hM.price _ hmem
      unfold integer
      rw [abs_le]
      omega
    have hy := hpart v hlen
    have hroot := hpart (Exit.root x) (by rw [hr.shaped.price_length]; exact hr.shaped.root)
    set z := scale (μ x * τDen x)
      (sub (Coordinates.read (yBal x) v) (Coordinates.read (yBal x) (Exit.root x))) with hz
    set D := Sg x * τNum x
    have hzv : |integer z| ≤ 2 * (M : ℤ) ^ 3 := by
      rw [hz, integer_scale, integer_sub, abs_mul]
      have h1 : |((μ x * τDen x : ℕ) : ℤ)| ≤ (M : ℤ) * M := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast Nat.mul_le_mul hM.grid hM.tau
      have h2 : |integer (Coordinates.read (yBal x) v) -
          integer (Coordinates.read (yBal x) (Exit.root x))| ≤ 2 * (M : ℤ) :=
        (abs_sub _ _).trans (by omega)
      calc _ ≤ ((M : ℤ) * M) * (2 * M) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hfl : |integer (floorParts z D)| ≤ |integer z| := by
      rw [integer_floorParts]
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · simp [h0]
      · have hD : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast h0
        have h1 := Int.ediv_add_emod (integer z) D
        have h2 := Int.emod_nonneg (integer z) (show (D : ℤ) ≠ 0 by omega)
        have h3 := Int.emod_lt_of_pos (integer z) (show (0 : ℤ) < D by omega)
        set q := integer z / (D : ℤ)
        rcases le_total 0 (integer z) with hs | hs
        · have hq : 0 ≤ q := Int.ediv_nonneg hs (by omega)
          have := mul_le_mul_of_nonneg_right hD hq
          rw [abs_of_nonneg hq, abs_of_nonneg hs]
          omega
        · have hq : q ≤ 0 := by
            by_contra hc
            have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by omega)
              (show (0 : ℤ) ≤ D by omega)
            omega
          have h4 : integer z ≤ q := by
            by_contra hc
            have h5 := mul_le_mul_of_nonneg_right hD (show 0 ≤ -q by omega)
            have h6 : (D : ℤ) * (q + 1) ≤ (D : ℤ) * integer z :=
              mul_le_mul_of_nonneg_left (by omega) (by omega)
            have h7 : (D : ℤ) * integer z ≤ 1 * integer z :=
              mul_le_mul_of_nonpos_right hD hs
            rw [mul_add, mul_one] at h6
            omega
          rw [abs_of_nonpos hq, abs_of_nonpos hs]
          omega
    have hcan := floorParts_canonical z D
    have hmag : (magnitude (floorParts z D) : ℤ) = |integer (floorParts z D)| := by
      unfold magnitude integer
      rcases hcan with h | h
      · simp [h]
      · simp [h]
    have := hmag.le.trans (hfl.trans hzv)
    have hfin : magnitude (floorParts z D) ≤ 2 * M ^ 3 := by exact_mod_cast this
    omega

/-! ## The premises are satisfiable -/

/-- For data on a common grid `1 / U` and any active state stored on a point
grid, static words and scales exist that make the call live. -/
theorem exit_live_exists {I : BlockInstance} (d : Problem I) {τ : ℝ}
    (hτ : StartTau I d.f0 d.L d.R τ) {k : ℕ} {s : IpmState I}
    (hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s)
    (hK : (I.K : ℝ) ≤ dyadicScale d.R)
    {E : Evaluator Store} {F : Family} (V : BlockView I F) {κ : ℝ} {W₀ : ℕ}
    {T H : ℕ → ℕ → ℕ} {store : Store} (hE : Implements E F store κ W₀ T H)
    (U εn δn : ℕ) (hU : 0 < U) (hε : d.ε = (εn : ℝ) / U) (hδ : d.δ = (δn : ℝ) / U)
    (hl : ∀ e, OnGrid U (I.lower e)) (hu : ∀ e, OnGrid U (I.upper e))
    (hc : ∀ e, OnGrid U (I.coeff e)) (hb : ∀ v, OnGrid U (I.demand v))
    (Sg τn τd : ℕ) (hSg : 0 < Sg) (hτd : 0 < τd) (htau : s.st.tau = (τn : ℝ) / τd)
    (flow slack : List ℕ) (ys : List Parts) (root : Fin I.n)
    (hfl : flow.length = I.m) (hsl : slack.length = I.m) (hyl : ys.length = I.n)
    (hf : ∀ e : Fin I.m, I.flowOf s.X e = point Sg (Coordinates.read flow e.val))
    (hsk : ∀ e : Fin I.m, I.slackOf s.X e = point Sg (Coordinates.read slack e.val))
    (hy : ∀ v : Fin I.n, s.y (.inl v) = value Sg (Coordinates.read ys v.val))
    (cl : List ℕ) (hcl : ∀ v ∈ cl, v < I.n) :
    ∃ x : Call, x.2.2 = ((Sg, τn, τd, root.val), (flow, slack, ys)) ∧ collapse x = cl ∧
      Live d τ k s E F V κ W₀ T H store x := by
  set Ws := ((List.finRange I.m).map (fun e =>
    Coordinates.read flow e.val + Coordinates.read slack e.val)).sum with hWs
  obtain ⟨static, params, hcol, hsort, hrep, hsc⟩ :=
    exists_words d V hE U εn δn hU hε hδ hl hu hc hb Ws cl hcl
  refine ⟨(static, params, (Sg, τn, τd, root.val), (flow, slack, ys)), rfl, hcol, ?_⟩
  refine ⟨hτ, hs, hK, hE,
    ⟨hrep.graph, hrep.group_length, hrep.group, hrep.coeff_length, hrep.coeff,
      hrep.cap_length, hrep.cap, hrep.lower_length, hrep.lower, hrep.demand_length,
      hrep.demand, hrep.count, hrep.blocks, hrep.collapse, hrep.zeros⟩,
    ⟨hsc.α_pos, hsc.grid, hsc.bits_pos, hsc.scale, hsc.precision, hsc.width_low,
      hsc.width_high, hsc.shift, hsc.inv_error, hsc.U_pos, hsc.eps, hsc.delta,
      hsc.margin_low, hsc.margin_high, hsc.cap_low, hsc.cap_high⟩,
    ⟨hSg, hτd, htau, root.isLt, hfl, hsl, hyl, hf, hsk, hy, Ws, hsort, fun e => ?_⟩⟩
  change Coordinates.read flow e.val + Coordinates.read slack e.val ≤ 2 ^ Ws
  refine le_trans ?_ Nat.lt_two_pow_self.le
  rw [hWs]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)

/-! ## WP2's exit callback -/

variable {I : BlockInstance}

section Adapter

variable {d : Problem I} {τ : ℝ} {E : Evaluator Store} {F : Family} {V : BlockView I F}
  {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ} {store : Store} {static : Static} {params : Params}
  {C S A : ℕ}

theorem Cert.solved {out : ExitResult I} (h : Cert d out) : Solved d out := by
  have hf : I.Feasible out.flow := h.1.feasible
  have hpos : ∀ j, 0 < I.load out.flow j := fun j => h.1.positive j
  exact ⟨hf, objective_le_of_certificate I (costGrad I.totalCost) out.flow out.price d.ε d.δ
    d.eps_pos.le h.2 h.1.2
    (subgradient_at_positive (hasCostGrad_of_curv d.curvature) hpos) ⟨out.flow, hf⟩⟩

/-- The controller's call is ready: fixed words and a point of the right shape. -/
theorem Fixed.ready (h : Fixed d E F V κ W₀ T H store static params S)
    (p : PointData I.n I.m I.J) (st : BlockStage I.m I.J) :
    Ready d E F V κ W₀ T H store (mkCall static params S p st) := by
  have hm : 0 < I.m := by
    have := d.edges
    exact_mod_cast (lt_of_lt_of_le one_pos this : (0 : ℝ) < I.m)
  have hn : 0 < I.n := Fin.pos (I.G.tail ⟨0, hm⟩)
  refine ⟨h.blocks_le, h.eval,
    ⟨h.rep.graph, h.rep.group_length, h.rep.group, h.rep.coeff_length, h.rep.coeff,
      h.rep.cap_length, h.rep.cap, h.rep.lower_length, h.rep.lower, h.rep.demand_length,
      h.rep.demand, h.rep.count, h.rep.blocks, h.rep.collapse, h.rep.zeros⟩,
    ⟨h.scales.α_pos, h.scales.grid, h.scales.bits_pos, h.scales.scale, h.scales.precision,
      h.scales.width_low, h.scales.width_high, h.scales.shift, h.scales.inv_error,
      h.scales.U_pos, h.scales.eps, h.scales.delta, h.scales.margin_low, h.scales.margin_high,
      h.scales.cap_low, h.scales.cap_high⟩,
    ⟨hn, p.flow.length_toList, p.slack.length_toList, p.yBal.length_toList⟩⟩

/-- A live controller cursor gives a live exit call. -/
theorem Fixed.live (hτ : StartTau I d.f0 d.L d.R τ)
    (h : Fixed d E F V κ W₀ T H store static params S) {k : ℕ}
    {p : PointData I.n I.m I.J} {st : BlockStage I.m I.J}
    (hl : BlockFlow.Word.Live d τ C S ⟨.objective k, 0, p, st⟩) :
    Exit.Live d τ k (cursorModel d τ S ⟨.objective k, 0, p, st⟩) E F V κ W₀ T H store
      (mkCall static params S p st) := by
  have hr := h.ready p st
  set s := cursorModel d τ S ⟨.objective k, 0, p, st⟩ with hs
  have hact : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s :=
    hl.active
  have hread : ∀ {α : Type} [Inhabited α] {n : ℕ} (v : Vector α n) (i : Fin n),
      Coordinates.read v.toList i.val = v[i.val] := by
    intro α _ n v i
    rw [read_of_lt _ (by simp), Vector.getElem_toList]
  have hflow : ∀ e : Fin I.m, I.flowOf s.X e = point S (Coordinates.read p.flow.toList e.val) := by
    intro e
    rw [hread]
    rfl
  have hslack : ∀ e : Fin I.m,
      I.slackOf s.X e = point S (Coordinates.read p.slack.toList e.val) := by
    intro e
    rw [hread]
    rfl
  have hbounds : ∀ i, s.X i ≤ dyadicScale d.R ^ 10 := by
    intro i
    have := scheduled_point_bounds_at d.feasible d.curvature d.edges d.data hτ
      (.objective k) hact.valid (X := s.X) hact.ipm.2.1 (fun Xs hXs => by
        have he := hact.stage_eq
        change s.st = (chosenScheduleAt I d.f0 τ d.R).stage (.objective k) at he
        rw [← he] at hXs ⊢
        exact (hact.ipm.2.2.2.2.2.2 Xs hXs).trans hact.ipm.2.2.2.1)
    exact (this i).2
  refine ⟨hτ, hact, hr.blocks_le, hr.eval, hr.static, hr.scales, ?_⟩
  refine ⟨h.grid_pos, st.tau.den_pos, ?_, hr.shaped.root, hr.shaped.flow_length,
    hr.shaped.slack_length, hr.shaped.price_length, hflow, hslack, ?_, ?_⟩
  · exact hl.stage.1.symm
  · intro v
    change _ = Engine.FixedGrid.value S (Coordinates.read p.yBal.toList v.val)
    rw [hread]
    rfl
  · obtain ⟨Ws, hWs, hle⟩ := h.sort
    refine ⟨Ws, hWs, fun e => ?_⟩
    have hS : (0 : ℝ) < S := by exact_mod_cast h.grid_pos
    have hb : ∀ (n : ℕ), point S n ≤ dyadicScale d.R ^ 10 → (n : ℝ) ≤ S * dyadicScale d.R ^ 10 := by
      intro n hn
      unfold point at hn
      rwa [div_le_iff₀ hS, mul_comm] at hn
    have h1 := hb _ ((hflow e).symm.le.trans (hbounds (.inl e)))
    have h2 := hb _ ((hslack e).symm.le.trans (hbounds (.inr (.inl e))))
    have h3 : ((Coordinates.read p.flow.toList e.val +
        Coordinates.read p.slack.toList e.val : ℕ) : ℝ) ≤ (2 : ℝ) ^ Ws := by
      push_cast
      linarith
    exact_mod_cast h3

theorem blockExitWords_sound (h : Fixed d E F V κ W₀ T H store static params S) :
    (blockExitWords E store static params S A T).Sound d τ (CertWords d static params) := by
  intro k p st _ _ a ha
  change (if flag (exitRun E (store, mkCall static params S p st)).2 = 1
    then some (exitRun E (store, mkCall static params S p st)).2 else none) = some a at ha
  split at ha
  next hf =>
    obtain rfl := Option.some.inj ha
    exact exit_sound (h.ready p st) hf
  next => cases ha

theorem blockExitWords_correct (hτ : StartTau I d.f0 d.L d.R τ)
    (h : Fixed d E F V κ W₀ T H store static params S) :
    (blockExitWords E store static params S A T).Correct d τ C S
      (CertWords d static params) := by
  intro k p st hl
  have hlive := h.live hτ hl
  have hv : (blockExitWords (I := I) E store static params S A T p st).value =
      (if flag (exitRun E (store, mkCall static params S p st)).2 = 1
        then some (exitRun E (store, mkCall static params S p st)).2 else none) := rfl
  rw [hv]
  by_cases hf : flag (exitRun E (store, mkCall static params S p st)).2 = 1
  · rw [if_pos hf]
    exact exit_sound hlive.ready hf
  · rw [if_neg hf]
    have hk : k < (scheduleAt d τ).doublings := by
      have hle : k ≤ (scheduleAt d τ).doublings := hlive.active.valid
      refine lt_of_le_of_ne hle (fun hk => hf (exit_accepts_at_cap hlive hk))
    have h0 : flag (exitRun E (store, mkCall static params S p st)).2 = 0 :=
      (exit_flag E _).resolve_right hf
    exact ⟨hk, exit_failure hlive hk h0⟩

theorem cert_decode (hc : collapse (baseCall static params) = List.range I.n) {y : Reply}
    (h : CertWords d static params y) : Cert d (decodeReply I y) := by
  obtain ⟨p, hp, hpr⟩ := h
  have he : (decodeReply I y).price = p := by
    funext v
    have hi : v.val < (collapse (baseCall static params)).length := by
      rw [hc, List.length_range]
      exact v.isLt
    obtain ⟨hv, he⟩ := hpr v.val hi
    refine he.trans (congrArg p (Fin.ext ?_))
    simp [hc]
  unfold Cert
  rw [he]
  exact hp

theorem blockExit_sound (h : Fixed d E F V κ W₀ T H store static params S)
    (hc : collapse (baseCall static params) = List.range I.n) :
    (blockExitOf E store static params S A T).Sound d τ (Cert d) := by
  intro k p st hk hs a ha
  change Option.map (decodeReply I)
    ((blockExitWords E store static params S A T p st).value) = some a at ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact cert_decode hc (blockExitWords_sound h k p st hk hs y hy)

theorem blockExit_correct (hτ : StartTau I d.f0 d.L d.R τ)
    (h : Fixed d E F V κ W₀ T H store static params S)
    (hc : collapse (baseCall static params) = List.range I.n) :
    (blockExitOf E store static params S A T).Correct d τ C S (Cert d) := by
  intro k p st hl
  have hw := blockExitWords_correct (A := A) (C := C) hτ h k p st hl
  have hv : (blockExitOf (I := I) E store static params S A T p st).value =
      Option.map (decodeReply I)
        ((blockExitWords E store static params S A T p st).value) := rfl
  rw [hv]
  revert hw
  cases (blockExitWords (I := I) E store static params S A T p st).value with
  | none => exact id
  | some y => exact cert_decode hc

theorem blockExit_bounded :
    (blockExitOf E store static params S A T).Bounded d τ
      (exitWork A T (baseCall static params)) :=
  fun _ _ _ _ _ => le_rfl

end Adapter

/-- The region, its work bound and WP2's three exit contracts together, with the
exit allowance `exitWork A T (baseCall static params)`. -/
theorem blockExit_contract [Loader Store] [Layout.MetricBound Store] (E : Evaluator Store) :
    ∃ (X : VerifiedRegion (exitRun E)) (A : ℕ),
      ∀ (I : BlockInstance) (d : Problem I) (τ : ℝ) (F : Family) (V : BlockView I F)
        (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (static : Static)
        (params : Params) (C S : ℕ), StartTau I d.f0 d.L d.R τ →
        Fixed d E F V κ W₀ T H store static params S →
        collapse (baseCall static params) = List.range I.n →
        (∀ (p : PointData I.n I.m I.J) (st : BlockStage I.m I.J),
          X.plan.cost (store, mkCall static params S p st) ≤
            exitWork A T (baseCall static params)) ∧
        (blockExitOf E store static params S A T).Sound d τ (Solved d) ∧
        (blockExitOf E store static params S A T).Correct d τ C S (Solved d) ∧
        (blockExitOf E store static params S A T).Bounded d τ
          (exitWork A T (baseCall static params)) := by
  obtain ⟨X, A, hX⟩ := exit_region E
  refine ⟨X, A, fun I d τ F V κ W₀ T H store static params C S hτ h hc => ?_⟩
  refine ⟨fun p st => hX I d F V κ W₀ T H store _ (h.ready p st), ?_, ?_, blockExit_bounded⟩
  · intro k p st hk hs a ha
    exact Cert.solved (blockExit_sound h hc k p st hk hs a ha)
  · intro k p st hl
    have hw := blockExit_correct (A := A) (C := C) hτ h hc k p st hl
    revert hw
    cases (blockExitOf (I := I) E store static params S A T p st).value with
    | none => exact id
    | some y => exact Cert.solved

/-- The fixed words exist for data on a common grid `1 / U`. -/
theorem fixed_exists {I : BlockInstance} (d : Problem I)
    (hK : (I.K : ℝ) ≤ dyadicScale d.R)
    {E : Evaluator Store} {F : Family} (V : BlockView I F) {κ : ℝ} {W₀ : ℕ}
    {T H : ℕ → ℕ → ℕ} {store : Store} (hE : Implements E F store κ W₀ T H)
    (U εn δn : ℕ) (hU : 0 < U) (hε : d.ε = (εn : ℝ) / U) (hδ : d.δ = (δn : ℝ) / U)
    (hl : ∀ e, OnGrid U (I.lower e)) (hu : ∀ e, OnGrid U (I.upper e))
    (hc : ∀ e, OnGrid U (I.coeff e)) (hb : ∀ v, OnGrid U (I.demand v))
    (S : ℕ) (hS : 0 < S) :
    ∃ (static : Static) (params : Params),
      collapse (baseCall static params) = List.range I.n ∧
      Fixed d E F V κ W₀ T H store static params S := by
  set Ws := Nat.clog 2 ⌈2 * (S : ℝ) * dyadicScale d.R ^ 10⌉₊ with hWs
  obtain ⟨static, params, hcol, hsort, hrep, hsc⟩ :=
    exists_words d V hE U εn δn hU hε hδ hl hu hc hb Ws (List.range I.n)
      (fun _ h => List.mem_range.mp h)
  refine ⟨static, params, hcol, hK, hE, hrep, hsc, hS, Ws, hsort, ?_⟩
  refine (Nat.le_ceil _).trans ?_
  rw [hWs]
  exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _

end BlockFlow.Word.Exit
