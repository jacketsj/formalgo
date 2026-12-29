import BlockFlow.Word.Eval
import BlockFlow.Word.Rounding
import BlockFlow.Word.Controller
import BlockFlow.Word.BlockStep
import BlockFlow.Word.Trial
import BlockFlow.Word.Refine
import BlockFlow.Word.Exit
import BlockFlow.Word.Params
import BlockFlow.Word.Residual
import BlockFlow.Word.Setup
import BlockFlow.Word.StageRegion
import BlockFlow.Block.Components.Instance
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare.Invoke
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordConsumer

/-!
# WP6: core types, startup scale seeds, and solver configuration

Defines the shared flat word types for the compiled block-convex flow pipeline:

1. `ParsedCore`: the common parsed representation of a rational network with
   groups, blocks, rational curvature `L = L_num / L_den`, accuracy `eps / U`,
   and public scale parameters (`R`, `k`, `T_base`).
2. `WideSeeds`: the startup scale words seeded once in binary on the wide
   interpreter from the public scale `R` (`B = 2 ^ ell`, `Z = 2 ^ U_unit`,
   `K_pow = 2 ^ a_κ`, etc.), so no `VerifiedRegion` ever computes `2 ^ b` from
   a small exponent (Protocol Rule 6).
3. `SolverCfg`: the flat static configuration carried inside
   `StageRegion.LoopState SolverCfg Store` for every compiled refinement step
   (`Prepare.call`, `Params`, `Setup`, `Trial`, `Residual`, `Readout`).
4. `Stage1Reply`: the candidate checkpoint output of the Stage 1 producer VM,
   which Stage 2 (`Exit.exit_region`) independently verifies on every tape.
5. `CoreInstance` and `CoreProvider`: the generic interface for `T-core` so
   WP7 (`T-lin`, `T-quad`, `T-pow`, `T-high`) instantiates `T-core` directly
   without duplicating the solver pipeline.

All typeclasses required by `StageRegion.stageLoop_region` and `Trial.trialRegion`
are checked to synthesize on `SolverCfg` and `Eval.CircuitStore` (Rule 7).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion

/-! ## 1. Parsed network & startup seeds (flat word types) -/

/-- Flat parsed network and partition emitted by any application's front codec:
- `((n, m, J, K), (U, eps, delta))`
- `(L_num, L_den)` (rational curvature `L = L_num / L_den ≥ 1`)
- `(R_pub, k_arity, T_base)` (public scale `R`, block arity `k`, base query work `T_base`)
- edge rows `(tail, head, lower, upper, start, group, coeff)` with signed bounds as `Parts`
- vertex demands as `Parts`
- block label of each group (`Fin J → Fin K`). -/
abbrev ParsedEdge := (ℕ × ℕ) × (Parts × Parts × Parts) × (ℕ × ℕ)

abbrev ParsedCore :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
  (ℕ × ℕ) ×
  (ℕ × ℕ × ℕ) ×
  List ParsedEdge ×
  List Parts ×
  List ℕ

namespace ParsedCore
variable (x : ParsedCore)

def n : ℕ := x.1.1.1
def m : ℕ := x.1.1.2.1
def J : ℕ := x.1.1.2.2.1
def K : ℕ := x.1.1.2.2.2
def U : ℕ := x.1.2.1
def eps : ℕ := x.1.2.2.1
def delta : ℕ := x.1.2.2.2
def Lnum : ℕ := x.2.1.1
def Lden : ℕ := x.2.1.2
def Rpub : ℕ := x.2.2.1.1
def arity : ℕ := x.2.2.1.2.1
def baseWork : ℕ := x.2.2.1.2.2
def edges : List ParsedEdge := x.2.2.2.1
def demands : List Parts := x.2.2.2.2.1
def blocks : List ℕ := x.2.2.2.2.2

end ParsedCore

/-- Startup scale words seeded in binary on the wide machine before any wide
`VerifiedRegion` runs (Protocol Rule 6):
- `(ell, U_unit, a_κ, W₀)` (small bit-length parameters)
- `(B, Z, K_pow)` (`B = 2 ^ ell`, `Z = 2 ^ U_unit`, `K_pow = 2 ^ a_κ`)
- `(reps, fuel, metricCap)` (trial retry half-count, stage loop fuel, guarded metric cap)
- `(hierBudget, hierWidthPow, hierGameExp)` (`hierarchyPolynomial`, `2 ^ width`, `gameExponent`)
- `(floorScale, quality, overlap)` (`Params.Input.floorScale`, `cutQuality`, `cutOverlap`). -/
abbrev WideSeeds :=
  (ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ)

namespace WideSeeds
variable (w : WideSeeds)

def ell : ℕ := w.1.1
def unit : ℕ := w.1.2.1
def kappaBits : ℕ := w.1.2.2.1
def widthBase : ℕ := w.1.2.2.2
def B : ℕ := w.2.1.1
def Z : ℕ := w.2.1.2.1
def kappaPow : ℕ := w.2.1.2.2
def reps : ℕ := w.2.2.1.1
def fuel : ℕ := w.2.2.1.2.1
def metricCap : ℕ := w.2.2.1.2.2
def hierBudget : ℕ := w.2.2.2.1.1
def hierWidthPow : ℕ := w.2.2.2.1.2.1
def hierGameExp : ℕ := w.2.2.2.1.2.2
def floorScale : ℕ := w.2.2.2.2.1
def quality : ℕ := w.2.2.2.2.2.1
def overlap : ℕ := w.2.2.2.2.2.2

/-- Sum of the small bit-width parameters (`O(polylog R)`). -/
def smallSum : ℕ := w.ell + w.unit + w.kappaBits + w.widthBase + 1

/-- Sum of all seeded scale words EXCEPT `w.metricCap` (used for non-circular `metricCap`
preconditions in D81). -/
def baseScale : ℕ :=
  w.smallSum + w.B + w.Z + w.kappaPow + w.floorScale + w.hierBudget + w.hierWidthPow +
    w.hierGameExp + w.quality + w.overlap + w.fuel + w.reps + 2

end WideSeeds

/-- Two `Exit.Static` tables agree on all 9 fields except the `collapse` map (D81). -/
def ExitStaticMatch (s1 s2 : Exit.Static) : Prop :=
  s1.1 = s2.1 ∧
  s1.2.1 = s2.2.1 ∧
  s1.2.2.1 = s2.2.2.1 ∧
  s1.2.2.2.1 = s2.2.2.2.1 ∧
  s1.2.2.2.2.1 = s2.2.2.2.2.1 ∧
  s1.2.2.2.2.2.1 = s2.2.2.2.2.2.1 ∧
  s1.2.2.2.2.2.2.1 = s2.2.2.2.2.2.2.1 ∧
  s1.2.2.2.2.2.2.2.1 = s2.2.2.2.2.2.2.2.1 ∧
  s1.2.2.2.2.2.2.2.2.2 = s2.2.2.2.2.2.2.2.2.2

/-! ## 2. Static solver configuration inside `StageRegion.LoopState` -/

/-- Static words carried by the compiled refinement callback across all steps
of `StageRegion.stageLoop_region`:
1. `Prepare.Controls` + graph endpoints `(n, m, [(tail, head)])` + `(B25, B10)` range guard words;
2. `Params` static inputs `((B, m, J, K), (quality, overlap, k), (Lnum, Lden), (eps, U), floor)`;
3. `Setup.StaticWords` (the joined graph, incidences, coefficients, demands, capacities);
4. `ReadoutStatic` (`((n, m, J), edges)`);
5. Precomputed static scale words for `Setup.Fine`, `BlockStep.WordsFine`, and `Residual.Fine`:
   - block-step scales `((b_step, S_step, W_step), (B_rad, fuelH, K_clamp), (P_rep, M_cap), G0)`
   - residual scales `((D_res, Cmax_res), (M_res, T_res, V_mult), (b_res, S_res, W_res))`
   - `F 0` evaluation scales `((b_fine, S_fine, W_fine), expCap_fine)`
   - `reps` (half the number of trial retries `2 * reps`). -/
abbrev StepScaleWords :=
  (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ

abbrev ResScaleWords :=
  (ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

abbrev FineScaleWords :=
  (ℕ × ℕ × ℕ) × ℕ

abbrev ParamsStatic :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ

abbrev SolverCfg :=
  (Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) ×
  ParamsStatic ×
  Setup.StaticWords ×
  ReadoutStatic ×
  (StepScaleWords × ResScaleWords × FineScaleWords × ℕ)

namespace SolverCfg
variable (cfg : SolverCfg)

def hierControls : Prepare.Controls := cfg.1.1
def hierGraph : ArcRowsWords.Input := cfg.1.2.1
def B25 : ℕ := cfg.1.2.2.1
def B10 : ℕ := cfg.1.2.2.2
def paramsStatic : ParamsStatic := cfg.2.1
def setupStatic : Setup.StaticWords := cfg.2.2.1
def readoutStatic : ReadoutStatic := cfg.2.2.2.1
def stepScales : StepScaleWords := cfg.2.2.2.2.1
def resScales : ResScaleWords := cfg.2.2.2.2.2.1
def fineScales : FineScaleWords := cfg.2.2.2.2.2.2.1
def reps : ℕ := cfg.2.2.2.2.2.2.2

end SolverCfg

/-! ## 3. Typeclass synthesis checks (Protocol Rule 7) -/

section Instances

example : MachineKit.Control.Layout SolverCfg := inferInstance
example : Formalgo.Code SolverCfg ℕ := inferInstance
example : Loader SolverCfg := inferInstance
example : MachineKit.Control.Layout.MetricBound SolverCfg := inferInstance
example : ClonePlan SolverCfg := inferInstance
example : RawMetricPlan.Measure SolverCfg := inferInstance

example : MachineKit.Control.Layout ParsedCore := inferInstance
example : Formalgo.Code ParsedCore ℕ := inferInstance
example : Loader ParsedCore := inferInstance
example : MachineKit.Control.Layout.MetricBound ParsedCore := inferInstance

example : MachineKit.Control.Layout WideSeeds := inferInstance
example : Formalgo.Code WideSeeds ℕ := inferInstance
example : Loader WideSeeds := inferInstance
example : MachineKit.Control.Layout.MetricBound WideSeeds := inferInstance

example : MachineKit.Control.Layout (SolverCfg × CircuitStore) := inferInstance
example : Formalgo.Code (SolverCfg × CircuitStore) ℕ := inferInstance
example : Loader (SolverCfg × CircuitStore) := inferInstance
example : MachineKit.Control.Layout.MetricBound (SolverCfg × CircuitStore) := inferInstance
example : ClonePlan (SolverCfg × CircuitStore) := inferInstance
example : RawMetricPlan.Measure (SolverCfg × CircuitStore) := inferInstance

end Instances

/-! ## 4. Stage 1 / Stage 2 wide-VM packet types -/

/-- Input to the Stage 1 producer wide VM:
`(parsed network, startup scale seeds, cost store, random tape bits)`. -/
abbrev Stage1Input (Store : Type) := ParsedCore × WideSeeds × Store × List ℕ

/-- Output of the Stage 1 producer wide VM:
`(acceptFlag, exitReply)` where `exitReply` uses `collapse = List.range I.n`
(so flows and joined-vertex prices are on the exit grid `μ`). -/
abbrev Stage1Output := ℕ × Exit.Reply

/-- Input to the Stage 2 independent verifier wide VM:
`(parsed network, startup scale seeds, cost store, candidate flowOut, candidate priceW)`.
Stage 2 re-runs `Exit.exit_region E` on the clamped candidate with the real
component `collapse` map, providing unconditional soundness on every tape. -/
abbrev Stage2Input (Store : Type) :=
  ParsedCore × WideSeeds × Store × List Parts × List Parts

/-- Output of the Stage 2 independent verifier wide VM:
the certified `WordSpec.Output = (flag, denom, flows, prices)`. -/
abbrev Stage2Output := Formalgo.Algorithms.BlockConvexFlow.Word.Output

/-! ## 5. Generic core instance & provider interface (`T-core` for WP7) -/

/-- Mathematical view of one valid input `x : α` as a rational block-convex
flow problem with an evaluator family `F`. -/
structure CoreInstance (Store : Type) where
  net : NetData
  valid : net.Valid
  J : ℕ
  K : ℕ
  group : Fin net.m → Fin J
  onto : Function.Surjective group
  coeff : Fin net.m → ℕ
  coeff_pos : ∀ e, 1 ≤ coeff e
  coeff_le : ∀ e, coeff e ≤ net.U ^ 2
  block : Fin J → Fin K
  cost : Fin K → (Fin J → ℝ) → ℝ
  cost_local : ∀ B u v, (∀ j, block j = B → u j = v j) → cost B u = cost B v
  cost_nonneg : ∀ B u, u ∈ BlockFlow.Nonneg J → 0 ≤ cost B u
  cost_convex : ∀ B, ConvexOn ℝ (BlockFlow.Nonneg J) (cost B)
  cost_continuous : ∀ B, ContinuousOn (cost B) (BlockFlow.Nonneg J)
  Lnum : ℕ
  Lden : ℕ
  Lden_pos : 0 < Lden
  Lden_le : Lden ≤ net.U ^ 2
  L_one_le : Lden ≤ Lnum
  /-- Curvature bound `L = Lnum / Lden`. -/
  smooth : (net.problem valid ⟨group, onto, fun e => (coeff e : ℝ) / net.U,
      fun e => div_pos (by exact_mod_cast coeff_pos e) valid.U_pos, block⟩
    cost cost_local cost_nonneg cost_convex cost_continuous).SmoothCosts ((Lnum : ℝ) / Lden)
  /-- Starting cost bound `C(z(f0)) ≤ U`. -/
  start_cost : (net.problem valid ⟨group, onto, fun e => (coeff e : ℝ) / net.U,
      fun e => div_pos (by exact_mod_cast coeff_pos e) valid.U_pos, block⟩
    cost cost_local cost_nonneg cost_convex cost_continuous).objective net.startFlow ≤ net.U
  /-- Evaluator cost family in ascending block-member order (`WordSpec.member`). -/
  family : Eval.Family
  view : Exit.BlockView
    (net.problem valid ⟨group, onto, fun e => (coeff e : ℝ) / net.U,
      fun e => div_pos (by exact_mod_cast coeff_pos e) valid.U_pos, block⟩
    cost cost_local cost_nonneg cost_convex cost_continuous) family
  /-- Ascending member order agreement with `WordSpec.member`. -/
  view_asc : ∀ (B : Fin family.K),
    List.ofFn (fun t => (view.member B t).val) =
      List.ofFn (fun t => (member block (Fin.cast view.count B) t).val)
  /-- Store, precision constant, base width, query work, and exponent bound. -/
  store : Store
  κ : ℝ
  W₀ : ℕ
  Tbase : ℕ
  queryWork : ℕ → ℕ → ℕ
  queryExp : ℕ → ℕ → ℕ

namespace CoreInstance

variable {Store : Type} (ci : CoreInstance Store)

/-- The partition of `ci`. -/
noncomputable def partition : Applications.Partition ci.net.m ci.J ci.K where
  group := ci.group
  onto := ci.onto
  coeff := fun e => (ci.coeff e : ℝ) / ci.net.U
  pos := fun e => div_pos (by exact_mod_cast ci.coeff_pos e) ci.valid.U_pos
  block := ci.block

/-- The unjoined `BlockInstance` of `ci`. -/
noncomputable def inst : BlockInstance :=
  ci.net.problem ci.valid ci.partition ci.cost
    ci.cost_local ci.cost_nonneg ci.cost_convex ci.cost_continuous

/-- The rational curvature constant `L = Lnum / Lden`. -/
noncomputable def L : ℝ := (ci.Lnum : ℝ) / ci.Lden

/-- Block arity `k = blockArity block ≥ 1`. -/
def arity : ℕ := blockArity ci.block

/-- The exact `ParsedCore` encoding of `ci` at public scale `Rpub`. -/
def toParsed (Rpub : ℕ) : ParsedCore :=
  (((ci.net.n, ci.net.m, ci.J, ci.K), (ci.net.U, ci.net.eps, ci.net.delta)),
   (ci.Lnum, ci.Lden),
   (Rpub, ci.arity, ci.Tbase),
   List.ofFn fun e =>
     (((ci.net.tail e).val, (ci.net.head e).val),
      (((ci.net.lower e).toNat, (-ci.net.lower e).toNat),
       ((ci.net.upper e).toNat, (-ci.net.upper e).toNat),
       ((ci.net.start e).toNat, (-ci.net.start e).toNat)),
      (ci.group e).val, ci.coeff e),
   List.ofFn fun v =>
     ((ci.net.demand v).toNat, (-ci.net.demand v).toNat),
   List.ofFn fun j => (ci.block j).val)

end CoreInstance

/-- A generic application provider for `T-core`: supplies an evaluator `E` over
`Store`, a compiled front codec from `PublicInput.encode` + tape length to
`ParsedCore × Store`, and polynomial scale/cost bounds tying the parsed instance
to `PublicInput.R` and `PublicInput.size`.

WP7 instantiates `CoreProvider` for `EdgeInput 1`, `EdgeInput 2`, `PowInput`,
and the subproblem of `HighInput`. -/
structure CoreProvider (α : Type) [PublicInput α] (Store : Type)
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store] where
  evaluator : Evaluator Store
  /-- Compiled copy region for `Store`, linear in store list lengths (not `inputMetric`). -/
  copyStore : VerifiedRegion (fun s : Store => (s, s))
  /-- Compiled metric-scan region for `Store`, linear in store list lengths. -/
  measureStore : VerifiedRegion (fun s : Store => (s, RawMetricPlan.measure s))
  /-- Compiled front codec reading `(Code.encode (PublicInput.encode x), tapeLen)` as a flat
  word stream and emitting `(ParsedCore, Store)`. -/
  front : List ℕ × ℕ → ParsedCore × Store
  frontRegion : VerifiedRegion front
  /-- Mathematical interpretation of each public input `x : α`. -/
  core : α → CoreInstance Store
  /-- Fixed polynomial constants for front work, store size, query work, and precision. -/
  C_front : ℕ
  d_front : ℕ
  C_eval : ℕ
  d_eval : ℕ
  C_κ : ℕ
  C_W₀ : ℕ
  C_H : ℕ
  d_H : ℕ
  C_size : ℕ
  /-- Minimum tape length required for the front codec to compute exact degrees/scales
  without hitting the cap. -/
  minTape : α → ℕ
  minTape_le : ∀ x : α, minTape x ≤ C_size * PublicInput.size x
  /-- Exactness of the front codec on valid encoded inputs with sufficient tape length. -/
  front_eq : ∀ (x : α) (tapeLen : ℕ), minTape x ≤ tapeLen →
    front (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) =
      ((core x).toParsed (PublicInput.R x), (core x).store)
  /-- Cost of the front codec on encoded inputs. -/
  front_cost : ∀ (x : α) (tapeLen : ℕ),
    frontRegion.plan.cost
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) ≤
      C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front
  /-- The produced store implements the block cost family. -/
  implements : ∀ x : α,
    Implements evaluator (core x).family (core x).store
      (core x).κ (core x).W₀ (core x).queryWork (core x).queryExp
  /-- Store copy and metric scan costs are bounded by `O(size x * polylog R)`. -/
  copyStore_cost : ∀ x : α,
    copyStore.plan.cost (core x).store ≤
      C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front
  measureStore_cost : ∀ x : α,
    measureStore.plan.cost (core x).store ≤
      C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front
  /-- Store encoded metric and length fit polynomial/near-linear bounds. -/
  store_metric : ∀ x : α,
    inputMetric (core x).store ≤ (PublicInput.R x + 2) ^ C_front * (PublicInput.size x + 1)
  /-- Query work is `O(Tbase * (b + W + logScale)^d_eval)`. -/
  queryWork_le : ∀ (x : α) (W b : ℕ),
    (core x).queryWork W b ≤ C_eval * ((core x).Tbase + 1) * (b + W + logScale x) ^ d_eval
  /-- Precision constant `κ`, base width `W₀`, and output exponent `H` are polynomially bounded. -/
  kappa_le : ∀ x : α, (core x).κ ≤ (PublicInput.R x + 2 : ℝ) ^ C_κ
  W₀_le : ∀ x : α, (core x).W₀ ≤ C_W₀ * logScale x
  H_le : ∀ (x : α) (W b : ℕ),
    (core x).queryExp W b ≤ C_H * (PublicInput.R x + 2) ^ d_H * (W + b + logScale x) ^ d_H
  /-- Public scale `R` dominates all network, curvature, and cost parameters. -/
  R_two : ∀ x : α, 2 ≤ PublicInput.R x
  R_dims : ∀ x : α,
    (core x).net.n + (core x).net.m + (core x).K + 2 * (core x).net.U ≤ PublicInput.R x
  R_curv : ∀ x : α, ((core x).Lnum : ℝ) / (core x).Lden ≤ PublicInput.R x
  /-- `PublicInput.size x` dominates `solverSize` (up to constant `C_size`), is polynomially
  bounded by `PublicInput.R x`, and `PublicInput.encode x` has near-linear length and
  polynomial metric (D81). -/
  size_dom : ∀ x : α,
    let ci := core x
    solverSize ci.net.n ci.net.m ci.K ci.arity ci.Tbase
      ((ci.Lnum + ci.Lden - 1) / ci.Lden) ci.net.U ci.net.eps ≤ C_size * PublicInput.size x
  size_le_R : ∀ x : α, PublicInput.size x ≤ (PublicInput.R x + 2) ^ C_size
  encode_len : ∀ x : α,
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      C_front * (PublicInput.size x + 1) * (logScale x) ^ d_front
  encode_metric : ∀ x : α,
    inputMetric (PublicInput.encode x) ≤
      C_front * (PublicInput.R x + PublicInput.size x + 2) ^ d_front

end BlockFlow.Word.Program
