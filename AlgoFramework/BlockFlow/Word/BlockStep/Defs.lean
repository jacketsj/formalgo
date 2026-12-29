import BlockFlow.Word.Eval
import BlockFlow.Word.ProbeSize
import BlockFlow.Word.Trial
import BlockFlow.Spec.RationalWidthTrace
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Scalar
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightSolve
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Projection
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.FrameBound
import BlockFlow.Ipm.Nonlinear.Cache.Live.Stored
import BlockFlow.Ipm.Nonlinear.Words.Runtime.TickAnswerWords

/-! Definitions and structures of the block step. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-- Base point, linear term, price, multiplicity and right side of one
member. -/
abbrev Member := Ratio × Ratio × Ratio × Ratio × Ratio

/-- Evaluator block id and load flag. -/
abbrev Ids := Nat × Nat

/-- Precision `b`, its scale `2^b`, evaluator input width. -/
abbrev EvalWords := Nat × Nat × Nat

/-- Radius exponent `B`, `H` fuel `f`, solver grid `G`, frame clamp `K`. -/
abbrev SolverWords := Nat × Nat × Nat × Nat

/-- Reply grid `P`, largest usable block scale `M`, answer grid `N`. -/
abbrev RoundWords := Nat × Nat × Nat

/-- `h`, `alpha`, `tau`, approximate block rate. -/
abbrev CallScalars := Ratio × Ratio × Ratio × Ratio

/-- Solver radius `R`, target tolerance `ω`, domain guard `ρ`. -/
abbrev Radii := Ratio × Ratio × Ratio

abbrev Header := Ids × EvalWords × SolverWords × RoundWords × CallScalars × Radii

/-- One selected block: scalars, then the members in answer-slot order. -/
abbrev Packet := Header × List Member

namespace Packet

variable (x : Packet)

def size : ℕ := x.2.length

def blockId : ℕ := x.1.1.1

def loads : ℕ := x.1.1.2

def bits : ℕ := x.1.2.1.1

def scaleWord : ℕ := x.1.2.1.2.1

def width : ℕ := x.1.2.1.2.2

def B : ℕ := x.1.2.2.1.1

def fuelH : ℕ := x.1.2.2.1.2.1

def G : ℕ := x.1.2.2.1.2.2.1

def K : ℕ := x.1.2.2.1.2.2.2

def P : ℕ := x.1.2.2.2.1.1

def M : ℕ := x.1.2.2.2.1.2.1

def N : ℕ := x.1.2.2.2.1.2.2

def h : ℚ := decode x.1.2.2.2.2.1.1

def alpha : ℚ := decode x.1.2.2.2.2.1.2.1

def tau : ℚ := decode x.1.2.2.2.2.1.2.2.1

def rate : ℚ := decode x.1.2.2.2.2.1.2.2.2

def R : ℚ := decode x.1.2.2.2.2.2.1

def omega : ℚ := decode x.1.2.2.2.2.2.2.1

def rho : ℚ := decode x.1.2.2.2.2.2.2.2

/-- The root exponent of the cuts: the tight cap, clamped by the word `K` so
that `2 ^ rootExp` is polynomial in the packet's values on every input. The
clamp is inactive when `frameBound B ≤ K`. -/
def rootExp : ℕ :=
  min (tightRootCap (x.size + 2) x.B (x.B + x.B)) (Nat.log2 x.K + rootBits (x.size + 2))

def base (j : Fin x.size) : ℚ := decode (x.2.get j).1

def linear (j : Fin x.size) : ℚ := decode (x.2.get j).2.1

def price (j : Fin x.size) : ℚ := decode (x.2.get j).2.2.1

def mult (j : Fin x.size) : ℚ := decode (x.2.get j).2.2.2.1

def rhs (j : Fin x.size) : ℚ := decode (x.2.get j).2.2.2.2

def oracleData : Oracle.Data ℚ x.size :=
  { base := x.base, linear := x.linear, price := x.price, mult := x.mult,
    h := x.h, alpha := x.alpha, tau := x.tau, loads := decide (x.loads ≠ 0) }

/-- All stored naturals are at most `2^w` and all ratios fit width `w`. -/
structure Bounded (w : ℕ) : Prop where
  size : x.size ≤ 2 ^ w
  nat : ∀ a ∈ [x.blockId, x.loads, x.bits, x.scaleWord, x.width, x.B, x.fuelH,
    x.G, x.K, x.P, x.M, x.N], a ≤ 2 ^ w
  scalar : ∀ a ∈ [x.1.2.2.2.2.1.1, x.1.2.2.2.2.1.2.1, x.1.2.2.2.2.1.2.2.1,
    x.1.2.2.2.2.1.2.2.2, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2.1,
    x.1.2.2.2.2.2.2.2], SignedRatio.Fits a w
  member : ∀ m ∈ x.2, SignedRatio.Fits m.1 w ∧ SignedRatio.Fits m.2.1 w ∧
    SignedRatio.Fits m.2.2.1 w ∧ SignedRatio.Fits m.2.2.2.1 w ∧
    SignedRatio.Fits m.2.2.2.2 w

end Packet

/-- The evaluator request `(block, b, S, W, point)` with the supplied scale
word `S`. -/
def evalCall {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (block b scaleWord W : ℕ) (xs : List SignedRatio.Ratio) : Precision.Physical.Answer :=
  (E.run (s, (block, b, scaleWord, W, xs))).2

/-- The exact rational value of one returned float, with the supplied scale
word `S = 2 ^ b`. -/
def replyValue (S : ℕ) (w : SignedWords) : ℚ :=
  (if w.1 = 0 then 1 else -1) * ((w.2.2 : ℚ) / (S : ℚ)) * (2 : ℚ) ^ integer w.2.1

/-- Clamp to `[-M, M]`. -/
def clampQ (M : ℕ) (a : ℚ) : ℚ := max (-(M : ℚ)) (min (M : ℚ) a)

/-- Round down to the grid `1/P`. -/
def gridQ (P : ℕ) (a : ℚ) : ℚ := (⌊(P : ℚ) * a⌋ : ℚ) / P

/-- The stored exponent of a returned float, `0` for a zero mantissa. -/
def replyExp (w : SignedWords) : ℤ := if w.2.2 = 0 then 0 else integer w.2.1

/-- The common block exponent: the largest stored exponent, at least `0`. -/
def blockExp (l : ℕ) (y : List SignedWords) : ℕ :=
  Finset.univ.sup fun j : Fin l => (replyExp (y.getD j.val default)).toNat

/-- Entry `j` divided by `2^E` and rounded to the grid. The clamp is inactive
on valid replies, whose scaled entries are below `2`. -/
def scaledEntry (S P E : ℕ) (w : SignedWords) : ℚ :=
  gridQ P (clampQ 2 (replyValue S w / 2 ^ E))

/-- `2^-E` while `2^E ≤ M`; above that the non-cost terms are dropped. -/
def blockScale (M E : ℕ) : ℚ := if 2 ^ E ≤ M then (2 ^ E)⁻¹ else 0

/-- The block exponent and scaled cost gradient at the moved point `z`. Blocks
without cost loads, and empty blocks, make no call. -/
def scaledReply {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (z : Fin x.size → ℚ) : ℕ × (Fin x.size → ℚ) :=
  if x.loads ≠ 0 ∧ 0 < x.size then
    let y := evalCall E s x.blockId x.bits x.scaleWord x.width
      (List.ofFn fun j => encode (z j))
    let e := blockExp x.size y.2
    (e, fun j => scaledEntry x.scaleWord x.P e (y.2.getD j.val default))
  else (0, fun _ => 0)

/-- Cut with `-e_j` at the first member coordinate not above `lo`. -/
def guardScanM {V : Type} [Inhabited V] {l : ℕ} (lo : V) (y : Dense.Vec V (l + 2)) :
    List (Fin l) → Method (OpRet V) (Option (Fin l))
  | [] => pure none
  | j :: js => do
    let bad : Bool ← Method.ask (R := OpRet V) (.le (y ⟨j.val + 2, by omega⟩) lo)
    if bad then pure (some j) else guardScanM lo y js

def domainL {V : Type} [Inhabited V] {l : ℕ} (lo : V) : Dense.DomainCall V (l + 2) := fun y => do
  match ← guardScanM lo y (List.finRange l) with
  | none => pure none
  | some j =>
    let z : V ← Method.ask (R := OpRet V) (.const 0)
    let m : V ← Method.ask (R := OpRet V) (.const (-1))
    pure (some fun a => if a.val = j.val + 2 then m else z)

/-- The residual of `Arithmetic.gradientM` with `H` evaluated by `hM`, the
block map given by `Oracle.blockM`, and the `H` term multiplied by `σ`. Axes
`0, 1` are the padding pair; member `j` is axis `j + 2`. -/
def gradientL {V : Type} [Inhabited V] {l : ℕ} (f : ℕ) (σ : V) (d : Oracle.Data V l)
    (cost : Oracle.CostCall V l) (rate : V) (rhs : Fin l → V) : Dense.GradCall V (l + 2) :=
  fun y => do
    let g ← Oracle.blockM d cost (fun j => y ⟨j.val + 2, by omega⟩)
    Method.gather fun a : Fin (l + 2) => do
      let h ← hM (y a) f
      let hx : V ← Method.ask (R := OpRet V) (.mul σ h)
      if ha : 2 ≤ a.val then
        let j : Fin l := ⟨a.val - 2, by have := a.isLt; omega⟩
        let sc : V ← Method.ask (R := OpRet V) (.div (g j) rate)
        let rc : V ← Method.ask (R := OpRet V) (.sub sc (rhs j))
        Method.ask (R := OpRet V) (.add hx rc)
      else pure hx

/-- The residual at scale `σ` is obtained by scaling the non-cost terms. -/
def scaleData {l : ℕ} (σ : ℚ) (d : Oracle.Data ℚ l) : Oracle.Data ℚ l :=
  { d with linear := fun j => σ * d.linear j, mult := fun j => σ * d.mult j,
           price := fun j => σ * d.price j }

/-- One visit at a center inside the ball and the guarded domain: form the
residual scaled by `2^-E` and round every entry down to the grid `1/P`, so that
all later sums share a denominator. Accept when the unscaled norm of the rounded
vector is at most `ω / 2`, and return the rounded vector otherwise. -/
def residualProbe {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (y : Dense.Vec ℚ (x.size + 2)) :
    Method (OpRet ℚ) (Option (Dense.Vec ℚ (x.size + 2))) := do
  let z ← Oracle.movedM 0 1 x.oracleData (fun j => y ⟨j.val + 2, by omega⟩)
  let reply := scaledReply E s x z
  let σ := blockScale x.M reply.1
  let exact ← gradientL x.fuelH σ (scaleData σ x.oracleData) (fun _ => pure reply.2)
    x.rate (fun j => σ * x.rhs j) y
  let g : Dense.Vec ℚ (x.size + 2) := fun a => gridQ x.P (exact a)
  let normSq ← Dense.dotM 0 g g
  let small : Bool ← Method.ask (R := OpRet ℚ) (.le normSq ((σ * (x.omega / 2)) ^ 2))
  pure (if σ ≠ 0 ∧ small = true then none else some g)

/-- `Dense.probeM` with the scaled residual test. -/
def probeQ {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : Dense.DomainCall ℚ (x.size + 2) := fun y => do
  let q ← Dense.dotM 0 y y
  let inside : Bool ← Method.ask (R := OpRet ℚ) (.le q (x.R ^ 2))
  if inside then
    match ← domainL (-1 / x.h + x.rho) y with
    | some a => pure (some a)
    | none => residualProbe E s x y
  else pure (some y)

def clampFrame {n : ℕ} (K : ℕ) (s : Dense.Frame ℚ n) : Dense.Frame ℚ n :=
  (fun i => clampQ K (s.1 i), fun i j => clampQ K (s.2 i j))

/-- Clamp, then regrid with the exact signed-ratio projection. -/
def projectL {n : ℕ} (G K : ℕ) (s : Dense.Frame ℚ n) : Method (OpRet ℚ) (Dense.Frame ℚ n) :=
  pure (projectRat G (clampFrame K s))

/-- The `tightSolveM` search with a supplied probe and root exponent `M`: the
same initial ball and visit count. -/
def searchM {V : Type} [Inhabited V] {n : ℕ} (probe : Dense.DomainCall V n)
    (project : Dense.Frame V n → Method (OpRet V) (Dense.Frame V n))
    (c : Dense.Vec V n) (R tol : V) (M b : ℕ) : Method (OpRet V) (Dense.DenseResult V n) := do
  let init ← Dense.initialM c R tol
  tightRunM probe project M (Regrid.fuel n b) init.state

/-- The local solve at `ℚ` on the packet. -/
def solveQ {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : Method (OpRet ℚ) (Dense.DenseResult ℚ (x.size + 2)) :=
  searchM (probeQ E s x) (projectL x.G x.K) (fun _ => 0) x.R (x.omega / 2) x.rootExp
    (x.B + x.B)

/-- The local answer words: the member coordinates truncated on the grid `N`.
This is the function computed by the word region on every input. -/
def answer {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : List Parts :=
  match evalRat (solveQ E s x) with
  | some (some z, _) =>
    List.ofFn fun j : Fin x.size => SignedRatio.convert x.N (encode (z ⟨j.val + 2, by omega⟩))
  | _ => []

/-- Entry bound on reachable cut frames. -/
def frameBound (B : ℕ) : ℕ := 16 ^ (upperBits B (B + B) + 1)

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- The price prediction term of the block right side. It does not involve the
cost gradient. -/
noncomputable def numer (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    (a : Fin c.saddle.N) : ℝ :=
  c.saddle.Mv (c.saddle.predict r v) a - c.saddle.mu * H (r a)

/-- The exact block right side of member `j`, formed with a supplied rate. -/
noncomputable def rhsAt {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) (rate : ℝ) (j : Fin l) : ℝ :=
  H (r (order.symm j).val) + numer c r v (order.symm j).val / rate

/-- The local residual with a supplied block rate, right side and cost
gradient. At the true rate and `rhsAt` this is `ScaledProbe.groupedResidual`. -/
noncomputable def probeResidual {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (rate : ℝ) (rhs : Fin l → ℝ) (g : (Fin l → ℝ) → Fin l → ℝ)
    (y : BlockSolver.Space c.saddle i) :
    BlockSolver.Space c.saddle i :=
  let f := Oracle.blockValue (src c i order) g (fun j => y (.inr (order.symm j)))
  WithLp.toLp 2 fun a => H (y a) + Sum.elim (fun _ => 0)
    (fun m => f (order m) / rate - rhs (order m)) a

/-- Coefficient of the cost gradient in member `j` of the residual. -/
noncomputable def costCoeff {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (rate : ℝ) (j : Fin l) : ℝ :=
  (src c i order).base j * (src c i order).tau /
    ((src c i order).alpha * (src c i order).h * rate)

/-- The packet holds the local data of block `i` at `(r, v)` in the member
order `order`. All data are exact except the block rate and the right side,
whose errors `Slack` bounds. -/
structure Gathered {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) (x : Packet) : Prop where
  size : x.size = l
  base : ∀ j, (x.base j : ℝ) = (src c i order).base (Fin.cast size j)
  linear : ∀ j, (x.linear j : ℝ) = (src c i order).linear (Fin.cast size j)
  price : ∀ j, (x.price j : ℝ) = (src c i order).price (Fin.cast size j)
  mult : ∀ j, (x.mult j : ℝ) = (src c i order).mult (Fin.cast size j)
  rate_pos : 0 < x.rate
  h : (x.h : ℝ) = (src c i order).h
  alpha : (x.alpha : ℝ) = (src c i order).alpha
  tau : (x.tau : ℝ) = (src c i order).tau
  loads : decide (x.loads ≠ 0) = (src c i order).loads
  radius : (x.R : ℝ) = R c
  guard : (x.rho : ℝ) = margin c k
  omega : (x.omega : ℝ) = storedTolerance c k
  radiusBits : bitsAt c k i (storedTolerance c k) ≤ x.B
  solverGrid : x.G = grid (l + 2) x.B
  frameClamp : frameBound x.B ≤ x.K
  hFuel : R c + 1 ≤ (2 : ℝ) ^ exponentCap x.fuelH
  answerGrid : 2 ^ storedBits c k ≤ x.N

/-- The rounding words `P`, `M`, the rate and the right side are fine enough.
None of the bounds here depends on the block cost. -/
structure Slack {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) (x : Packet) : Prop where
  one_le_grid : 1 ≤ x.P
  one_le_cap : 1 ≤ x.M
  bounds : ∃ δ ε κmin O : ℝ, 0 ≤ δ ∧ 0 ≤ ε ∧ 0 < κmin ∧
    (∀ j : Fin x.size, ∀ hj : x.size = l, |(x.rhs j : ℝ) -
      rhsAt c i order r v x.rate (Fin.cast hj j)| ≤ ε) ∧
    (∀ _ : Fiber c.saddle i, |c.saddle.blockRate r v i - x.rate| ≤ δ * x.rate) ∧
    (∀ j, κmin ≤ costCoeff c i order x.rate j) ∧
    (∀ y : BlockSolver.Space c.saddle i, ‖y‖ ≤ R c → Inexact.Inside (margin c k) y →
      ∑ a, |probeResidual c i order x.rate (rhsAt c i order r v x.rate) (fun _ _ => 0) y a|
        ≤ O) ∧
    2 * O ≤ κmin * x.M ∧ 4 * storedTolerance c k ≤ κmin * x.M ∧
    let n : ℝ := l + 2
    let ω := storedTolerance c k
    let τ := n * δ * (2 * R c + ω / 2) + n * ε
    -- `n` pays for rounding the `l + 2` residual entries
    let s := ∑ j, costCoeff c i order x.rate j + n
    τ + s / x.P * (1 + O / κmin) +
        (s / (x.P * κmin) + 2 * O / (κmin * x.M)) * (ω / 2 + τ) ≤
      probeAccuracyAt c k i order ω r v

/-- What an occupied load block needs from the evaluator. -/
structure Calls {S : Type} [Layout S] [Formalgo.Code S ℕ] {F : Family} (κ : ℝ) (W₀ : ℕ)
    (i : Fin c.saddle.q) (B : Fin F.K) (order : Fiber c.saddle i ≃ Fin (F.width B))
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) (x : Packet) : Prop where
  blockId : x.blockId = B.val
  cost : localC c i order = F.cost B
  curvature : ∃ L₀, CurvatureBound L₀ (localC c i order)
  one_le_bits : 1 ≤ x.bits
  scaleWord : x.scaleWord = Precision.scale x.bits
  width : W₀ ≤ x.width
  hbits : κ ≤ min 1 (probeAccuracyAt c k i order (storedTolerance c k) r v) * 2 ^ x.bits
  /-- Every point queried from a grid center fits the request width. -/
  fits : ∀ (j : Fin (F.width B)) (t : ℤ), |(t : ℝ) / x.G| ≤ R c →
    ∀ z : ℚ, (z : ℝ) = (src c i order).base j *
        (if 0 < 1 + (src c i order).h * ((t : ℝ) / x.G)
          then 1 + (src c i order).h * ((t : ℝ) / x.G) else 1) →
      SignedRatio.Fits (encode z) x.width

/-- The response read from a dense answer vector: member `j` is axis `j + 2`. -/
noncomputable def responseOf {l n : ℕ} {i : Fin c.saddle.q}
    (order : Fiber c.saddle i ≃ Fin l) (hn : n = l + 2) (r : Fin c.saddle.N → ℝ)
    (z : Fin n → ℚ) : Fin c.saddle.N → ℝ := fun a =>
  if ha : c.saddle.blk a = i then
    (z ⟨(order ⟨a, ha⟩).val + 2, by have := (order ⟨a, ha⟩).isLt; omega⟩ : ℝ)
  else r a

/-- The data other than the block rate are rational. -/
structure RationalData {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) : Prop where
  base : ∀ j, ∃ a : ℚ, (a : ℝ) = (src c i order).base j
  linear : ∀ j, ∃ a : ℚ, (a : ℝ) = (src c i order).linear j
  price : ∀ j, ∃ a : ℚ, (a : ℝ) = (src c i order).price j
  mult : ∀ j, ∃ a : ℚ, (a : ℝ) = (src c i order).mult j
  old : ∀ j, ∃ a : ℚ, (a : ℝ) = H (r (order.symm j).val)
  numer : ∀ j, ∃ a : ℚ, (a : ℝ) = numer c r v (order.symm j).val
  h : ∃ a : ℚ, (a : ℝ) = (src c i order).h
  alpha : ∃ a : ℚ, (a : ℝ) = (src c i order).alpha
  tau : ∃ a : ℚ, (a : ℝ) = (src c i order).tau
  radius : ∃ a : ℚ, (a : ℝ) = R c
  guard : ∃ a : ℚ, (a : ℝ) = margin c k
  omega : ∃ a : ℚ, (a : ℝ) = storedTolerance c k

/-- The reals that are casts of rationals. -/
noncomputable def ratField : Subfield ℝ := (Rat.castHom ℝ).fieldRange

/-- The trimmed point has entries on one grid. On the finite path the trim uses
grid multipliers and grid point words, so this holds by construction. -/
def TrimOnGrid : Prop := ∃ G : ℕ, ∀ j, ∃ z : ℤ, c.trimmed.X j = (z : ℝ) / G

/-- A finite call at a finite state: trimmed point on a grid, prices and stage
data, an integer curvature constant and rational instance data. -/
structure FiniteCall (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) : Prop where
  trim : TrimOnGrid c
  prices : ∀ a, c.s.y a ∈ ratField
  tau : c.s.st.tau ∈ ratField
  linear : ∀ j, c.s.st.c j ∈ ratField
  gamma : c.s.Γ ∈ ratField
  curvature : ∃ n : ℕ, d.L = n
  eps : d.ε ∈ ratField
  quality : q ∈ ratField
  coeff : ∀ e, I.coeff e ∈ ratField
  demand : ∀ u, I.demand u ∈ ratField
  lower : ∀ e, I.lower e ∈ ratField
  upper : ∀ e, I.upper e ∈ ratField
  state : ∀ a, r a ∈ ratField
  dual : ∀ j, v j ∈ ratField

/-- Work of one local solve: `cuts` search visits, each with the dense matrix
update, `O(B)` root halvings, one `hM` per axis and one evaluator call. Every
rational operand is on a common grid, so sums over the block add only
`log size` bits: the factor `(w + B + 2^fuelH + log₂(size+2) + 1)^e` pays for
rational arithmetic at the operand width. -/
def stepWork (A e T : ℕ) (x : Packet) (w : ℕ) : ℕ :=
  A * (Regrid.fuel (x.size + 2) (x.B + x.B) + 1) *
    ((x.size + 3) ^ 2 + 4 * Root.rounds (rootBits (x.size + 2))
        (tightRootCap (x.size + 2) x.B (x.B + x.B)) +
      (x.size + 2) * (x.fuelH + 2) ^ 2 + T + 1) *
    (w + x.B + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1) ^ e

/-- The block rate from the sampling words for `|F 0|`, the truncated column
masses and the current state. -/
noncomputable def rateWord (n : ℕ) (primal : Fin c.saddle.N → ℕ) (r : Fin c.saddle.N → ℝ)
    (v : Fin c.saddle.p → ℝ) (i : Fin c.saddle.q) : ℝ :=
  200 * (c.saddle.bCoef r i + (∑ a with c.saddle.blk a = i, (primal a : ℝ) / n) +
    ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n * c.saddle.aCoef v j)

/-- `(b, S, W)`, `(B, fuelH, K)`, `(P, M)`, `(h, alpha, tau)`, `(R, ω, ρ)`. -/
abbrev CtxScalars := EvalWords × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (Ratio × Ratio × Ratio) × Radii

/-- Cost block id, load flag, solver grid `G`, and the sum of the `|F 0|`
sampling words of the block (the static part of its rate). -/
abbrev BlockHead := ℕ × ℕ × ℕ × ℕ

/-- Global coordinate, base point, linear term, price and multiplicity. -/
abbrev CtxMember := ℕ × Ratio × Ratio × Ratio × Ratio

/-- Scalars, one head per saddle block, and the flat member rows in slot order. -/
abbrev BlockData := CtxScalars × List BlockHead × (List ℕ × List CtxMember)

/-- The cost store and the static block data. -/
abbrev Ctx (S : Type) := S × BlockData

def gridVal (n : ℕ) (p : Parts) : ℚ := ((p.1 : ℚ) - p.2) / n

def qH (f : ℕ) (x : ℚ) : ℚ := (evalRat (hM x f)).getD 0

def qHinv (f : ℕ) (x : ℚ) : ℚ := (evalRat (hinvM x f)).getD 0

/-- The sparse columns of block `i`, sliced from the trial's static table. -/
def columnsAt (static : TickWords.Static) (i : ℕ) : List Incident.Column :=
  let loc := GlobalBlockTable.output (static.1, i)
  (List.range loc.2.1.length).map fun m =>
    ((loc.2.1.getD m default).1, (loc.2.1.getD m default).2,
      Segments.slice (loc.2.2.1, loc.2.2.2) m)

/-- The predicted price of column `j` from the cached words, rounded down to
the grid. The argument of `Hinv` is clamped to `H v ± 1`; on valid caches the
clamp is inactive. -/
def predictQ (f n : ℕ) (pt : PriceTable) (z : Mutable) (j : ℕ) : ℚ :=
  let col := Storage.read pt.2.2 j
  let w := Storage.read z.1.2.1 j
  let v := gridVal n w.1
  let g := gridVal n col.1
  let mu := gridVal n pt.2.1
  let dot := ((w.2.1.1 : ℚ) - w.2.1.2) / (n : ℚ) ^ 2
  let weight := (w.2.2 : ℚ) / (n : ℚ) ^ 2
  let hv := qH f v
  let y := hv - (g + dot + mu * hv) / (200 * (1 + |v| + |g| + weight))
  gridQ n (qHinv f (max (hv - 1) (min (hv + 1) y)))

/-- The price term of the right side of the member in slot `j`, coordinate `a`. -/
def numerQ (f n : ℕ) (pt : PriceTable) (cols : List Incident.Column) (z : Mutable)
    (j a : ℕ) : ℚ :=
  (cols.map fun col => ((col.2.2.filter fun row => row.2.1 = j).map
      fun row => gridVal n row.2.2 * predictQ f n pt z col.1).sum).sum -
    gridVal n pt.2.1 * qH f (gridVal n (Storage.read z.1.1 a))

/-- `rateWord` computed from the words. -/
def rateQ (n f0 : ℕ) (ms : List CtxMember) (cols : List Incident.Column) (z : Mutable) : ℚ :=
  200 * ((ms.length : ℚ) + (ms.map fun m => |gridVal n (Storage.read z.1.1 m.1)|).sum +
    (f0 : ℚ) / n +
    (cols.map fun col => (col.2.1 : ℚ) / n *
      (1 + |gridVal n (Storage.read z.1.2.1 col.1).1|)).sum)

/-- The packet of block `i` at state `z`. It reads the block's context slice,
its columns in the static table and the incident state records only. No
evaluator call is made. -/
def gather (d : BlockData) (static : TickWords.Static) (z : Mutable) (i : ℕ) : Packet :=
  let hd := d.2.1.getD i default
  let ms := Segments.slice d.2.2 i
  let cols := columnsAt static i
  let n := static.2.2
  let f := d.1.2.1.2.1
  let rate := rateQ n hd.2.2.2 ms cols z
  (((hd.1, hd.2.1), d.1.1, (d.1.2.1.1, f, hd.2.2.1, d.1.2.1.2.2),
    (d.1.2.2.1.1, d.1.2.2.1.2, n),
    (d.1.2.2.2.1.1, d.1.2.2.2.1.2.1, d.1.2.2.2.1.2.2, encode rate), d.1.2.2.2.2),
   ms.mapIdx fun j m =>
     (m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2,
       encode (qH f (gridVal n (Storage.read z.1.1 m.1)) +
         numerQ f n static.2.1 cols z j m.1 / rate)))

/-- The block index is the selector code after the price options. -/
def blockOf (y : TickWords.Selected) : ℕ := y.1.1.1 - y.1.2.1.1.1

def packetAt {S : Type} (y : Ctx S × TickWords.Selected) : Packet :=
  gather y.1.2 y.2.2 y.2.1.2.2 (blockOf y.2)

/-- The WP4 callback. -/
def provider {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) :
    TickWords.Context.Provider (Ctx S) := fun y => answer E y.1.1 (packetAt y)

/-- The local oracle read by `Trial.Reads`. -/
def oracle {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (ctx : Ctx S)
    (static : TickWords.Static) : LocalBlock.Oracle := fun z i =>
  answer E ctx.1 (gather ctx.2 static z i)

/-- The exactness the incidence handlers give the cache. -/
structure CacheExact (n : ℕ) (z : Mutable) : Prop where
  dot : ∀ j : Fin c.saddle.p, Dot.dotValue n (Storage.read z.1.2.1 j.val).2 =
    ∑ a, value n (truncateReal n (c.saddle.M a j)) * (observe c.saddle n z).1 a
  weight : ∀ j : Fin c.saddle.p, Dot.weightValue n (Storage.read z.1.2.1 j.val).2 =
    ∑ i, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n *
      c.saddle.bCoef (observe c.saddle n z).1 i

/-- A live state of the call. -/
structure LiveState (n : ℕ) (z : Mutable) : Prop where
  buffers : Buffers c.saddle z
  cache : CacheExact c n z
  dom : c.saddle.Dom (observe c.saddle n z).1
  norm : (∑ a, |(observe c.saddle n z).1 a|) + ∑ j, |(observe c.saddle n z).2 j| <
    cutoff (initialBound c)

/-- The price table of the mounted call; it does not depend on the response. -/
noncomputable def priceTableOf (n : ℕ) : PriceTable :=
  (⌈2 * (1 + priceBound (initialBound c))⌉₊, truncateReal n c.saddle.mu,
    List.ofFn (PriceTable.column c.saddle n))

/-- The static part of `Trial.headOf` for a mounted call. -/
noncomputable def staticOf (n : ℕ) (slot : LocalBlock.Slots c.saddle)
    (offset : Fin c.saddle.N → Parts) : TickWords.Static :=
  (GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle n slot offset), priceTableOf c n, n)

/-- What the context must give at every live state, with the member order used
as `slotsBy`. -/
structure CtxGood {S : Type} [Layout S] [Formalgo.Code S ℕ] (F : Family) (κ : ℝ) (W₀ : ℕ)
    (size : Fin c.saddle.q → ℕ) (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)) (n : ℕ)
    (ctx : Ctx S) : Prop where
  members : ∀ i : Fin c.saddle.q, (Segments.slice ctx.2.2.2 i.val).length = size i
  radius : (decode ctx.2.1.2.2.2.2.1 : ℝ) = R c
  packet : ∀ (offset : Fin c.saddle.N → Parts) (z : Mutable), LiveState c n z →
    ∀ i : Fin c.saddle.q, 0 < size i →
    let x := gather ctx.2 (staticOf c n (slotsBy c.saddle size order) offset) z i.val
    let r := (observe c.saddle n z).1
    let v := (observe c.saddle n z).2
    Gathered c k i (order i) r v x ∧ Slack c k i (order i) r v x ∧
      ((src c i (order i)).loads = true → 0 < size i →
        ∃ (B : Fin F.K) (hw : F.width B = size i),
          Calls (S := S) (F := F) c k κ W₀ i B ((order i).trans (finCongr hw.symm)) r v x)

/-- The context stores the call's local data: one head per saddle block, the
member rows in the order `order` with their global coordinates and decoded data,
the scalars `h`, `α`, `τ`, each head's load flag, and the cost block of every
occupied load block. -/
structure CtxRows {S : Type} (F : Family) (size : Fin c.saddle.q → ℕ)
    (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)) (ctx : Ctx S) : Prop where
  blocks : ctx.2.2.1.length = c.saddle.q
  count : ∀ i : Fin c.saddle.q, (Segments.slice ctx.2.2.2 i.val).length = size i
  member : ∀ (i : Fin c.saddle.q) (j : Fin (size i)),
    let m := (Segments.slice ctx.2.2.2 i.val).getD j.val default
    m.1 = ((order i).symm j).val.val ∧
      (decode m.2.1 : ℝ) = (src c i (order i)).base j ∧
      (decode m.2.2.1 : ℝ) = (src c i (order i)).linear j ∧
      (decode m.2.2.2.1 : ℝ) = (src c i (order i)).price j ∧
      (decode m.2.2.2.2 : ℝ) = (src c i (order i)).mult j
  scalar : ∀ i : Fin c.saddle.q,
    (decode ctx.2.1.2.2.2.1.1 : ℝ) = (src c i (order i)).h ∧
      (decode ctx.2.1.2.2.2.1.2.1 : ℝ) = (src c i (order i)).alpha ∧
      (decode ctx.2.1.2.2.2.1.2.2 : ℝ) = (src c i (order i)).tau
  loads : ∀ i : Fin c.saddle.q,
    decide ((ctx.2.2.1.getD i.val default).2.1 ≠ 0) = (src c i (order i)).loads
  cost : ∀ i : Fin c.saddle.q, (src c i (order i)).loads = true → 0 < size i →
    ∃ (B : Fin F.K) (hw : F.width B = size i),
      (ctx.2.2.1.getD i.val default).1 = B.val ∧
        localC c i ((order i).trans (finCongr hw.symm)) = F.cost B

/-- Every datum of `RationalData`, at every block, has a ratio of width `w`. -/
def DataWidths (size : Fin c.saddle.q → ℕ) (order : ∀ i, Fiber c.saddle i ≃ Fin (size i))
    (w : ℕ) : Prop :=
  (∀ i j, ∀ a ∈ [(src c i (order i)).base j, (src c i (order i)).linear j,
      (src c i (order i)).price j, (src c i (order i)).mult j, (src c i (order i)).h,
      (src c i (order i)).alpha, (src c i (order i)).tau],
    ∃ q : ℚ, (q : ℝ) = a ∧ SignedRatio.Fits (encode q) w) ∧
  ∀ a ∈ [R c, margin c k, storedTolerance c k],
    ∃ q : ℚ, (q : ℝ) = a ∧ SignedRatio.Fits (encode q) w

/-- Records read for the selected block. -/
def blockSize {S : Type} (y : Ctx S × TickWords.Selected) : ℕ :=
  let cols := columnsAt y.2.2 (blockOf y.2)
  (Segments.slice y.1.2.2.2 (blockOf y.2)).length + cols.length +
    (cols.map fun col => col.2.2.length).sum

/-- Stored words the gather may read are at most `w` bits. -/
structure GatherBounded {S : Type} (w : ℕ) (y : Ctx S × TickWords.Selected) : Prop where
  packet : (packetAt y).Bounded w
  primals : ∀ p ∈ y.2.1.2.2.1.1, magnitude p ≤ 2 ^ w
  columns : ∀ a ∈ y.2.1.2.2.1.2.1, magnitude a.1 ≤ 2 ^ w ∧ magnitude a.2.1 ≤ 2 ^ w ∧
    a.2.2 ≤ 2 ^ w
  prices : ∀ a ∈ y.2.2.2.1.2.2, magnitude a.1 ≤ 2 ^ w
  grid : y.2.2.2.2 ≤ 2 ^ w
  /-- The price table's `mu`. -/
  mu : magnitude y.2.2.2.1.2.1 ≤ 2 ^ w
  /-- The static columns of the selected block: masses and row weights. -/
  static : ∀ col ∈ columnsAt y.2.2 (blockOf y.2),
    col.2.1 ≤ 2 ^ w ∧ ∀ row ∈ col.2.2, magnitude row.2.2 ≤ 2 ^ w

end BlockFlow.Word.BlockStep
