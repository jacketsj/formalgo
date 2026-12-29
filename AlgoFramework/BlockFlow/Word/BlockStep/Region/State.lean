import BlockFlow.Word.BlockStep.Region.Replay

/-! # The word-level state of the compiled block step

The compiled solve keeps every vector as one common denominator and a list of
signed numerators, and every frame as one denominator, the center and the
row-major shape. With a shared denominator all folds are integer operations,
and no kernel can create large numbers on any input.

This file fixes the encodings, splits `answerValue` into the pure functions the
kernels must compute, and states the kernel contracts `Kernels`. The kernels are
proved in `Region/Vectors.lean`, the loop in `Region/Loop.lean` (from any
`Kernels`) and the gather in `Region/Gather.lean`.

**Widths.** A kernel is given a packet with `x.Bounded w` and operands bounded
by `2 ^ L`. Its cost is polynomial in `widthAt x w L` and its outputs are
bounded by `2 ^ (c * widthAt x w L)`. The frame after every cut is bounded by the
packet alone, so widths do not accumulate over the visits. -/

namespace BlockFlow.Word.BlockStep.Region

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

/-! ## Encodings -/

/-- A common denominator and the signed numerators. -/
abbrev IVec := ℕ × List Parts

/-- A common denominator, the center and the row-major shape. -/
abbrev IFrame := ℕ × List Parts × List Parts

/-- Entry `i`. A zero denominator reads as `0`, as division does. -/
def IVec.get (v : IVec) (i : ℕ) : ℚ := decode (v.2.getD i default, v.1)

def IVec.vec (v : IVec) (n : ℕ) : Fin n → ℚ := fun i => v.get i.val

def IFrame.center (F : IFrame) : IVec := (F.1, F.2.1)

def IFrame.val (F : IFrame) (n : ℕ) : Dense.Frame ℚ n :=
  (F.center.vec n, fun i j => IVec.get (F.1, F.2.2) (i.val * n + j.val))

def IFrame.Shape (F : IFrame) (n : ℕ) : Prop := F.2.1.length = n ∧ F.2.2.length = n * n

def IVec.Le (L : ℕ) (v : IVec) : Prop := v.1 ≤ 2 ^ L ∧ ∀ p ∈ v.2, magnitude p ≤ 2 ^ L

def IFrame.Le (L : ℕ) (F : IFrame) : Prop :=
  F.1 ≤ 2 ^ L ∧ (∀ p ∈ F.2.1, magnitude p ≤ 2 ^ L) ∧ ∀ p ∈ F.2.2, magnitude p ≤ 2 ^ L

/-- A scalar `decode t`, not necessarily reduced. -/
def ScalarLe (L : ℕ) (t : Engine.RationalWords.Words) : Prop :=
  magnitude t.1 ≤ 2 ^ L ∧ t.2 ≤ 2 ^ L

/-- The evaluator mantissas. Exponents are only added and compared. -/
def ReplyLe (L : ℕ) (y : Precision.Physical.Answer) : Prop := ∀ w ∈ y.2, w.2.2 ≤ 2 ^ L

/-- The operand width of one kernel call. -/
def widthAt (x : Packet) (w L : ℕ) : ℕ :=
  w + L + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1

/-- The cost bound of a kernel; `κ = 1` for folds and `κ = 2` for matrix passes. -/
def kernelWork (A e κ : ℕ) (x : Packet) (w L : ℕ) : ℕ :=
  A * (x.size + 3) ^ κ * widthAt x w L ^ e

/-! ## The pure pieces of `answerValue` -/

/-- The block exponent and scaled entries read from a given reply. -/
def replyOf (x : Packet) (y : Precision.Physical.Answer) : ℕ × (Fin x.size → ℚ) :=
  if x.loads ≠ 0 ∧ 0 < x.size then
    let e := blockExp x.size y.2
    (e, fun j => scaledEntry x.scaleWord x.P e (y.2.getD j.val default))
  else (0, fun _ => 0)

theorem scaledReply_eq {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (z : Fin x.size → ℚ) :
    scaledReply E s x z = replyOf x (evalCall E s x.blockId x.bits x.scaleWord x.width
      (List.ofFn fun j => encode (z j))) := rfl

/-- `residualValue` with the reply supplied. -/
def residualOf (x : Packet) (y : Fin (x.size + 2) → ℚ) (reply : Precision.Physical.Answer) :
    Option (Fin (x.size + 2) → ℚ) :=
  let r := replyOf x reply
  let σ := blockScale x.M r.1
  let d := scaleData σ x.oracleData
  let g : Fin (x.size + 2) → ℚ := fun a => gridQ x.P
    (axisValue x.fuelH σ x.rate (blockPart d r.2 y) (fun j => σ * x.rhs j) y a)
  if σ ≠ 0 ∧ ∑ a, g a * g a ≤ (σ * (x.omega / 2)) ^ 2 then none else some g

/-- The part of a visit before the evaluator: a cut, or the moved point. -/
def gateValue (x : Packet) (y : Fin (x.size + 2) → ℚ) :
    (Fin (x.size + 2) → ℚ) ⊕ (Fin x.size → ℚ) :=
  if ∑ a, y a * y a ≤ x.R ^ 2 then
    match guardScan (-1 / x.h + x.rho) y (List.finRange x.size) with
    | some j => .inl (guardNormal j)
    | none => .inr fun j => movedCell x.h (x.base j) (y ⟨j.val + 2, by omega⟩)
  else .inl y

theorem probeValue_eq {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (y : Fin (x.size + 2) → ℚ) :
    probeValue E s x y =
      match gateValue x y with
      | .inl a => some a
      | .inr z => residualOf x y (evalCall E s x.blockId x.bits x.scaleWord x.width
          (List.ofFn fun j => encode (z j))) := by
  unfold probeValue gateValue
  split
  · cases guardScan (-1 / x.h + x.rho) y (List.finRange x.size) <;> rfl
  · rfl

variable {n : ℕ}

/-- The cut before the root: `u = P a'` and the mass `t = a' · u`. -/
def cutPrep (s : Dense.Frame ℚ n) (a : Fin n → ℚ) : (Fin n → ℚ) × ℚ :=
  let m := maxAbs a
  let a' : Fin n → ℚ := fun i => a i / m
  let u : Fin n → ℚ := fun i => ∑ j, s.2 i j * a' j
  (u, ∑ i, a' i * u i)

/-- The cut after the root `rt` of `t`, projected to the grid. -/
def cutFinish (G K : ℕ) (s : Dense.Frame ℚ n) (u : Fin n → ℚ) (t rt : ℚ) : Dense.Frame ℚ n :=
  let cDen := ((n : ℚ) + 1) * rt
  let rank := 2 / (((n : ℚ) + 1) * t)
  let σ := (n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)
  let scale := (Dense.inflationRat n) ^ 2
  projectRat G (clampFrame K
    (fun i => s.1 i - u i / cDen, fun i j => scale * (σ * (s.2 i j - rank * (u i * u j)))))

theorem nextFrame_eq (G K M : ℕ) (s : Dense.Frame ℚ n) (a : Fin n → ℚ) :
    nextFrame G K M s a = cutFinish G K s (cutPrep s a).1 (cutPrep s a).2
      (rootValue (rootBits n) M (cutPrep s a).2) := rfl

/-! ## Kernel contracts

Every region returns its input where stated and is total. Values are asserted
under the stated shapes, costs under `x.Bounded w` and the operand bounds. -/

/-- `startFrame` as words. -/
structure StartKernel where
  run : Packet → Packet × IFrame
  region : VerifiedRegion run
  A : ℕ
  e : ℕ
  c : ℕ
  keeps : ∀ x, (run x).1 = x
  value : ∀ x, (run x).2.Shape (x.size + 2) ∧ (run x).2.val (x.size + 2) = startFrame x.R
  bound : ∀ x w, x.Bounded w → region.plan.cost x ≤ kernelWork A e 2 x w 0 ∧
    (run x).2.Le (c * widthAt x w 0)

/-- The ball test, the guard scan and the moved point. The output is a tag, the
cut vector (tag `0`) and the evaluator point (tag `1`). -/
structure GateKernel where
  run : Packet × IVec → (Packet × IVec) × (ℕ × IVec × List SignedRatio.Ratio)
  region : VerifiedRegion run
  A : ℕ
  e : ℕ
  c : ℕ
  keeps : ∀ z, (run z).1 = z
  value : ∀ x (y : IVec), y.2.length = x.size + 2 →
    match gateValue x (y.vec (x.size + 2)) with
    | .inl a => (run (x, y)).2.1 = 0 ∧ (run (x, y)).2.2.1.2.length = x.size + 2 ∧
        (run (x, y)).2.2.1.vec (x.size + 2) = a
    | .inr z => (run (x, y)).2.1 = 1 ∧
        (run (x, y)).2.2.2 = List.ofFn fun j => encode (z j)
  bound : ∀ x y w L, x.Bounded w → y.Le L → y.2.length = x.size + 2 →
    region.plan.cost (x, y) ≤ kernelWork A e 1 x w L ∧
    (run (x, y)).2.2.1.Le (c * widthAt x w L) ∧
    ∀ q ∈ (run (x, y)).2.2.2, ScalarLe (c * widthAt x w L) q

/-- The rounded residual from the evaluator's reply: tag `0` accepts, tag `1`
returns the cut. The reply is arbitrary when the packet makes no call. -/
structure ResidualKernel where
  run : Packet × IVec × Precision.Physical.Answer →
    (Packet × IVec × Precision.Physical.Answer) × (ℕ × IVec)
  region : VerifiedRegion run
  A : ℕ
  e : ℕ
  c : ℕ
  keeps : ∀ z, (run z).1 = z
  value : ∀ x (y : IVec) (reply : Precision.Physical.Answer), y.2.length = x.size + 2 →
    match residualOf x (y.vec (x.size + 2)) reply with
    | none => (run (x, y, reply)).2.1 = 0
    | some g => (run (x, y, reply)).2.1 = 1 ∧
        (run (x, y, reply)).2.2.2.length = x.size + 2 ∧
        (run (x, y, reply)).2.2.vec (x.size + 2) = g
  bound : ∀ x y reply w L, x.Bounded w → y.Le L → ReplyLe L reply →
    y.2.length = x.size + 2 →
    region.plan.cost (x, y, reply) ≤ kernelWork A e 1 x w L ∧
    (run (x, y, reply)).2.2.Le (c * widthAt x w L)

/-- `u` and `t` of the cut. -/
structure PrepKernel where
  run : Packet × IFrame × IVec →
    (Packet × IFrame × IVec) × (IVec × Engine.RationalWords.Words)
  region : VerifiedRegion run
  A : ℕ
  e : ℕ
  c : ℕ
  keeps : ∀ z, (run z).1 = z
  value : ∀ x (F : IFrame) (a : IVec), F.Shape (x.size + 2) → a.2.length = x.size + 2 →
    let out := (run (x, F, a)).2
    let p := cutPrep (F.val (x.size + 2)) (a.vec (x.size + 2))
    out.1.2.length = x.size + 2 ∧ out.1.vec (x.size + 2) = p.1 ∧ decode out.2 = p.2
  bound : ∀ x F a w L, x.Bounded w → F.Le L → a.Le L → F.Shape (x.size + 2) →
    a.2.length = x.size + 2 →
    region.plan.cost (x, F, a) ≤ kernelWork A e 2 x w L ∧
    (run (x, F, a)).2.1.Le (c * widthAt x w L) ∧
    ScalarLe (c * widthAt x w L) (run (x, F, a)).2.2

/-- The rank-one update, the clamp and the grid projection. The bound on the
new frame holds on every input and does not depend on the operands. -/
structure FinishKernel where
  run : Packet × IFrame × IVec × Engine.RationalWords.Words × Engine.RationalWords.Words →
    Packet × IFrame
  region : VerifiedRegion run
  A : ℕ
  e : ℕ
  keeps : ∀ z, (run z).1 = z.1
  grid : ∀ z, (run z).2.1 = z.1.G ∧ ∀ p, p ∈ (run z).2.2.1 ∨ p ∈ (run z).2.2.2 →
    magnitude p ≤ 4 * (z.1.G + 1) * (z.1.K + 1) + (z.1.size + 2)
  value : ∀ x (F : IFrame) (u : IVec) t rt, F.Shape (x.size + 2) →
    u.2.length = x.size + 2 →
    (run (x, F, u, t, rt)).2.Shape (x.size + 2) ∧
    (run (x, F, u, t, rt)).2.val (x.size + 2) =
      cutFinish x.G x.K (F.val (x.size + 2)) (u.vec (x.size + 2)) (decode t) (decode rt)
  bound : ∀ x F u t rt w L, x.Bounded w → F.Le L → u.Le L → ScalarLe L t → ScalarLe L rt →
    F.Shape (x.size + 2) → u.2.length = x.size + 2 →
    region.plan.cost (x, F, u, t, rt) ≤ kernelWork A e 2 x w L

/-- The answer words of an accepted center. -/
structure ReadoutKernel where
  run : Packet × IVec → (Packet × IVec) × List Parts
  region : VerifiedRegion run
  A : ℕ
  e : ℕ
  keeps : ∀ z, (run z).1 = z
  value : ∀ x (y : IVec), y.2.length = x.size + 2 →
    (run (x, y)).2 = List.ofFn fun j : Fin x.size =>
      SignedRatio.convert x.N (encode (y.vec (x.size + 2) ⟨j.val + 2, by omega⟩))
  bound : ∀ x y w L, x.Bounded w → y.Le L → y.2.length = x.size + 2 →
    region.plan.cost (x, y) ≤ kernelWork A e 1 x w L

/-- Everything the loop needs from the vector passes. -/
structure Kernels where
  start : StartKernel
  gate : GateKernel
  residual : ResidualKernel
  prep : PrepKernel
  finish : FinishKernel
  readout : ReadoutKernel

end BlockFlow.Word.BlockStep.Region
