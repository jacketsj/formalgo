import BlockFlow.Word.BlockStep
import BlockFlow.Word.Refine
import BlockFlow.Impl.BuildData
import BlockFlow.Word.Setup.Lift
import BlockFlow.Word.Setup.Build
import BlockFlow.Word.Setup.Words
import BlockFlow.Word.Setup.SetupProof

/-!
# WP4d: the compiled setup and context builder (interface)

From the static words, the trimmed point, the stage words, the cuts and the scale words,
one region builds WP4's `Head`, including the composed context `FullCtx` (WP3's `Ctx` and
WP4c's residual words) and the `|F 0|` sampling words. The block-step callback, oracle,
`provider_region` and the context copy are lifted to `FullCtx`.

* **Numbering.** The program lays tables out by `numC`, `numP`, `numB`
  (`Impl/BuildData`). That the saddle system of the call uses this numbering is the
  premise `Numbered`. It is WPN's deliverable (D78) and is not true of the current
  `Fintype.equivFin` numbering.
* **Member order.** Slots are ranks in ascending coordinate order (`ascOrder`). The head is
  the frozen `Trial.headOf`, whose block table lists `Setup.members`. That this is the
  ascending filter is `Numbered.members`, also WPN's deliverable.
* **Scales** are input words (rule 6). `Fine` states their thresholds. All are lower
  bounds, apart from the exact stored data, so they can be met (rule 7).
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Impl BlockFlow.Impl.Finite
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval BlockFlow.Word.Trial BlockFlow.Word.BlockStep
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

noncomputable section

/-! ## Input words -/

/-- `(n, m, J, K)`; `(tail, head, group)` per edge; cost block of each load; incident
edges of each vertex in `Segments` form (row ends, flat rows); the common denominator
`D` of the instance data; numerators over `D` of the coefficients, shifted demands and
capacities. -/
abbrev StaticWords := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ × (List ℕ × List ℕ) ×
  (ℕ × List Parts × List Parts × List Parts)

/-- The trimmed point on grid `S`: flow, slack and load numerators, then the balance,
capacity and load prices. -/
abbrev PointWords := ℕ × (List ℕ × List ℕ × List ℕ) × (List Parts × List Parts × List Parts)

/-- `tau` and the penalties in `numC` order, as fractions `(num, den)`. -/
abbrev StageWords := (ℕ × ℕ) × List (ℕ × ℕ)

/-- Vertex lists of the split graph, in `Segments` form (row ends, flat rows). -/
abbrev CutWords := List ℕ × List ℕ

/-- `(rate cap, stop, fuel, threshold, draws, bits, 2 ^ bits, price ceiling)`. -/
abbrev HeadScalars := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The evaluation of `F 0`: `(b, 2^b, width)`, the margin `δ` and the exponent cap. -/
abbrev FineWords := (ℕ × ℕ × ℕ) × Ratio × ℕ

/-- Response grid `n`; block-step scalars; `(G₀, mu)`; `h` and `alpha` as fractions;
head scalars; `F 0` words. -/
abbrev ScaleWords := ℕ × CtxScalars × (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ×
  HeadScalars × FineWords

/-- The residual words `((n, D, Cmax), (M, T, V), (b, S, W))` of WP4c, passed through. -/
abbrev ResWords := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- The composed context: the block-step context and the residual words. It is
definitionally WP4c's `Residual.ResCtx`. -/
abbrev FullCtx (S : Type) := Ctx S × ResWords

/-- Everything except the cost store. -/
abbrev Words := StaticWords × PointWords × StageWords × CutWords × ScaleWords × ResWords

namespace Words
variable (x : Words)

def static : StaticWords := x.1
def point : PointWords := x.2.1
def stage : StageWords := x.2.2.1
def cuts : CutWords := x.2.2.2.1
def scales : ScaleWords := x.2.2.2.2.1
def res : ResWords := x.2.2.2.2.2
def n : ℕ := x.scales.1
def ctxScalars : CtxScalars := x.scales.2.1
def gridBase : ℕ := x.scales.2.2.1.1
def muWords : ℕ × ℕ := x.scales.2.2.1.2
def stepWords : (ℕ × ℕ) × (ℕ × ℕ) := x.scales.2.2.2.1
def head : HeadScalars := x.scales.2.2.2.2.1
def fine : FineWords := x.scales.2.2.2.2.2

private def parts (l : List Parts) : List ℕ := l.flatMap fun a => [a.1, a.2]

private def ratio (a : Ratio) : List ℕ := [a.1.1, a.1.2, a.2]

/-- The numbers of the instance, point, stage and cut words, and the response grid. -/
def dataNats : List ℕ :=
  let y := x.static
  let p := x.point
  ([y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2] : List ℕ) ++
    y.2.1.flatMap (fun e => [e.1, e.2.1, e.2.2]) ++ y.2.2.1 ++ y.2.2.2.1.1 ++ y.2.2.2.1.2 ++
    [y.2.2.2.2.1] ++ parts y.2.2.2.2.2.1 ++ parts y.2.2.2.2.2.2.1 ++ parts y.2.2.2.2.2.2.2 ++
    [p.1] ++ p.2.1.1 ++ p.2.1.2.1 ++ p.2.1.2.2 ++ parts p.2.2.1 ++ parts p.2.2.2.1 ++
    parts p.2.2.2.2 ++ [x.stage.1.1, x.stage.1.2] ++ x.stage.2.flatMap (fun a => [a.1, a.2]) ++
    x.cuts.1 ++ x.cuts.2 ++ [x.n]

/-- The numbers of the other scale words. -/
def scaleNats : List ℕ :=
  let c := x.ctxScalars
  let z := x.res
  ([c.1.1, c.1.2.1, c.1.2.2, c.2.1.1, c.2.1.2.1, c.2.1.2.2, c.2.2.1.1, c.2.2.1.2,
      x.gridBase, x.muWords.1, x.muWords.2, x.stepWords.1.1, x.stepWords.1.2,
      x.stepWords.2.1, x.stepWords.2.2] : List ℕ) ++
    ratio c.2.2.2.1.1 ++ ratio c.2.2.2.1.2.1 ++ ratio c.2.2.2.1.2.2 ++ ratio c.2.2.2.2.1 ++
    ratio c.2.2.2.2.2.1 ++ ratio c.2.2.2.2.2.2 ++
    [x.head.1, x.head.2.1, x.head.2.2.1, x.head.2.2.2.1, x.head.2.2.2.2.1,
      x.head.2.2.2.2.2.1, x.head.2.2.2.2.2.2.1, x.head.2.2.2.2.2.2.2] ++
    [x.fine.1.1, x.fine.1.2.1, x.fine.1.2.2, x.fine.2.2] ++ ratio x.fine.2.1 ++
    [z.1.1, z.1.2.1, z.1.2.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2]

/-- Data words have `w` bits and scale words `v` bits. The two are separate because the
block-step precisions exceed any fixed multiple of `w`. -/
structure Bounded (w v : ℕ) : Prop where
  data : ∀ a ∈ x.dataNats, a ≤ 2 ^ w
  scales : ∀ a ∈ x.scaleNats, a ≤ 2 ^ v

end Words

/-! ## The call, its numbering and its member order -/

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

theorem card_N : I.m + (I.m + I.J) = c.saddle.N := by
  change _ = Fintype.card I.Coord
  simp only [Fintype.card_sum, Fintype.card_fin]

theorem card_p : c.cuts.length + I.J = c.saddle.p := by
  change _ = Fintype.card (Fin c.cuts.length ⊕ Fin I.J)
  simp only [Fintype.card_sum, Fintype.card_fin]

theorem card_q : I.m + (I.m + I.K) = c.saddle.q := by
  change _ = Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)
  simp only [Fintype.card_sum, Fintype.card_fin]

def coordIx (a : I.Coord) : Fin c.saddle.N := finCongr (card_N c) (numC I a)

def priceIx (a : Fin c.cuts.length ⊕ Fin I.J) : Fin c.saddle.p :=
  finCongr (card_p c) (numP I c.cuts.length a)

def blockIx (a : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) : Fin c.saddle.q :=
  finCongr (card_q c) (numB I a)

/-- The members of block `i` in ascending order. -/
def ascMembers (S : SaddleSystem) (i : Fin S.q) : List (Fin S.N) :=
  (List.finRange S.N).filter fun a => decide (S.blk a = i)

/-- WPN's layout of the call: the saddle system is numbered by `numC`, `numP`, `numB`, and
`Setup.members` lists each block in ascending order. -/
structure Numbered : Prop where
  members : ∀ i, Words.Runtime.Setup.members c.saddle i = ascMembers c.saddle i
  coord : ∀ a, Oracle.coordAt (eC := coordNum I) (eP := cutNum I c.cuts.length) (eB := blockNum I)
    (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (coordIx c a) = a
  block : ∀ b, Oracle.blockAt (eC := coordNum I) (eP := cutNum I c.cuts.length) (eB := blockNum I)
    (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (blockIx c b) = b
  blk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a)
  M : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) =
    c.t.X a * I.AT (colQ I c.t.X c.cuts j) a
  g : ∀ j, c.saddle.g (priceIx c j) =
    (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h
  F0 : ∀ a, c.saddle.F 0 (coordIx c a) = c.t.X a / (c.params.alpha * c.params.h) *
    (I.gradPsi (costGrad I.totalCost) c.s.st c.t.X a - I.AT c.s.y a)

/-- Every call satisfies `Numbered` unconditionally (D78): `Call.saddle` uses
`coordNum`/`cutNum`/`blockNum` and `Setup.members` is the ascending filter. -/
theorem numbered : Numbered c where
  members _ := rfl
  coord a := Equiv.symm_apply_apply (coordNum I) a
  block b := Equiv.symm_apply_apply (blockNum I) b
  blk a := by
    change blockNum I (blkOf I ((coordNum I).symm (coordNum I a))) = blockNum I (blkOf I a)
    rw [Equiv.symm_apply_apply]
  M a j := by
    change c.t.X ((coordNum I).symm (coordNum I a)) *
        I.AT (colQ I c.t.X c.cuts ((cutNum I c.cuts.length).symm (cutNum I c.cuts.length j)))
          ((coordNum I).symm (coordNum I a)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  g j := by
    change (∑ r, colQ I c.t.X c.cuts
        ((cutNum I c.cuts.length).symm (cutNum I c.cuts.length j)) r *
          (I.A c.t.X r - I.rhs r)) / c.params.h = _
    rw [Equiv.symm_apply_apply]
  F0 a := by
    change c.t.X ((coordNum I).symm (coordNum I a)) / (c.params.alpha * c.params.h) *
        (I.gradPsi (costGrad I.totalCost) c.s.st (moved I c.t.X c.params.h fun _ => 0)
          ((coordNum I).symm (coordNum I a)) -
          I.AT c.s.y ((coordNum I).symm (coordNum I a))) = _
    rw [Equiv.symm_apply_apply]
    have hm : moved I c.t.X c.params.h (fun _ => 0) = c.t.X := by
      funext d
      simp [moved]
    rw [hm]

/-- `Oracle.coordAt` inverts `coordIx` under WPN's numbering (D78/D79). -/
theorem numbered_coord (hτ : 0 ≤ c.s.st.tau) (a : I.Coord) :
    Oracle.coordAt (eC := coordNum I) (eP := cutNum I c.cuts.length) (eB := blockNum I)
      c.hyp hτ (coordIx c a) = a :=
  Equiv.symm_apply_apply (coordNum I) a

/-- `Oracle.blockAt` inverts `blockIx` under WPN's numbering (D78/D79). -/
theorem numbered_block (hτ : 0 ≤ c.s.st.tau) (b : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) :
    Oracle.blockAt (eC := coordNum I) (eP := cutNum I c.cuts.length) (eB := blockNum I)
      c.hyp hτ (blockIx c b) = b :=
  Equiv.symm_apply_apply (blockNum I) b

def ascSize (i : Fin c.saddle.q) : ℕ := Fintype.card (Fiber c.saddle i)

/-- Member `j` of block `i` is its `j`-th coordinate in ascending order. -/
noncomputable def ascOrder (i : Fin c.saddle.q) : Fiber c.saddle i ≃ Fin (ascSize c i) :=
  (Fintype.orderIsoFinOfCardEq (Fiber c.saddle i) rfl).symm.toEquiv

noncomputable def ascSlot : LocalBlock.Slots c.saddle :=
  slotsBy c.saddle (ascSize c) (ascOrder c)

/-! ## What the words represent -/

def frac (a : ℕ × ℕ) : ℝ := (a.1 : ℝ) / a.2

/-- The static, point, stage and cut words hold the data of the call. -/
structure Represents (x : Words) : Prop where
  dims : x.static.1 = (I.n, I.m, I.J, I.K)
  ends : x.static.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val)
  blocks : x.static.2.2.1 = List.ofFn fun j => (I.block j).val
  inc_length : x.static.2.2.2.1.1.length = I.n
  inc : ∀ v : Fin I.n, (Segments.slice x.static.2.2.2.1 v.val).Nodup ∧
    (∀ e ∈ Segments.slice x.static.2.2.2.1 v.val, e < I.m) ∧
    ∀ e : Fin I.m, e.val ∈ Segments.slice x.static.2.2.2.1 v.val ↔
      I.G.tail e = v ∨ I.G.head e = v
  denom_pos : 0 < x.static.2.2.2.2.1
  coeff : x.static.2.2.2.2.2.1.length = I.m ∧
    ∀ e : Fin I.m, value x.static.2.2.2.2.1 (x.static.2.2.2.2.2.1.getD e.val default) = I.coeff e
  demand : x.static.2.2.2.2.2.2.1.length = I.n ∧ ∀ v : Fin I.n,
    value x.static.2.2.2.2.1 (x.static.2.2.2.2.2.2.1.getD v.val default) = I.shiftedDemand v
  cap : x.static.2.2.2.2.2.2.2.length = I.m ∧ ∀ e : Fin I.m,
    value x.static.2.2.2.2.1 (x.static.2.2.2.2.2.2.2.getD e.val default) = I.cap e
  grid_pos : 0 < x.point.1
  lengths : x.point.2.1.1.length = I.m ∧ x.point.2.1.2.1.length = I.m ∧
    x.point.2.1.2.2.length = I.J ∧ x.point.2.2.1.length = I.n ∧
    x.point.2.2.2.1.length = I.m ∧ x.point.2.2.2.2.length = I.J
  flow : ∀ e : Fin I.m, c.t.X (.inl e) = (x.point.2.1.1.getD e.val 0 : ℝ) / x.point.1
  slack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (x.point.2.1.2.1.getD e.val 0 : ℝ) / x.point.1
  load : ∀ j : Fin I.J, c.t.X (.inr (.inr j)) = (x.point.2.1.2.2.getD j.val 0 : ℝ) / x.point.1
  yBal : ∀ v : Fin I.n, c.s.y (.inl v) = value x.point.1 (x.point.2.2.1.getD v.val default)
  yCap : ∀ e : Fin I.m,
    c.s.y (.inr (.inl e)) = value x.point.1 (x.point.2.2.2.1.getD e.val default)
  yLoad : ∀ j : Fin I.J,
    c.s.y (.inr (.inr j)) = value x.point.1 (x.point.2.2.2.2.getD j.val default)
  tau : 0 < x.stage.1.2 ∧ c.s.st.tau = frac x.stage.1
  linear_length : x.stage.2.length = I.m + (I.m + I.J)
  linear : ∀ a, 0 < (x.stage.2.getD (numC I a).val (0, 0)).2 ∧
    c.s.st.c a = frac (x.stage.2.getD (numC I a).val (0, 0))
  cuts_length : x.cuts.1.length = c.cuts.length
  cuts : ∀ j : Fin c.cuts.length, (Segments.slice x.cuts j.val).Nodup ∧
    (∀ v ∈ Segments.slice x.cuts j.val, v < I.n + I.m) ∧
    ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice x.cuts j.val ↔ v ∈ c.cuts.get j

/-- The scale words are exact where they encode data of the call, and large enough where
they are precisions. The block-step thresholds are those of WP3's `WordsFine`, with
`U = sizeUnit d.R j w a` and `w` the data width; they give `WordsFine` on the built
context. The response grid is at least `2 ^ (A (j+1) log R)`, where `A` is the region's
constant, chosen above the constant of `ctxGood_of_words`. -/
structure Fine {k : ℕ} (hk : BlockWidth I k) (κ : ℝ) (W₀ A j a w : ℕ) (x : Words) :
    Prop where
  /- exact data -/
  h : (decode x.ctxScalars.2.2.2.1.1 : ℝ) = c.params.h
  alpha : (decode x.ctxScalars.2.2.2.1.2.1 : ℝ) = c.params.alpha
  tau : (decode x.ctxScalars.2.2.2.1.2.2 : ℝ) = c.s.st.tau
  radius : (decode x.ctxScalars.2.2.2.2.1 : ℝ) = R c
  omega : (decode x.ctxScalars.2.2.2.2.2.1 : ℝ) = storedTolerance c k
  guard : (decode x.ctxScalars.2.2.2.2.2.2 : ℝ) = margin c k
  mu : 0 < x.muWords.2 ∧ c.saddle.mu = frac x.muWords
  stepH : 0 < x.stepWords.1.2 ∧ c.params.h = frac x.stepWords.1
  stepAlpha : 0 < x.stepWords.2.2 ∧ c.params.alpha = frac x.stepWords.2
  head : x.head =
    let t := reference c hk
    (ceilReal (x.n * x.n) (rate t.U (t.s * t.k)), ceilReal x.n (cutoff t.U),
      Cap.limit (callPlan c k).K (2 / t.k), FinalCheck.threshold t x.n, (callPlan c k).K,
      (callPlan c k).bits, (callPlan c k).D, ⌈2 * (1 + priceBound t.U)⌉₊)
  /- the response grid -/
  grid : 2 * denominator c hk ≤ x.n
  grid_fine : 2 * 2 ^ (A * (j + 1) * scaleBits d.R) ≤ x.n
  residualGrid : x.res.1.1 = x.n
  /- block step: `(b, 2^b, W)`, `(B, fuelH, K)`, `(P, M)` -/
  bits_pos : 1 ≤ x.ctxScalars.1.1
  bits : a + (166 * j + 4669) * scaleBits d.R ≤ x.ctxScalars.1.1
  scale : x.ctxScalars.1.2.1 = BlockFlow.Applications.Circuit.Precision.scale x.ctxScalars.1.1
  widthBase : W₀ ≤ x.ctxScalars.1.2.2
  width : 2 * x.ctxScalars.2.1.1 + 120 * sizeUnit d.R j w a ≤ x.ctxScalars.1.2.2
  radiusBits : (166 * j + 4669) * scaleBits d.R + 1 ≤ x.ctxScalars.2.1.1
  fuel : 40 * sizeUnit d.R j w a ≤ 2 ^ x.ctxScalars.2.1.2.1
  clamp : frameBound x.ctxScalars.2.1.1 ≤ x.ctxScalars.2.1.2.2
  reply : 2 ^ (5000 * sizeUnit d.R j w a) ≤ x.ctxScalars.2.2.1.1
  cap : 2 ^ (5000 * sizeUnit d.R j w a) ≤ x.ctxScalars.2.2.1.2
  gridBase : x.gridBase = 2 ^ (2 * x.ctxScalars.2.1.1 + 6)
  /- `F 0` -/
  fineBits : 1 ≤ x.fine.1.1 ∧ x.fine.1.2.1 =
    BlockFlow.Applications.Circuit.Precision.scale x.fine.1.1
  fineWidth : W₀ ≤ x.fine.1.2.2 ∧
    ∀ i : Fin I.J, SignedRatio.Fits
      (((x.point.2.1.2.2.getD i.val 0, 0), x.point.1) : Ratio) x.fine.1.2.2
  fineMargin : 0 < decode x.fine.2.1 ∧
    4 * (decode x.fine.2.1 : ℝ) ≤ 1 / (x.n : ℝ)
  /-- `cbar` bounds every block cost at the current loads. The precision resolves `δ`
  and the exponent cap is above every unclamped gradient. -/
  fineCost : ∃ cbar : ℝ, (∀ B, I.cost B (I.loadOf c.t.X) ≤ cbar) ∧
    κ * max 1 (c.s.st.tau * cbar / (c.params.alpha * c.params.h * decode x.fine.2.1)) ≤
      2 ^ x.fine.1.1 ∧
    ∀ i : Fin I.J, (|costGrad I.totalCost (I.loadOf c.t.X) i| +
      cbar / c.t.X (.inr (.inr i))) * x.fine.1.2.1 ≤ x.fine.2.2

/-- Cost block `B` of the family is saddle block `2m + B`, its variables in the order of
the block's members. -/
def CostBlocks (F : Family) : Prop :=
  F.K = I.K ∧ ∀ i : Fin c.saddle.q, (src c i (ascOrder c i)).loads = true → 0 < ascSize c i →
    ∃ (B : Fin F.K) (hw : F.width B = ascSize c i), I.m + I.m + B.val = i.val ∧
      localC c i ((ascOrder c i).trans (finCongr hw.symm)) = F.cost B ∧
      ∃ L₀, CurvatureBound L₀ (localC c i ((ascOrder c i).trans (finCongr hw.symm)))

/-- The degree of a split-graph vertex: graph vertices count their incident edges,
midpoints have two. -/
def splitDegree (I : BlockInstance) (v : Fin (I.n + I.m)) : ℕ :=
  if h : v.val < I.n then
    (univ.filter fun e => I.G.tail e = ⟨v.val, h⟩ ∨ I.G.head e = ⟨v.val, h⟩).card
  else 2

/-- The sparse volume of a call: the graph, the loads, the cuts with their degrees and
the nonzeros of `M`. -/
noncomputable def volume : ℕ :=
  I.n + I.m + I.J + I.K + (c.cuts.map fun C => ∑ v ∈ C, (1 + splitDegree I v)).sum +
    (univ.filter fun a : Fin c.saddle.N × Fin c.saddle.p => c.saddle.M a.1 a.2 ≠ 0).card

/-- The price layout read by the readout: graph rows and cut lists. The other fields are
not read. -/
noncomputable def callLayout (hm : 0 < I.m) : IpmIn ℕ I.n I.m I.J c.cuts.length I.K where
  tail := I.G.tail
  head := I.G.head
  group := I.group
  groupSize _ := 0
  blockOf := I.block
  blockInv _ := I.group ⟨0, hm⟩
  inc v := (univ.filter fun e => I.G.tail e = v ∨ I.G.head e = v).toList
  members _ := []
  cuts j := (c.cuts.get j).toList
  coeff _ := 0
  flow _ := 0
  slack _ := 0
  load _ := 0
  yBal _ := 0
  yCap _ := 0
  yLoad _ := 0
  cFlow _ := 0
  cSlack _ := 0
  cLoad _ := 0
  tau := 0
  w _ := 0
  alpha := 0
  h := 0
  mu := 0
  sDemand _ := 0
  cap _ := 0

/-! ## The region -/

/-! ## Lifts of the block step to the composed context -/

section Lift

variable {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)

/-- The block-step selection inside the composed one. -/
def inner (y : FullCtx S × TickWords.Selected) : Ctx S × TickWords.Selected := (y.1.1, y.2)

/-- WP3's callback on the composed context. -/
def liftProvider : TickWords.Context.Provider (FullCtx S) := fun y => provider E (inner y)

/-- WP3's local oracle on the composed context. -/
def liftOracle (ctx : FullCtx S) (static : TickWords.Static) : LocalBlock.Oracle :=
  oracle E ctx.1 static

/-- The composed context has the capabilities the trial loop needs. -/
example [Loader S] [Layout.MetricBound S] : Loader (FullCtx S) := inferInstance

example [Loader S] [Layout.MetricBound S] : Layout.MetricBound (FullCtx S) := inferInstance

example : Formalgo.Code (FullCtx S) ℕ := inferInstance

/-- WP3's `provider_region` on the composed context, with the same bound. -/
theorem liftProvider_region [Loader S] [Layout.MetricBound S]
    [Loader (Ctx S)] [Layout.MetricBound (Ctx S)]
    [Loader (FullCtx S)] [Layout.MetricBound (FullCtx S)] :
    ∃ (region : VerifiedRegion
        (fun y : FullCtx S × TickWords.Selected => (y, liftProvider E y)))
      (solve : VerifiedRegion (fun y : S × Packet => (y, answer E y.1 y.2))) (A e : ℕ),
      ∀ y w, GatherBounded w (inner y) →
        region.plan.cost y ≤ solve.plan.cost (y.1.1.1, packetAt (inner y)) +
          A * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e := by
  obtain ⟨base, solve, A, e, hbase⟩ := BlockStep.provider_region E
  refine ⟨Lift.liftProviderRegion E base, solve, A + 2, e, fun y w hb => ?_⟩
  rw [Lift.liftProviderRegion_cost]
  have h1 := hbase (inner y) w hb
  have h2 : 1 ≤ (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have h3 : A * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e + 2 ≤
      (A + 2) * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e := by
    have hmul : (A + 2) * (blockSize (inner y) + 1) *
        (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e =
      A * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e +
      2 * ((blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e) := by ring
    omega
  calc base.plan.cost (y.1.1, y.2) + 2
      ≤ solve.plan.cost (y.1.1.1, packetAt (inner y)) +
          A * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e + 2 :=
        Nat.add_le_add_right h1 2
    _ = solve.plan.cost (y.1.1.1, packetAt (inner y)) +
          (A * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e + 2) :=
        Nat.add_assoc _ _ _
    _ ≤ solve.plan.cost (y.1.1.1, packetAt (inner y)) +
          (A + 2) * (blockSize (inner y) + 1) * (w + 2 ^ (packetAt (inner y)).fuelH + 1) ^ e :=
        Nat.add_le_add_left h3 _

/-- The context copy of `Refine.compiledCall`, from a copy of the cost store. -/
theorem copyCtx_region (copyS : VerifiedRegion (fun s : S => (s, s))) :
    ∃ (region : VerifiedRegion (fun x : FullCtx S => (x, x))) (A : ℕ),
      ∀ x, region.plan.cost x ≤
        copyS.plan.cost x.1.1 + A * inputMetric (x.1.2, x.2) + A := by
  obtain ⟨A, hA⟩ := Lift.copyFullCtx_cost copyS
  exact ⟨Lift.copyFullCtx copyS, A, hA⟩

end Lift

/-! ## The setup region -/

/-- The conclusion for one call: the built head is the head of a mount whose context
meets the contracts of WP3 and WP4c. `Mount.Valid.outward` and `complete` concern the
final estimates and are WP4c's. `CtxRows`, `WordsFine`, `WordsSmall`, the head masses and
the accuracy of the sampling words are the premises of `ctxGood_of_words`, which gives
`CtxGood` and the packet bound of `GatherBounded`. `w` bounds the data words and `V` the
built words. -/
def Meets {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (F : Family)
    (s : S) (κ : ℝ) (W₀ : ℕ) {k : ℕ} (hk : BlockWidth I k) (A j a w V : ℕ) (x : Words)
    (out : Head (FullCtx S)) : Prop :=
  out.ctx.1.1 = s ∧ out.ctx.2 = x.res ∧
  out.ctx.1.2.2.2.1.length = c.saddle.q ∧ out.ctx.1.2.2.2.2.length = c.saddle.N ∧
  CtxGood c k F κ W₀ (ascSize c) (ascOrder c) x.n out.ctx.1 ∧
  CtxRows c F (ascSize c) (ascOrder c) out.ctx.1 ∧
  out.ctx.1.2.1 = x.ctxScalars ∧
  WordsFine c k W₀ j w a x.n (ascSize c) out.ctx.1 ∧
  WordsSmall c.saddle.q V out.ctx.1 ∧
  (∀ z, LiveState c x.n z → ∀ (i : Fin c.saddle.q) (fuel : ℕ),
    (∀ p ∈ z.1.1, magnitude p ≤ 2 ^ V) →
    (∀ a ∈ z.1.2.1, magnitude a.1 ≤ 2 ^ V ∧ magnitude a.2.1 ≤ 2 ^ V ∧ a.2.2 ≤ 2 ^ V) →
    GatherBounded V (inner (out.ctx, selectedAt out.fixed z i.val fuel))) ∧
  ∃ m : Mount d (FullCtx S) c hk,
    m.ctx = out.ctx ∧ m.n = x.n ∧ m.slot = ascSlot c ∧
    m.oracle = liftOracle E m.ctx (staticOf c m.n m.slot (offsetWords m.words.primal)) ∧
    m.h.model = c.params.h ∧ m.alpha.model = c.params.alpha ∧
    m.layout.tail = I.G.tail ∧ m.layout.head = I.G.head ∧
    (∀ v e, e ∈ m.layout.inc v ↔ m.layout.tail e = v ∨ m.layout.head e = v) ∧
    (∀ j : Fin c.cuts.length, (m.layout.cuts j).toFinset = c.cuts.get j) ∧
    (∀ i : Fin c.saddle.q,
      (out.ctx.1.2.2.1.getD i.val default).2.2.2 =
        ∑ a with c.saddle.blk a = i, m.words.primal a) ∧
    (∀ a, (m.words.primal a : ℝ) / m.n ≤ |c.saddle.F 0 a| ∧
      |c.saddle.F 0 a| - (m.words.primal a : ℝ) / m.n ≤
        1 / 2 ^ (A * (j + 1) * scaleBits d.R)) ∧
    ∀ G : FullCtx S × Mutable → List Parts,
      out = headOf m.ctx (m.mounted G) m.slot ∧
      Reads (liftProvider E) out m.oracle ∧
      2 ^ Correction.bits (m.mounted G).trial ≤ m.n ∧
      LocalBlock.Accurate (m.mounted G).precision m.n (m.mounted G).layout m.slot m.oracle ∧
      AnswersBounded (m.mounted G) m.oracle

private theorem localC_finCongr {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (i : Fin c.saddle.q) {m n : ℕ} (h : m = n)
    (e : Fiber c.saddle i ≃ Fin n) {L : ℝ}
    (hL : CurvatureBound L (localC c i (e.trans (finCongr h.symm)))) :
    CurvatureBound L (localC c i e) := by
  subst h
  simpa using hL

private theorem segments_eq_of_slices {α : Type} (M : ℕ) (ends : List ℕ) (flat : List α)
    (f : ℕ → List α)
    (hl : ends.length = M)
    (hsl : ∀ i < M, Segments.slice (ends, flat) i = f i)
    (hbd : ∀ i < M, Segments.start (ends, flat) i ≤ Coordinates.read ends i ∧
      Coordinates.read ends i ≤ flat.length)
    (hlast : M = 0 ∧ flat.length = 0 ∨ 0 < M ∧ Coordinates.read ends (M - 1) = flat.length) :
    ends = Segments.prefixEnds 0 (List.ofFn fun r : Fin M => (f r.val).length) ∧
    flat = (List.range M).flatMap f := by
  let lens : List ℕ := List.ofFn fun r : Fin M => (f r.val).length
  let endAt : ℕ → ℕ := fun k => if k = 0 then 0 else Coordinates.read ends (k - 1)
  have hstart_eq : ∀ k, Segments.start (ends, flat) k = endAt k := by
    intro k
    unfold Segments.start Segments.stop endAt Coordinates.read
    split_ifs <;> rfl
  have hind : ∀ k ≤ M,
      (∀ i < k, Coordinates.read ends i = (lens.take (i + 1)).sum) ∧
      endAt k = (lens.take k).sum ∧
      flat.take (endAt k) = (List.range k).flatMap f := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i hi => by omega, by simp [endAt], by simp [endAt]⟩
    | succ k ih =>
      intro hk
      have hkM : k < M := Nat.lt_of_succ_le hk
      obtain ⟨hread_prev, hend_prev, htake_prev⟩ := ih hkM.le
      have hbounds := hbd k hkM
      rw [hstart_eq k] at hbounds
      have hsl_k := hsl k hkM
      have hlen_fk : (f k).length = Coordinates.read ends k - endAt k := by
        rw [← hsl_k]
        unfold Segments.slice Segments.size Segments.stop
        rw [hstart_eq k, List.length_take, List.length_drop]
        change min (Coordinates.read ends k - endAt k) (flat.length - endAt k) = _
        omega
      have hread_k : Coordinates.read ends k = endAt k + (f k).length := by omega
      have htake_lens : (lens.take (k + 1)).sum = (lens.take k).sum + (f k).length := by
        have hk_lt : k < lens.length := by simp [lens, hkM]
        rw [List.take_succ_eq_append_getElem hk_lt, List.sum_append, List.sum_singleton]
        simp [lens]
      have hread_k_sum : Coordinates.read ends k = (lens.take (k + 1)).sum := by
        rw [hread_k, hend_prev, htake_lens]
      have htake_k : flat.take (Coordinates.read ends k) =
          flat.take (endAt k) ++ f k := by
        rw [← hsl_k]
        unfold Segments.slice Segments.size Segments.stop
        rw [hstart_eq k]
        change flat.take (Coordinates.read ends k) =
          flat.take (endAt k) ++ (flat.drop (endAt k)).take (Coordinates.read ends k - endAt k)
        have hdrop_take : flat.take (endAt k) ++
            (flat.drop (endAt k)).take (Coordinates.read ends k - endAt k) =
            flat.take (endAt k + (Coordinates.read ends k - endAt k)) := by
          rw [← List.take_add]
        rw [hdrop_take, Nat.add_sub_of_le hbounds.1]
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · by_cases hik : i < k
        · exact hread_prev i hik
        · have heq : i = k := by omega
          subst heq
          exact hread_k_sum
      · change Coordinates.read ends k = (lens.take (k + 1)).sum
        exact hread_k_sum
      · change flat.take (Coordinates.read ends k) = (List.range (k + 1)).flatMap f
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← htake_prev]
        exact htake_k
  obtain ⟨hread_all, _, htake_all⟩ := hind M le_rfl
  constructor
  · have hps := Bucket.prefixStartsEnds_spec lens
    rw [← hps.2.2.2.2]
    apply List.ext_getElem
    · rw [hl, hps.2.1]; simp [lens]
    · intro i hi1 hi2
      have hiM : i < M := hl ▸ hi1
      have h1 : ends[i]'hi1 = Coordinates.read ends i := by
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem hi1, Option.getD_some]
      have h2 : (Bucket.prefixStartsEnds lens).2[i]'hi2 =
          Coordinates.read (Bucket.prefixStartsEnds lens).2 i := by
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem hi2, Option.getD_some]
      rw [h1, h2, hread_all i hiM, hps.2.2.2.1 i (by simp [lens, hiM])]
  · rcases hlast with ⟨hM0, hfl0⟩ | ⟨hMpos, hfl_eq⟩
    · subst hM0
      simpa using List.eq_nil_of_length_eq_zero hfl0
    · have hendM : endAt M = flat.length := by
        change (if M = 0 then 0 else Coordinates.read ends (M - 1)) = flat.length
        rw [if_neg hMpos.ne']
        exact hfl_eq
      rw [hendM, List.take_length] at htake_all
      exact htake_all

private theorem double_denominator_le {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k) (n : ℕ)
    (hgrid : 2 * denominator c hk ≤ n)
    (response : Response c.saddle)
    (approximate : CallApprox c k (storedResponse c n response)) :
    let t := ofCall c k hk (storedResponse c n response) approximate
    2 ^ bits c hk ≤ n ∧ 2 ^ (t.sampleBits + 1) ≤ n ∧ 2 ^ Correction.bits t ≤ n := by
  intro t
  have hd : 2 * denominator c hk =
      2 ^ (max (bits c hk) (Correction.bits (reference c hk)) + 1) := by
    unfold denominator
    rw [pow_succ, Nat.mul_comm]
  have hs : t.sampleBits = (reference c hk).sampleBits := rfl
  have hcb : Correction.bits t = Correction.bits (reference c hk) := rfl
  have hle {x : ℕ} (hx : x ≤ max (bits c hk) (Correction.bits (reference c hk)) + 1) :
      2 ^ x ≤ n := (hd ▸ Nat.pow_le_pow_right (by decide) hx).trans hgrid
  have hb : Words.Runtime.Setup.bits (reference c hk) ≤ bits c hk := le_max_right _ _
  unfold Words.Runtime.Setup.bits at hb
  refine ⟨hle (by omega), hle (by omega), hle (by omega)⟩

private theorem blocks_tables_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (x : Blocks.Input)
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hends : x.1.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hblocks : x.1.2.2.1 = List.ofFn fun l => (I.block l).val)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a)) :
    let b := Blocks.buildBlocks x
    b.1.2.1 = Segments.prefixEnds 0 (List.ofFn fun l : Fin I.J => I.groupSize l) ∧
    b.2.1.2.1.1 = Segments.prefixEnds 0
      (List.ofFn fun B : Fin I.K => ascSize c (blockIx c (.inr (.inr B)))) ∧
    b.2.1.2.1.2 = ((List.finRange I.K).flatMap fun B =>
      ((List.finRange I.J).filter fun l => decide (I.block l = B)).map Fin.val) := by
  intro b
  have hgrp := BlocksProof.buildBlocks_group_spec x hdims hends
  have hblk_sp := BlocksProof.buildBlocks_block_spec c x hdims hblocks hblk
  dsimp only at hgrp hblk_sp
  have hK_eq : x.1.1.2.2.2 = I.K := by rw [hdims]
  have hbe_eq : b.2.1.2.1.1 = (Bucket.prefixStartsEnds b.2.1.1).2 := by
    unfold b Blocks.buildBlocks Bucket.bucketIndices; rfl
  refine ⟨?_, ?_, ?_⟩
  · have h1 : b.1.2.1 = (Bucket.prefixStartsEnds b.1.1).2 := by
      unfold b Blocks.buildBlocks Bucket.bucketIndices; rfl
    have h2 : b.1.1 = List.ofFn fun l : Fin I.J => I.groupSize l := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hgrp.1
      · intro l hl1 hl2
        have hl : l < I.J := hgrp.1 ▸ hl1
        have hr := hgrp.2.2.2.1 ⟨l, hl⟩
        rw [Coordinates.read, List.getElem?_eq_getElem hl1, Option.getD_some] at hr
        simpa using hr
    rw [h1, h2]
    exact (Bucket.prefixStartsEnds_spec _).2.2.2.2
  · have h2 : b.2.1.1 = List.ofFn fun B : Fin I.K => ascSize c (blockIx c (.inr (.inr B))) := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hblk_sp.1
      · intro B hB1 hB2
        have hB : B < I.K := hblk_sp.1 ▸ hB1
        have hr := hblk_sp.2.2.2.2.1 ⟨B, hB⟩
        rw [Coordinates.read, List.getElem?_eq_getElem hB1, Option.getD_some] at hr
        rw [List.getElem_ofFn]
        exact hr
    rw [hbe_eq, h2]
    exact (Bucket.prefixStartsEnds_spec _).2.2.2.2
  · have hps := Bucket.prefixStartsEnds_spec b.2.1.1
    have hbl_sum : b.2.1.1.sum = I.J := by
      have hB_lt : ∀ l < x.1.2.2.1.length, Coordinates.read x.1.2.2.1 l < I.K := by
        intro l hl
        rw [hblocks, List.length_ofFn] at hl
        simp only [Coordinates.read, hblocks, List.getElem?_ofFn, hl, ↓reduceDIte, Option.getD_some]
        exact (I.block ⟨l, hl⟩).isLt
      have hck := Bucket.countKeys_spec I.K x.1.2.2.1 hB_lt
      have hb1 : b.2.1.1 = Bucket.countKeys I.K x.1.2.2.1 := by
        unfold b Blocks.buildBlocks Bucket.bucketIndices
        rw [hK_eq]
      rw [hb1, hck.2.2, hblocks, List.length_ofFn]
    let fB : ℕ → List ℕ := fun B =>
      if hB : B < I.K then
        ((List.finRange I.J).filter fun l => decide (I.block l = ⟨B, hB⟩)).map Fin.val
      else []
    have hrngJ : List.range I.J = (List.finRange I.J).map Fin.val := by
      apply List.ext_getElem <;> simp
    have hseg := segments_eq_of_slices I.K b.2.1.2.1.1 b.2.1.2.1.2 fB hblk_sp.2.1
      (fun B hB => by
        rw [hblk_sp.2.2.2.2.2.1 ⟨B, hB⟩]
        simp only [fB, dif_pos hB]
        rw [hrngJ, List.filter_map]
        congr 1
        apply List.filter_congr
        intro l _
        simp [l.isLt])
      (fun B hB => by
        have hB' : B < b.2.1.1.length := hblk_sp.1.symm ▸ hB
        have hst : Segments.start b.2.1.2.1 B = (b.2.1.1.take B).sum := by
          unfold Segments.start Segments.stop
          by_cases h0 : B = 0
          · subst h0; simp
          · rw [if_neg h0, hbe_eq]
            change Coordinates.read (Bucket.prefixStartsEnds b.2.1.1).2 (B - 1) = _
            rw [hps.2.2.2.1 (B - 1) (by omega), show B - 1 + 1 = B by omega]
        have hend : Coordinates.read b.2.1.2.1.1 B = (b.2.1.1.take (B + 1)).sum := by
          rw [hbe_eq]; exact hps.2.2.2.1 B hB'
        rw [hst, hend, hblk_sp.2.2.1, ← hbl_sum]
        constructor
        · obtain ⟨t, ht⟩ := List.take_prefix B (b.2.1.1.take (B + 1))
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ B)] at ht
          rw [← ht, List.sum_append]; omega
        · obtain ⟨t, ht⟩ := List.take_prefix (B + 1) b.2.1.1
          conv_rhs => rw [← ht, List.sum_append]
          omega)
      (by
        by_cases hK0 : I.K = 0
        · left
          refine ⟨hK0, ?_⟩
          rw [hblk_sp.2.2.1]
          by_contra hJ0
          exact Fin.elim0 (hK0 ▸ I.block ⟨0, Nat.pos_of_ne_zero hJ0⟩)
        · right
          refine ⟨Nat.pos_of_ne_zero hK0, ?_⟩
          rw [hbe_eq, hps.2.2.2.1 (I.K - 1) (by rw [hblk_sp.1]; omega),
            show I.K - 1 + 1 = I.K by omega, ← hblk_sp.1, List.take_length, hbl_sum, hblk_sp.2.2.1])
    rw [hseg.2]
    have hrngK : List.range I.K = (List.finRange I.K).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hrngK, List.flatMap_map]
    apply List.flatMap_congr
    intro B _
    simp [fB, B.isLt]

private theorem build_ctx_eq {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (s : S) (x : Words) :
    (Build.build E (s, x)).2.1 =
      (((EvalF0.evalF0 E (s, (Build.pureStage1 x).1)).1,
        (x.ctxScalars,
         (EvalF0.evalF0 E (s, (Build.pureStage1 x).1)).2.2,
         (Blocks.buildBlocks (Build.staticWithInc (Build.staticNoInc x.1) ([], []),
           x.2.1, x.2.2.1)).2.2)),
       x.res) := rfl

private theorem build_tail_eq {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (s : S) (x : Words) :
    (Build.build E (s, x)).2.2 =
      Tables.buildHeadTail
        (Build.makeTablesIn
          (EvalF0.evalF0 E (s, (Build.pureStage1 x).1)).2.1
          (EvalF0.evalF0 E (s, (Build.pureStage1 x).1)).2.2
          (Build.pureStage1 x).2.2.2
          (Matrix.buildMatrix
            (Build.makeMatrixIn (Build.pureStage1 x).2.2.2
              (Cuts.buildCuts (Build.makeCutsIn (Build.pureStage1 x).2.2.2))))) := by
  unfold Build.build Build.pureStage2
  dsimp only
  congr 3

private theorem headOf_fixed_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k} {C₁ C₂ : Type} (c₁ : C₁) (c₂ : C₂)
    (l : CallSetup.ApproxLocal c hk) (slot : LocalBlock.Slots c.saddle) :
    (headOf c₁ l slot).fixed = (headOf c₂ l slot).fixed := rfl

private theorem pureStage1_s2 (x : Words) :
    let statDummy := Build.staticWithInc (Build.staticNoInc x.1) ([], [])
    let bOut := Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)
    (Build.pureStage1 x).2.2.2 =
      (Build.staticNoInc x.1, x.2.1, (x.1.2.2.2.1, x.2.2.2.1), x.2.2.2.2.1,
        (bOut.1.1, bOut.1.2.1, bOut.1.2.2),
        (bOut.2.1.1, bOut.2.1.2.1.1, bOut.2.1.2.1.2, bOut.2.1.2.2)) := rfl

private theorem build_head_tail_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k) (x : Words)
    (hnum : Numbered c) (hrep : Represents c x)
    (hhN_pos : 0 < x.stepWords.1.1)
    (hstepH : 0 < x.stepWords.1.2 ∧ c.params.h = frac x.stepWords.1)
    (hmu : 0 < x.muWords.2 ∧ c.saddle.mu = frac x.muWords)
    (hhead : x.head =
      let t := reference c hk
      (ceilReal (x.n * x.n) (rate t.U (t.s * t.k)), ceilReal x.n (cutoff t.U),
        Cap.limit (callPlan c k).K (2 / t.k), FinalCheck.threshold t x.n, (callPlan c k).K,
        (callPlan c k).bits, (callPlan c k).D, ⌈2 * (1 + priceBound t.U)⌉₊)) :
    let p1 := Build.pureStage1 x
    let cOut2 := Cuts.buildCuts (Build.makeCutsIn p1.2.2.2)
    cOut2.2.2.2.length =
      ((List.range (2 * I.m)).flatMap (CutsSweepProof.expectedCutRow c x.n)).length ∧
    ∀ {Ctx' : Type} (ctx : Ctx') (l : CallSetup.ApproxLocal c hk)
      (primal : List ℕ) (bh : List BlockHead),
      l.n = x.n →
      (∀ a : Fin c.saddle.N, Coordinates.read primal a.val = l.words.primal a) →
      (∀ i : Fin c.saddle.q, (Coordinates.read bh i.val).2.2.2 =
        ∑ a with c.saddle.blk a = i, l.words.primal a) →
      Tables.buildHeadTail (Build.makeTablesIn primal bh p1.2.2.2
        (Matrix.buildMatrix (Build.makeMatrixIn p1.2.2.2 cOut2))) =
        (Trial.headOf ctx l (ascSlot c)).2 := by
  intro p1 cOut2
  have hdims : x.1.1 = (I.n, I.m, I.J, I.K) := hrep.dims
  set statDummy := Build.staticWithInc (Build.staticNoInc x.1) ([], [])
  have hgrp := BlocksProof.buildBlocks_group_spec (statDummy, x.2.1, x.2.2.1) hrep.dims hrep.ends
  have hblk_sp := BlocksProof.buildBlocks_block_spec c (statDummy, x.2.1, x.2.2.1)
    hrep.dims hrep.blocks hnum.blk
  dsimp only at hgrp hblk_sp
  obtain ⟨hgPref, hbEnds, hbLoads⟩ := blocks_tables_spec c (statDummy, x.2.1, x.2.2.1)
    hrep.dims hrep.ends hrep.blocks hnum.blk
  have hp1_s2 := pureStage1_s2 x
  dsimp only at hp1_s2
  dsimp only [cOut2, p1]
  rw [hp1_s2]
  generalize Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1) = bOut at hgrp hblk_sp hgPref hbEnds hbLoads ⊢
  set st2 : Build.Stage2Static :=
    (Build.staticNoInc x.1, x.2.1, (x.1.2.2.2.1, x.2.2.2.1), x.2.2.2.2.1,
      (bOut.1.1, bOut.1.2.1, bOut.1.2.2),
      (bOut.2.1.1, bOut.2.1.2.1.1, bOut.2.1.2.1.2, bOut.2.1.2.2))
  have hcuts_spec := CutsSweepProof.buildCuts_spec c (Build.makeCutsIn st2)
    ⟨by change x.1.1.1 = I.n; rw [hdims], by change x.1.1.2.1 = I.m; rw [hdims],
      by change x.1.1.2.2.1 = I.J; rw [hdims]⟩
    hrep.denom_pos hrep.grid_pos hhN_pos hstepH.1 hstepH.2
    hrep.ends hrep.inc hrep.flow hrep.slack hrep.load
    hrep.demand.2 hrep.cap.2 hrep.coeff.2 hrep.cuts_length hrep.cuts
    hnum.blk hnum.M hnum.g
  dsimp only at hcuts_spec
  generalize Cuts.buildCuts (Build.makeCutsIn st2) = cO2 at hcuts_spec ⊢
  obtain ⟨_, hcs_lres, _, hcs_cutG, _, _, hcs_cutCnt, _, hcs_cutFlat, _, _,
    hcs_cutTot, hcs_cutWt, hcs_creLen, hcs_creSl, hcs_creBd, hcs_creLast⟩ := hcuts_spec
  have hcutRows := segments_eq_of_slices (2 * I.m) cO2.2.2.1 cO2.2.2.2
    (CutsSweepProof.expectedCutRow c x.n)
    hcs_creLen hcs_creSl hcs_creBd hcs_creLast
  have hmat_spec := MatrixProof.buildMatrix_spec c (Build.makeMatrixIn st2 cO2) x.point.1
    ⟨by change x.1.1.2.1 = I.m; rw [hdims], by change x.1.1.2.2.1 = I.J; rw [hdims],
      hrep.cuts_length⟩
    hrep.denom_pos hrep.grid_pos hstepH.1 hstepH.2
    hgrp.2.2.2.1 hgrp.2.1 hgrp.2.2.1 hgPref hgrp.2.2.2.2
    hrep.blocks hblk_sp.2.2.2.2.1
    hrep.flow hrep.load hrep.coeff.2
    hcs_lres hcs_cutG hcs_cutCnt hcs_cutFlat hcs_cutTot hcs_cutWt
    ⟨x.point.2.1.2.1, hrep.slack⟩ hnum.blk hnum.M hnum.g
  dsimp only at hmat_spec
  generalize Matrix.buildMatrix (Build.makeMatrixIn st2 cO2) = mO at hmat_spec ⊢
  have hlSlot : ∀ l : Fin I.J, Coordinates.read bOut.2.1.2.2 l.val =
      slotsBy c.saddle (ascSize c) (ascOrder c) (blockIx c (.inr (.inr (I.block l))))
        (coordIx c (.inr (.inr l))) := by
    intro l
    have hmem : c.saddle.blk (coordIx c (.inr (.inr l))) = blockIx c (.inr (.inr (I.block l))) := by
      rw [hnum.blk]; rfl
    rw [hblk_sp.2.2.2.2.2.2 l]
    unfold slotsBy
    rw [dif_pos hmem]
    rfl
  refine ⟨congrArg List.length hcutRows.2, fun ctx l primal bh hln hprimal hbh => ?_⟩
  exact TablesProof.buildHeadTail_spec c hk ctx l
    (Build.makeTablesIn primal bh st2 mO)
    ⟨by change x.1.1.2.1 = I.m; rw [hdims], by change x.1.1.2.2.1 = I.J; rw [hdims],
      by change x.1.1.2.2.2 = I.K; rw [hdims], hrep.cuts_length, hln.symm⟩
    hmu (by rw [hln]; exact hhead) hrep.ends hbEnds hbLoads hlSlot hblk_sp.2.2.2.2.1
    hprimal hbh
    (by rw [hln]; exact hmat_spec.1)
    (by rw [hln]; exact hmat_spec.2.1)
    (by rw [hln]; exact hmat_spec.2.2.1)
    (by rw [hln]; exact hmat_spec.2.2.2.1.trans hcutRows.1)
    (by rw [hln]; exact hmat_spec.2.2.2.2.1.trans hcutRows.2)
    (by rw [hln]; exact hmat_spec.2.2.2.2.2.2)
    hnum.members hnum.blk hnum.M

set_option maxHeartbeats 1200000 in
-- `setup_region` combines `evalF0_of_build`, `ctxRows_of_buildBlocks`, `ctxGood_of_words`,
-- `build_head_tail_spec`, `gatherBounded_of_headOf`, and `work_bound_of_volume`.
/-- **The setup region.** One program per evaluator and one precision constant `A`, fixed
before the instance. It retains the words, moves the store into the context and builds the
head. Its cost is linear in the sparse volume, times a power of the word lengths, plus one
evaluator call per cost block. -/
theorem setup_region {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) :
    ∃ (build : S × Words → Words × Head (FullCtx S)) (region : VerifiedRegion build)
      (A e : ℕ),
      ∀ (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
        Implements E F s κ W₀ T Hx →
      ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
        {k : ℕ} (hk : BlockWidth I k), k ≤ I.m →
        Numbered c → CostBlocks c F →
      ∀ (j a w v : ℕ), BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j → κ ≤ 2 ^ a →
        DataWidths c k (ascSize c) (ascOrder c) w → W₀ ≤ 2 ^ w →
      ∀ x : Words, Represents c x → Fine c hk κ W₀ A j a w x → x.Bounded w v →
        (build (s, x)).1 = x ∧
        Meets c E F s κ W₀ hk A j a w (A * (j + 1) * (w + v + scaleBits d.R + a + 1)) x
          (build (s, x)).2 ∧
        region.plan.cost (s, x) ≤
          A * (volume c + 1) * (A * (j + 1) * (w + v + scaleBits d.R + a + 1)) ^ e +
            I.K * T x.fine.1.2.2 x.fine.1.1 := by
  obtain ⟨C₀, hC₀⟩ := BlockStep.ctxGood_of_words
  let A : ℕ := max C₀ 3000
  refine ⟨Build.build E, Build.buildRegion E, A, 2, ?_⟩
  intro F s κ W₀ T Hx hE I d q overlap c k hk hk_le hnum hcost j a w v henv hκ hdata hW₀
    x hrep hfine hbdd
  have hC₀_le_A : C₀ ≤ A := le_max_left _ _
  have h3000_le_A : 3000 ≤ A := le_max_right _ _
  set V : ℕ := A * (j + 1) * (w + v + scaleBits d.R + a + 1) with hV_def
  set out : Head (FullCtx S) := (Build.build E (s, x)).2 with hout_def
  -- Unpack `x.Bounded w v` into per-field bounds
  have hdata_mem : ∀ u ∈ x.dataNats, u ≤ 2 ^ w := hbdd.data
  have hscale_mem : ∀ u ∈ x.scaleNats, u ≤ 2 ^ v := hbdd.scales
  have hdims : x.1.1 = (I.n, I.m, I.J, I.K) := hrep.dims
  have hm_w : I.m ≤ 2 ^ w := by
    have : x.1.1.2.1 ∈ x.dataNats := by simp [Words.dataNats, Words.static]
    rw [show x.1.1.2.1 = I.m by rw [hdims]] at this
    exact hdata_mem _ this
  have hJ_w : I.J ≤ 2 ^ w := by
    have : x.1.1.2.2.1 ∈ x.dataNats := by simp [Words.dataNats, Words.static]
    rw [show x.1.1.2.2.1 = I.J by rw [hdims]] at this
    exact hdata_mem _ this
  have hK_w : I.K ≤ 2 ^ w := by
    have : x.1.1.2.2.2 ∈ x.dataNats := by simp [Words.dataNats, Words.static]
    rw [show x.1.1.2.2.2 = I.K by rw [hdims]] at this
    exact hdata_mem _ this
  have hD_w : x.1.2.2.2.2.1 ≤ 2 ^ w :=
    hdata_mem _ (by simp [Words.dataNats, Words.static])
  have hS_w : x.2.1.1 ≤ 2 ^ w :=
    hdata_mem _ (by simp [Words.dataNats, Words.point])
  have hn_w : x.n ≤ 2 ^ w :=
    hdata_mem _ (by simp [Words.dataNats, Words.n, Words.scales])
  have hτN_w : x.2.2.1.1.1 ≤ 2 ^ w :=
    hdata_mem _ (by simp [Words.dataNats, Words.stage])
  have hparts_le : ∀ (l : List Parts), (∀ u ∈ Words.parts l, u ≤ 2 ^ w) →
      ∀ p ∈ l, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w := by
    intro l hl p hp
    exact ⟨hl p.1 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩),
      hl p.2 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩
  have hcoeff_w : ∀ p ∈ x.1.2.2.2.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w :=
    hparts_le _ (fun u hu => hdata_mem u (by simp [Words.dataNats, Words.static, hu]))
  have hflow_w : ∀ u ∈ x.2.1.2.1.1, u ≤ 2 ^ w :=
    fun u hu => hdata_mem u (by simp [Words.dataNats, Words.point, hu])
  have hslack_w : ∀ u ∈ x.2.1.2.1.2.1, u ≤ 2 ^ w :=
    fun u hu => hdata_mem u (by simp [Words.dataNats, Words.point, hu])
  have hload_w : ∀ u ∈ x.2.1.2.1.2.2, u ≤ 2 ^ w :=
    fun u hu => hdata_mem u (by simp [Words.dataNats, Words.point, hu])
  have hyBal_w : ∀ p ∈ x.2.1.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w :=
    hparts_le _ (fun u hu => hdata_mem u (by simp [Words.dataNats, Words.point, hu]))
  have hyCap_w : ∀ p ∈ x.2.1.2.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w :=
    hparts_le _ (fun u hu => hdata_mem u (by simp [Words.dataNats, Words.point, hu]))
  have hyLoad_w : ∀ p ∈ x.2.1.2.2.2.2, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w :=
    hparts_le _ (fun u hu => hdata_mem u (by simp [Words.dataNats, Words.point, hu]))
  have hlin_w : ∀ p ∈ x.2.2.1.2, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w := by
    intro p hp
    have h1 : p.1 ∈ x.stage.2.flatMap (fun a => [a.1, a.2]) :=
      List.mem_flatMap.mpr ⟨p, hp, by simp⟩
    have h2 : p.2 ∈ x.stage.2.flatMap (fun a => [a.1, a.2]) :=
      List.mem_flatMap.mpr ⟨p, hp, by simp⟩
    exact ⟨hdata_mem p.1 (by simp [Words.dataNats, h1]),
      hdata_mem p.2 (by simp [Words.dataNats, h2])⟩
  have hcs_words_v : ∀ t ∈ [x.ctxScalars.1.1, x.ctxScalars.1.2.1, x.ctxScalars.1.2.2,
      x.ctxScalars.2.1.1, x.ctxScalars.2.1.2.1, x.ctxScalars.2.1.2.2,
      x.ctxScalars.2.2.1.1, x.ctxScalars.2.2.1.2], t ≤ 2 ^ v := by
    intro t ht
    apply hscale_mem
    simp only [Words.scaleNats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hcs_ratios_v : ∀ t ∈ [x.ctxScalars.2.2.2.1.1, x.ctxScalars.2.2.2.1.2.1,
      x.ctxScalars.2.2.2.1.2.2, x.ctxScalars.2.2.2.2.1,
      x.ctxScalars.2.2.2.2.2.1, x.ctxScalars.2.2.2.2.2.2],
      t.1.1 ≤ 2 ^ v ∧ t.1.2 ≤ 2 ^ v ∧ t.2 ≤ 2 ^ v := by
    intro t ht
    have hmem_rat : ∀ u ∈ Words.ratio t, u ≤ 2 ^ v := by
      intro u hu
      apply hscale_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      simp only [Words.scaleNats, List.mem_append]
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hu]
    exact ⟨hmem_rat _ (by simp [Words.ratio]), hmem_rat _ (by simp [Words.ratio]),
      hmem_rat _ (by simp [Words.ratio])⟩
  have hgridBase_v : x.gridBase ≤ 2 ^ v :=
    hscale_mem _ (by simp [Words.scaleNats])
  have hmuN_v : x.muWords.1 ≤ 2 ^ v :=
    hscale_mem _ (by simp [Words.scaleNats])
  have hhD_v : x.stepWords.1.2 ≤ 2 ^ v :=
    hscale_mem _ (by simp [Words.scaleNats])
  have hαD_v : x.stepWords.2.2 ≤ 2 ^ v :=
    hscale_mem _ (by simp [Words.scaleNats])
  have hexpCap_v : x.fine.2.2 ≤ 2 ^ v :=
    hscale_mem _ (by simp [Words.scaleNats])
  -- Positivity of `x.n` and `x.stepWords.1.1`
  have hn_pos : 0 < x.n := lt_of_lt_of_le (by positivity) hfine.grid_fine
  have hhN_pos : 0 < x.stepWords.1.1 := by
    by_contra h0
    have heq : x.stepWords.1.1 = 0 := by omega
    have hhp := c.hyp.h_pos
    have hsh := hfine.stepH.2
    unfold frac at hsh
    rw [heq, Nat.cast_zero, zero_div] at hsh
    linarith
  -- Step 1: Stage C (`evalF0_of_build`)
  have heval := SetupProof.evalF0_of_build E F s κ W₀ T Hx hE c x
    hnum.coord hnum.block hnum.blk hnum.F0 hcost
    hrep.dims hrep.ends hrep.blocks hrep.denom_pos hrep.coeff hrep.grid_pos hrep.lengths
    hrep.flow hrep.slack hrep.load hrep.yBal hrep.yCap hrep.yLoad hrep.tau hrep.linear
    hn_pos hfine.gridBase hfine.stepH hfine.stepAlpha hfine.fineBits hfine.fineWidth
    hfine.fineMargin hfine.fineCost
  obtain ⟨hcOut_s, ⟨primalFn, hprimal_read, hprimal_acc, hbh_len, hbh_id, hbh_ld,
    hbh_grid, hbh_f0⟩, hT_eval⟩ := heval
  -- Shorthands for Stage 1 and Stage 2 objects
  set p1 := Build.pureStage1 x
  set cOut := EvalF0.evalF0 E (s, p1.1)
  set statDummy := Build.staticWithInc (Build.staticNoInc x.1) ([], [])
  set bOut := Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)
  have hout_ctx_eq : out.ctx = ((s, (x.ctxScalars, cOut.2.2, bOut.2.2)), x.res) := by
    change (Build.build E (s, x)).2.1 = _
    rw [build_ctx_eq E s x, hcOut_s]
  have hout_ctx1_eq : out.ctx.1 = (s, (x.ctxScalars, cOut.2.2, bOut.2.2)) := by
    rw [hout_ctx_eq]
  -- Step 2: `CtxRows`, `WordsFine`, `WordsSmall`
  have hbh_len' : cOut.2.2.length = I.m + I.m + I.K := by
    rw [hbh_len, ← card_q c]; omega
  have hctxRows : CtxRows c F (ascSize c) (ascOrder c) out.ctx.1 := by
    rw [hout_ctx1_eq]
    exact BlocksProof.ctxRows_of_buildBlocks c F s x.ctxScalars cOut.2.2
      (statDummy, x.2.1, x.2.2.1)
      hrep.dims hrep.ends hrep.blocks hrep.denom_pos hrep.coeff hrep.grid_pos
      hrep.flow hrep.slack hrep.load hrep.yBal hrep.yCap hrep.yLoad hrep.linear
      hnum.coord hnum.block hnum.blk hcost
      hfine.h hfine.alpha hfine.tau hbh_len' hbh_id hbh_ld
  have hwordsFine : WordsFine c k W₀ j w a x.n (ascSize c) out.ctx.1 := by
    rw [hout_ctx1_eq]
    refine ⟨hfine.bits_pos, hfine.bits, hfine.scale, hfine.widthBase, hfine.width,
      hfine.radiusBits, hfine.fuel, hfine.clamp, hfine.reply, hfine.cap,
      hbh_grid, hfine.radius, hfine.omega, hfine.guard, fun i hsz => ?_⟩
    rw [hbh_f0 i]
    have hemp : univ.filter (fun b => c.saddle.blk b = i) = ∅ := by
      have hcard : (univ.filter (fun b => c.saddle.blk b = i)).card = 0 := by
        rw [← Fintype.card_subtype]; exact hsz
      exact Finset.card_eq_zero.mp hcard
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _
  have hwordsSmall : WordsSmall c.saddle.q V out.ctx.1 := by
    rw [hout_ctx1_eq]
    exact SetupProof.wordsSmall_of_build c s x cOut.2.2 w v j a A (by omega)
      hrep.dims hrep.ends hrep.blocks hnum.blk
      hm_w hJ_w hK_w hD_w hS_w hcoeff_w hflow_w hslack_w hload_w hyBal_w hyCap_w hyLoad_w hlin_w
      hcs_words_v hcs_ratios_v hfine.gridBase hgridBase_v hbh_id hbh_ld hbh_grid
  -- Step 3: `CtxGood` and packet word bound via `ctxGood_of_words`
  have hcurv : ∀ i : Fin c.saddle.q, (src c i (ascOrder c i)).loads = true → 0 < ascSize c i →
      ∃ L₀, CurvatureBound L₀ (localC c i (ascOrder c i)) := by
    intro i hld hsz
    obtain ⟨B, hw, _, _, L₀, hL₀⟩ := hcost.2 i hld hsz
    exact ⟨L₀, localC_finCongr c i hw (ascOrder c i) hL₀⟩
  have hpow_C0_le : 2 ^ (C₀ * (j + 1) * scaleBits d.R) ≤ 2 ^ (A * (j + 1) * scaleBits d.R) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC₀_le_A))
  have hgrid_C0 : 2 ^ (C₀ * (j + 1) * scaleBits d.R) ≤ x.n := by
    have h1 : 2 ^ (A * (j + 1) * scaleBits d.R) ≤ 2 * 2 ^ (A * (j + 1) * scaleBits d.R) := by omega
    exact (hpow_C0_le.trans h1).trans hfine.grid_fine
  have hprimal_A : ∀ b : Fin c.saddle.N,
      (primalFn b : ℝ) / x.n ≤ |c.saddle.F 0 b| ∧
      |c.saddle.F 0 b| - (primalFn b : ℝ) / x.n ≤ 1 / 2 ^ (A * (j + 1) * scaleBits d.R) := by
    intro b
    refine ⟨(hprimal_acc b).1, (hprimal_acc b).2.trans ?_⟩
    have hnr : (0 : ℝ) < (x.n : ℝ) := by exact_mod_cast hn_pos
    have hpr : (0 : ℝ) < (2 : ℝ) ^ (A * (j + 1) * scaleBits d.R) := by positivity
    change (2 : ℝ) / (x.n : ℝ) ≤ 1 / (2 : ℝ) ^ (A * (j + 1) * scaleBits d.R)
    rw [div_le_div_iff₀ hnr hpr, one_mul]
    exact_mod_cast hfine.grid_fine
  have hprimal_C0 : ∀ b : Fin c.saddle.N,
      (primalFn b : ℝ) / x.n ≤ |c.saddle.F 0 b| ∧
      |c.saddle.F 0 b| - (primalFn b : ℝ) / x.n ≤ 1 / 2 ^ (C₀ * (j + 1) * scaleBits d.R) := by
    intro b
    refine ⟨(hprimal_A b).1, (hprimal_A b).2.trans ?_⟩
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast hpow_C0_le
  have hhead_mass : ∀ i : Fin c.saddle.q, 0 < ascSize c i →
      (out.ctx.1.2.2.1.getD i.val default).2.2.2 =
        ∑ b with c.saddle.blk b = i, primalFn b := by
    intro i _
    rw [hout_ctx1_eq]
    exact hbh_f0 i
  obtain ⟨hCtxGood, hPktBound⟩ := hC₀ I d q overlap k c S F κ W₀ hk hk_le j a w x.n
    henv hκ (ascSize c) (ascOrder c) hdata hcurv hn_w hgrid_C0 primalFn hprimal_C0
    out.ctx.1 hctxRows hhead_mass hwordsFine
  -- Step 4: `provider_accurate`, `SampleWords`, and `Mount`
  have henough : 2 ^ CallSetup.bits c hk ≤ x.n := by
    have hd : 2 * denominator c hk =
        2 ^ (max (CallSetup.bits c hk) (Correction.bits (reference c hk)) + 1) := by
      unfold denominator; rw [pow_succ, Nat.mul_comm]
    have hle : CallSetup.bits c hk ≤
        max (CallSetup.bits c hk) (Correction.bits (reference c hk)) + 1 := by omega
    exact (hd ▸ Nat.pow_le_pow_right (by decide) hle).trans hfine.grid
  obtain ⟨response, approximate, hacc⟩ := BlockStep.provider_accurate c k hE hk
    (ascSize c) (ascOrder c) x.n henough out.ctx.1 (by rw [hout_ctx1_eq]) hCtxGood
  have hdd := double_denominator_le c hk x.n hfine.grid response approximate
  let tTrial := ofCall c k hk (storedResponse c x.n response) approximate
  let sampleWords : Cap.Stored.SampleWords tTrial x.n :=
    { primal := primalFn
      error := 2 / (x.n : ℝ)
      lower := fun b => (hprimal_acc b).1
      close := fun b => (hprimal_acc b).2
      grid_le := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      small := by
        have hnr : (0 : ℝ) < (x.n : ℝ) := by exact_mod_cast hn_pos
        rw [div_mul_eq_mul_div, div_le_one hnr]
        have h2 : (2 : ℝ) * (2 : ℝ) ^ tTrial.sampleBits = (2 : ℝ) ^ (tTrial.sampleBits + 1) := by
          rw [pow_succ, mul_comm]
        rw [h2]
        exact_mod_cast hdd.2.1 }
  have hm_pos : 0 < I.m := by exact_mod_cast lt_of_lt_of_le zero_lt_one d.edges
  let m : Mount d (FullCtx S) c hk :=
    { ctx := out.ctx
      n := x.n
      enough := henough
      response := response
      approximate := approximate
      words := sampleWords
      slot := ascSlot c
      oracle := liftOracle E out.ctx (staticOf c x.n (ascSlot c) (offsetWords sampleWords.primal))
      h := ⟨x.stepWords.1.1, x.stepWords.1.2, hfine.stepH.1⟩
      alpha := ⟨x.stepWords.2.1, x.stepWords.2.2, hfine.stepAlpha.1⟩
      layout := callLayout c hm_pos }
  -- Step 5: Wire Cuts → Matrix → Tables via `build_head_tail_spec`
  have hblk_sp := BlocksProof.buildBlocks_block_spec c (statDummy, x.2.1, x.2.2.1)
    hrep.dims hrep.blocks hnum.blk
  dsimp only at hblk_sp
  obtain ⟨hcutNnz_eq, htail_spec⟩ := build_head_tail_spec c hk x hnum hrep
    hhN_pos hfine.stepH hfine.mu hfine.head
  have hout_headOf : ∀ G : FullCtx S × Mutable → List Parts,
      out = headOf m.ctx (m.mounted G) m.slot := by
    intro G
    refine Prod.ext rfl ?_
    exact (build_tail_eq E s x).trans (htail_spec m.ctx (m.mounted G) cOut.2.1 cOut.2.2
      rfl hprimal_read hbh_f0)
  -- Step 6: `GatherBounded V`
  have hmu_bounds : 0 ≤ c.saddle.mu ∧ c.saddle.mu ≤ (2 ^ v : ℕ) := by
    rw [hfine.mu.2]
    unfold frac
    refine ⟨by positivity, ?_⟩
    have hden_ge1 : (1 : ℝ) ≤ (x.muWords.2 : ℝ) := by exact_mod_cast hfine.mu.1
    calc (x.muWords.1 : ℝ) / (x.muWords.2 : ℝ)
        ≤ (x.muWords.1 : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hden_ge1
      _ = (x.muWords.1 : ℝ) := div_one _
      _ ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast hmuN_v
  have hC0_size_le_V : C₀ * sizeUnit d.R j w a ≤ V := by
    unfold sizeUnit
    rw [hV_def, mul_assoc]
    have h1 : w + scaleBits d.R + a + 1 ≤ w + v + scaleBits d.R + a + 1 := by omega
    have h2 : (j + 1) * (w + scaleBits d.R + a + 1) ≤ (j + 1) * (w + v + scaleBits d.R + a + 1) :=
      Nat.mul_le_mul_left _ h1
    exact Nat.mul_le_mul hC₀_le_A h2
  have hgather : ∀ z, LiveState c x.n z → ∀ (i : Fin c.saddle.q) (fuel : ℕ),
      (∀ p ∈ z.1.1, magnitude p ≤ 2 ^ V) →
      (∀ u ∈ z.1.2.1, magnitude u.1 ≤ 2 ^ V ∧ magnitude u.2.1 ≤ 2 ^ V ∧ u.2.2 ≤ 2 ^ V) →
      GatherBounded V (inner (out.ctx, selectedAt out.fixed z i.val fuel)) := by
    intro z hz i fuel hprim hcol
    let G0 : FullCtx S × Mutable → List Parts := fun _ => []
    have hho := hout_headOf G0
    have hfixed : out.fixed = (headOf out.ctx (m.mounted G0) (ascSlot c)).fixed :=
      congrArg Head.fixed hho
    have hfixed' : out.fixed = (headOf out.ctx.1 (m.mounted G0) (ascSlot c)).fixed :=
      hfixed.trans (headOf_fixed_eq out.ctx out.ctx.1 (m.mounted G0) (ascSlot c))
    rw [hfixed']
    exact SetupProof.gatherBounded_of_headOf c hk out.ctx.1 (m.mounted G0) z i fuel j a w v A
      (by omega) henv hn_w hmu_bounds
      (hPktBound V hC0_size_le_V hwordsSmall (offsetWords sampleWords.primal) z hz i)
      hprim hcol
  -- Step 7: Assemble all 3 conclusions of `setup_region`!
  have hmem_ends_len : out.ctx.1.2.2.2.1.length = c.saddle.q := by
    rw [hout_ctx1_eq]
    change (Blocks.memberEnds statDummy.1.2.1 bOut.2.1.2.1.1).length = c.saddle.q
    unfold Blocks.memberEnds
    simp only [List.length_map, List.length_range]
    have hm' : statDummy.1.2.1 = I.m := by rw [show statDummy.1 = (I.n, I.m, I.J, I.K) from hrep.dims]
    rw [hm', hblk_sp.2.1, ← card_q c]; omega
  have hmem_flat_len : out.ctx.1.2.2.2.2.length = c.saddle.N := by
    rw [hout_ctx1_eq]
    change (Blocks.memberRows _).length = c.saddle.N
    unfold Blocks.memberRows Blocks.memberRowCount Blocks.toRowInput
    simp only [List.length_map, List.length_range]
    have hm' : statDummy.1.2.1 = I.m := by rw [show statDummy.1 = (I.n, I.m, I.J, I.K) from hrep.dims]
    have hbl' : (Bucket.bucketIndices statDummy.1.2.2.2 statDummy.2.2.1).2.2.1.length = I.J := by
      have := hblk_sp.2.2.1
      unfold bOut Blocks.buildBlocks at this
      exact this
    rw [hm', hbl', ← card_N c]; omega
  refine ⟨Build.build_fst E (s, x), ?_, ?_⟩
  · -- `Meets`
    refine ⟨by rw [hout_ctx1_eq], by rw [hout_ctx_eq], hmem_ends_len, hmem_flat_len,
      hCtxGood, hctxRows,
      by rw [hout_ctx1_eq], hwordsFine, hwordsSmall, hgather, ⟨m, rfl, rfl, rfl, rfl,
        hfine.stepH.2.symm, hfine.stepAlpha.2.symm, rfl, rfl, ?_, ?_,
        fun i => by rw [hout_ctx1_eq]; exact hbh_f0 i, hprimal_A, fun G => ?_⟩⟩
    · intro u e
      change e ∈ (univ.filter fun e' => I.G.tail e' = u ∨ I.G.head e' = u).toList ↔
        I.G.tail e = u ∨ I.G.head e = u
      simp
    · intro kk
      change (c.cuts.get kk).toList.toFinset = c.cuts.get kk
      exact Finset.toList_toFinset _
    · refine ⟨hout_headOf G, ?_, hdd.2.2, hacc sampleWords (fun z => G (m.ctx, z)),
        BlockStep.answers_bounded c k E hk (m.mounted G) hCtxGood (offsetWords sampleWords.primal)⟩
      -- `Reads (liftProvider E) out m.oracle`
      intro z i fuel
      have hpr := BlockStep.provider_reads E (headOf out.ctx.1 (m.mounted G) (ascSlot c)) z i fuel
      have hho := hout_headOf G
      have hfix_eq : out.fixed = (headOf out.ctx.1 (m.mounted G) (ascSlot c)).fixed :=
        (congrArg Head.fixed hho).trans (headOf_fixed_eq out.ctx out.ctx.1 (m.mounted G) (ascSlot c))
      change BlockStep.provider E (out.ctx.1, selectedAt out.fixed z i fuel) =
        BlockStep.oracle E out.ctx.1 (staticOf c x.n (ascSlot c) (offsetWords sampleWords.primal)) z i
      rw [hfix_eq]
      exact hpr
  · -- Cost bound via `work_bound_of_volume`
    have hwb := SetupProof.work_bound_of_volume E c (T x.fine.1.2.2 x.fine.1.1) s x j a w v A
      h3000_le_A hrep.dims hrep.ends hrep.blocks hrep.inc_length hrep.inc
      hrep.coeff.1 hrep.demand.1 hrep.cap.1 hrep.lengths hrep.linear_length hrep.cuts_length
      hrep.cuts hm_w hK_w hn_w hload_w hτN_w hhD_v hαD_v hexpCap_v
      hnum.blk hnum.M hcutNnz_eq hT_eval
    dsimp only at hwb
    generalize (Build.buildRegion E).plan.cost (s, x) = costTotal at hwb ⊢
    exact hwb

/-- **Satisfiability** (rule 7). On a finite call with rational curvature constant, for
every constant `A` there are words that represent it, meet every scale condition and are
bounded. -/
theorem exists_words {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {k : ℕ} (hk : BlockWidth I k) (κ : ℝ) (W₀ A j a : ℕ)
    (hfin : FiniteCall c 0 0) (hL : ∃ b : ℚ, d.L = b) :
    ∃ (x : Words) (w v : ℕ), Represents c x ∧ Fine c hk κ W₀ A j a w x ∧ x.Bounded w v ∧
      DataWidths c k (ascSize c) (ascOrder c) w ∧ W₀ ≤ 2 ^ w := by
  classical
  have _ := hL
  -- 1. Static words: common denominator `D` for `coeff`, `shiftedDemand`, `cap`
  obtain ⟨D, hD_pos, hcf_z, hdm_z, hcp_z⟩ := WordsHelp.exists_common_denom3
    I.coeff I.shiftedDemand I.cap hfin.coeff
    (WordsHelp.shiftedDemand_mem_ratField hfin) (WordsHelp.cap_mem_ratField hfin)
  choose cfZ hcfZ using hcf_z
  choose dmZ hdmZ using hdm_z
  choose cpZ hcpZ using hcp_z
  let incSeg := WordsHelp.finsetSegments (fun u : Fin I.n =>
    univ.filter fun e : Fin I.m => I.G.tail e = u ∨ I.G.head e = u)
  let staticW : StaticWords :=
    ((I.n, I.m, I.J, I.K),
     List.ofFn (fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val)),
     List.ofFn (fun l : Fin I.J => (I.block l).val),
     incSeg,
     (D,
      List.ofFn (fun e : Fin I.m => WordsHelp.intParts (cfZ e)),
      List.ofFn (fun u : Fin I.n => WordsHelp.intParts (dmZ u)),
      List.ofFn (fun e : Fin I.m => WordsHelp.intParts (cpZ e))))
  -- 2. Point words on common positive grid `S`
  obtain ⟨S_pt, hS_pos, hfl_n, hsl_n, hld_n, hyB_p, hyC_p, hyL_p⟩ :=
    WordsHelp.exists_point_grid c hfin
  choose flN hflN using hfl_n
  choose slN hslN using hsl_n
  choose ldN hldN using hld_n
  choose yBP hyBP using hyB_p
  choose yCP hyCP using hyC_p
  choose yLP hyLP using hyL_p
  let pointW : PointWords :=
    (S_pt,
     (List.ofFn flN, List.ofFn slN, List.ofFn ldN),
     (List.ofFn yBP, List.ofFn yCP, List.ofFn yLP))
  -- 3. Stage words (`tau` and linear penalties `c.s.st.c`)
  obtain ⟨tauW, htau_pos, htau_eq⟩ := WordsHelp.exists_nonneg_frac hfin.tau c.active.ipm.1.tau_pos.le
  have hlin_ex : ∀ y : I.Coord, ∃ p : ℕ × ℕ, 0 < p.2 ∧ c.s.st.c y = (p.1 : ℝ) / p.2 :=
    fun y => WordsHelp.exists_nonneg_frac (hfin.linear y) (c.active.ipm.1.c_nonneg y)
  choose linW hlinW using hlin_ex
  let linList : List (ℕ × ℕ) := List.ofFn fun idx : Fin (I.m + (I.m + I.J)) =>
    linW ((numC I).symm idx)
  let stageW : StageWords := (tauW, linList)
  -- 4. Cut words
  let cutW : CutWords := WordsHelp.finsetSegments (fun kk : Fin c.cuts.length => c.cuts.get kk)
  -- 5. Response grid `nG` (fixed before `w`, since it only depends on `c, hk, A, j, d.R`)
  let nG : ℕ := max (2 * denominator c hk) (2 * 2 ^ (A * (j + 1) * scaleBits d.R))
  have hnG_pos : 0 < nG := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  -- 6. Choose data width `w` (note `x.dataNats` depends ONLY on `staticW, pointW, stageW, cutW, nG`!)
  obtain ⟨w_dw, hw_dw⟩ := WordsHelp.exists_dataWidths_of_finite c (ascSize c) (ascOrder c) hfin
  let dummyRes : ResWords := ((nG, 0, 0), (0, 0, 0), (0, 0, 0))
  let dummyHead : HeadScalars :=
    let t := reference c hk
    (ceilReal (nG * nG) (rate t.U (t.s * t.k)), ceilReal nG (cutoff t.U),
      Cap.limit (callPlan c k).K (2 / t.k), FinalCheck.threshold t nG, (callPlan c k).K,
      (callPlan c k).bits, (callPlan c k).D, ⌈2 * (1 + priceBound t.U)⌉₊)
  -- Rational call scalars
  obtain ⟨hmu_rat, hh_rat, hα_rat, hR_rat, hω_rat, hρ_rat⟩ := WordsHelp.call_scalars_rat (k := k) c hfin
  have hmu_nn : 0 ≤ c.saddle.mu := by
    change 0 ≤ c.params.mu
    unfold RefineParameters.mu kappa
    have hα : 0 < c.params.alpha := c.hyp.α_pos
    have hell : (0 : ℝ) ≤ (c.params.ell : ℝ) := Nat.cast_nonneg _
    positivity
  obtain ⟨muW, hmu_pos, hmu_eq⟩ := WordsHelp.exists_nonneg_frac hmu_rat hmu_nn
  obtain ⟨hW, hhW_pos, hhW_eq⟩ := WordsHelp.exists_nonneg_frac hh_rat c.hyp.h_pos.le
  obtain ⟨αW, hαW_pos, hαW_eq⟩ := WordsHelp.exists_nonneg_frac hα_rat c.hyp.α_pos.le
  obtain ⟨qh, hqh⟩ := WordsHelp.rat_of_mem hh_rat
  obtain ⟨qα, hqα⟩ := WordsHelp.rat_of_mem hα_rat
  obtain ⟨qτ, hqτ⟩ := WordsHelp.rat_of_mem hfin.tau
  obtain ⟨qR, hqR⟩ := WordsHelp.rat_of_mem hR_rat
  obtain ⟨qω, hqω⟩ := WordsHelp.rat_of_mem hω_rat
  obtain ⟨qρ, hqρ⟩ := WordsHelp.rat_of_mem hρ_rat
  -- Measure `dataNats` using a placeholder `x0` with the same `staticW, pointW, stageW, cutW, nG`
  let x0_data : List ℕ :=
    ([staticW.1.1, staticW.1.2.1, staticW.1.2.2.1, staticW.1.2.2.2] : List ℕ) ++
      staticW.2.1.flatMap (fun e => [e.1, e.2.1, e.2.2]) ++ staticW.2.2.1 ++
      staticW.2.2.2.1.1 ++ staticW.2.2.2.1.2 ++ [staticW.2.2.2.2.1] ++
      Words.parts staticW.2.2.2.2.2.1 ++ Words.parts staticW.2.2.2.2.2.2.1 ++
      Words.parts staticW.2.2.2.2.2.2.2 ++
      [pointW.1] ++ pointW.2.1.1 ++ pointW.2.1.2.1 ++ pointW.2.1.2.2 ++
      Words.parts pointW.2.2.1 ++ Words.parts pointW.2.2.2.1 ++ Words.parts pointW.2.2.2.2 ++
      [stageW.1.1, stageW.1.2] ++ stageW.2.flatMap (fun p => [p.1, p.2]) ++
      cutW.1 ++ cutW.2 ++ [nG]
  obtain ⟨w_data, hw_data⟩ := WordsHelp.exists_pow_bound x0_data
  let w : ℕ := max w_dw (max w_data (Nat.clog 2 (W₀ + 1)))
  have hw_le_dw : w_dw ≤ w := le_max_left _ _
  have hw_le_data : w_data ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hW0_le_w : W₀ ≤ 2 ^ w := by
    have h1 : W₀ ≤ W₀ + 1 := Nat.le_succ _
    have h2 : W₀ + 1 ≤ 2 ^ Nat.clog 2 (W₀ + 1) := Nat.le_pow_clog (by decide) _
    have h3 : Nat.clog 2 (W₀ + 1) ≤ w := (le_max_right _ _).trans (le_max_right _ _)
    exact (h1.trans h2).trans (Nat.pow_le_pow_right (by decide) h3)
  -- 7. Block-step scalars (`CtxScalars`) depending on `w`
  let b_ctx : ℕ := max 1 (a + (166 * j + 4669) * scaleBits d.R)
  let B_rad : ℕ := (166 * j + 4669) * scaleBits d.R + 1
  let W_ctx : ℕ := max W₀ (2 * B_rad + 120 * sizeUnit d.R j w a)
  let fuelH : ℕ := Nat.clog 2 (40 * sizeUnit d.R j w a + 1)
  let K_clamp : ℕ := frameBound B_rad
  let P_rep : ℕ := 2 ^ (5000 * sizeUnit d.R j w a)
  let ctxSc : CtxScalars :=
    ((b_ctx, BlockFlow.Applications.Circuit.Precision.scale b_ctx, W_ctx),
     (B_rad, fuelH, K_clamp),
     ((P_rep, P_rep),
      ((encode qh, encode qα, encode qτ), (encode qR, encode qω, encode qρ))))
  -- 8. `F 0` fine words
  let δ : Ratio := ((1, 0), 4 * nG)
  have hδ_dec : RationalWords.decode δ = (1 : ℚ) / (4 * nG : ℕ) := by
    rw [RationalWords.decode_eq]
    change (((1 : ℤ) - (0 : ℤ) : ℤ) : ℚ) / ((4 * nG : ℕ) : ℚ) = _
    simp
  have hδ_pos : (0 : ℚ) < RationalWords.decode δ := by
    rw [hδ_dec]; positivity
  let cbar : ℝ := ∑ B : Fin I.K, I.cost B (I.loadOf c.t.X)
  have hcbar_le : ∀ B : Fin I.K, I.cost B (I.loadOf c.t.X) ≤ cbar := fun B =>
    Finset.single_le_sum (f := fun B' => I.cost B' (I.loadOf c.t.X))
      (fun B' _ => I.cost_nonneg B' _ (fun l => (c.hyp.pos (.inr (.inr l))).le))
      (Finset.mem_univ B)
  let b_fine : ℕ := max 1 ⌈κ * max 1 (c.s.st.tau * cbar /
    (c.params.alpha * c.params.h * (RationalWords.decode δ : ℝ)))⌉₊
  let S_fine : ℕ := BlockFlow.Applications.Circuit.Precision.scale b_fine
  let W_fine : ℕ := max W₀ w
  let expCap : ℕ := ∑ l : Fin I.J, ⌈(|costGrad I.totalCost (I.loadOf c.t.X) l| +
    cbar / c.t.X (.inr (.inr l))) * (S_fine : ℝ)⌉₊
  let fineW : FineWords := ((b_fine, S_fine, W_fine), δ, expCap)
  let scalesW : ScaleWords :=
    (nG, ctxSc, (2 ^ (2 * B_rad + 6), muW), (hW, αW), dummyHead, fineW)
  let x : Words := (staticW, pointW, stageW, cutW, scalesW, dummyRes)
  -- 9. Choose scale width `v`
  obtain ⟨v, hv⟩ := WordsHelp.exists_pow_bound x.scaleNats
  refine ⟨x, w, v, ?_, ?_, ?_, WordsHelp.dataWidths_mono hw_dw hw_le_dw, hW0_le_w⟩
  · -- `Represents c x`
    refine ⟨rfl, rfl, rfl, WordsHelp.finsetSegments_length _, fun u => ?_, hD_pos,
      ⟨by simp [x, Words.static, staticW], fun e => ?_⟩,
      ⟨by simp [x, Words.static, staticW], fun u => ?_⟩,
      ⟨by simp [x, Words.static, staticW], fun e => ?_⟩,
      hS_pos,
      ⟨by simp [x, Words.point, pointW], by simp [x, Words.point, pointW],
       by simp [x, Words.point, pointW], by simp [x, Words.point, pointW],
       by simp [x, Words.point, pointW], by simp [x, Words.point, pointW]⟩,
      fun e => ?_, fun e => ?_, fun l => ?_,
      fun u => ?_, fun e => ?_, fun l => ?_,
      ⟨htau_pos, htau_eq⟩, by simp [x, Words.stage, stageW, linList], fun y => ?_,
      WordsHelp.finsetSegments_length _, fun kk => WordsHelp.finsetSegments_slice _ kk⟩
    · have hs := WordsHelp.finsetSegments_slice (fun u' : Fin I.n =>
        univ.filter fun e : Fin I.m => I.G.tail e = u' ∨ I.G.head e = u') u
      simpa [x, Words.static, staticW, incSeg] using hs
    · change FixedGrid.value D ((List.ofFn fun e' : Fin I.m => WordsHelp.intParts (cfZ e')).getD e.val default) = _
      simp [List.getD_eq_getElem?_getD, e.isLt, WordsHelp.value_intParts, hcfZ e]
    · change FixedGrid.value D ((List.ofFn fun u' : Fin I.n => WordsHelp.intParts (dmZ u')).getD u.val default) = _
      simp [List.getD_eq_getElem?_getD, u.isLt, WordsHelp.value_intParts, hdmZ u]
    · change FixedGrid.value D ((List.ofFn fun e' : Fin I.m => WordsHelp.intParts (cpZ e')).getD e.val default) = _
      simp [List.getD_eq_getElem?_getD, e.isLt, WordsHelp.value_intParts, hcpZ e]
    · change c.t.X (.inl e) = ((List.ofFn flN).getD e.val 0 : ℝ) / S_pt
      simp [List.getD_eq_getElem?_getD, e.isLt, hflN e]
    · change c.t.X (.inr (.inl e)) = ((List.ofFn slN).getD e.val 0 : ℝ) / S_pt
      simp [List.getD_eq_getElem?_getD, e.isLt, hslN e]
    · change c.t.X (.inr (.inr l)) = ((List.ofFn ldN).getD l.val 0 : ℝ) / S_pt
      simp [List.getD_eq_getElem?_getD, l.isLt, hldN l]
    · change c.s.y (.inl u) = FixedGrid.value S_pt ((List.ofFn yBP).getD u.val default)
      simp [List.getD_eq_getElem?_getD, u.isLt, hyBP u]
    · change c.s.y (.inr (.inl e)) = FixedGrid.value S_pt ((List.ofFn yCP).getD e.val default)
      simp [List.getD_eq_getElem?_getD, e.isLt, hyCP e]
    · change c.s.y (.inr (.inr l)) = FixedGrid.value S_pt ((List.ofFn yLP).getD l.val default)
      simp [List.getD_eq_getElem?_getD, l.isLt, hyLP l]
    · change 0 < (linList.getD (numC I y).val (0, 0)).2 ∧
        c.s.st.c y = frac (linList.getD (numC I y).val (0, 0))
      have hget : linList.getD (numC I y).val (0, 0) = linW y := by
        simp [linList, List.getD_eq_getElem?_getD, (numC I y).isLt]
      rw [hget]
      exact hlinW y
  · -- `Fine c hk κ W₀ A j a w x`
    have hdec_enc : ∀ r : ℚ, (RationalWords.decode (encode r) : ℝ) = (r : ℝ) := fun r =>
      congrArg ((↑) : ℚ → ℝ) (RationalWords.domain.left r)
    refine ⟨(hdec_enc qh).trans hqh, (hdec_enc qα).trans hqα, (hdec_enc qτ).trans hqτ,
      (hdec_enc qR).trans hqR, (hdec_enc qω).trans hqω, (hdec_enc qρ).trans hqρ,
      ⟨hmu_pos, hmu_eq⟩, ⟨hhW_pos, hhW_eq⟩, ⟨hαW_pos, hαW_eq⟩, rfl,
      le_max_left _ _, le_max_right _ _, rfl,
      le_max_left _ _, le_max_right _ _, rfl, le_max_left _ _, le_max_right _ _, le_rfl,
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _), le_rfl, le_rfl, le_rfl, rfl,
      ⟨le_max_left _ _, rfl⟩, ⟨le_max_left _ _, fun l => ?_⟩, ⟨hδ_pos, ?_⟩,
      ⟨cbar, hcbar_le, ?_, fun l => ?_⟩⟩
    · -- `SignedRatio.Fits (((load_l, 0), S_pt) : Ratio) W_fine`
      have hld_mem : pointW.2.1.2.2.getD l.val 0 ∈ x0_data := by
        have hget : pointW.2.1.2.2.getD l.val 0 = ldN l := by
          simp [pointW, List.getD_eq_getElem?_getD, l.isLt]
        rw [hget]
        have hmem_l : ldN l ∈ pointW.2.1.2.2 := List.mem_ofFn.mpr ⟨l, rfl⟩
        simp [x0_data, hmem_l]
      have hS_mem : pointW.1 ∈ x0_data := by simp [x0_data]
      have h1 : pointW.2.1.2.2.getD l.val 0 ≤ 2 ^ W_fine :=
        (hw_data _ hld_mem).trans (Nat.pow_le_pow_right (by decide) (hw_le_data.trans (le_max_right _ _)))
      have h2 : pointW.1 ≤ 2 ^ W_fine :=
        (hw_data _ hS_mem).trans (Nat.pow_le_pow_right (by decide) (hw_le_data.trans (le_max_right _ _)))
      exact ⟨by change magnitude (pointW.2.1.2.2.getD l.val 0, 0) ≤ 2 ^ W_fine; simpa [magnitude] using h1, h2⟩
    · -- `4 * decode δ ≤ 1 / nG`
      change 4 * (RationalWords.decode δ : ℝ) ≤ 1 / (nG : ℝ)
      rw [hδ_dec]
      push_cast
      have hnG_ne : (nG : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnG_pos.ne'
      have : (4 : ℝ) * (1 / (4 * (nG : ℝ))) = 1 / (nG : ℝ) := by field_simp [hnG_ne]
      linarith
    · -- `κ * max 1 (...) ≤ 2 ^ b_fine`
      set Rval : ℝ := κ * max 1 (c.s.st.tau * cbar /
        (c.params.alpha * c.params.h * (RationalWords.decode δ : ℝ)))
      have h1 : Rval ≤ (⌈Rval⌉₊ : ℝ) := Nat.le_ceil Rval
      have h2 : (⌈Rval⌉₊ : ℝ) ≤ (b_fine : ℝ) := by exact_mod_cast le_max_right 1 ⌈Rval⌉₊
      have h3 : (b_fine : ℝ) ≤ (2 : ℝ) ^ b_fine := by exact_mod_cast (Nat.lt_two_pow_self (n := b_fine)).le
      exact h1.trans (h2.trans h3)
    · -- `(|grad_l| + cbar / X_l) * S_fine ≤ expCap`
      set term : ℝ := (|costGrad I.totalCost (I.loadOf c.t.X) l| +
        cbar / c.t.X (.inr (.inr l))) * (S_fine : ℝ)
      have h1 : term ≤ (⌈term⌉₊ : ℝ) := Nat.le_ceil term
      have h2 : ⌈term⌉₊ ≤ expCap :=
        Finset.single_le_sum (f := fun l' : Fin I.J =>
          ⌈(|costGrad I.totalCost (I.loadOf c.t.X) l'| +
            cbar / c.t.X (.inr (.inr l'))) * (S_fine : ℝ)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      exact h1.trans (by exact_mod_cast h2)
  · -- `x.Bounded w v`
    refine ⟨fun u hu => (hw_data u hu).trans (Nat.pow_le_pow_right (by decide) hw_le_data), hv⟩

end

end BlockFlow.Word.Setup
