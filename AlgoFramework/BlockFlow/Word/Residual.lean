import BlockFlow.Word.BlockStep.Sizes
import BlockFlow.Word.Refine
import BlockFlow.Word.Residual.Math
import BlockFlow.Word.Residual.Region

/-! # The compiled residual estimator (WP4c, D78), interface

One region computes, for every global primal coordinate `c`, an estimate of
`S.F r c` on the grid `n`, block by block. It reads the context of the block
step (`BlockStep.Ctx`: store, `h`, `α`, `τ`, block heads and member rows) and a
few residual words.

A block with cost loads is *flagged* unless
* every member has `1 ≤ D * (1 + h r)`;
* the value reply decodes, with exponent within the caps, to at most `Cmax`;
* every gradient entry decodes with exponent within the cap `M`.
All members of a flagged block get the sentinel word `V`, which forces the final
check to reject. So the estimator is outward on every live state. On the good
event (small Lyapunov potential) no block is flagged (`distance_le`, then the
progress and cost-growth bounds).

A float is converted to a rational only when its binary exponent is at most
`log₂ M`; an exponent below `-log₂ T` gives `0`. No scale is computed from a
small parameter: `n`, `D`, `Cmax`, `M`, `T`, `V`, `b`, `S = 2 ^ b` and the
request width `W` are all input words. Empty blocks and blocks without cost
loads make no evaluator call. -/

namespace BlockFlow.Word.Residual

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.BlockStep.Sizes
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-! ## Words and context -/

/-- The residual words `((n, D, Cmax), (M, T, V), (b, S, W))`: the grid, the
margin denominator, the value cap, the exponent cap, the tiny-value floor, the
sentinel numerator, and the evaluator precision, scale and request width. -/
abbrev Words3 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

namespace Words3

variable (w : Words3)

def n : ℕ := w.1.1
def D : ℕ := w.1.2.1
def Cmax : ℕ := w.1.2.2
def M : ℕ := w.2.1.1
def T : ℕ := w.2.1.2.1
def V : ℕ := w.2.1.2.2
def bits : ℕ := w.2.2.1
def scaleWord : ℕ := w.2.2.2.1
def width : ℕ := w.2.2.2.2

end Words3

/-- The block-step context and the residual words. -/
abbrev ResCtx (S : Type) := BlockStep.Ctx S × Words3

/-! ## The source function -/

section Source

variable {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)

/-- A returned float as a rational, under the exponent caps. `none` means the
magnitude is above the cap. -/
def floatQ (M T S : ℕ) (w : SignedWords) : Option ℚ :=
  if w.2.2 = 0 then some 0
  else if 0 ≤ integer w.2.1 then
    if 2 ^ (integer w.2.1).toNat ≤ M then some (replyValue S w) else none
  else if 2 ^ (-integer w.2.1).toNat ≤ T then some (replyValue S w) else some 0

/-- Member rows of block `i`. -/
def rowsAt (x : ResCtx S) (i : ℕ) : List CtxMember := Segments.slice x.1.2.2.2 i

/-- The head of block `i`: cost block id and load flag (the rest is unused). -/
def headAt (x : ResCtx S) (i : ℕ) : BlockHead := x.1.2.2.1.getD i default

def hQ (x : ResCtx S) : ℚ := Engine.RationalWords.decode x.1.2.1.2.2.2.1.1

def alphaQ (x : ResCtx S) : ℚ := Engine.RationalWords.decode x.1.2.1.2.2.2.1.2.1

def tauQ (x : ResCtx S) : ℚ := Engine.RationalWords.decode x.1.2.1.2.2.2.1.2.2

/-- The move factor `1 + h r` of a member at the state `z`. -/
def factor (x : ResCtx S) (z : Mutable) (m : CtxMember) : ℚ :=
  1 + hQ x * gridVal x.2.n (Storage.read z.1.1 m.1)

/-- The evaluator request of block `i`. -/
def request (x : ResCtx S) (z : Mutable) (i : ℕ) : Eval.Request :=
  ((headAt x i).1, x.2.bits, x.2.scaleWord, x.2.width,
    (rowsAt x i).map fun m => encode (Engine.RationalWords.decode m.2.1 * factor x z m))

/-- Block `i` calls the evaluator: it has loads, members, and passes the margin
test. -/
def calls (x : ResCtx S) (z : Mutable) (i : ℕ) : Bool :=
  decide ((headAt x i).2.1 ≠ 0 ∧ rowsAt x i ≠ [] ∧
    ∀ m ∈ rowsAt x i, 1 ≤ (x.2.D : ℚ) * factor x z m)

/-- The reply accepted: capped value and every capped gradient entry. -/
def decodeReply (w : Words3) (l : ℕ) (y : Eval.Answer) : Option (List ℚ) :=
  match floatQ w.M w.T w.scaleWord (0, y.1) with
  | none => none
  | some v =>
    if v ≤ (w.Cmax : ℚ) then
      (List.range l).mapM fun j => floatQ w.M w.T w.scaleWord (y.2.getD j default)
    else none

/-- The scaled cost gradient of block `i`; `none` flags the block. -/
def blockGrad (x : ResCtx S) (z : Mutable) (i : ℕ) : Option (List ℚ) :=
  if (headAt x i).2.1 = 0 ∨ rowsAt x i = [] then
    some (List.replicate (rowsAt x i).length 0)
  else if calls x z i then
    decodeReply x.2 (rowsAt x i).length (E.run (x.1.1, request x z i)).2
  else none

/-- `base / (α h) * (τ g + linear - mult / z - price)`. -/
def memberF (x : ResCtx S) (z : Mutable) (m : CtxMember) (g : ℚ) : ℚ :=
  let base := Engine.RationalWords.decode m.2.1
  base / (alphaQ x * hQ x) *
    (tauQ x * g + Engine.RationalWords.decode m.2.2.1 -
      Engine.RationalWords.decode m.2.2.2.2 / (base * factor x z m) -
      Engine.RationalWords.decode m.2.2.2.1)

/-- The `(coordinate, grid word)` writes of block `i`. -/
def blockWrites (x : ResCtx S) (z : Mutable) (i : ℕ) : List (ℕ × Parts) :=
  match blockGrad E x z i with
  | some gs => (rowsAt x i).mapIdx fun j m =>
      (m.1, SignedRatio.convert x.2.n (encode (memberF x z m (gs.getD j 0))))
  | none => (rowsAt x i).map fun m => (m.1, (x.2.V, 0))

/-- The estimates of `F`, in global coordinate order. -/
def residualF (y : ResCtx S × Mutable) : List Parts :=
  (List.range y.1.1.2.2.1.length).foldl
    (fun bank i => (blockWrites E y.1 y.2 i).foldl (fun b p => b.set p.1 p.2) bank)
    (List.replicate y.2.1.1.length (0, 0))

/-! ## The compiled region and its cost -/

/-- Work of the evaluator call of block `i`, if it makes one. -/
noncomputable def callCost (y : ResCtx S × Mutable) (i : ℕ) : ℕ :=
  if calls y.1 y.2 i then E.region.plan.cost (y.1.1.1, request y.1 y.2 i) else 0

/-- Every word the estimator reads, replies included, has at most `w` bits. -/
structure ResBounded (w : ℕ) (y : ResCtx S × Mutable) : Prop where
  nat : ∀ a ∈ [y.1.2.n, y.1.2.D, y.1.2.Cmax, y.1.2.M, y.1.2.T, y.1.2.V, y.1.2.bits,
    y.1.2.scaleWord, y.1.2.width], a ≤ 2 ^ w
  scalar : SignedRatio.Fits y.1.1.2.1.2.2.2.1.1 w ∧ SignedRatio.Fits y.1.1.2.1.2.2.2.1.2.1 w ∧
    SignedRatio.Fits y.1.1.2.1.2.2.2.1.2.2 w
  member : ∀ m ∈ y.1.1.2.2.2.2, SignedRatio.Fits m.2.1 w ∧ SignedRatio.Fits m.2.2.1 w ∧
    SignedRatio.Fits m.2.2.2.1 w ∧ SignedRatio.Fits m.2.2.2.2 w
  primals : ∀ p ∈ y.2.1.1, magnitude p ≤ 2 ^ w
  reply : ∀ i, calls y.1 y.2 i →
    let a := (E.run (y.1.1.1, request y.1 y.2 i)).2
    magnitude a.1.1 ≤ 2 ^ w ∧ a.1.2 ≤ 2 ^ w ∧
      ∀ g ∈ a.2, magnitude g.2.1 ≤ 2 ^ w ∧ g.2.2 ≤ 2 ^ w

/-- One compiled region, fixed before the input. Its work is the evaluator
calls plus a linear pass over blocks, members and coordinates, with a
polynomial factor in the word length. -/
theorem residual_region [Loader (ResCtx S)] [Layout.MetricBound (ResCtx S)] :
    ∃ (region : VerifiedRegion (fun y : ResCtx S × Mutable => (y, residualF E y)))
      (A e : ℕ), ∀ y w, ResBounded E w y →
        region.plan.cost y ≤
          ∑ i ∈ range y.1.1.2.2.1.length, callCost E y i +
          A * (y.2.1.1.length + y.1.1.2.2.1.length +
              ∑ i ∈ range y.1.1.2.2.1.length, (rowsAt y.1 i).length + 1) * (w + 1) ^ e := by
  refine ⟨(Region.fullRegion E).congr (fun _ => rfl), 100, 1, fun y w hb => ?_⟩
  have hn : y.1.2.1.1 ≤ 2 ^ w := hb.nat y.1.2.n (by simp)
  have hM : y.1.2.2.1.1 ≤ 2 ^ w := hb.nat y.1.2.M (by simp)
  have hT : y.1.2.2.1.2.1 ≤ 2 ^ w := hb.nat y.1.2.T (by simp)
  exact Region.fullRegion_cost E y w hn hM hT hb.scalar.1 (fun m hm => (hb.member m hm).1) hb.primals

end Source

/-! ## Contracts of the context -/

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- The residual words are fine enough for the trial `t`. Every bound is a
"large enough" condition on an input word. `κ` and `W₀` are the evaluator's
constants. -/
structure Fine {S : Type} [Layout S] [Formalgo.Code S ℕ] {D K : ℕ}
    (t : Trial c.saddle D K) (κ : ℝ) (W₀ : ℕ) (size : Fin c.saddle.q → ℕ)
    (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)) (n : ℕ) (x : ResCtx S) : Prop where
  grid : x.2.n = n
  residual : 2 ^ t.primalResidualBits ≤ n
  margin : 2 * (progressBound c + 2) ≤ x.2.D
  cap : ∀ i : Fin c.saddle.q,
    4 * Local.growth d.L (progressBound c) (baseCost c) ≤
      x.2.Cmax * (src c i (order i)).tau
  one_le_bits : 1 ≤ x.2.bits
  scale : x.2.scaleWord = BlockFlow.Applications.Circuit.Precision.scale x.2.bits
  widthBase : W₀ ≤ x.2.width
  accuracy : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ κ ≤ ε * 2 ^ x.2.bits ∧
    ∀ i : Fin c.saddle.q,
      (src c i (order i)).tau * ε * (2 * (x.2.Cmax + 1)) * x.2.D /
          ((src c i (order i)).alpha * (src c i (order i)).h) ≤
        FinalCheck.toleranceHalf t / 8
  two_le_floor : 2 ≤ x.2.T
  floor : ∀ (i : Fin c.saddle.q) (j : Fin (size i)),
    (src c i (order i)).tau * (src c i (order i)).base j * (2 / x.2.T) /
        ((src c i (order i)).alpha * (src c i (order i)).h) ≤
      FinalCheck.toleranceHalf t / 8
  valueCap : (x.2.scaleWord : ℝ) * x.2.Cmax ≤ x.2.M
  gradCap : ∀ (i : Fin c.saddle.q) (j : Fin (size i)),
    (x.2.scaleWord : ℝ) * (5 * d.L + 1) * x.2.Cmax * x.2.D ≤
      x.2.M * (src c i (order i)).base j
  sentinel : t.η + 6 * cutoff t.U + 1 ≤ (x.2.V : ℝ) / n
  /-- Every point of a guarded call fits the request width. -/
  fits : ∀ (i : Fin c.saddle.q) (j : Fin (size i)) (z : ℤ),
    |(z : ℝ) / n| < cutoff t.U → ∀ a : ℚ,
      (a : ℝ) = (src c i (order i)).base j * (1 + (src c i (order i)).h * ((z : ℝ) / n)) →
      0 < a → SignedRatio.Fits (encode a) x.2.width

/-! ## Outward on every live state, complete on the good event -/

/-- On the good event the iterate is within the trial radius of the reference
solution (the `hnear` step of the acceptance proof). -/
theorem distance_le_radius {D K : ℕ} (t : Trial c.saddle D K)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff t.U)
    (hlyap : c.saddle.lyap t.rs t.vs r v ≤ t.ζ) :
    ∀ a, |r a - t.rs a| ≤ t.radius :=
  Math.distance_le_radius_aux c t hlive hlyap

/-- The reference solution and every good state keep the margin and a bounded
block cost: no block is flagged for these reasons. -/
theorem good_margin_cost {D K : ℕ} (t : Trial c.saddle D K)
    (hU : t.U = initialBound c) (hradius : t.radius ≤ callRadius c)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff t.U)
    (hlyap : c.saddle.lyap t.rs t.vs r v ≤ t.ζ)
    (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l) :
    let z := Oracle.movedValues (src c i order) (fun j => r (order.symm j))
    (∀ j, 1 ≤ 2 * (progressBound c + 2) * (1 + (src c i order).h * r (order.symm j))) ∧
      (src c i order).tau * localC c i order z ≤
        2 * Local.growth d.L (progressBound c) (baseCost c) :=
  Math.good_margin_cost_aux c t hU hradius hlive hlyap i order

section Contracts

variable {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S} {F : Family} {s : S}
  {κ : ℝ} {W₀ : ℕ} {Tm Hm : ℕ → ℕ → ℕ} {D K : ℕ} {t : Trial c.saddle D K}
  {pr : Precision t} {a : Layout} {n : ℕ}
  {size : Fin c.saddle.q → ℕ} {order : ∀ i, Fiber c.saddle i ≃ Fin (size i)}
  {x : ResCtx S}

/-- Decoded value of a normalized float under `floatQ`. -/
private theorem floatQ_spec {M T b : ℕ} {w : SignedWords} (hw : w.1 ≤ 1) (hv : Valid b w.2)
    (hT : 2 ≤ T) :
    (∀ q : ℚ, floatQ M T (BlockFlow.Applications.Circuit.Precision.scale b) w = some q →
      |(q : ℝ) - signedReal b w| ≤ 2 / (T : ℝ) ∧
        (w.1 = 0 → real b w.2 ≤ (q : ℝ) + 2 / (T : ℝ)) ∧
        (q : ℝ) ≤ |signedReal b w|) ∧
    (|signedReal b w| ≤ (M : ℝ) →
      ∃ q : ℚ, floatQ M T (BlockFlow.Applications.Circuit.Precision.scale b) w = some q) := by
  obtain ⟨he, hle, hlow⟩ := replyValue_bounds hw hv
  have hT0 : (0 : ℝ) < T := by positivity
  have hreal0 : w.1 = 0 → signedReal b w = real b w.2 := fun h0 => by
    unfold signedReal
    simp [h0]
  have hnonneg0 : w.1 = 0 → 0 ≤ signedReal b w := fun h0 => by
    rw [hreal0 h0]
    unfold real FloatWords.model BlockFlow.Applications.Circuit.Precision.decode
      BlockFlow.Applications.Circuit.Precision.scale
    positivity
  constructor
  · intro q hq
    unfold floatQ at hq
    by_cases h0 : w.2.2 = 0
    · rw [if_pos h0] at hq
      obtain rfl := Option.some.inj hq
      have hsr : signedReal b w = 0 := by rw [← he]; simp [replyValue, h0]
      rw [hsr]
      refine ⟨by norm_num; positivity, fun h1 => ?_, by norm_num⟩
      rw [← hreal0 h1, hsr]; norm_num; positivity
    · rw [if_neg h0] at hq
      by_cases hpos : 0 ≤ integer w.2.1
      · rw [if_pos hpos] at hq
        by_cases hM : 2 ^ (integer w.2.1).toNat ≤ M
        · rw [if_pos hM] at hq
          obtain rfl := Option.some.inj hq
          rw [he]
          refine ⟨by rw [sub_self, abs_zero]; positivity, fun h1 => ?_, le_abs_self _⟩
          rw [hreal0 h1]; linarith [show (0 : ℝ) ≤ 2 / T by positivity]
        · rw [if_neg hM] at hq; cases hq
      · rw [if_neg hpos] at hq
        by_cases hTle : 2 ^ (-integer w.2.1).toNat ≤ T
        · rw [if_pos hTle] at hq
          obtain rfl := Option.some.inj hq
          rw [he]
          refine ⟨by rw [sub_self, abs_zero]; positivity, fun h1 => ?_, le_abs_self _⟩
          rw [hreal0 h1]; linarith [show (0 : ℝ) ≤ 2 / T by positivity]
        · rw [if_neg hTle] at hq
          obtain rfl := Option.some.inj hq
          have hexp : replyExp w = integer w.2.1 := by unfold replyExp; rw [if_neg h0]
          have hneg : integer w.2.1 < 0 := not_le.mp hpos
          have hpow : (2 : ℝ) ^ integer w.2.1 = 1 / (2 : ℝ) ^ (-integer w.2.1).toNat := by
            have h1 : integer w.2.1 = -((-integer w.2.1).toNat : ℤ) := by omega
            conv_lhs => rw [h1]
            rw [zpow_neg, zpow_natCast, one_div]
          have hTlt : (T : ℝ) < (2 : ℝ) ^ (-integer w.2.1).toNat := by
            exact_mod_cast not_le.mp hTle
          have habs : |signedReal b w| ≤ 2 / (T : ℝ) := by
            rw [← he]
            refine hle.trans ?_
            rw [hexp, hpow, mul_one_div]
            exact div_le_div_of_nonneg_left (by norm_num) hT0 hTlt.le
          refine ⟨by simpa using habs, fun h1 => ?_, by simp [abs_nonneg]⟩
          rw [← hreal0 h1, ← abs_of_nonneg (hnonneg0 h1)]
          simpa using habs
  · intro hbound
    unfold floatQ
    split_ifs with h0 hpos hM hTle
    · exact ⟨0, rfl⟩
    · exact ⟨replyValue (BlockFlow.Applications.Circuit.Precision.scale b) w, rfl⟩
    · exfalso
      have hexp : replyExp w = integer w.2.1 := by unfold replyExp; rw [if_neg h0]
      have h1 := hlow h0
      rw [he, hexp] at h1
      have h2 : (2 : ℝ) ^ (integer w.2.1).toNat = (2 : ℝ) ^ integer w.2.1 := by
        have : ((integer w.2.1).toNat : ℤ) = integer w.2.1 := Int.toNat_of_nonneg hpos
        rw [← zpow_natCast, this]
      have h3 : (2 : ℝ) ^ (integer w.2.1).toNat ≤ (M : ℝ) := by linarith
      exact hM (by exact_mod_cast h3)
    · exact ⟨replyValue (BlockFlow.Applications.Circuit.Precision.scale b) w, rfl⟩
    · exact ⟨0, rfl⟩

/-- Every `gridVal` cast to `ℝ` equals `FixedGrid.value`. -/
private theorem gridVal_cast (m : ℕ) (p : Parts) :
    (gridVal m p : ℝ) = FixedGrid.value m p := by
  unfold gridVal FixedGrid.value raw
  push_cast
  rfl

/-- Unpack an evaluator call on a block where `calls x z i = true`. -/
private theorem calls_eval (hE : Implements E F s κ W₀ Tm Hm) (_hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (ha : Config pr n a) (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z) (i : Fin c.saddle.q)
    (hcall : calls x z i.val = true) :
    ∃ (B : Fin F.K) (hw : F.width B = size i) (zloc : Fin (F.width B) → ℝ),
      (headAt x i.val).1 = B.val ∧
      localC c i ((order i).trans (finCongr hw.symm)) = F.cost B ∧
      (∀ j : Fin (F.width B),
        zloc j = Oracle.movedValues (src c i ((order i).trans (finCongr hw.symm)))
          (fun j' => (observe c.saddle n z).1 (((order i).trans (finCongr hw.symm)).symm j')) j) ∧
      (∀ j : Fin (size i),
        1 ≤ (x.2.D : ℝ) * (1 + (src c i (order i)).h *
          (observe c.saddle n z).1 ((order i).symm j).val)) ∧
      zloc ∈ posOrthant ∧
      Represents x.2.width (request x z i.val).2.2.2.2 zloc ∧
      E.region.plan.cost (s, request x z i.val) ≤ Tm x.2.width x.2.bits ∧
      AnswerFits x.2.bits (Hm x.2.width x.2.bits) (F.width B) (E.run (s, request x z i.val)).2 ∧
      (∀ ε : ℝ, ε ≤ 1 → κ ≤ ε * 2 ^ x.2.bits →
        Accurate x.2.bits ε (F.cost B) zloc (E.run (s, request x z i.val)).2) := by
  have hlive : (∑ e, |(observe c.saddle n z).1 e|) + ∑ j, |(observe c.saddle n z).2 j| <
      cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  have hcnt : (rowsAt x i.val).length = size i := hrows.count i
  have hcall' : (headAt x i.val).2.1 ≠ 0 ∧ rowsAt x i.val ≠ [] ∧
      ∀ m ∈ rowsAt x i.val, 1 ≤ (x.2.D : ℚ) * factor x z m := by
    simpa [calls] using hcall
  have hloads : (src c i (order i)).loads = true := by
    rw [← hrows.loads i]
    exact decide_eq_true hcall'.1
  have hsize : 0 < size i := by
    rw [← hcnt]
    exact List.length_pos_iff.mpr hcall'.2.1
  obtain ⟨B, hw, hBid, hcost⟩ := hrows.cost i hloads hsize
  set ord' := (order i).trans (finCongr hw.symm)
  set r := (observe c.saddle n z).1
  have hfactor_eq (j : Fin (size i)) :
      let m := (rowsAt x i.val).getD j.val default
      (factor x z m : ℝ) = 1 + (src c i (order i)).h * r ((order i).symm j).val := by
    intro m
    have hm := hrows.member i j
    have hsc := hrows.scalar i
    unfold factor hQ
    rw [hfine.grid]
    push_cast
    rw [hsc.1, gridVal_cast]
    change 1 + (src c i (order i)).h *
      FixedGrid.value n (Storage.read z.1.1 ((Segments.slice x.1.2.2.2 i.val).getD j.val default).1) = _
    rw [hm.1]
    rfl
  have hmargin : ∀ j : Fin (size i),
      1 ≤ (x.2.D : ℝ) * (1 + (src c i (order i)).h * r ((order i).symm j).val) := by
    intro j
    have hjlt : j.val < (rowsAt x i.val).length := by rw [hcnt]; exact j.isLt
    have hmem : (rowsAt x i.val).getD j.val default ∈ rowsAt x i.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
      exact List.getElem_mem hjlt
    have hq := hcall'.2.2 _ hmem
    have hr : (1 : ℝ) ≤ ((x.2.D : ℚ) * factor x z ((rowsAt x i.val).getD j.val default) : ℚ) := by
      exact_mod_cast hq
    push_cast at hr
    rw [hfactor_eq j] at hr
    exact hr
  have hfac_pos (j : Fin (size i)) : 0 < 1 + (src c i (order i)).h * r ((order i).symm j).val := by
    have hm := hmargin j
    by_contra! hle
    have hD0 : (0 : ℝ) ≤ x.2.D := Nat.cast_nonneg _
    have := mul_nonpos_of_nonneg_of_nonpos hD0 hle
    linarith
  set zloc : Fin (F.width B) → ℝ := fun j =>
    Oracle.movedValues (src c i ord') (fun j' => r (ord'.symm j').val) j
  have hzloc_eq (j : Fin (F.width B)) :
      let j0 : Fin (size i) := ⟨j.val, hw ▸ j.isLt⟩
      zloc j = (src c i (order i)).base j0 * (1 + (src c i (order i)).h * r ((order i).symm j0).val) := by
    intro j0
    have hsymm : ord'.symm j = (order i).symm j0 := by
      change (order i).symm ((finCongr hw.symm).symm j) = (order i).symm j0
      rfl
    have h1 : 0 < 1 + (src c i ord').h * r (ord'.symm j).val := by
      rw [hsymm]; exact hfac_pos j0
    change (src c i ord').base j * (if 0 < 1 + (src c i ord').h * r (ord'.symm j).val then
      1 + (src c i ord').h * r (ord'.symm j).val else 1) = _
    rw [if_pos h1, hsymm]
    rfl
  have hzpos : zloc ∈ posOrthant := by
    intro j
    rw [hzloc_eq j]
    exact mul_pos (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i (order i) ⟨j.val, hw ▸ j.isLt⟩)
      (hfac_pos ⟨j.val, hw ▸ j.isLt⟩)
  have hrep : Represents x.2.width (request x z i.val).2.2.2.2 zloc := by
    let inp : Fin (F.width B) → SignedRatio.Ratio := fun j =>
      let m := (rowsAt x i.val).getD j.val default
      encode (Engine.RationalWords.decode m.2.1 * factor x z m)
    refine ⟨inp, ?_, ?_, ?_⟩
    · refine List.ext_getElem (by simp [request, hcnt, hw]) fun k hk1 hk2 => ?_
      simp only [request, List.getElem_map, List.getElem_ofFn, inp]
      have hk' : k < (rowsAt x i.val).length := by simpa [request] using hk1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    · intro j
      let j0 : Fin (size i) := ⟨j.val, hw ▸ j.isLt⟩
      simp only [inp, Engine.RationalWords.model_encode]
      push_cast
      have hb : (Engine.RationalWords.decode ((rowsAt x i.val).getD j.val default).2.1 : ℝ) =
          (src c i (order i)).base j0 := (hrows.member i j0).2.1
      rw [hb, show (factor x z ((rowsAt x i.val).getD j.val default) : ℝ) =
        (factor x z ((rowsAt x i.val).getD j0.val default) : ℝ) from rfl, hfactor_eq j0, hzloc_eq j]
    · intro j
      let j0 : Fin (size i) := ⟨j.val, hw ▸ j.isLt⟩
      let m := (rowsAt x i.val).getD j0.val default
      let p := Storage.read z.1.1 m.1
      let zp : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
      have hzp : (zp : ℝ) / n = r ((order i).symm j0).val := by
        have hm1 : m.1 = ((order i).symm j0).val.val := (hrows.member i j0).1
        change (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) / n = FixedGrid.value n (Storage.read z.1.1 ((order i).symm j0).val.val)
        rw [← hm1]
        simp [p, FixedGrid.value, raw]
      have hre_lt : |(zp : ℝ) / n| < cutoff t.U := by
        rw [hzp]
        have h2 := single_le_sum (f := fun e => |r e|) (fun _ _ => abs_nonneg _)
          (mem_univ ((order i).symm j0).val)
        have h3 : 0 ≤ ∑ j', |(observe c.saddle n z).2 j'| := sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have ha_eq : ((Engine.RationalWords.decode m.2.1 * factor x z m : ℚ) : ℝ) =
          (src c i (order i)).base j0 * (1 + (src c i (order i)).h * ((zp : ℝ) / n)) := by
        push_cast
        have hb : (Engine.RationalWords.decode m.2.1 : ℝ) = (src c i (order i)).base j0 :=
          (hrows.member i j0).2.1
        rw [hb, hfactor_eq j0, hzp]
      have ha_pos : 0 < Engine.RationalWords.decode m.2.1 * factor x z m := by
        have : (0 : ℝ) < ((Engine.RationalWords.decode m.2.1 * factor x z m : ℚ) : ℝ) := by
          rw [ha_eq, hzp]
          exact mul_pos (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i (order i) j0)
            (hfac_pos j0)
        exact_mod_cast this
      exact hfine.fits i j0 zp hre_lt _ ha_eq ha_pos
  have hreq : request x z i.val =
      (B.val, x.2.bits, BlockFlow.Applications.Circuit.Precision.scale x.2.bits,
        x.2.width, (request x z i.val).2.2.2.2) := by
    unfold request headAt
    rw [hBid, hfine.scale]
  have hev := hE.eval B x.2.bits x.2.width zloc (request x z i.val).2.2.2.2
    hfine.one_le_bits hfine.widthBase hzpos hrep
  rw [← hreq] at hev
  exact ⟨B, hw, zloc, hBid, hcost, fun _ => rfl, hmargin, hzpos, hrep, hev.1, hev.2.1, hev.2.2⟩

/-- Reading `residualF` at coordinate `e` extracts the unique write of its block and slot. -/
private theorem residualF_read (hrows : CtxRows c F size order x.1)
    (hz : Retained pr n a (CacheRep pr n) z) (e : Fin c.saddle.N) :
    let i := c.saddle.blk e
    let j := order i ⟨e, rfl⟩
    let m := (rowsAt x i.val).getD j.val default
    Storage.read (residualF E (x, z)) e.val =
      match blockGrad E x z i.val with
      | some gs => SignedRatio.convert x.2.n (encode (memberF x z m (gs.getD j.val 0)))
      | none => (x.2.V, 0) := by
  intro i j m
  have hN : z.1.1.length = c.saddle.N := hz.1.primals
  have hlen : (residualF E (x, z)).length = c.saddle.N := by
    unfold residualF
    rw [Math.foldl_blocks_length, List.length_replicate, hN]
  have he_lt : e.val < (residualF E (x, z)).length := hlen.symm ▸ e.isLt
  have hread : Storage.read (residualF E (x, z)) e.val = (residualF E (x, z))[e.val]'he_lt := by
    simp [Engine.Coordinates.read, List.getElem?_eq_getElem he_lt]
  rw [hread]
  have hcnt (i' : Fin c.saddle.q) : (rowsAt x i'.val).length = size i' := hrows.count i'
  have hrow_coord (i' : Fin c.saddle.q) (j' : Fin (size i')) :
      ((rowsAt x i'.val)[j'.val]'(by rw [hcnt i']; exact j'.isLt)).1 =
        ((order i').symm j').val.val := by
    have hm := (hrows.member i' j').1
    change ((rowsAt x i'.val).getD j'.val default).1 = _ at hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcnt i']; exact j'.isLt),
      Option.getD_some] at hm
    exact hm
  have hblk_mem : ∀ i' < x.1.2.2.1.length, i' ≠ i.val →
      ∀ p ∈ blockWrites E x z i', p.1 ≠ e.val := by
    intro i' hi' hne p hp
    have hi'q : i' < c.saddle.q := hrows.blocks ▸ hi'
    let fi' : Fin c.saddle.q := ⟨i', hi'q⟩
    have hidx : ∃ k : Fin (size fi'), p.1 = ((rowsAt x i')[k.val]'(by
        rw [hcnt fi']; exact k.isLt)).1 := by
      unfold blockWrites at hp
      cases hbg : blockGrad E x z i' with
      | none =>
        rw [hbg] at hp
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm'
        exact ⟨⟨k, by rw [← hcnt fi']; exact hk⟩, rfl⟩
      | some gs =>
        rw [hbg] at hp
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hk' : k < (rowsAt x i').length := by simpa using hk
        simp only [List.getElem_mapIdx] at hpk
        exact ⟨⟨k, by rw [← hcnt fi']; exact hk'⟩, congrArg Prod.fst hpk.symm⟩
    obtain ⟨k, hk⟩ := hidx
    rw [hk, hrow_coord fi' k]
    intro heq
    have he' : ((order fi').symm k).val = e := Fin.ext heq
    have hblkeq : fi' = i := by
      have := ((order fi').symm k).property
      rw [he'] at this
      exact this.symm
    exact hne (congrArg Fin.val hblkeq)
  set v : Parts := match blockGrad E x z i.val with
    | some gs => SignedRatio.convert x.2.n (encode (memberF x z m (gs.getD j.val 0)))
    | none => (x.2.V, 0)
  have hjlt : j.val < (rowsAt x i.val).length := by rw [hcnt i]; exact j.isLt
  have hm_eq : m = (rowsAt x i.val)[j.val]'hjlt := by
    simp only [m, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
  have hm1 : m.1 = e.val := by
    have h1 : m.1 = ((order i).symm j).val.val := (hrows.member i j).1
    have h2 : ((order i).symm j).val = e := by simp [j]
    rw [h1, h2]
  have hmem : (e.val, v) ∈ blockWrites E x z i.val := by
    unfold blockWrites
    cases hbg : blockGrad E x z i.val with
    | none =>
      simp only [v, hbg]
      refine List.mem_map.mpr ⟨m, ?_, Prod.ext hm1 rfl⟩
      rw [hm_eq]
      exact List.getElem_mem hjlt
    | some gs =>
      simp only [v, hbg]
      refine List.mem_iff_getElem.mpr ⟨j.val, by simp [hjlt], ?_⟩
      simp only [List.getElem_mapIdx, ← hm_eq, hm1]
  have huniq : ∀ p ∈ blockWrites E x z i.val, p.1 = e.val → p.2 = v := by
    intro p hp hp1
    unfold blockWrites at hp
    cases hbg : blockGrad E x z i.val with
    | none =>
      rw [hbg] at hp
      obtain ⟨m', _, rfl⟩ := List.mem_map.mp hp
      simp [v, hbg]
    | some gs =>
      rw [hbg] at hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hk' : k < (rowsAt x i.val).length := by simpa using hk
      simp only [List.getElem_mapIdx] at hp1 ⊢
      let fk : Fin (size i) := ⟨k, by rw [← hcnt i]; exact hk'⟩
      have hcoord : ((order i).symm fk).val.val = e.val := by
        rw [← hrow_coord i fk]; exact hp1
      have hfk : fk = j := by
        apply (order i).symm.injective
        exact Subtype.ext (by simpa [j] using Fin.ext hcoord)
      have hk_eq : k = j.val := congrArg Fin.val hfk
      subst hk_eq
      simp only [v, hbg, ← hm_eq]
  have hmain := Math.foldl_blocks_getElem_unique (W := blockWrites E x z)
    (b := List.replicate z.1.1.length (0, 0)) (i₀ := i.val) (k := e.val) (v := v)
    (by rw [hrows.blocks]; exact i.isLt) (by rw [List.length_replicate, hN]; exact e.isLt)
    hmem huniq hblk_mem
  exact hmain

/-- When `blockGrad E x z i.val = some gs`, every coordinate in block `i` is within
`toleranceHalf t / 2` of `c.saddle.F`. -/
private theorem blockGrad_some_error (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (ha : Config pr n a) (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z) (i : Fin c.saddle.q) {gs : List ℚ}
    (hbg : blockGrad E x z i.val = some gs) (j : Fin (size i)) :
    let m := (rowsAt x i.val).getD j.val default
    |FixedGrid.value n (SignedRatio.convert x.2.n (encode (memberF x z m (gs.getD j.val 0)))) -
        c.saddle.F (observe c.saddle n z).1 ((order i).symm j).val| ≤
      FinalCheck.toleranceHalf t / 2 := by
  intro m
  have hn : 0 < n := ha.positive
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set r := (observe c.saddle n z).1
  set e := ((order i).symm j).val
  have htol : 0 < FinalCheck.toleranceHalf t := by
    unfold FinalCheck.toleranceHalf slack
    have := t.budget.target
    have := t.region.lip_nonneg
    have := t.hs
    positivity
  have h1n_le : 1 / (n : ℝ) ≤ FinalCheck.toleranceHalf t / 10 := by
    have hM1 : 1 ≤ t.magnitude :=
      le_max_of_le_left (by unfold cutoff; linarith [t.initial.one_le])
    have h1 := (le_dyadicScale (10 * t.magnitude / FinalCheck.toleranceHalf t)).trans (by
      change (2 : ℝ) ^ t.primalResidualBits ≤ n
      exact_mod_cast hfine.residual)
    have h2 : 10 * t.magnitude ≤ FinalCheck.toleranceHalf t * n := by
      simpa [mul_comm] using (div_le_iff₀ htol).mp h1
    rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 10)]
    nlinarith
  -- Step 1: convert error ≤ 1 / n
  have hconv : |FixedGrid.value n (SignedRatio.convert x.2.n
      (encode (memberF x z m (gs.getD j.val 0)))) -
      (memberF x z m (gs.getD j.val 0) : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [hfine.grid, SignedRatio.convert_eq, Engine.RationalWords.model_encode]
    exact (truncateReal_bound hn _).2.le
  -- Step 2: real value of memberF
  have hcnt : (rowsAt x i.val).length = size i := hrows.count i
  have hm : m.1 = ((order i).symm j).val.val ∧
      (Engine.RationalWords.decode m.2.1 : ℝ) = (src c i (order i)).base j ∧
      (Engine.RationalWords.decode m.2.2.1 : ℝ) = (src c i (order i)).linear j ∧
      (Engine.RationalWords.decode m.2.2.2.1 : ℝ) = (src c i (order i)).price j ∧
      (Engine.RationalWords.decode m.2.2.2.2 : ℝ) = (src c i (order i)).mult j :=
    hrows.member i j
  have hsc := hrows.scalar i
  have hfac_eq : (factor x z m : ℝ) = 1 + (src c i (order i)).h * r e := by
    unfold factor hQ
    rw [hfine.grid]
    push_cast
    rw [hsc.1, gridVal_cast, hm.1]
    rfl
  have hz_eq : Oracle.movedValues (src c i (order i)) (fun j' => r ((order i).symm j').val) j =
      (src c i (order i)).base j * (1 + (src c i (order i)).h * r e) := by
    have h1 : 0 < 1 + (src c i (order i)).h * r e := by
      have := (div_lt_iff₀ c.hyp.h_pos).mp (hl.1 e)
      change 0 < 1 + c.params.h * r e
      linarith
    change (src c i (order i)).base j * (if 0 < 1 + (src c i (order i)).h * r e then
      1 + (src c i (order i)).h * r e else 1) = _
    rw [if_pos h1]
  have hmem_real (g : ℚ) : (memberF x z m g : ℝ) =
      (src c i (order i)).base j / ((src c i (order i)).alpha * (src c i (order i)).h) *
        ((src c i (order i)).tau * (g : ℝ) + (src c i (order i)).linear j -
          (src c i (order i)).mult j /
            Oracle.movedValues (src c i (order i)) (fun j' => r ((order i).symm j').val) j -
          (src c i (order i)).price j) := by
    unfold memberF alphaQ hQ tauQ
    push_cast
    rw [hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hsc.1, hsc.2.1, hsc.2.2, hfac_eq, hz_eq]
  have hF : c.saddle.F r e =
      (src c i (order i)).base j / ((src c i (order i)).alpha * (src c i (order i)).h) *
        ((src c i (order i)).tau *
            (if (src c i (order i)).loads then
              costGrad (localC c i (order i))
                (Oracle.movedValues (src c i (order i)) (fun j' => r ((order i).symm j').val)) j
            else 0) +
          (src c i (order i)).linear j -
          (src c i (order i)).mult j /
            Oracle.movedValues (src c i (order i)) (fun j' => r ((order i).symm j').val) j -
          (src c i (order i)).price j) := Math.saddle_F_eq_local c hl.1 i (order i) j
  -- Step 3: case split on blockGrad
  unfold blockGrad at hbg
  by_cases hskip : (headAt x i.val).2.1 = 0 ∨ rowsAt x i.val = []
  · rw [if_pos hskip] at hbg
    obtain rfl := Option.some.inj hbg
    have hloadsF : (src c i (order i)).loads = false := by
      rcases hskip with h0 | hemp
      · rw [← hrows.loads i, decide_eq_false_iff_not]
        exact not_not.mpr h0
      · exfalso
        have hlen0 : (rowsAt x i.val).length = 0 := by rw [hemp]; rfl
        rw [hcnt] at hlen0
        exact Nat.not_lt_zero j.val (hlen0 ▸ j.isLt)
    have hg0 : (List.replicate (rowsAt x i.val).length (0 : ℚ)).getD j.val 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    have heq : (memberF x z m ((List.replicate (rowsAt x i.val).length 0).getD j.val 0) : ℝ) =
        c.saddle.F r e := by
      rw [hg0, hmem_real, hF]
      simp [hloadsF]
    rw [heq] at hconv
    linarith
  · rw [if_neg hskip] at hbg
    by_cases hcall : calls x z i.val = true
    · rw [if_pos hcall] at hbg
      obtain ⟨B, hw, zloc, _, hcost, hzloc_def, hmargin, _, _, _, hans, hacc⟩ :=
        calls_eval c hE hs hrows hfine ha z hz hl i hcall
      obtain ⟨ε, hε0, hε12, hκε, hacc_fine⟩ := hfine.accuracy
      have haccE := hacc ε (by linarith) hκε
      set y := (E.run (s, request x z i.val)).2 with hyd
      have hbg' : decodeReply x.2 (size i) y = some gs := by
        rw [← hcnt]
        simpa only [hyd, ← hs] using hbg
      unfold decodeReply at hbg'
      rw [hfine.scale] at hbg'
      cases hv : floatQ x.2.M x.2.T (BlockFlow.Applications.Circuit.Precision.scale x.2.bits) (0, y.1) with
      | none => rw [hv] at hbg'; cases hbg'
      | some val =>
        rw [hv] at hbg'
        dsimp only at hbg'
        by_cases hval_le : val ≤ (x.2.Cmax : ℚ)
        · rw [if_pos hval_le] at hbg'
          -- Value bound: F.cost B zloc ≤ 2 * (Cmax + 1)
          have hval_spec := (floatQ_spec (b := x.2.bits) (M := x.2.M) (T := x.2.T)
            (by norm_num) hans.1.1 hfine.two_le_floor).1 val hv
          have hT2 : 2 / (x.2.T : ℝ) ≤ 1 := by
            have : (2 : ℝ) ≤ x.2.T := by exact_mod_cast hfine.two_le_floor
            exact (div_le_one (by linarith)).mpr this
          have hreal_le : real x.2.bits y.1 ≤ (x.2.Cmax : ℝ) + 1 := by
            have h1 := hval_spec.2.1 rfl
            have h2 : (val : ℝ) ≤ (x.2.Cmax : ℝ) := by exact_mod_cast hval_le
            linarith
          have hC_le : F.cost B zloc ≤ 2 * ((x.2.Cmax : ℝ) + 1) := by
            have h1 := (abs_le.mp haccE.1).1
            nlinarith
          -- Extract the gradient entry for slot j
          have hmapM_spec : ∀ (ks : List ℕ) (f : ℕ → Option ℚ) (gs : List ℚ),
              ks.mapM f = some gs →
                gs.length = ks.length ∧ ∀ a (ha : a < ks.length) (hb : a < gs.length),
                  f ks[a] = some gs[a] := by
            intro ks f
            induction ks with
            | nil =>
              intro gs hgs
              simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hgs
              subst hgs
              exact ⟨rfl, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
            | cons k rest ih =>
              intro gs hgs
              simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at hgs
              obtain ⟨g, hg, gs', hgs', rfl⟩ := hgs
              obtain ⟨hlen, hget⟩ := ih gs' hgs'
              refine ⟨by simp [hlen], fun a ha hb => ?_⟩
              cases a with
              | zero => simpa using hg
              | succ a => exact hget a (by simpa using ha) (by simpa using hb)
          have hgs_len : gs.length = size i := by
            have h1 := (hmapM_spec _ _ _ hbg').1
            simpa using h1
          have hj_float : floatQ x.2.M x.2.T
              (BlockFlow.Applications.Circuit.Precision.scale x.2.bits)
              (y.2.getD j.val default) = some (gs.getD j.val 0) := by
            have hmap := (hmapM_spec _ _ _ hbg').2 j.val (by simp [j.isLt])
              (by rw [hgs_len]; exact j.isLt)
            simp only [List.getElem_range] at hmap
            conv_rhs =>
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hgs_len]; exact j.isLt), Option.getD_some]
            exact hmap
          have hj_in : y.2.getD j.val default ∈ y.2 := by
            have hjy : j.val < y.2.length := by rw [hans.2.1, hw]; exact j.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some]
            exact List.getElem_mem hjy
          have hj_fit := hans.2.2 _ hj_in
          have hg_floor : |((gs.getD j.val 0 : ℚ) : ℝ) - gradientAt x.2.bits y j.val| ≤
              2 / (x.2.T : ℝ) :=
            ((floatQ_spec hj_fit.1 hj_fit.2.1 hfine.two_le_floor).1 _ hj_float).1
          -- Relate true gradient of localC to F.cost B via totalCost
          set jB : Fin (F.width B) := ⟨j.val, hw.symm ▸ j.isLt⟩
          have hloadsT : (src c i (order i)).loads = true := by
            have hcall' : (headAt x i.val).2.1 ≠ 0 ∧ rowsAt x i.val ≠ [] ∧
                ∀ m ∈ rowsAt x i.val, 1 ≤ (x.2.D : ℚ) * factor x z m := by
              simpa [calls] using hcall
            rw [← hrows.loads i]
            exact decide_eq_true hcall'.1
          have hgrad_eq : costGrad (localC c i (order i))
              (Oracle.movedValues (src c i (order i)) (fun j' => r ((order i).symm j').val)) j =
              costGrad (F.cost B) zloc jB := by
            let e' : Fiber c.saddle i := (order i).symm j
            have hloadc : Oracle.isLoadCoord I ((coordNum I).symm e'.val) = true := by
              have hk := Oracle.load_key (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i e'
              exact hk.trans hloadsT
            rcases hco : (coordNum I).symm e'.val with u | u | u
            · simp [Oracle.isLoadCoord, hco] at hloadc
            · simp [Oracle.isLoadCoord, hco] at hloadc
            · have h1 := Math.localC_costGrad_eq_totalCost c hl.1 i (order i) j hco
              have hsymm_eq : (((order i).trans (finCongr hw.symm)).symm jB).val = e'.val := rfl
              have hco2 : (coordNum I).symm
                  (((order i).trans (finCongr hw.symm)).symm jB).val = .inr (.inr u) := by
                rw [hsymm_eq]; exact hco
              have h2 := Math.localC_costGrad_eq_totalCost c hl.1 i
                ((order i).trans (finCongr hw.symm)) jB hco2
              have hzfun : zloc = Oracle.movedValues (src c i ((order i).trans (finCongr hw.symm)))
                  (fun j' => r (((order i).trans (finCongr hw.symm)).symm j').val) :=
                funext hzloc_def
              rw [← hcost, hzfun, h1, h2]
          -- Combine gradient errors
          have hdiff : (memberF x z m (gs.getD j.val 0) : ℝ) - c.saddle.F r e =
              (src c i (order i)).tau * (src c i (order i)).base j /
                ((src c i (order i)).alpha * (src c i (order i)).h) *
                (((gs.getD j.val 0 : ℚ) : ℝ) - costGrad (F.cost B) zloc jB) := by
            rw [hmem_real, hF]
            simp only [hloadsT, ↓reduceIte, hgrad_eq]
            ring
          have hbase0 : 0 < (src c i (order i)).base j :=
            Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i (order i) j
          have hτ0 : 0 ≤ (src c i (order i)).tau := c.active.ipm.1.tau_pos.le
          have hαh0 : 0 < (src c i (order i)).alpha * (src c i (order i)).h :=
            mul_pos c.hyp.α_pos c.hyp.h_pos
          have hcoeff0 : 0 ≤ (src c i (order i)).tau * (src c i (order i)).base j /
              ((src c i (order i)).alpha * (src c i (order i)).h) := by positivity
          have hz_jB : zloc jB = (src c i (order i)).base j *
              (1 + (src c i (order i)).h * r e) := by
            rw [hzloc_def]
            have h1 : 0 < 1 + (src c i (order i)).h * r e := by
              have := (div_lt_iff₀ c.hyp.h_pos).mp (hl.1 e)
              change 0 < 1 + c.params.h * r e
              linarith
            change (src c i (order i)).base j *
              (if 0 < 1 + (src c i (order i)).h * r e then
                1 + (src c i (order i)).h * r e else 1) = _
            rw [if_pos h1]
          have heval_err : (src c i (order i)).base j *
              |gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB| ≤
              ε * (2 * ((x.2.Cmax : ℝ) + 1)) * x.2.D := by
            have h1 := haccE.2 jB
            rw [hz_jB] at h1
            have h2 : (src c i (order i)).base j *
                |gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB| ≤
                (x.2.D : ℝ) * (|gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB| *
                  ((src c i (order i)).base j * (1 + (src c i (order i)).h * r e))) := by
              have hmul := mul_le_mul_of_nonneg_left (hmargin j)
                (show 0 ≤ (src c i (order i)).base j *
                  |gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB| by positivity)
              linarith
            have h3 : (x.2.D : ℝ) * (|gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB| *
                  ((src c i (order i)).base j * (1 + (src c i (order i)).h * r e))) ≤
                (x.2.D : ℝ) * (ε * (2 * ((x.2.Cmax : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hC_le hε0.le))
                (Nat.cast_nonneg _)
            linarith
          have hmem_err : |(memberF x z m (gs.getD j.val 0) : ℝ) - c.saddle.F r e| ≤
              FinalCheck.toleranceHalf t / 4 := by
            rw [hdiff, abs_mul, abs_of_nonneg hcoeff0]
            have htri : |((gs.getD j.val 0 : ℚ) : ℝ) - costGrad (F.cost B) zloc jB| ≤
                2 / (x.2.T : ℝ) + |gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB| :=
              (abs_sub_le _ (gradientAt x.2.bits y j.val) _).trans (add_le_add_left hg_floor _)
            calc (src c i (order i)).tau * (src c i (order i)).base j /
                    ((src c i (order i)).alpha * (src c i (order i)).h) *
                    |((gs.getD j.val 0 : ℚ) : ℝ) - costGrad (F.cost B) zloc jB|
                ≤ (src c i (order i)).tau * (src c i (order i)).base j /
                    ((src c i (order i)).alpha * (src c i (order i)).h) *
                    (2 / (x.2.T : ℝ) +
                      |gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB|) :=
                  mul_le_mul_of_nonneg_left htri hcoeff0
              _ = (src c i (order i)).tau * (src c i (order i)).base j * (2 / (x.2.T : ℝ)) /
                    ((src c i (order i)).alpha * (src c i (order i)).h) +
                  (src c i (order i)).tau * ((src c i (order i)).base j *
                    |gradientAt x.2.bits y j.val - costGrad (F.cost B) zloc jB|) /
                    ((src c i (order i)).alpha * (src c i (order i)).h) := by ring
              _ ≤ FinalCheck.toleranceHalf t / 8 +
                  (src c i (order i)).tau * (ε * (2 * ((x.2.Cmax : ℝ) + 1)) * x.2.D) /
                    ((src c i (order i)).alpha * (src c i (order i)).h) :=
                  add_le_add (hfine.floor i j)
                    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heval_err hτ0) hαh0.le)
              _ ≤ FinalCheck.toleranceHalf t / 8 + FinalCheck.toleranceHalf t / 8 := by
                  have h4 := hacc_fine i
                  have h5 : (src c i (order i)).tau * (ε * (2 * ((x.2.Cmax : ℝ) + 1)) * x.2.D) /
                      ((src c i (order i)).alpha * (src c i (order i)).h) =
                      (src c i (order i)).tau * ε * (2 * ((x.2.Cmax : ℝ) + 1)) * x.2.D /
                      ((src c i (order i)).alpha * (src c i (order i)).h) := by ring
                  rw [h5]
                  linarith
              _ = FinalCheck.toleranceHalf t / 4 := by ring
          have htot := abs_sub_le
            (FixedGrid.value n (SignedRatio.convert x.2.n (encode (memberF x z m (gs.getD j.val 0)))))
            (memberF x z m (gs.getD j.val 0) : ℝ) (c.saddle.F r e)
          linarith
        · rw [if_neg hval_le] at hbg'; cases hbg'
    · rw [if_neg hcall] at hbg; cases hbg

set_option maxHeartbeats 600000 in
-- Nonlinear arithmetic and cast-heavy bounds across evaluator precision and cost growth.
/-- On the good event, no block is flagged: `blockGrad E x z i.val` is always `some`. -/
private theorem blockGrad_good (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (hU : t.U = initialBound c) (hradius : t.radius ≤ callRadius c)
    (ha : Config pr n a) (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z)
    (hlyap : c.saddle.lyap t.rs t.vs (observe c.saddle n z).1 (observe c.saddle n z).2 ≤ t.ζ)
    (i : Fin c.saddle.q) :
    ∃ gs, blockGrad E x z i.val = some gs := by
  have hlive : (∑ e, |(observe c.saddle n z).1 e|) + ∑ j, |(observe c.saddle n z).2 j| <
      cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  have hcnt : (rowsAt x i.val).length = size i := hrows.count i
  unfold blockGrad
  by_cases hskip : (headAt x i.val).2.1 = 0 ∨ rowsAt x i.val = []
  · rw [if_pos hskip]; exact ⟨_, rfl⟩
  · rw [if_neg hskip]
    have hskip' : (headAt x i.val).2.1 ≠ 0 ∧ rowsAt x i.val ≠ [] := by
      exact ⟨fun h => hskip (Or.inl h), fun h => hskip (Or.inr h)⟩
    obtain ⟨hm_all, htot_cost⟩ := Math.good_margin_totalCost c t hU hradius hlive hlyap
    have hcall : calls x z i.val = true := by
      unfold calls
      rw [decide_eq_true_iff]
      refine ⟨hskip'.1, hskip'.2, fun m hm => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
      let j : Fin (size i) := ⟨k, by rw [← hcnt]; exact hk⟩
      have hmj : ((rowsAt x i.val).getD j.val default).1 = ((order i).symm j).val.val :=
        (hrows.member i j).1
      have hsc := hrows.scalar i
      have hfac_eq : (factor x z ((rowsAt x i.val)[k]'hk) : ℝ) =
          1 + c.params.h * (observe c.saddle n z).1 ((order i).symm j).val := by
        unfold factor hQ
        rw [hfine.grid]
        push_cast
        have hget : (rowsAt x i.val).getD j.val default = (rowsAt x i.val)[k]'hk := by
          simp [j, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        rw [← hget, hsc.1, gridVal_cast, hmj]
        rfl
      have h1 := hm_all ((order i).symm j).val
      have hpos : 0 < 1 + c.params.h * (observe c.saddle n z).1 ((order i).symm j).val := by
        have hB : 0 ≤ progressBound c := by
          have := c.hyp.α_pos; unfold progressBound; positivity
        nlinarith
      have hreal : (1 : ℝ) ≤ (x.2.D : ℝ) * (factor x z ((rowsAt x i.val)[k]'hk) : ℝ) := by
        rw [hfac_eq]
        exact h1.trans (mul_le_mul_of_nonneg_right hfine.margin hpos.le)
      exact_mod_cast hreal
    rw [if_pos hcall]
    obtain ⟨B, hw, zloc, _, hcost, hzloc_def, hmargin, hzpos, _, _, hans, hacc⟩ :=
      calls_eval c hE hs hrows hfine ha z hz hl i hcall
    obtain ⟨ε, hε0, hε12, hκε, _⟩ := hfine.accuracy
    have haccE := hacc ε (by linarith) hκε
    set y := (E.run (s, request x z i.val)).2 with hyd
    change ∃ gs, decodeReply x.2 (rowsAt x i.val).length (E.run (x.1.1, request x z i.val)).2 =
      some gs
    rw [hs, hcnt]
    unfold decodeReply
    rw [hfine.scale]
    -- Bound total cost and local cost by Cmax / 2
    have hτpos : 0 < c.s.st.tau := c.active.ipm.1.tau_pos
    have htot_le : I.totalCost (I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h (observe c.saddle n z).1)) ≤
        (x.2.Cmax : ℝ) / 2 := by
      have hcap := hfine.cap i
      change 4 * Local.growth d.L (progressBound c) (baseCost c) ≤ (x.2.Cmax : ℝ) * c.s.st.tau at hcap
      nlinarith
    have hzfun : zloc = Oracle.movedValues (src c i ((order i).trans (finCongr hw.symm)))
        (fun j' => (observe c.saddle n z).1 (((order i).trans (finCongr hw.symm)).symm j').val) :=
      funext hzloc_def
    have hFloc_le : F.cost B zloc ≤ (x.2.Cmax : ℝ) / 2 := by
      have hloc := Math.localC_le_totalCost c hl.1 i ((order i).trans (finCongr hw.symm))
      rw [hcost, ← hzfun] at hloc
      exact hloc.trans htot_le
    have hF0 : 0 ≤ F.cost B zloc := by
      rw [← hcost]
      exact Math.localC_nonneg c i ((order i).trans (finCongr hw.symm)) hzpos
    have hval_real_le : real x.2.bits y.1 ≤ (x.2.Cmax : ℝ) := by
      have h1 := (abs_le.mp haccE.1).2
      nlinarith
    have hval_nonneg : 0 ≤ real x.2.bits y.1 := by
      unfold real FloatWords.model BlockFlow.Applications.Circuit.Precision.decode
        BlockFlow.Applications.Circuit.Precision.scale
      positivity
    have hscale1 : (1 : ℝ) ≤ (x.2.scaleWord : ℝ) := by
      rw [hfine.scale]
      unfold BlockFlow.Applications.Circuit.Precision.scale
      exact_mod_cast Nat.one_le_two_pow
    have hval_M : |signedReal x.2.bits (0, y.1)| ≤ (x.2.M : ℝ) := by
      have h0 : signedReal x.2.bits (0, y.1) = real x.2.bits y.1 := by simp [signedReal]
      rw [h0, abs_of_nonneg hval_nonneg]
      have := hfine.valueCap
      nlinarith
    obtain ⟨val, hval⟩ := (floatQ_spec (b := x.2.bits) (M := x.2.M) (T := x.2.T)
      (by norm_num) hans.1.1 hfine.two_le_floor).2 hval_M
    rw [hval]
    dsimp only
    have hval_le : val ≤ (x.2.Cmax : ℚ) := by
      have h1 := ((floatQ_spec (b := x.2.bits) (M := x.2.M) (T := x.2.T)
        (by norm_num) hans.1.1 hfine.two_le_floor).1 val hval).2.2
      have h0 : signedReal x.2.bits (0, y.1) = real x.2.bits y.1 := by simp [signedReal]
      rw [h0, abs_of_nonneg hval_nonneg] at h1
      exact_mod_cast (h1.trans hval_real_le)
    rw [if_pos hval_le]
    -- Show every gradient entry succeeds in floatQ
    have hgrad_some : ∀ k ∈ List.range (size i),
        ∃ g : ℚ, floatQ x.2.M x.2.T
          (BlockFlow.Applications.Circuit.Precision.scale x.2.bits) (y.2.getD k default) = some g := by
      intro k hk
      rw [List.mem_range] at hk
      let j : Fin (size i) := ⟨k, hk⟩
      let jB : Fin (F.width B) := ⟨k, hw.symm ▸ hk⟩
      have hjy : k < y.2.length := by rw [hans.2.1, hw]; exact hk
      have hmemy : y.2.getD k default ∈ y.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some]
        exact List.getElem_mem hjy
      have hfit := hans.2.2 _ hmemy
      apply (floatQ_spec hfit.1 hfit.2.1 hfine.two_le_floor).2
      -- Bound |gradientAt x.2.bits y k| ≤ x.2.M
      set r := (observe c.saddle n z).1
      set W := Local.pointWith I (coordNum I) c.trimmed.X c.params.h r
      have hWp : I.loadOf W ∈ posOrthant := fun u =>
        Local.point_pos_with (coordNum I) c.hyp.pos c.hyp.h_pos hl.1 (.inr (.inr u))
      have hz_jB : zloc jB = (src c i (order i)).base j *
          (1 + (src c i (order i)).h * r ((order i).symm j).val) := by
        rw [hzloc_def]
        have h1 : 0 < 1 + (src c i (order i)).h * r ((order i).symm j).val := by
          have := (div_lt_iff₀ c.hyp.h_pos).mp (hl.1 ((order i).symm j).val)
          change 0 < 1 + c.params.h * _; linarith
        change (src c i (order i)).base j *
          (if 0 < 1 + (src c i (order i)).h * r ((order i).symm j).val then
            1 + (src c i (order i)).h * r ((order i).symm j).val else 1) = _
        rw [if_pos h1]
      have hz_jB_pos : 0 < zloc jB := hzpos jB
      -- True gradient bound via l1_grad_bound on I.totalCost
      have htrue_grad : |zloc jB * costGrad (F.cost B) zloc jB| ≤ 5 * d.L * (x.2.Cmax : ℝ) / 2 := by
        have hloadsT : (src c i (order i)).loads = true := by
          rw [← hrows.loads i]; exact decide_eq_true hskip'.1
        let e' : Fiber c.saddle i := (order i).symm j
        have hloadc : Oracle.isLoadCoord I ((coordNum I).symm e'.val) = true := by
          have hk' := Oracle.load_key (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i e'
          exact hk'.trans hloadsT
        rcases hco : (coordNum I).symm e'.val with u | u | u
        · simp [Oracle.isLoadCoord, hco] at hloadc
        · simp [Oracle.isLoadCoord, hco] at hloadc
        · have hge : costGrad (F.cost B) zloc jB = costGrad I.totalCost (I.loadOf W) u := by
            have hsymm_eq : (((order i).trans (finCongr hw.symm)).symm jB).val = e'.val := rfl
            have hco2 : (coordNum I).symm
                (((order i).trans (finCongr hw.symm)).symm jB).val = .inr (.inr u) := by
              rw [hsymm_eq]; exact hco
            rw [← hcost, hzfun]
            exact Math.localC_costGrad_eq_totalCost c hl.1 i
              ((order i).trans (finCongr hw.symm)) jB hco2
          have hzeq : zloc jB = I.loadOf W u := by
            rw [hz_jB]
            change c.trimmed.X ((coordNum I).symm e'.val) * (1 + c.params.h * r e'.val) =
              Local.pointWith I (coordNum I) c.trimmed.X c.params.h r (.inr (.inr u))
            rw [Local.point_eq_with (coordNum I) c.hyp.h_pos hl.1, hco]
            have : coordNum I (.inr (.inr u)) = e'.val := by
              rw [← hco]; exact Equiv.apply_symm_apply _ _
            rw [this]
          rw [hge, hzeq]
          have h1 := single_le_sum (f := fun u' => |I.loadOf W u' * costGrad I.totalCost (I.loadOf W) u'|)
            (fun _ _ => abs_nonneg _) (mem_univ u)
          have h2 := h1.trans (l1_grad_bound d.curvature (I.loadOf W) hWp)
          have hL0 : 0 ≤ d.L := by linarith [d.curvature.1]
          nlinarith
      have hgrad_err := haccE.2 jB
      have hz_grad_le : zloc jB * |gradientAt x.2.bits y k| ≤ (5 * d.L + 1) * (x.2.Cmax : ℝ) := by
        have htri := abs_add_le (gradientAt x.2.bits y k - costGrad (F.cost B) zloc jB)
          (costGrad (F.cost B) zloc jB)
        rw [sub_add_cancel] at htri
        have h1 : zloc jB * |gradientAt x.2.bits y k| ≤
            |gradientAt x.2.bits y k - costGrad (F.cost B) zloc jB| * zloc jB +
              |zloc jB * costGrad (F.cost B) zloc jB| := by
          rw [abs_mul, abs_of_pos hz_jB_pos]
          nlinarith
        have hL0 : 0 ≤ d.L := by linarith [d.curvature.1]
        nlinarith
      have hbase0 : 0 < (src c i (order i)).base j :=
        Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i (order i) j
      have hbase_grad : (src c i (order i)).base j * |gradientAt x.2.bits y k| ≤
          (5 * d.L + 1) * (x.2.Cmax : ℝ) * (x.2.D : ℝ) := by
        have h1 : (src c i (order i)).base j * |gradientAt x.2.bits y k| ≤
            (x.2.D : ℝ) * (zloc jB * |gradientAt x.2.bits y k|) := by
          rw [hz_jB]
          have hmul := mul_le_mul_of_nonneg_left (hmargin j)
            (show 0 ≤ (src c i (order i)).base j * |gradientAt x.2.bits y k| by positivity)
          linarith
        exact h1.trans (by nlinarith [show (0 : ℝ) ≤ x.2.D from Nat.cast_nonneg _])
      have hcap := hfine.gradCap i j
      have hprod : (src c i (order i)).base j * |signedReal x.2.bits (y.2.getD k default)| ≤
          (x.2.M : ℝ) * (src c i (order i)).base j := by
        change (src c i (order i)).base j * |gradientAt x.2.bits y k| ≤ _
        have hL0 : 0 ≤ 5 * d.L + 1 := by linarith only [d.curvature.1]
        have hnonneg : 0 ≤ (5 * d.L + 1) * (x.2.Cmax : ℝ) * (x.2.D : ℝ) := by positivity
        have h1 : (5 * d.L + 1) * (x.2.Cmax : ℝ) * (x.2.D : ℝ) ≤
            (x.2.scaleWord : ℝ) * (5 * d.L + 1) * (x.2.Cmax : ℝ) * (x.2.D : ℝ) := by
          have := le_mul_of_one_le_left hnonneg hscale1
          linarith only [this]
        linarith only [hbase_grad, h1, hcap]
      exact le_of_mul_le_mul_left (by linarith only [hprod]) hbase0
    -- Lift pointwise `∃ g, f k = some g` to `∃ gs, mapM f l = some gs`
    have hmapM : ∀ (ks : List ℕ) (f : ℕ → Option ℚ),
        (∀ k ∈ ks, ∃ g, f k = some g) → ∃ gs, ks.mapM f = some gs := by
      intro ks f hks
      induction ks with
      | nil => exact ⟨[], rfl⟩
      | cons k rest ih =>
        obtain ⟨g, hg⟩ := hks k (List.mem_cons_self ..)
        obtain ⟨gs, hgs⟩ := ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
        exact ⟨g :: gs, by simp [List.mapM_cons, hg, hgs]⟩
    exact hmapM _ _ hgrad_some

/-- Each `F` estimate is within half the slack, or the word is the sentinel. -/
theorem estimate_spec (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (ha : Config pr n a) (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z) :
    (residualF E (x, z)).length = c.saddle.N ∧ ∀ e : Fin c.saddle.N,
      |value n (Storage.read (residualF E (x, z)) e.val) -
          c.saddle.F (observe c.saddle n z).1 e| ≤ FinalCheck.toleranceHalf t / 2 ∨
        Storage.read (residualF E (x, z)) e.val = (x.2.V, 0) := by
  refine ⟨by unfold residualF; rw [Math.foldl_blocks_length, List.length_replicate, hz.1.primals],
    fun e => ?_⟩
  let i := c.saddle.blk e
  let j := order i ⟨e, rfl⟩
  have hread := residualF_read (E := E) c hrows hz e
  rw [hread]
  cases hbg : blockGrad E x z i.val with
  | none => exact Or.inr rfl
  | some gs =>
    left
    have h := blockGrad_some_error c hE hs hrows hfine ha z hz hl i hbg j
    have he : ((order i).symm j).val = e := by simp [j]
    simpa [he] using h

/-- On the good event no coordinate carries the sentinel. -/
theorem estimate_good (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (hU : t.U = initialBound c) (hradius : t.radius ≤ callRadius c)
    (ha : Config pr n a) (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z)
    (hlyap : c.saddle.lyap t.rs t.vs (observe c.saddle n z).1 (observe c.saddle n z).2 ≤ t.ζ) :
    ∀ e : Fin c.saddle.N,
      |value n (Storage.read (residualF E (x, z)) e.val) -
        c.saddle.F (observe c.saddle n z).1 e| ≤ FinalCheck.toleranceHalf t / 2 := by
  intro e
  let i := c.saddle.blk e
  let j := order i ⟨e, rfl⟩
  obtain ⟨gs, hbg⟩ := blockGrad_good c hE hs hrows hfine hU hradius ha z hz hl hlyap i
  have hread := residualF_read (E := E) c hrows hz e
  rw [hread, hbg]
  have h := blockGrad_some_error c hE hs hrows hfine ha z hz hl i hbg j
  have he : ((order i).symm j).val = e := by simp [j]
  simpa [he] using h

/-- `FinalCheck.PrimalOutward`, on every retained live state. -/
theorem residual_outward (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (ha : Config pr n a) (hres : 5 * pr.M * (1 / (n : ℝ)) ≤ FinalCheck.toleranceHalf t / 2) :
    FinalCheck.PrimalOutward pr n a
      (FinalCheck.fromF (PrimalTable.canonical c.saddle n) n (truncateReal n c.saddle.mu)
        (fun z => residualF E (x, z))) := by
  intro z hz hl
  have hlive : (∑ e, |(observe c.saddle n z).1 e|) + ∑ j, |(observe c.saddle n z).2 j| <
      cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  have hp := PrimalTable.canonical_rep c.saddle n
  refine ⟨by simp [FinalCheck.fromF, PrimalTable.residuals, hp.length], fun e => ?_⟩
  have he_lt : e.val < (PrimalTable.canonical c.saddle n).1.length := hp.length.symm ▸ e.isLt
  have hread : Storage.read (FinalCheck.fromF (PrimalTable.canonical c.saddle n) n
      (truncateReal n c.saddle.mu) (fun z => residualF E (x, z)) z) e.val =
      (PrimalTable.canonical c.saddle n).residual n (truncateReal n c.saddle.mu) z
        (residualF E (x, z)) e.val := by
    change (((List.range (PrimalTable.canonical c.saddle n).1.length).map _)[e.val]?.getD default) = _
    rw [List.getElem?_eq_getElem (by simpa using he_lt), List.getElem_map, List.getElem_range]
    rfl
  rw [hread]
  rcases (estimate_spec c hE hs hrows hfine ha z hz hl).2 e with hacc | hsent
  · left
    exact ((PrimalTable.canonical c.saddle n).residual_error (q := pr) ha.positive hp z hlive
      (residualF E (x, z)) e hacc).trans (by linarith)
  · right
    exact Math.sentinel_residual_gt ha.positive (PrimalTable.canonical c.saddle n) hp z hlive
      (residualF E (x, z)) e hsent hfine.sentinel

/-- `FinalCheck.PrimalComplete`, on the low-Lyapunov event. -/
theorem residual_complete (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (hU : t.U = initialBound c) (hradius : t.radius ≤ callRadius c)
    (ha : Config pr n a) (hres : 5 * pr.M * (1 / (n : ℝ)) ≤ FinalCheck.toleranceHalf t / 2) :
    FinalCheck.PrimalComplete pr n a
      (FinalCheck.fromF (PrimalTable.canonical c.saddle n) n (truncateReal n c.saddle.mu)
        (fun z => residualF E (x, z))) := by
  intro z hz hl hlyap e
  have hlive : (∑ e, |(observe c.saddle n z).1 e|) + ∑ j, |(observe c.saddle n z).2 j| <
      cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  have hp := PrimalTable.canonical_rep c.saddle n
  have he_lt : e.val < (PrimalTable.canonical c.saddle n).1.length := hp.length.symm ▸ e.isLt
  have hread : Storage.read (FinalCheck.fromF (PrimalTable.canonical c.saddle n) n
      (truncateReal n c.saddle.mu) (fun z => residualF E (x, z)) z) e.val =
      (PrimalTable.canonical c.saddle n).residual n (truncateReal n c.saddle.mu) z
        (residualF E (x, z)) e.val := by
    change (((List.range (PrimalTable.canonical c.saddle n).1.length).map _)[e.val]?.getD default) = _
    rw [List.getElem?_eq_getElem (by simpa using he_lt), List.getElem_map, List.getElem_range]
    rfl
  rw [hread]
  have hacc := estimate_good c hE hs hrows hfine hU hradius ha z hz hl hlyap e
  exact ((PrimalTable.canonical c.saddle n).residual_error (q := pr) ha.positive hp z hlive
    (residualF E (x, z)) e hacc).trans (by linarith)

/-- On a good state every evaluator call of the estimator meets its work and
output bounds. -/
theorem call_cost (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1) (hfine : Fine c t κ W₀ size order n x)
    (ha : Config pr n a) (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z) (i : Fin c.saddle.q) :
    callCost E (x, z) i.val ≤ Tm x.2.width x.2.bits ∧
      (calls x z i.val = true →
        ∃ B : Fin F.K, AnswerFits x.2.bits (Hm x.2.width x.2.bits) (F.width B)
          (E.run (s, request x z i.val)).2) := by
  by_cases hcall : calls x z i.val = true
  · obtain ⟨B, _, _, _, _, _, _, _, _, hcost, hans, _⟩ :=
      calls_eval c hE hs hrows hfine ha z hz hl i hcall
    refine ⟨?_, fun _ => ⟨B, hans⟩⟩
    unfold callCost
    rw [if_pos hcall, hs]
    exact hcost
  · refine ⟨?_, fun h => absurd h hcall⟩
    unfold callCost
    rw [if_neg hcall]
    exact Nat.zero_le _

end Contracts

/-! ## The frozen mount fields -/

/-- The two estimator fields of `Word.Mount.Valid`, for the composed context. -/
theorem mount_estimates {k : ℕ} {hk : BlockWidth I k} {S : Type} [Layout S]
    [Formalgo.Code S ℕ] {E : Evaluator S} {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ}
    {Tm Hm : ℕ → ℕ → ℕ} {size : Fin c.saddle.q → ℕ}
    {order : ∀ i, Fiber c.saddle i ≃ Fin (size i)}
    (m : Mount d (ResCtx S) c hk) (hE : Implements E F s κ W₀ Tm Hm) (hs : m.ctx.1.1 = s)
    (hrows : CtxRows c F size order m.ctx.1)
    (hfine : Fine c (m.mounted (residualF E)).trial κ W₀ size order m.n m.ctx) :
    FinalCheck.PrimalOutward (m.mounted (residualF E)).precision m.n
        (m.mounted (residualF E)).layout
        (FinalCheck.fromF (PrimalTable.canonical c.saddle m.n) m.n
          (truncateReal m.n c.saddle.mu) (fun z => residualF E (m.ctx, z))) ∧
      FinalCheck.PrimalComplete (m.mounted (residualF E)).precision m.n
        (m.mounted (residualF E)).layout
        (FinalCheck.fromF (PrimalTable.canonical c.saddle m.n) m.n
          (truncateReal m.n c.saddle.mu) (fun z => residualF E (m.ctx, z))) := by
  let l := m.mounted (residualF E)
  have ha : Config l.precision m.n l.layout := Setup.config_with l.sample l.words
  have hres : 5 * l.precision.M * (1 / (m.n : ℝ)) ≤ FinalCheck.toleranceHalf l.trial / 2 :=
    primal_residual_budget_grid l.trial l.sample hfine.residual
  exact ⟨residual_outward c hE hs hrows hfine ha hres,
    residual_complete c hE hs hrows hfine rfl le_rfl ha hres⟩

/-- The estimator fills `Mount.Valid`; the other three fields are the
block step's. -/
theorem mount_valid {k : ℕ} {hk : BlockWidth I k} {S : Type} [Layout S]
    [Formalgo.Code S ℕ] {E : Evaluator S} {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ}
    {Tm Hm : ℕ → ℕ → ℕ} {size : Fin c.saddle.q → ℕ}
    {order : ∀ i, Fiber c.saddle i ≃ Fin (size i)}
    (m : Mount d (ResCtx S) c hk) (hE : Implements E F s κ W₀ Tm Hm) (hs : m.ctx.1.1 = s)
    (hrows : CtxRows c F size order m.ctx.1)
    (hfine : Fine c (m.mounted (residualF E)).trial κ W₀ size order m.n m.ctx)
    (hcorr : 2 ^ Correction.bits (m.mounted (residualF E)).trial ≤ m.n)
    (hacc : LocalBlock.Accurate (m.mounted (residualF E)).precision m.n
      (m.mounted (residualF E)).layout m.slot m.oracle)
    (hbound : BlockFlow.Word.Trial.AnswersBounded (m.mounted (residualF E)) m.oracle) :
    m.Valid (residualF E) :=
  have h := mount_estimates c m hE hs hrows hfine
  ⟨hcorr, hacc, h.1, h.2, hbound⟩

/-! ## Satisfiability -/

/-- A positive datum with a ratio of width `w` lies in `[2^-w, 2^w]`. -/
private theorem datum_bounds {a : ℝ} {w : ℕ}
    (h : ∃ q : ℚ, (q : ℝ) = a ∧ SignedRatio.Fits (encode q) w) (ha : 0 < a) :
    a ≤ 2 ^ w ∧ 1 ≤ a * 2 ^ w ∧
      ∃ q : ℚ, (q : ℝ) = a ∧ q.den ≤ 2 ^ w := by
  obtain ⟨q, hq, hf⟩ := h
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := hq ▸ ha
    exact_mod_cast this
  have hnum : q.num.natAbs ≤ 2 ^ w := by
    have := hf.num
    rwa [Engine.RationalWords.encode_magnitude] at this
  have hden : q.den ≤ 2 ^ w := hf.den
  have hn1 : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq0).ne'
  have heq : q * q.den = (q.num.natAbs : ℚ) := by
    rw [Rat.mul_den_eq_num, Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr hq0)]
  have hd1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have h1 : q ≤ 2 ^ w := by
    refine le_trans (le_mul_of_one_le_right hq0.le hd1) ?_
    rw [heq]
    exact_mod_cast hnum
  have h2 : 1 ≤ q * 2 ^ w := by
    have h3 : (1 : ℚ) ≤ q * q.den := by
      rw [heq]
      exact_mod_cast hn1
    exact h3.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hden) hq0.le)
  refine ⟨?_, ?_, q, hq, hden⟩
  · rw [← hq]
    exact_mod_cast h1
  · rw [← hq]
    exact_mod_cast h2

set_option maxHeartbeats 1000000 in
-- one choice of words with all its bounds
/-- **A meeting context exists**, with `O(j log R + w + a)`-bit words, for the
stored trial of any call, on any grid `n` which is fine enough for the block
step and for the residual rows. The same context serves the block step
(`CtxGood`). `C` is fixed before the instance. -/
theorem exists_context : ∃ C : ℕ, ∀ (I : BlockInstance) (d : Problem I) (q : ℝ)
    (overlap k : ℕ) (c : Call d q overlap) (hk : BlockWidth I k) (resp : Response c.saddle)
    (happ : CallApprox c k resp) (S : Type) [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (Tm Hm : ℕ → ℕ → ℕ),
    Implements E F s κ W₀ Tm Hm → k ≤ I.m →
    ∀ (j a w n : ℕ), BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j → κ ≤ 2 ^ a →
    ∀ (size : Fin c.saddle.q → ℕ) (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)),
      DataWidths c k size order w →
      (∀ i, (src c i (order i)).loads = true → 0 < size i →
        ∃ (B : Fin F.K) (hw : F.width B = size i),
          localC c i ((order i).trans (finCongr hw.symm)) = F.cost B ∧
          ∃ L₀, CurvatureBound L₀ (localC c i ((order i).trans (finCongr hw.symm)))) →
      F.K ≤ 2 ^ w → W₀ ≤ 2 ^ w → n ≤ 2 ^ w →
      2 ^ (C * (j + 1) * scaleBits d.R) ≤ n →
      2 ^ (Cap.Stored.ofCall c k hk resp happ).primalResidualBits ≤ n →
      ∀ primal : Fin c.saddle.N → ℕ,
        (∀ b, (primal b : ℝ) / n ≤ |c.saddle.F 0 b| ∧
          |c.saddle.F 0 b| - (primal b : ℝ) / n ≤ 1 / 2 ^ (C * (j + 1) * scaleBits d.R)) →
        ∃ x : ResCtx S, x.1.1 = s ∧ CtxGood c k F κ W₀ size order n x.1 ∧
          CtxRows c F size order x.1 ∧
          Fine c (Cap.Stored.ofCall c k hk resp happ) κ W₀ size order n x ∧
          ∀ b ∈ [x.2.D, x.2.Cmax, x.2.M, x.2.T, x.2.V, x.2.bits, x.2.scaleWord, x.2.width],
            b ≤ 2 ^ (C * (j + 1) * (w + scaleBits d.R + a + 1)) := by
  obtain ⟨C₀, hC₀⟩ := packet_sizes
  refine ⟨C₀ + 1000, ?_⟩
  intro I d q overlap k c hk resp happ S _ _ E F s κ W₀ Tm Hm himp hkm j a w n e hκ size
    order hdata hcalls hFK hW₀ hn hgrid hres primal hprimal
  set σ := scaleBits d.R with hσ
  have hσ1 : 1 ≤ σ := scaleBits_pos d.data.two_le
  have hmono : 2 ^ (C₀ * (j + 1) * σ) ≤ 2 ^ ((C₀ + 1000) * (j + 1) * σ) :=
    Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have hprimal' : ∀ b, (primal b : ℝ) / n ≤ |c.saddle.F 0 b| ∧
      |c.saddle.F 0 b| - (primal b : ℝ) / n ≤ 1 / 2 ^ (C₀ * (j + 1) * σ) := fun b =>
    ⟨(hprimal b).1, (hprimal b).2.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmono))⟩
  obtain ⟨ctx, hs, -, hgood, hrows, -⟩ := hC₀ I d q overlap k c S E F s κ W₀ Tm Hm himp hk
    hkm j a w n e hκ size order hdata hcalls hFK hW₀ hn (hmono.trans hgrid) primal hprimal'
  set U := (j + 1) * (w + σ + a + 1) with hU
  have hsum : w + σ + a + 1 ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
  have hwU : w ≤ U := by omega
  have haU : a ≤ U := by omega
  have hU1 : 1 ≤ U := by omega
  have hJU : (j + 1) * σ ≤ U := Nat.mul_le_mul_left _ (by omega)
  set Z : ℝ := 2 ^ U with hZ
  have hZ2 : (2 : ℝ) ≤ Z := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hU1
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have zmono : ∀ {a b : ℕ}, a ≤ b → Z ^ a ≤ Z ^ b := fun h => pow_le_pow_right₀ hZ1 h
  have zpow : ∀ t : ℕ, Z ^ t = (2 : ℝ) ^ (t * U) := fun t => by
    rw [hZ, ← pow_mul, Nat.mul_comm]
  set x := dyadicScale d.R with hxd
  have hxσ : x = 2 ^ σ := rfl
  have hx : (2 : ℝ) ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have xZ : ∀ m t : ℕ, m ≤ t * (j + 1) → x ^ m ≤ Z ^ t := by
    intro m t h
    rw [zpow, hxσ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ?_
    calc σ * m ≤ σ * (t * (j + 1)) := Nat.mul_le_mul_left _ h
      _ = t * ((j + 1) * σ) := by ring
      _ ≤ t * U := Nat.mul_le_mul_left _ hJU
  have wZ : (2 : ℝ) ^ w ≤ Z := pow_le_pow_right₀ one_le_two hwU
  have mulZ : ∀ {u v : ℝ} {m l : ℕ}, u ≤ Z ^ m → v ≤ Z ^ l → 0 ≤ v → u * v ≤ Z ^ (m + l) :=
    fun hu hv h0 => mul_le_power hZ0.le hu hv h0
  -- a nonempty block, and the common scalars
  have hNpos : 0 < c.saddle.N := by
    have h1 : 1 ≤ I.m := hk.1.trans hkm
    change 0 < Fintype.card I.Coord
    exact Fintype.card_pos_iff.2 ⟨.inl ⟨0, h1⟩⟩
  obtain ⟨i0, ⟨j0⟩⟩ : ∃ i0, Nonempty (Fin (size i0)) :=
    ⟨c.saddle.blk ⟨0, hNpos⟩, ⟨order _ ⟨⟨0, hNpos⟩, rfl⟩⟩⟩
  obtain ⟨hdm, -⟩ := hdata
  set τ := c.s.st.tau with hτd
  set h := c.params.h with hhd
  set α := c.params.alpha with hαd
  have hτ0 : 0 < τ := c.active.ipm.1.tau_pos
  have hh0 : 0 < h := c.hyp.h_pos
  have hα0 : 0 < α := c.hyp.α_pos
  have hτ := datum_bounds (w := w) (a := τ) (hdm i0 j0 (src c i0 (order i0)).tau (by simp)) hτ0
  have hh := datum_bounds (w := w) (a := h) (hdm i0 j0 (src c i0 (order i0)).h (by simp)) hh0
  have hα := datum_bounds (w := w) (a := α)
    (hdm i0 j0 (src c i0 (order i0)).alpha (by simp)) hα0
  have low : ∀ {y : ℝ}, 0 < y → 1 ≤ y * 2 ^ w → 1 ≤ y * Z := fun hy h1 =>
    h1.trans (mul_le_mul_of_nonneg_left wZ hy.le)
  have hβ0 : ∀ i (jj : Fin (size i)), 0 < (src c i (order i)).base jj := fun i jj =>
    Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i (order i) jj
  have hβ := fun i jj => datum_bounds (w := w)
    (hdm i jj ((src c i (order i)).base jj) (by simp)) (hβ0 i jj)
  -- sizes of the call
  set t := Cap.Stored.ofCall c k hk resp happ with ht
  have htU : t.U = initialBound c := rfl
  have htη : t.η = c.params.eta := rfl
  have htLF : t.LF = callLip c := rfl
  have hts : t.s = 2 * (overlap : ℝ) + 1 := rfl
  have hP0 : 0 ≤ progressBound c := by
    have := initialBound_one c
    unfold progressBound
    positivity
  have hP : progressBound c ≤ Z ^ 56 :=
    (BlockFlow.Ipm.Nonlinear.Size.progress_power c e).trans (xZ _ _ (by omega))
  have hG0 : 0 ≤ baseCost c := by
    have := d.eps_pos
    unfold baseCost
    positivity
  have hG : baseCost c ≤ Z ^ 10 :=
    (BlockFlow.Ipm.Nonlinear.Size.baseCost_power c).trans (xZ _ _ (by omega))
  have hL1 : 1 ≤ d.L := d.curvature.1
  have hL : d.L ≤ Z := by
    have h1 : d.L ≤ x ^ 1 := by
      rw [pow_one]
      exact BlockFlow.Ipm.Nonlinear.Size.curvature_power (d := d)
    simpa using h1.trans (xZ 1 1 (by omega))
  have const : ∀ (v : ℝ) (m : ℕ), v ≤ 2 ^ m → v ≤ Z ^ m := fun v m hv =>
    constant_le_power hZ2 hv
  have hP2 : progressBound c + 2 ≤ Z ^ 57 := by
    have h1 : (2 : ℝ) ≤ Z ^ 56 := hZ2.trans (le_self_pow₀ hZ1 (by norm_num))
    have h2 : Z ^ 56 * 2 ≤ Z ^ 57 := by
      rw [pow_succ Z 56]
      exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
    linarith
  have h5L : 5 * d.L ≤ Z ^ 4 :=
    mulZ (m := 3) (l := 1) (const 5 3 (by norm_num)) (by simpa using hL) (by linarith)
  set gr := Local.growth d.L (progressBound c) (baseCost c) with hgr
  have hgr0 : 0 ≤ gr := by
    unfold gr Local.growth
    have : 0 ≤ d.L := by linarith
    positivity
  have hgrZ : gr ≤ Z ^ 73 := by
    have h1 : (progressBound c + 2) * (5 * d.L) ≤ Z ^ 61 :=
      mulZ (m := 57) (l := 4) hP2 h5L (by linarith)
    have h2 : 1 + (progressBound c + 2) * (5 * d.L) ≤ Z ^ 62 := by
      have h3 : (1 : ℝ) ≤ Z ^ 61 := one_le_pow₀ hZ1
      have h4 : Z ^ 61 * 2 ≤ Z ^ 62 := by
        rw [pow_succ Z 61]
        exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
      linarith
    have h5 : (1 + (progressBound c + 2) * (5 * d.L)) * baseCost c ≤ Z ^ 72 :=
      mulZ (m := 62) (l := 10) h2 hG hG0
    have h6 : Z ^ 56 ≤ Z ^ 72 := zmono (by norm_num)
    have h7 : Z ^ 72 * 2 ≤ Z ^ 73 := by
      rw [pow_succ Z 72]
      exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
    unfold gr Local.growth
    linarith
  have hη0 : 0 < c.params.eta := c.valid.eta_pos
  have hη1 : c.params.eta ≤ 1 := by
    have h1 := c.valid.eta_mu
    have h2 : c.params.mu ≤ 1 := c.hyp.mu_le
    linarith
  -- the final tolerance is inverse polynomial
  set th := FinalCheck.toleranceHalf t with hthd
  have hth : th = c.params.eta / (2 + callLip c + (2 * (overlap : ℝ) + 1)) / 2 := rfl
  have hF0 := callLip_nonneg c
  have hth0 : 0 < th := by
    rw [hth]
    positivity
  have hthZ : 1 ≤ th * Z ^ 407 := by
    have hreg := (BlockFlow.Ipm.Nonlinear.Size.call_regularity c e).2
    have htwo : (2 : ℝ) ≤ x ^ (9 * j + 203) := hx.trans
      (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 9 * j + 203 by omega))
    have hsm := e.rowMass.trans
      (pow_le_pow_right₀ hx1 (show j + 2 ≤ 9 * j + 203 by omega))
    have hden : 2 + callLip c + (2 * (overlap : ℝ) + 1) ≤ x ^ (9 * j + 205) := by
      calc _ ≤ x ^ (9 * j + 203) * 3 := by
            change callLip c ≤ x ^ (9 * j + 203) at hreg
            change 2 * (overlap : ℝ) + 1 ≤ x ^ (9 * j + 203) at hsm
            linarith only [htwo, hreg, hsm]
        _ ≤ x ^ (9 * j + 203) * x ^ 2 :=
          mul_le_mul_of_nonneg_left (constant_le_power hx (by norm_num)) (by positivity)
        _ = _ := by rw [← pow_add]
    have hηl : 1 ≤ c.params.eta * x ^ (5 * j + 201) := by
      have h1 : 1 / x ^ (5 * j + 201) ≤ c.params.eta := e.parameters.eta_lower
      exact (div_le_iff₀ (pow_pos hx0 _)).mp h1
    have h2 : 1 ≤ th * x ^ (14 * j + 407) := by
      set den := 2 + callLip c + (2 * (overlap : ℝ) + 1) with hdn
      have hd0 : 0 < den := by
        rw [hdn]
        positivity
      have h3 : den * 2 ≤ x ^ (9 * j + 206) := by
        rw [show 9 * j + 206 = (9 * j + 205) + 1 by omega, pow_succ]
        exact mul_le_mul hden hx two_pos.le (by positivity)
      rw [hth, div_div, div_mul_eq_mul_div, one_le_div (by positivity)]
      calc den * 2 ≤ x ^ (9 * j + 206) * 1 := by rw [mul_one]; exact h3
        _ ≤ x ^ (9 * j + 206) * (c.params.eta * x ^ (5 * j + 201)) :=
          mul_le_mul_of_nonneg_left hηl (by positivity)
        _ = c.params.eta * x ^ (14 * j + 407) := by
          rw [show 14 * j + 407 = (9 * j + 206) + (5 * j + 201) by omega, pow_add]
          ring
    exact h2.trans (mul_le_mul_of_nonneg_left (xZ _ _ (by omega)) hth0.le)
  have hcut : cutoff t.U ≤ Z ^ 29 := by
    rw [htU]
    unfold cutoff
    exact mulZ (m := 9) (l := 20) (const 260 9 (by norm_num))
      (e.U_upper.trans (xZ _ _ (by omega))) (by linarith [initialBound_one c])
  have hcut0 : 0 ≤ cutoff t.U := by
    rw [htU]
    unfold cutoff
    linarith [initialBound_one c]
  -- the words
  set m := 550 * U with hm
  set bits := a + m with hbits
  set W := W₀ + 40 * U with hW
  set Cm : ℕ := 2 ^ (76 * U) with hCm
  set Dm : ℕ := 2 ^ (59 * U) with hDm
  set M : ℕ := 2 ^ (700 * U) with hM
  set T : ℕ := 2 ^ (415 * U) with hT
  set V : ℕ := n * 2 ^ (33 * U) with hV
  have cCm : (Cm : ℝ) = Z ^ 76 := by rw [zpow, hCm]; push_cast; rfl
  have cDm : (Dm : ℝ) = Z ^ 59 := by rw [zpow, hDm]; push_cast; rfl
  have cM : (M : ℝ) = Z ^ 700 := by rw [zpow, hM]; push_cast; rfl
  have cT : (T : ℝ) = Z ^ 415 := by rw [zpow, hT]; push_cast; rfl
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hgrid
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hS : ((2 ^ bits : ℕ) : ℝ) ≤ Z ^ 551 := by
    rw [zpow]
    push_cast
    exact pow_le_pow_right₀ one_le_two (by omega)
  refine ⟨(ctx, (n, Dm, Cm), (M, T, V), (bits, 2 ^ bits, W)), hs, hgood, hrows, ?_, ?_⟩
  swap
  · have hC : (C₀ + 1000) * (j + 1) * (w + σ + a + 1) = (C₀ + 1000) * U := by
      rw [hU, Nat.mul_assoc]
    have le : ∀ m : ℕ, m ≤ 1000 * U → 2 ^ m ≤ 2 ^ ((C₀ + 1000) * U) := fun m hm =>
      Nat.pow_le_pow_right two_pos (hm.trans (Nat.mul_le_mul_right _ (by omega)))
    have hbitsU : bits ≤ 551 * U := by omega
    rw [hC]
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
    · change 2 ^ (59 * U) ≤ _
      exact le _ (by omega)
    · change 2 ^ (76 * U) ≤ _
      exact le _ (by omega)
    · change 2 ^ (700 * U) ≤ _
      exact le _ (by omega)
    · change 2 ^ (415 * U) ≤ _
      exact le _ (by omega)
    · change n * 2 ^ (33 * U) ≤ _
      refine le_trans (Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_right two_pos hwU))) ?_
      rw [← pow_add]
      exact le _ (by omega)
    · change bits ≤ _
      exact (Nat.lt_two_pow_self).le.trans (le _ (by omega))
    · change 2 ^ bits ≤ _
      exact le _ (by omega)
    · change W₀ + 40 * U ≤ _
      have h1 : W₀ ≤ 2 ^ (40 * U) :=
        hW₀.trans (Nat.pow_le_pow_right two_pos (by omega))
      have h2 : 40 * U ≤ 2 ^ (40 * U) := (Nat.lt_two_pow_self).le
      have h4 : 2 ^ (40 * U + 1) = 2 ^ (40 * U) * 2 := pow_succ _ _
      refine le_trans ?_ (le (40 * U + 1) (by omega))
      omega
  have hαh : 1 ≤ α * h * Z ^ 2 := by
    have := mul_le_mul (low hα0 hα.2.1) (low hh0 hh.2.1) zero_le_one (by positivity)
    rw [one_mul] at this
    exact this.trans_eq (by ring)
  have hthαh : 1 ≤ th * (α * h) * Z ^ 409 := by
    have := mul_le_mul hthZ hαh zero_le_one (by positivity)
    rw [one_mul] at this
    exact this.trans_eq (by ring)
  have hτZ : τ ≤ Z := hτ.1.trans wZ
  refine
    { grid := rfl
      residual := hres
      margin := ?_
      cap := fun i => ?_
      one_le_bits := by change 1 ≤ bits; omega
      scale := rfl
      widthBase := Nat.le_add_right _ _
      accuracy := ?_
      two_le_floor := ?_
      floor := fun i jj => ?_
      valueCap := ?_
      gradCap := fun i jj => ?_
      sentinel := ?_
      fits := ?_ }
  · change 2 * (progressBound c + 2) ≤ (Dm : ℝ)
    rw [cDm]
    exact (mulZ (m := 1) (l := 57) (const 2 1 (by norm_num)) hP2 (by linarith)).trans
      (zmono (by norm_num))
  · change 4 * gr ≤ (Cm : ℝ) * τ
    rw [cCm]
    have h1 : 4 * gr ≤ Z ^ 75 :=
      mulZ (m := 2) (l := 73) (const 4 2 (by norm_num)) hgrZ hgr0
    refine h1.trans ?_
    rw [show Z ^ 76 * τ = Z ^ 75 * (τ * Z) by ring]
    exact le_mul_of_one_le_right (by positivity) (low hτ0 hτ.2.1)
  · refine ⟨(Z ^ 550)⁻¹, by positivity, ?_, ?_, fun i => ?_⟩
    · rw [one_div]
      exact inv_anti₀ two_pos (hZ2.trans (le_self_pow₀ hZ1 (by norm_num)))
    · change κ ≤ (Z ^ 550)⁻¹ * 2 ^ bits
      rw [hbits, pow_add, hm, ← zpow, mul_comm ((2 : ℝ) ^ a), inv_mul_cancel_left₀]
      · exact hκ
      · positivity
    · change τ * (Z ^ 550)⁻¹ * (2 * ((Cm : ℝ) + 1)) * (Dm : ℝ) / (α * h) ≤ th / 8
      rw [cCm, cDm, div_le_iff₀ (mul_pos hα0 hh0)]
      have hC1 : Z ^ 76 + 1 ≤ Z ^ 77 := by
        have h3 : (1 : ℝ) ≤ Z ^ 76 := one_le_pow₀ hZ1
        have h4 : Z ^ 76 * 2 ≤ Z ^ 77 := by
          rw [pow_succ Z 76]
          exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
        linarith
      have h16 : 16 * τ * (Z ^ 76 + 1) * Z ^ 59 ≤ Z ^ 141 := by
        have h1 : 16 * τ ≤ Z ^ 5 :=
          mulZ (m := 4) (l := 1) (const 16 4 (by norm_num)) (by simpa using hτZ) hτ0.le
        exact mulZ (m := 82) (l := 59) (mulZ (m := 5) (l := 77) h1 hC1 (by positivity))
          le_rfl (by positivity)
      have h2 : Z ^ 141 ≤ th * (α * h) * Z ^ 550 := by
        refine le_trans (le_mul_of_one_le_right (by positivity) hthαh) ?_
        rw [show Z ^ 141 * (th * (α * h) * Z ^ 409) = th * (α * h) * Z ^ 550 by ring_nf]
      have h3 := h16.trans h2
      have h5 : (0 : ℝ) < Z ^ 550 := by positivity
      rw [show τ * (Z ^ 550)⁻¹ * (2 * (Z ^ 76 + 1)) * Z ^ 59 =
        (2 * τ * (Z ^ 76 + 1) * Z ^ 59) / Z ^ 550 by ring, div_le_iff₀ h5]
      linear_combination (1 / 8 : ℝ) * h3
  · change 2 ≤ T
    calc 2 = 2 ^ 1 := rfl
      _ ≤ T := Nat.pow_le_pow_right two_pos (by omega)
  · change τ * (src c i (order i)).base jj * (2 / (T : ℝ)) / (α * h) ≤ th / 8
    set β := (src c i (order i)).base jj with hbd
    have hβZ : β ≤ Z := (hβ i jj).1.trans wZ
    rw [cT, div_le_iff₀ (mul_pos hα0 hh0)]
    have h16 : 16 * τ * β ≤ Z ^ 6 := by
      have h1 : 16 * τ ≤ Z ^ 5 :=
        mulZ (m := 4) (l := 1) (const 16 4 (by norm_num)) (by simpa using hτZ) hτ0.le
      exact mulZ (m := 5) (l := 1) h1 (by simpa using hβZ) (hβ0 i jj).le
    have h2 : Z ^ 6 ≤ th * (α * h) * Z ^ 415 := by
      refine le_trans (le_mul_of_one_le_right (by positivity) hthαh) ?_
      rw [show Z ^ 6 * (th * (α * h) * Z ^ 409) = th * (α * h) * Z ^ 415 by ring_nf]
    have h3 := h16.trans h2
    have h5 : (0 : ℝ) < Z ^ 415 := by positivity
    rw [show τ * β * (2 / Z ^ 415) = (2 * τ * β) / Z ^ 415 by ring, div_le_iff₀ h5]
    linear_combination (1 / 8 : ℝ) * h3
  · change ((2 ^ bits : ℕ) : ℝ) * (Cm : ℝ) ≤ (M : ℝ)
    rw [cCm, cM]
    exact (mulZ (m := 551) (l := 76) hS le_rfl (by positivity)).trans (zmono (by norm_num))
  · change ((2 ^ bits : ℕ) : ℝ) * (5 * d.L + 1) * (Cm : ℝ) * (Dm : ℝ) ≤
      (M : ℝ) * (src c i (order i)).base jj
    set β := (src c i (order i)).base jj with hbd
    rw [cCm, cDm, cM]
    have h5L1 : 5 * d.L + 1 ≤ Z ^ 5 := by
      have h3 : (1 : ℝ) ≤ Z ^ 4 := one_le_pow₀ hZ1
      have h4 : Z ^ 4 * 2 ≤ Z ^ 5 := by
        rw [pow_succ Z 4]
        exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
      linarith
    have h1 : ((2 ^ bits : ℕ) : ℝ) * (5 * d.L + 1) * Z ^ 76 * Z ^ 59 ≤ Z ^ 691 :=
      (mulZ (m := 632) (l := 59) (mulZ (m := 556) (l := 76)
        (mulZ (m := 551) (l := 5) hS h5L1 (by linarith)) le_rfl (by positivity))
        le_rfl (by positivity)).trans (zmono (by norm_num))
    refine h1.trans ?_
    rw [show Z ^ 700 * β = Z ^ 691 * (β * Z ^ 9) by ring_nf]
    refine le_mul_of_one_le_right (by positivity) ?_
    exact (low (hβ0 i jj) (hβ i jj).2.1).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hZ1 (by norm_num)) (hβ0 i jj).le)
  · change t.η + 6 * cutoff t.U + 1 ≤ (V : ℝ) / n
    have hVn : (V : ℝ) / n = Z ^ 33 := by
      rw [zpow, hV]
      push_cast
      field_simp
    rw [hVn, htη]
    have h1 : (8 : ℝ) * Z ^ 29 ≤ Z ^ 33 :=
      mulZ (m := 4) (l := 29) (const 8 4 (by norm_num)) le_rfl (by positivity)
        |>.trans (zmono (by norm_num))
    have h2 : (1 : ℝ) ≤ Z ^ 29 := one_le_pow₀ hZ1
    linarith
  · intro i jj z hz y hy hy0
    change SignedRatio.Fits (encode y) W
    change |(z : ℝ) / n| < cutoff t.U at hz
    change (y : ℝ) = (src c i (order i)).base jj * (1 + h * ((z : ℝ) / n)) at hy
    set β := (src c i (order i)).base jj with hbd
    obtain ⟨qb, hqb, hdb⟩ := (hβ i jj).2.2
    obtain ⟨qh, hqh, hdh⟩ := hh.2.2
    have hyq : y = qb * (1 + qh * ((z : ℚ) / n)) := by
      have : (y : ℝ) = ((qb * (1 + qh * ((z : ℚ) / n)) : ℚ) : ℝ) := by
        have hqb' : (qb : ℝ) = β := hqb
        rw [hy, ← hqb', ← hqh]
        push_cast
        ring
      exact_mod_cast this
    have hD0 : 0 < qb.den * qh.den * n := Nat.mul_pos (Nat.mul_pos qb.den_pos qh.den_pos) hn0
    have hgridy : OnGrid (qb.den * qh.den * n) y := by
      refine ⟨qb.num * (qh.den * n + qh.num * z), ?_⟩
      have h1 : (qb.den : ℚ) ≠ 0 := by exact_mod_cast qb.den_pos.ne'
      have h2 : (qh.den : ℚ) ≠ 0 := by exact_mod_cast qh.den_pos.ne'
      have h3 : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
      have e1 : qb = (qb.num : ℚ) / qb.den := (Rat.num_div_den qb).symm
      have e2 : qh = (qh.num : ℚ) / qh.den := (Rat.num_div_den qh).symm
      rw [hyq]
      conv_lhs => rw [e1, e2]
      push_cast
      field_simp
    refine fits_of_grid (g := 3 * U) (h := 32 * U) hgridy hD0 ?_ ?_ (by omega)
    · have h1 := Nat.mul_le_mul (Nat.mul_le_mul hdb hdh) hn
      rw [← pow_add, ← pow_add] at h1
      exact h1.trans (Nat.pow_le_pow_right two_pos (by omega))
    · rw [← zpow, abs_of_pos (by exact_mod_cast hy0), hy]
      have h1 : h * ((z : ℝ) / n) ≤ Z ^ 30 := by
        refine (mul_le_mul_of_nonneg_left (le_abs_self _) hh0.le).trans ?_
        exact mulZ (m := 1) (l := 29) (by simpa using hh.1.trans wZ) (hz.le.trans hcut)
          (abs_nonneg _)
      have h2 : 1 + h * ((z : ℝ) / n) ≤ Z ^ 31 := by
        have h3 : (1 : ℝ) ≤ Z ^ 30 := one_le_pow₀ hZ1
        have h4 : Z ^ 30 * 2 ≤ Z ^ 31 := by
          rw [pow_succ Z 30]
          exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
        linarith
      have h5 : 0 ≤ 1 + h * ((z : ℝ) / n) := by
        have h6 : (0 : ℝ) < y := by exact_mod_cast hy0
        rw [hy] at h6
        exact (pos_of_mul_pos_right h6 (hβ0 i jj).le).le
      exact mulZ (m := 1) (l := 31) (by simpa using (hβ i jj).1.trans wZ) h2 h5

end BlockFlow.Word.Residual
