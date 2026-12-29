import BlockFlow.Word.Rounding
import BlockFlow.Word.Controller.TrimScale
import BlockFlow.Impl.Finite.OuterMagnitude
import BlockFlow.Impl.Finite.OuterPriceBudget
import BlockFlow.Impl.Finite.OuterTrim
import BlockFlow.Impl.Settings.Fraction
import Engine.Library.SparseScatterPlan
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StageLoop

/-!
# WP2: the block finite controller (interface)

The max-flow controller (`Impl/Finite/OuterController`) over a general `Problem I`.
State: a cursor holding the phase, the refinements left, the point on the public grid `S`
and the exact stage coefficients. One action is either

* a refinement: the grouped word trim (flows lowered; slack and load words kept), then the
  open numerical callback `BlockRefine` (WP4); or
* a stage boundary: penalty halve / drop, or the open exit callback `BlockExit` (WP5),
  followed by an objective doubling on failure.

`blockStep_contract` instantiates `StageLoop.Contract` from the callback contracts.

The public scale enters as the input words `S` (grid) and `ell = scaleBits d.R`; no scale is
computed here. The price reserve increment `C` is a parameter supplied by the refinement.
-/

namespace BlockFlow.Word

open Engine Engine.Library Engine.FixedGrid Engine.GridBracket Engine.FixedGridTrim
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear
open BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Algo
open MachineKit.Control
open Formalgo.Algorithms.BlockConvexFlow
open scoped ENNReal

variable {I : BlockInstance}

/-! ## Stage data

Unlike max flow's `StageData`, the load penalties are a third array: a group load has
multiplicity `groupSize j` and is not a copy of one edge flow. -/

/-- The exact scale and the three penalty arrays. -/
structure BlockStage (m J : ℕ) where
  tau : Fraction
  flow : Vector Fraction m
  slack : Vector Fraction m
  load : Vector Fraction J

namespace BlockStage

variable {m J : ℕ}

/-- The penalty of each lifted coordinate. -/
noncomputable def coeff (s : BlockStage m J) : (Fin m ⊕ Fin m ⊕ Fin J) → ℝ
  | .inl e => s.flow[e.val].model
  | .inr (.inl e) => s.slack[e.val].model
  | .inr (.inr j) => s.load[j.val].model

/-- Halve all three penalty arrays. -/
def halve (s : BlockStage m J) : Charged (BlockStage m J) :=
  (tabulatePlan (fun i : Fin m => Charged.pay 2 (s.flow[i.val] / 2))).thenDo fun f =>
  (tabulatePlan (fun i : Fin m => Charged.pay 2 (s.slack[i.val] / 2))).thenDo fun b =>
  (tabulatePlan (fun j : Fin J => Charged.pay 2 (s.load[j.val] / 2))).thenDo fun z =>
    Charged.pay 1 ⟨s.tau, f, b, z⟩

/-- Zero all penalties at the start of the objective phase. -/
def drop (s : BlockStage m J) : Charged (BlockStage m J) :=
  (Charged.pay m (Vector.replicate m (0 : Fraction))).thenDo fun e =>
  (Charged.pay J (Vector.replicate J (0 : Fraction))).thenDo fun j =>
    Charged.pay 1 ⟨s.tau, e, e, j⟩

/-- Double the objective scale. -/
def double (s : BlockStage m J) : Charged (BlockStage m J) :=
  Charged.pay 3 { s with tau := 2 * s.tau }

end BlockStage

/-! ## Cursor and invariants -/

/-- The persistent controller state. -/
structure BlockCursor (I : BlockInstance) where
  phase : Phase
  left : ℕ
  point : PointData I.n I.m I.J
  stage : BlockStage I.m I.J

/-- A continuing cursor, an accepted answer, or failure. -/
abbrev BlockMove (I : BlockInstance) (A : Type) := BlockCursor I ⊕ Option A

/-- Install a returned point at the next refinement countdown. -/
def BlockCursor.advance (c : BlockCursor I) (r : ℕ) (p : PointData I.n I.m I.J) :
    BlockCursor I :=
  { c with left := r, point := p }

variable (d : Problem I) (τ : ℝ)

/-- The words `z` are the exact controls of `phase`. -/
def StageRep (z : BlockStage I.m I.J) (phase : Phase) : Prop :=
  z.tau.model = ((scheduleAt d τ).stage phase).tau ∧
    ∀ i, z.coeff i = ((scheduleAt d τ).stage phase).c i

/-- The mathematical state of a cursor on grid `S`. -/
noncomputable def cursorModel (S : ℕ) (c : BlockCursor I) : IpmState I :=
  c.point.model S ((scheduleAt d τ).stage c.phase) ((scheduleAt d τ).gamma c.left)

/-- The structural invariant: it survives every reply of both callbacks. -/
structure Shape (c : BlockCursor I) : Prop where
  valid : (scheduleAt d τ).Valid c.phase
  left_le : c.left ≤ (scheduleAt d τ).refinements
  stage : StageRep d τ c.stage c.phase

/-- The live invariant used for the probability estimate. -/
structure Live (C S : ℕ) (c : BlockCursor I) : Prop where
  active : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε c.phase c.left
    (cursorModel d τ S c)
  stage : StageRep d τ c.stage c.phase
  price : c.point.PriceBound (priceAllowance (scheduleAt d τ) C c.phase c.left)

/-- What the refinement callback may assume about its trimmed argument. -/
structure TrimReady (C S : ℕ) (c : BlockCursor I) (q : PointData I.n I.m I.J) : Prop where
  trimmed : TrimmedInv (costGrad I.totalCost) d.ε
    (q.model S ((scheduleAt d τ).stage c.phase) (5 * (scheduleAt d τ).gamma c.left))
  price : q.PriceBound (priceAllowance (scheduleAt d τ) C c.phase c.left)
  slack : q.slack = c.point.slack
  load : q.load = c.point.load

theorem Live.shape {C S : ℕ} {c : BlockCursor I} (h : Live d τ C S c) : Shape d τ c :=
  ⟨h.active.valid, h.active.refinements_le, h.stage⟩

theorem Shape.advance {c : BlockCursor I} (h : Shape d τ c) {r : ℕ} (hr : c.left = r + 1)
    (p : PointData I.n I.m I.J) : Shape d τ (c.advance r p) := by
  refine ⟨h.valid, ?_, h.stage⟩
  have := h.left_le
  change r ≤ _
  omega

theorem stageRep_halve (z : BlockStage I.m I.J) (k : ℕ) (hz : StageRep d τ z (.penalty k)) :
    StageRep d τ z.halve.value (.penalty (k + 1)) := by
  obtain ⟨ht, hc⟩ := hz
  unfold StageRep
  rw [(scheduleAt d τ).stage_halve]
  refine ⟨ht, fun i => ?_⟩
  change _ = ((scheduleAt d τ).stage (.penalty k)).c i / 2
  rw [← hc i]
  have h2 : (2 : Fraction).model = (2 : ℝ) :=
    Fraction.model_nat 2
  rcases i with e | (e | j) <;>
    simp [BlockStage.halve, BlockStage.coeff, tabulatePlan_value, h2]

theorem stageRep_drop (z : BlockStage I.m I.J) (k : ℕ) (hz : StageRep d τ z (.penalty k)) :
    StageRep d τ z.drop.value (.objective 0) := by
  unfold StageRep
  rw [(scheduleAt d τ).stage_drop k]
  refine ⟨hz.1, fun i => ?_⟩
  have h0 : (0 : Fraction).model = (0 : ℝ) :=
    (Fraction.model_nat 0).trans Nat.cast_zero
  rcases i with e | (e | j) <;> simp [BlockStage.drop, BlockStage.coeff, h0]

theorem stageRep_double (z : BlockStage I.m I.J) (k : ℕ)
    (hz : StageRep d τ z (.objective k)) :
    StageRep d τ z.double.value (.objective (k + 1)) := by
  obtain ⟨ht, hc⟩ := hz
  unfold StageRep
  rw [(scheduleAt d τ).stage_double]
  refine ⟨?_, fun i => ?_⟩
  · change (2 * z.tau).model = 2 * ((scheduleAt d τ).stage (.objective k)).tau
    rw [Fraction.model_mul, Fraction.model_ofNat, ht]
    norm_num
  · change z.coeff i = 0
    exact hc i

/-! ## The grouped word trim -/

section Trim

variable {n m J L K : ℕ}

/-- One edge: coefficient and flow row, group index, slack word. -/
def trimEdgeRow (p : PointData n m J) (base : IpmIn ℕ n m J L K) (e : Fin m)
    (z : List (ℕ × ℕ) × List ℕ × List ℕ) : Charged (List (ℕ × ℕ) × List ℕ × List ℕ) :=
  Charged.pay 8 ((base.coeff e, p.flow[e.val]) :: z.1, (base.group e).val :: z.2.1,
    p.slack[e.val] :: z.2.2)

/-- One group: load word, member count, member indices. -/
def trimGroupRow (p : PointData n m J) (base : IpmIn ℕ n m J L K) (j : Fin J)
    (z : List ℕ × List ℕ × List ℕ) : Charged (List ℕ × List ℕ × List ℕ) :=
  (Method.listLengthPlan (base.members j)).thenDo fun k =>
  (Buckets.foldrPlan (fun (e : Fin m) ids => Charged.pay 2 (e.val :: ids))
    (base.members j) z.2.2).thenDo fun ids =>
    Charged.pay 4 (p.load[j.val] :: z.1, k :: z.2.1, ids)

/-- Write the trim call from the stored point and the static layout. -/
def blockTrimInput (p : PointData n m J) (base : IpmIn ℕ n m J L K) (S nb : ℕ) :
    Charged LowerComplete.Input :=
  (Charged.pay (2 * m + 1) (List.finRange m)).thenDo fun es =>
  (Buckets.foldrPlan (trimEdgeRow p base) es ([], [], [])).thenDo fun edges =>
  (Charged.pay (2 * J + 1) (List.finRange J)).thenDo fun js =>
  (Buckets.foldrPlan (trimGroupRow p base) js ([], [], [])).thenDo fun groups =>
    Charged.pay 1
      (((S, nb, groups.1, edges.1, groups.2.1, groups.2.2), edges.2.1), edges.2.2)

/-- Keep the returned flows only. Slack and load words are the stored ones. -/
def loadFlowPlan (p : PointData n m J) (f : List ℕ) : Charged (Option (PointData n m J)) :=
  (freezeListPlan f).thenDo fun a =>
    Charged.pay 2 (if h : a.size = m then some { p with flow := ⟨a, h⟩ } else none)

/-- Assemble, run the verified grouped trim, and load the new flows. -/
def blockTrimPlan (p : PointData n m J) (base : IpmIn ℕ n m J L K) (S nb : ℕ) :
    Charged (Option (PointData n m J)) :=
  (blockTrimInput p base S nb).thenDo fun x =>
  (Charged.pay (total LowerComplete.work x) (LowerComplete.trim x)).thenDo fun out =>
    loadFlowPlan p out.2.1

theorem blockTrimInput_value (p : PointData n m J) (base : IpmIn ℕ n m J L K) (S nb : ℕ) :
    (blockTrimInput p base S nb).value = lowerInput (p.trimInput base) S nb := by
  have he (es : List (Fin m)) :
      (Buckets.foldrPlan (trimEdgeRow p base) es ([],[],[])).value =
        (es.map (fun e => (base.coeff e, p.flow[e.val])), es.map (fun e => (base.group e).val),
          es.map (fun e => p.slack[e.val])) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [Buckets.foldrPlan, trimEdgeRow, ih]
  have hi (ms : List (Fin m)) (t : List ℕ) :
      (Buckets.foldrPlan (fun (e : Fin m) ids => Charged.pay 2 (e.val :: ids)) ms t).value =
        ms.map Fin.val ++ t := by
    induction ms with
    | nil => rfl
    | cons e es ih => simp [Buckets.foldrPlan, ih]
  have hg (js : List (Fin J)) :
      (Buckets.foldrPlan (trimGroupRow p base) js ([],[],[])).value =
        (js.map (fun j => p.load[j.val]), js.map (fun j => (base.members j).length),
          (js.map (fun j => (base.members j).map Fin.val)).flatten) := by
    induction js with
    | nil => rfl
    | cons j js ih => simp [Buckets.foldrPlan, trimGroupRow, ih, hi]
  simp only [blockTrimInput, Charged.thenDo_value, Charged.pay_value, he, hg]
  simp only [lowerInput, completeInput, countedInput, memberRows, PointData.trimInput,
    Segments.countEncode, List.finRange, List.map_ofFn, Function.comp_def,
    List.length_map]

end Trim

/-- The static layout premises of the trim. -/
structure BlockLayout {L : ℕ} (base : IpmIn ℕ I.n I.m I.J L I.K) (S : ℕ) : Prop where
  members : Members I base.members
  group : base.group = I.group
  coeff : ∀ e, |point S (base.coeff e) - I.coeff e| ≤ 1 / (S : ℝ)

variable {L : ℕ} (base : IpmIn ℕ I.n I.m I.J L I.K)

/-- At a live cursor the grouped trim succeeds and meets the callback premise. -/
theorem blockTrim_ready {C S ell : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    (hell : ell = scaleBits d.R) (hS : sharpGrid d.R ≤ S) (hb : BlockLayout base S)
    (c : BlockCursor I) (hc : Live d τ C S c) :
    ∃ q, (blockTrimPlan c.point base S (75 * ell + 3)).value = some q ∧
      TrimReady d τ C S c q := by
  have hdep : 75 * ell + 3 = depth d.R := by rw [hell]; rfl
  have hSp : 0 < S := (sharpGrid_pos d.R).trans_le hS
  set p := c.point with hp
  have hs := hc.active
  have hv := Engine.FixedGridTrim.LowerComplete.correct
    (lowerInput (p.trimInput base) S (depth d.R))
  set out := LowerComplete.trim (lowerInput (p.trimInput base) S (depth d.R)) with hout
  obtain ⟨hf, hsl, hz⟩ := lower_lengths hv
  have hr : Rounded I (cursorModel d τ S c).X (p.trimInput base) S :=
    p.trimInput_rounded S base hb.members hb.coeff
  have hac := active_agreement_accuracy_tau hτ d.feasible d.curvature d.edges d.data hs
    ((sharpGrid_ge d.R).trans hS) hr
  have hlam : TrimOK (cursorModel d τ S c)
      (fun j => point S (multiplierIndices out.1 j)) := by
    rw [lower_multipliers_eq hv]
    exact decode_good hs.ipm.2.1 _ S (depth d.R) hac.1 hac.2
  have hx := active_exactPoint_bounds d.feasible d.curvature d.edges d.data hτ hs
    (by exact_mod_cast hS) hr hb.group
    (fun _ => rfl) (fun _ => rfl) (multiplierIndices out.1) hlam
  let q : PointData I.n I.m I.J := { p with flow := ⟨out.2.1.toArray, by simpa using hf⟩ }
  have hq : (blockTrimPlan p base S (75 * ell + 3)).value = some q := by
    simp only [blockTrimPlan, Charged.thenDo_value, Charged.pay_value, blockTrimInput_value, hdep,
      ← hout, loadFlowPlan, freezeListPlan_value]
    simp [hf, q]
  have hZ : q.primal S = exactPoint (p.trimInput base) S (multiplierIndices out.1) := by
    funext i
    rcases i with e | (e | j)
    · have h := congrFun (lower_output_eq (I := I) hv) (.inl e)
      have he : e.val < out.2.1.length := by rw [hf]; exact e.isLt
      change point S q.flow[e.val] = point S _
      congr 1
      refine Eq.trans ?_ h
      simp [q, outputIndices, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    · rfl
    · rfl
  refine ⟨q, hq, ?_, hc.price, rfl, rfl⟩
  have h := lower_trimmed_inv_equal_loads d.feasible d.curvature d.edges d.data hτ hs _ hlam
    (q.primal S) (by rw [hZ]; exact fun i => (hx.1 i).1) (by rw [hZ]; exact fun i => (hx.1 i).2)
    (by rw [hZ]; exact hx.2)
  exact h

/-- The charged trim work bound holds on every point, live or not. -/
def trimBill (m ell : ℕ) : ℕ := 2000 * m * ell + 100

private theorem sum_members_length {members : Fin I.J → List (Fin I.m)}
    (hm : Members I members) : ∑ j, (members j).length = I.m := by
  classical
  have h (j : Fin I.J) : (members j).length =
      (Finset.univ.filter fun e => I.group e = j).card := by
    rw [← List.toFinset_card_of_nodup (hm j).1]
    congr 1
    ext e
    simp [(hm j).2 e]
  simp only [h]
  exact (Finset.card_eq_sum_card_fiberwise (f := I.group) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)

private theorem blockTrimInput_cost {n m J L K : ℕ} (p : PointData n m J)
    (base : IpmIn ℕ n m J L K) (S nb : ℕ) :
    (blockTrimInput p base S nb).cost ≤
      10 * m + 7 * J + 4 * (∑ j, (base.members j).length) + 3 := by
  have he (es : List (Fin m)) :
      (Buckets.foldrPlan (trimEdgeRow p base) es ([], [], [])).cost ≤ 8 * es.length :=
    Buckets.foldrPlan_cost _ es _ 8 (fun _ _ => le_rfl)
  have hl (ms : List (Fin m)) : (Method.listLengthPlan ms).cost = 2 * ms.length + 1 := by
    induction ms with
    | nil => rfl
    | cons e es ih => simp [Method.listLengthPlan]; omega
  have hr (j : Fin J) (z) : (trimGroupRow p base j z).cost ≤
      4 * (base.members j).length + 5 := by
    have hf := Buckets.foldrPlan_cost
      (fun (e : Fin m) ids => Charged.pay 2 (e.val :: ids)) (base.members j) z.2.2 2
      (fun _ _ => le_rfl)
    simp only [trimGroupRow, Charged.thenDo_cost, Charged.pay_cost, hl]
    omega
  have hg (js : List (Fin J)) :
      (Buckets.foldrPlan (trimGroupRow p base) js ([], [], [])).cost ≤
        (js.map fun j => 4 * (base.members j).length + 5).sum := by
    induction js with
    | nil => simp [Buckets.foldrPlan]
    | cons j js ih =>
      simp only [Buckets.foldrPlan, Charged.thenDo_cost, List.map_cons, List.sum_cons]
      have := hr j (Buckets.foldrPlan (trimGroupRow p base) js ([], [], [])).value
      omega
  have h1 := he (List.finRange m)
  have h2 := hg (List.finRange J)
  rw [List.length_finRange] at h1
  have hsum : ((List.finRange J).map fun j => 4 * (base.members j).length + 5).sum =
      4 * (∑ j, (base.members j).length) + 5 * J := by
    rw [Buckets.sum_finRange, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  rw [hsum] at h2
  simp only [blockTrimInput, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
  omega

theorem blockTrim_cost {S ell : ℕ} (hell : ell = scaleBits d.R)
    (hm : Members I base.members) (p : PointData I.n I.m I.J) :
    (blockTrimPlan p base S (75 * ell + 3)).cost ≤ trimBill I.m ell := by
  have hR := d.data.two_le
  have hm1 : 1 ≤ I.m := by exact_mod_cast d.edges
  have hbits : 1 ≤ scaleBits d.R := scaleBits_pos hR
  have hdep : 75 * ell + 3 = depth d.R := by rw [hell]; rfl
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hinput := blockTrimInput_cost p base S (75 * ell + 3)
  have hsum : ∑ j, (base.members j).length = I.m := sum_members_length hm
  have hv := Engine.FixedGridTrim.LowerComplete.correct
    (lowerInput (p.trimInput base) S (75 * ell + 3))
  obtain ⟨hf, -, -⟩ := lower_lengths hv
  have htot : total LowerComplete.work (lowerInput (p.trimInput base) S (75 * ell + 3)) ≤
      1328 * I.m * ell := by
    rw [hdep, hell]
    exact active_finer_total (x := p.trimInput base) hm hR hm1 S
  have hload : ∀ f : List ℕ, (loadFlowPlan p f).cost = 5 * f.length + 4 := by
    intro f
    simp only [loadFlowPlan, Charged.thenDo_cost, freezeListPlan_cost, Charged.pay_cost]
  have hme : I.m ≤ I.m * ell :=
    Nat.le_mul_of_pos_right I.m (by rw [hell]; exact hbits)
  simp only [blockTrimPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value,
    blockTrimInput_value, hload, hf, trimBill]
  rw [show 2000 * I.m * ell = 2000 * (I.m * ell) by ring]
  rw [show 1328 * I.m * ell = 1328 * (I.m * ell) by ring] at htot
  rw [hsum] at hinput
  omega

/-! ## The open refinement callback (WP4) -/

variable {Q : Type} {R : Q → Type}

/-- The current cursor and its trimmed point in; an optional next point out. -/
abbrev BlockRefine (I : BlockInstance) {Q : Type} (R : Q → Type) :=
  BlockCursor I → PointData I.n I.m I.J →
    Method R (FiniteMeter (Option (PointData I.n I.m I.J)))

/-- Almost every run returns a point giving the next live cursor. -/
def BlockRefine.Correct (C S : ℕ) (call : BlockRefine I R) (provide : ∀ q, PMF (R q))
    (risk : ℝ≥0∞) : Prop :=
  ∀ c q r, c.left = r + 1 → Live d τ C S c → TrimReady d τ C S c q →
    Almost ((call c q).interpret provide)
      (fun z => ∃ p, z.value = some p ∧ Live d τ C S (c.advance r p)) risk

/-- All-reply work and request bounds, for any point words. -/
structure BlockRefine.Bounded (call : BlockRefine I R) (B : FiniteWork) (bits : ℕ) : Prop where
  work : ∀ c q r, c.left = r + 1 → Shape d τ c → (call c q).Ensures (fun z => z.work ≤ B)
  draws : ∀ c q r, c.left = r + 1 → Shape d τ c → (call c q).Within (fun _ => 1) bits

/-! ## The open exit callback (WP5) -/

/-- The stored point and stage words in; an accepted answer, or `none` to retry. -/
abbrev BlockExit (I : BlockInstance) (A : Type) :=
  PointData I.n I.m I.J → BlockStage I.m I.J → Charged (Option A)

/-- The mathematical meaning of an accepted exit. -/
def Solved (out : ExitResult I) : Prop :=
  I.Feasible out.flow ∧ I.objective out.flow ≤ (1 + d.ε) * I.OPT + d.δ

variable {A : Type}

/-- Acceptance is sound on every point, live or not. -/
def BlockExit.Sound (valid : A → Prop) (exit : BlockExit I A) : Prop :=
  ∀ k p st, k ≤ (scheduleAt d τ).doublings → StageRep d τ st (.objective k) →
    ∀ a, (exit p st).value = some a → valid a

/-- At a live completed objective stage, either accept a valid answer, or justify the
doubled stage with exactly doubled prices. -/
def BlockExit.Correct (C S : ℕ) (valid : A → Prop) (exit : BlockExit I A) : Prop :=
  ∀ k p st, Live d τ C S ⟨.objective k, 0, p, st⟩ →
    match (exit p st).value with
    | some a => valid a
    | none => k < (scheduleAt d τ).doublings ∧
        ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective (k + 1))
          (scheduleAt d τ).refinements
          (enterStage (scheduleAt d τ) (.objective (k + 1)) (p.primal S)
            (fun i => 2 * p.prices S i))

/-- The charged work of one exit attempt, for any point words. -/
def BlockExit.Bounded (exit : BlockExit I A) (E : ℕ) : Prop :=
  ∀ k p st, k ≤ (scheduleAt d τ).doublings → StageRep d τ st (.objective k) →
    (exit p st).cost ≤ E

/-! ## The controller -/

/-- The deterministic action at a completed stage. -/
def boundaryPlan (ell : ℕ) (exit : BlockExit I A) (c : BlockCursor I) :
    Charged (BlockMove I A) :=
  match c.phase with
  | .penalty k =>
    if k < 8 * ell then
      c.stage.halve.thenDo fun z =>
        Charged.pay 1 (.inl ⟨.penalty (k + 1), 169 * ell, c.point, z⟩)
    else
      c.stage.drop.thenDo fun z =>
        Charged.pay 1 (.inl ⟨.objective 0, 169 * ell, c.point, z⟩)
  | .objective k =>
    (exit c.point c.stage).thenDo fun y =>
      match y with
      | some a => Charged.pay 1 (.inr (some a))
      | none =>
        if k < 12 * ell then
          c.point.doublePricesPlan.thenDo fun q =>
          c.stage.double.thenDo fun z =>
            Charged.pay 2 (.inl ⟨.objective (k + 1), 169 * ell, q, z⟩)
        else Charged.pay 1 (.inr none)

/-- One action: trim then refine, or a stage boundary. -/
def blockStep (S ell : ℕ) (call : BlockRefine I R) (exit : BlockExit I A)
    (c : BlockCursor I) : Method R (FiniteMeter (BlockMove I A)) :=
  match c.left with
  | 0 =>
    let z := boundaryPlan ell exit c
    pure ⟨z.value, ⟨1, 0, z.cost⟩⟩
  | r + 1 => do
    let t := blockTrimPlan c.point base S (75 * ell + 3)
    match t.value with
    | none => pure ⟨.inr none, ⟨1, 0, t.cost⟩⟩
    | some q =>
      let z ← call c q
      pure ((z.map (fun out => match out with
        | none => .inr none
        | some p => .inl (c.advance r p))).prepend ⟨2, 0, t.cost⟩)

def boundaryBill (n m J E : ℕ) : ℕ := 40 * (n + m + J + 1) + E

/-- Per-action work: trim, boundary, and one callback allowance. -/
def actionBill (I : BlockInstance) (ell E : ℕ) (B : FiniteWork) : FiniteWork :=
  ⟨2, 0, trimBill I.m ell + boundaryBill I.n I.m I.J E⟩ + B

/-- Stage boundaries keep a live cursor live and lower the rank, or finish. -/
theorem boundary_correct {C S ell : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    (hell : ell = scaleBits d.R) {valid : A → Prop} {exit : BlockExit I A}
    (he : exit.Correct d τ C S valid) (c : BlockCursor I) (hc : c.left = 0)
    (hs : Live d τ C S c) :
    StopTape.progress (Live d τ C S) (fun c => (scheduleAt d τ).rank c.phase c.left)
      (fun o => o ≠ none) c (boundaryPlan ell exit c).value := by
  have bounds := chosen_schedule_bounds_at d.feasible d.curvature d.edges d.data hτ
    d.eps_pos d.eps_le d.delta_pos
  have facts := stageFacts_at d.feasible d.curvature d.edges d.data hτ
    d.eps_pos d.eps_le d.delta_pos
  have href : 169 * ell = (scheduleAt d τ).refinements := by rw [hell]; rfl
  have hhalf : 8 * ell = (scheduleAt d τ).halvings := by rw [hell]; rfl
  have hdouble : 12 * ell = (scheduleAt d τ).doublings := by rw [hell]; rfl
  rcases c with ⟨phase, left, p, st⟩
  change left = 0 at hc
  subst left
  have hact := hs.active
  have hrep : StageRep d τ st phase := hs.stage
  have hprice : p.PriceBound (priceAllowance (scheduleAt d τ) C phase 0) := hs.price
  cases phase with
  | penalty k =>
    have hv : k ≤ (scheduleAt d τ).halvings := hact.valid
    simp only [boundaryPlan]
    rw [href, hhalf]
    split
    · rename_i hk
      refine ⟨⟨?_, stageRep_halve d τ st k hrep, ?_⟩, ?_⟩
      · change ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.penalty (k + 1))
          (scheduleAt d τ).refinements (p.model S ((scheduleAt d τ).stage (.penalty (k + 1)))
            ((scheduleAt d τ).gamma (scheduleAt d τ).refinements))
        rw [(scheduleAt d τ).gamma_initial]
        exact inv_step bounds facts
          (s := .active (.penalty k) 0 (cursorModel d τ S ⟨.penalty k, 0, p, st⟩))
          hact (.halve k hk _)
      · exact fun i => (hprice i).trans (priceAllowance_halve _ C k hk)
      · exact Nat.lt_of_succ_le ((scheduleAt d τ).rank_change (.halve k hk)).le
    · rename_i hk
      have hk' : k = (scheduleAt d τ).halvings := by omega
      subst k
      refine ⟨⟨?_, stageRep_drop d τ st _ hrep, ?_⟩, ?_⟩
      · change ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective 0)
          (scheduleAt d τ).refinements (p.model S ((scheduleAt d τ).stage (.objective 0))
            ((scheduleAt d τ).gamma (scheduleAt d τ).refinements))
        rw [(scheduleAt d τ).gamma_initial]
        exact inv_step bounds facts
          (s := .active (.penalty (scheduleAt d τ).halvings) 0
            (cursorModel d τ S ⟨.penalty (scheduleAt d τ).halvings, 0, p, st⟩))
          hact (.drop _)
      · exact fun i => (hprice i).trans (priceAllowance_drop _ C)
      · exact Nat.lt_of_succ_le ((scheduleAt d τ).rank_change .drop).le
  | objective k =>
    have hx := he k p st hs
    simp only [boundaryPlan, Charged.thenDo_value]
    cases hy : (exit p st).value with
    | some a => exact Option.some_ne_none a
    | none =>
      rw [hy] at hx
      obtain ⟨hk, hn⟩ := hx
      dsimp only
      rw [href, hdouble, if_pos hk]
      refine ⟨⟨?_, stageRep_double d τ st k hrep, ?_⟩, ?_⟩
      · change ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective (k + 1))
          (scheduleAt d τ).refinements
          (p.doublePricesPlan.value.model S ((scheduleAt d τ).stage (.objective (k + 1)))
            ((scheduleAt d τ).gamma (scheduleAt d τ).refinements))
        rw [(scheduleAt d τ).gamma_initial]
        have hm : p.doublePricesPlan.value.model S ((scheduleAt d τ).stage (.objective (k + 1)))
            (9 * I.m) = enterStage (scheduleAt d τ) (.objective (k + 1)) (p.primal S)
              (fun i => 2 * p.prices S i) := by
          unfold PointData.model enterStage
          congr 1
          exact funext (p.doublePricesPlan_prices S)
        rw [hm]
        exact hn
      · exact fun i => (doublePrices_bound p hprice i).trans
          (priceAllowance_double _ C k hk)
      · exact Nat.lt_of_succ_le ((scheduleAt d τ).rank_change (.double k hk)).le

theorem boundary_cost {ell E : ℕ} (hell : ell = scaleBits d.R) {exit : BlockExit I A}
    (he : exit.Bounded d τ E) (c : BlockCursor I) (hs : Shape d τ c) :
    (boundaryPlan ell exit c).cost ≤ boundaryBill I.n I.m I.J E := by
  have hdouble : 12 * ell = (scheduleAt d τ).doublings := by rw [hell]; rfl
  rcases c with ⟨phase, left, p, st⟩
  have hrep : StageRep d τ st phase := hs.stage
  cases phase with
  | penalty k =>
    simp only [boundaryPlan]
    split
    · simp only [BlockStage.halve, Charged.thenDo_cost, tabulatePlan_cost, Charged.pay_cost,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, boundaryBill]
      omega
    · simp only [BlockStage.drop, Charged.thenDo_cost, Charged.pay_cost, boundaryBill]
      omega
  | objective k =>
    have hv : k ≤ (scheduleAt d τ).doublings := hs.valid
    have hx := he k p st hv hrep
    simp only [boundaryPlan, Charged.thenDo_cost, boundaryBill]
    cases (exit p st).value with
    | some a => simp only [Charged.pay_cost]; omega
    | none =>
      dsimp only
      split
      · simp only [Charged.thenDo_cost, PointData.doublePricesPlan_cost, BlockStage.double,
          Charged.pay_cost]
        omega
      · simp only [Charged.pay_cost]; omega

private theorem boundary_shape {ell : ℕ} (hell : ell = scaleBits d.R) {exit : BlockExit I A}
    (c : BlockCursor I) (hs : Shape d τ c) :
    continues (Shape d τ) (boundaryPlan ell exit c).value := by
  have href : 169 * ell = (scheduleAt d τ).refinements := by rw [hell]; rfl
  have hhalf : 8 * ell = (scheduleAt d τ).halvings := by rw [hell]; rfl
  have hdouble : 12 * ell = (scheduleAt d τ).doublings := by rw [hell]; rfl
  rcases c with ⟨phase, left, p, st⟩
  have hrep : StageRep d τ st phase := hs.stage
  cases phase with
  | penalty k =>
    have hv : k ≤ (scheduleAt d τ).halvings := hs.valid
    simp only [boundaryPlan]
    split
    · rename_i hk
      exact ⟨(scheduleAt d τ).next_valid (.halve k (hhalf ▸ hk)), href.le,
        stageRep_halve d τ st k hrep⟩
    · rename_i hk
      have hk' : k = (scheduleAt d τ).halvings := by omega
      subst k
      exact ⟨(scheduleAt d τ).next_valid .drop, href.le, stageRep_drop d τ st _ hrep⟩
  | objective k =>
    simp only [boundaryPlan, Charged.thenDo_value]
    cases (exit p st).value with
    | some a => trivial
    | none =>
      dsimp only
      split
      · rename_i hk
        exact ⟨(scheduleAt d τ).next_valid (.double k (hdouble ▸ hk)), href.le,
          stageRep_double d τ st k hrep⟩
      · trivial

private theorem boundary_safe {ell : ℕ} {valid : A → Prop}
    {exit : BlockExit I A} (he : exit.Sound d τ valid) (c : BlockCursor I) (hs : Shape d τ c) :
    ∀ a, (boundaryPlan ell exit c).value = .inr (some a) → valid a := by
  rcases c with ⟨phase, left, p, st⟩
  have hrep : StageRep d τ st phase := hs.stage
  intro a ha
  cases phase with
  | penalty k =>
    simp only [boundaryPlan] at ha
    split at ha <;> cases ha
  | objective k =>
    have hv : k ≤ (scheduleAt d τ).doublings := hs.valid
    have hx := he k p st hv hrep
    simp only [boundaryPlan, Charged.thenDo_value] at ha
    cases hy : (exit p st).value with
    | some b =>
      rw [hy] at ha
      cases ha
      exact hx _ hy
    | none =>
      rw [hy] at ha
      dsimp only at ha
      split at ha <;> cases ha

/-- The `StageLoop` contract of the block controller. -/
theorem blockStep_contract {C S ell E bits : ℕ} {B : FiniteWork} {risk : ℝ≥0∞}
    (hτ : StartTau I d.f0 d.L d.R τ) (hell : ell = scaleBits d.R)
    (hS : sharpGrid d.R ≤ S) (hb : BlockLayout base S)
    (call : BlockRefine I StoredTape.Ret)
    (hc : call.Correct d τ C S StoredTape.provide risk)
    (hcb : call.Bounded d τ B bits)
    {valid : A → Prop} (exit : BlockExit I A) (hes : exit.Sound d τ valid)
    (he : exit.Correct d τ C S valid) (heb : exit.Bounded d τ E) :
    StageLoop.Contract (blockStep base S ell call exit) (Shape d τ) (Live d τ C S)
      (fun c => (scheduleAt d τ).rank c.phase c.left) valid (actionBill I ell E B) bits risk := by
  refine ⟨?_, ?_, ?_, fun c _ => (scheduleAt d τ).rank_pos _ _, ?_⟩
  · intro c hs
    cases hl : c.left with
    | zero => simp only [blockStep, hl]; exact Method.within_pure _ _
    | succ r =>
      cases hq : (blockTrimPlan c.point base S (75 * ell + 3)).value with
      | none => simp only [blockStep, hl, hq]; exact Method.within_pure _ _
      | some q =>
        simp only [blockStep, hl, hq]
        exact (hcb.draws c q r hl hs).bind (m := 0) (fun _ => Method.within_pure _ _)
  · intro c hs
    have ht := blockTrim_cost d base (S := S) hell hb.members c.point
    cases hl : c.left with
    | zero =>
      simp only [blockStep, hl, Method.ensures_pure]
      have hz := boundary_cost d τ hell heb c hs
      refine ⟨⟨?_, ?_, ?_⟩, boundary_shape d τ hell c hs⟩
      · change 1 ≤ 2 + B.structural; omega
      · exact Nat.zero_le _
      · change (boundaryPlan ell exit c).cost ≤
          trimBill I.m ell + boundaryBill I.n I.m I.J E + B.integer
        omega
    | succ r =>
      cases hq : (blockTrimPlan c.point base S (75 * ell + 3)).value with
      | none =>
        simp only [blockStep, hl, hq, Method.ensures_pure]
        refine ⟨⟨?_, Nat.zero_le _, ?_⟩, trivial⟩
        · change 1 ≤ 2 + B.structural; omega
        · change (blockTrimPlan c.point base S (75 * ell + 3)).cost ≤
            trimBill I.m ell + boundaryBill I.n I.m I.J E + B.integer
          omega
      | some q =>
        simp only [blockStep, hl, hq, Method.ensures_bind, Method.ensures_pure]
        refine (hcb.work c q r hl hs).weaken ?_
        intro z hz
        refine ⟨FiniteWork.add_le_add ⟨le_rfl, le_rfl, ?_⟩ hz, ?_⟩
        · change (blockTrimPlan c.point base S (75 * ell + 3)).cost ≤
            trimBill I.m ell + boundaryBill I.n I.m I.J E
          omega
        · change continues (Shape d τ) (match z.value with
            | none => .inr none
            | some p => .inl (c.advance r p))
          cases z.value with
          | none => trivial
          | some p => exact hs.advance d τ hl p
  · intro c hs
    cases hl : c.left with
    | zero =>
      simp only [blockStep, hl, Method.ensures_pure]
      exact boundary_safe d τ hes c hs
    | succ r =>
      cases hq : (blockTrimPlan c.point base S (75 * ell + 3)).value with
      | none =>
        simp only [blockStep, hl, hq, Method.ensures_pure]
        intro a ha
        cases ha
      | some q =>
        simp only [blockStep, hl, hq, Method.ensures_bind, Method.ensures_pure]
        refine (hcb.work c q r hl hs).weaken ?_
        intro z _ a ha
        change (match z.value with
          | none => .inr none
          | some p => .inl (c.advance r p)) = (Sum.inr (some a) : BlockMove I _) at ha
        cases hz : z.value <;> rw [hz] at ha <;> cases ha
  · intro c hs
    cases hl : c.left with
    | zero =>
      have hp := boundary_correct d τ hτ hell he c hl hs
      simp only [blockStep, hl]
      change Almost (PMF.pure (⟨(boundaryPlan ell exit c).value,
        ⟨1, 0, (boundaryPlan ell exit c).cost⟩⟩ : FiniteMeter (BlockMove I _))) _ _
      apply Almost.pure_of
      exact hp
    | succ r =>
      obtain ⟨q, hq, hready⟩ := blockTrim_ready d τ base hτ hell hS hb c hs
      simp only [blockStep, hl, hq, Method.interpret_bind]
      apply Almost.map
      apply (hc c q r hl hs hready).monoOn
      intro z _ hz
      obtain ⟨p, hp, hlive⟩ := hz
      simp only [FiniteMeter.prepend, FiniteMeter.map, hp, StopTape.progress]
      refine ⟨hlive, ?_⟩
      change (scheduleAt d τ).rank c.phase r < (scheduleAt d τ).rank c.phase c.left
      rw [hl]
      exact Nat.lt_of_succ_le ((scheduleAt d τ).rank_refine c.phase r).le

/-! ## Entry -/

/-- The exact lifted start with zero prices is live at the first stage. -/
theorem first_live {C S : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    (p : PointData I.n I.m I.J) (z : BlockStage I.m I.J)
    (hz : StageRep d τ z (.penalty 0)) (hx : p.primal S = liftStart I d.f0)
    (hy : ∀ i, p.prices S i = 0) (hp : p.PriceBound 0) :
    Live d τ C S ⟨.penalty 0, (scheduleAt d τ).refinements, p, z⟩ := by
  have facts := stageFacts_at d.feasible d.curvature d.edges d.data hτ
    d.eps_pos d.eps_le d.delta_pos
  have href : (scheduleAt d τ).refinements ≠ 0 := by
    have := scaleBits_pos d.data.two_le
    change 169 * scaleBits d.R ≠ 0
    omega
  refine ⟨?_, hz, ?_⟩
  · have hm : cursorModel d τ S ⟨.penalty 0, (scheduleAt d τ).refinements, p, z⟩ =
        startPoint (scheduleAt d τ) (liftStart I d.f0) := by
      unfold cursorModel PointData.model startPoint enterStage
      dsimp only
      rw [(scheduleAt d τ).gamma_initial, hx, funext hy]
    refine ⟨Nat.zero_le _, le_rfl, rfl, rfl, ?_, fun h => absurd h href, trivial⟩
    rw [hm]
    exact facts.start
  · change p.PriceBound (priceAllowance (scheduleAt d τ) C (.penalty 0)
      (scheduleAt d τ).refinements)
    rw [priceAllowance_initial]
    exact hp

/-- The loop fuel needed from the first cursor, in public scale bits. -/
theorem first_rank {ell : ℕ} (hell : ell = scaleBits d.R) :
    (scheduleAt d τ).rank (.penalty 0) (scheduleAt d τ).refinements =
      (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 := by
  subst hell
  simp [Schedule.rank, Schedule.stagesLeft, scheduleAt, chosenScheduleAt]

/-! ## The callback contracts are satisfiable

Both instances are noncomputable ideal services. They show only that the contracts are not
contradictory, so the controller theorem is not vacuous. -/

/-- On the fine grid of `rounded_refine_inv`, some reserve `C` allows a free exact
refinement: round the next center and its prices. -/
theorem exists_blockRefine {S : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ)) :
    ∃ C : ℕ, ∃ call : BlockRefine I StoredTape.Ret,
      call.Correct d τ C S StoredTape.provide 0 ∧ call.Bounded d τ FiniteWork.zero 0 := by
  classical
  set a := scheduleAt d τ with ha
  have facts := stageFacts_at d.feasible d.curvature d.edges d.data hτ
    d.eps_pos d.eps_le d.delta_pos
  have hSpos : (0 : ℝ) < S :=
    (pow_pos (by linarith [(d.data.mono (le_dyadicScale d.R)).two_le] :
      0 < dyadicScale d.R) 260).trans_le hS
  -- One center and price vector per phase.
  let Good (p : Phase) (z : (I.Coord → ℝ) × (I.Row → ℝ)) : Prop :=
    Center.IsCenter I (a.stage p) z.1 ∧
      ∀ i, I.residual (costGrad I.totalCost) (a.stage p) z.1 z.2 i = 0
  let z (p : Phase) : (I.Coord → ℝ) × (I.Row → ℝ) :=
    if h : ∃ z, Good p z then h.choose else (fun _ => 0, fun _ => 0)
  let num (p : Phase) (i : I.Row) : ℤ := ⌊(z p).2 i * S⌋
  let F (p : Phase) : ℕ := Finset.univ.sup fun i => (num p i).natAbs
  let C := (Finset.range (a.halvings + 1)).sup (fun k => F (.penalty k)) +
    (Finset.range (a.doublings + 1)).sup (fun k => F (.objective k))
  have hC (p : Phase) (hp : a.Valid p) (i : I.Row) : (num p i).natAbs ≤ C := by
    refine (Finset.le_sup (f := fun i => (num p i).natAbs) (Finset.mem_univ i)).trans ?_
    cases p with
    | penalty k =>
      exact (Finset.le_sup (f := fun k => F (.penalty k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).trans (Nat.le_add_right _ _)
    | objective k =>
      exact (Finset.le_sup (f := fun k => F (.objective k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).trans (Nat.le_add_left _ _)
  let parts (v : ℤ) : Parts := (v.toNat, (-v).toNat)
  let next (p : Phase) : PointData I.n I.m I.J :=
    { flow := Vector.ofFn fun e => ⌊(z p).1 (.inl e) * S⌋₊
      slack := Vector.ofFn fun e => ⌊(z p).1 (.inr (.inl e)) * S⌋₊
      load := Vector.ofFn fun j => ⌊(z p).1 (.inr (.inr j)) * S⌋₊
      yBal := Vector.ofFn fun v => parts (num p (.inl v))
      yCap := Vector.ofFn fun e => parts (num p (.inr (.inl e)))
      yLoad := Vector.ofFn fun j => parts (num p (.inr (.inr j))) }
  have hprimal (p : Phase) (i : I.Coord) :
      (next p).primal S i = (⌊(z p).1 i * S⌋₊ : ℝ) / S := by
    rcases i with e | (e | j) <;>
      simp [next, PointData.primal, PointData.primalNum, GridBracket.point]
  have hnum (p : Phase) (i : I.Row) : (next p).priceNum i = parts (num p i) := by
    rcases i with v | (e | j) <;> simp [next, PointData.priceNum]
  refine ⟨C, fun c _ => pure ⟨some (next c.phase), FiniteWork.zero⟩, ?_,
    ⟨fun _ _ _ _ _ => FiniteWork.le_refl _, fun _ _ _ _ _ => Method.within_pure _ _⟩⟩
  intro c q r hl hc _
  change Almost (PMF.pure (⟨some (next c.phase), FiniteWork.zero⟩ :
    FiniteMeter (Option (PointData I.n I.m I.J)))) _ _
  apply Almost.pure_of
  refine ⟨next c.phase, rfl, ?_⟩
  set s := cursorModel d τ S c with hsdef
  have hact : ActiveInv a (costGrad I.totalCost) d.ε c.phase (r + 1) s := hl ▸ hc.active
  have hex : ∃ w, Good c.phase w := by
    obtain ⟨⟨Xs, hXs⟩, hprice⟩ := center_facts hact.ipm
    rw [hact.stage_eq] at hXs hprice
    obtain ⟨ys, hys⟩ := hprice Xs hXs
    exact ⟨(Xs, ys), hXs, hys⟩
  have hz : Good c.phase (z c.phase) := by
    simp only [z, dif_pos hex]
    exact hex.choose_spec
  set X := (z c.phase).1 with hX
  set y := (z c.phase).2 with hy
  have hcen : Center.IsCenter I s.st X := by rw [hact.stage_eq]; exact hz.1
  have hres : ∀ i, I.residual (costGrad I.totalCost) s.st X y i = 0 := by
    rw [hact.stage_eq]; exact hz.2
  have hok : Center.StageOK I s.st (costGrad I.totalCost) := hact.ipm.1
  have hΓ : 0 < s.Γ := hact.ipm.2.2.1
  have hΓ' : s.Γ ≤ 50 * I.m := hact.ipm.2.2.2.1
  have hm : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hcost : I.Gval s.st X ≤ 20 * I.m / d.ε := by
    have h := facts.center_cost c.phase hact.valid hact.scale X hz.1
    rw [hact.stage_eq]
    exact h
  have hwres : I.weightedResidual (costGrad I.totalCost) s.st X y = 0 := by
    unfold BlockInstance.weightedResidual
    simp [hres]
  have hJ : ∀ Xs, Center.IsCenter I s.st Xs →
      I.Jmeas (costGrad I.totalCost) s.st Xs X = 0 := by
    intro Xs hXs
    rw [(Center.exists_unique_center hok).unique hXs hcen]
    unfold BlockInstance.Jmeas
    simp
  let t : IpmState I := ⟨X, y, s.st, s.Γ / 2⟩
  have hbound (k : ℝ) (hk : 20 ≤ k) : I.Gval s.st X ≤ k * I.m / d.ε :=
    hcost.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk hm) d.eps_pos.le)
  have ht : RefineMargin (costGrad I.totalCost) d.ε t := by
    refine ⟨⟨hok, hcen.2.1, ?_, ?_, ?_, hbound 200 (by norm_num), ?_⟩,
      hbound 40 (by norm_num), ?_, ?_⟩
    · exact half_pos hΓ
    · change s.Γ / 2 ≤ 50 * I.m
      linarith
    · change I.weightedResidual (costGrad I.totalCost) s.st X y ≤ _
      rw [hwres]
      positivity
    · intro Xs hXs
      change I.Jmeas (costGrad I.totalCost) s.st Xs X ≤ s.Γ / 2
      rw [hJ Xs hXs]
      exact (half_pos hΓ).le
    · change I.weightedResidual (costGrad I.totalCost) s.st X y ≤ _
      rw [hwres]
      positivity
    · intro Xs hXs
      change I.Jmeas (costGrad I.totalCost) s.st Xs X ≤ (5 / 8 : ℝ) * (s.Γ / 2)
      rw [hJ Xs hXs]
      positivity
  have hfloor : ∀ i, (next c.phase).primal S i ≤ t.X i ∧
      t.X i - (next c.phase).primal S i < 1 / (S : ℝ) := by
    intro i
    have hpos : 0 ≤ X i * S := mul_nonneg (hcen.2.1 i).le hSpos.le
    have h1 := Nat.floor_le hpos
    have h2 := Nat.lt_floor_add_one (X i * S)
    rw [hprimal]
    change (⌊X i * S⌋₊ : ℝ) / S ≤ X i ∧ X i - (⌊X i * S⌋₊ : ℝ) / S < 1 / S
    constructor
    · rw [div_le_iff₀ hSpos]; exact h1
    · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hSpos]; linarith
  have hprices : ∀ i, |t.y i - (next c.phase).prices S i| ≤
      (2 * ((0 : ℕ) : ℝ) + 1) / S := by
    intro i
    have h1 := Int.floor_le (y i * S)
    have h2 := Int.lt_floor_add_one (y i * S)
    have hv : (next c.phase).prices S i = (num c.phase i : ℝ) / S := by
      unfold PointData.prices value raw
      rw [hnum]
      congr 1
      exact_mod_cast Int.toNat_sub_toNat_neg (num c.phase i)
    rw [hv]
    change |y i - (⌊y i * S⌋ : ℝ) / S| ≤ _
    rw [show y i - (⌊y i * S⌋ : ℝ) / S = (y i * S - ⌊y i * S⌋) / S by
      field_simp, abs_div, abs_of_pos hSpos]
    apply div_le_div_of_nonneg_right _ hSpos.le
    rw [abs_of_nonneg (by linarith)]
    rw [Nat.cast_zero, mul_zero, zero_add]
    linarith
  have hD : ((0 : ℕ) : ℝ) ≤ dyadicScale d.R ^ 8 := by
    rw [Nat.cast_zero]
    exact pow_nonneg (by linarith [(d.data.mono (le_dyadicScale d.R)).two_le]) _
  have h := rounded_refine_inv d hτ hact (t := t) rfl rfl ht
    (hbound 34 (by norm_num)) hS hD (next c.phase) hfloor hprices
  refine ⟨?_, hc.stage, ?_⟩
  · change ActiveInv a (costGrad I.totalCost) d.ε c.phase r
      ((next c.phase).model S (a.stage c.phase) (a.gamma r))
    have hg : a.gamma r = s.Γ / 2 := by
      rw [hact.gamma_eq, a.gamma_refine r hact.refinements_le]
    rw [hg, ← hact.stage_eq]
    exact h
  · intro i
    change magnitude ((next c.phase).priceNum i) ≤ priceAllowance a C c.phase r
    rw [hnum]
    have hmag : magnitude (parts (num c.phase i)) = (num c.phase i).natAbs := by
      simp only [magnitude, parts]
      omega
    rw [hmag]
    refine (hC c.phase hact.valid i).trans ?_
    unfold priceAllowance
    rw [spent_refine a c.phase r hact.refinements_le]
    calc C ≤ (spent a c.phase (r + 1) + 1) * C := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- A free ideal exit: answer with an optimal flow. -/
theorem exists_blockExit (C S : ℕ) :
    ∃ exit : BlockExit I (ExitResult I),
      exit.Sound d τ (Solved d) ∧ exit.Correct d τ C S (Solved d) ∧ exit.Bounded d τ 0 := by
  obtain ⟨f, hf, hv⟩ := I.exists_optimal ⟨d.f0,
    ⟨fun e => ⟨(d.feasible.1 e).1.le, (d.feasible.1 e).2.le⟩, d.feasible.2⟩⟩
  have hopt : 0 ≤ I.OPT := by
    rw [← hv]
    exact I.objective_nonneg fun e => (hf.1 e).1
  have hs : Solved d ⟨f, fun _ => 0⟩ := by
    refine ⟨hf, ?_⟩
    change I.objective f ≤ _
    rw [hv]
    have := mul_nonneg d.eps_pos.le hopt
    linarith [d.delta_pos]
  refine ⟨fun _ _ => ⟨some ⟨f, fun _ => 0⟩, 0⟩, ?_, ?_, ?_⟩
  · intro k p st _ _ a ha
    cases ha
    exact hs
  · intro k p st _
    exact hs
  · intro k p st _ _
    exact le_rfl

end BlockFlow.Word
