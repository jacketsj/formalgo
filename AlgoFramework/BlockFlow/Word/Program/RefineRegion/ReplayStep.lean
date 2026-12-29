import BlockFlow.Word.Program.RefineRegion.RefineCost
import BlockFlow.Word.Program.RefineRegion.ReplayHelpers
import BlockFlow.Word.Program.RefineRegion.StageBounds
import BlockFlow.Word.Program.RefineRegion.HierPoly
import BlockFlow.Word.Refine
import BlockFlow.Word.Controller
import BlockFlow.Word.Exit
import BlockFlow.Word.StageRegion
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StageLoop

/-!
# WP6 helper: single-step ideal/compiled refinement coupling and `StageLoop.Contract`

Constructs the ideal single-refinement step `idealRefine` over the unforgotten
`Sampling.Family` draw (`familyDraw`) so that:
1. `familyDraw` agrees bit-for-bit on replay with `Native.Hierarchy.Prepare.invoke`,
   retaining exact cut element ordering (`DriverWords.familyWords f`) and `rows_nodup`;
2. On every valid `(Live, TrimReady, StageWordsBounded, SparseGuarantee)` call, `idealRefine`
   uses the exact same `pOut`, `sWords`, `head`, `FlagRetry.reservedOutput`, and `updatePlan`
   point as `compiledRefine' E setupBuild`;
3. `idealRefine` satisfies `Almost` progress with risk `cutRisk d.R a + (1/4)^w.reps`,
   `Within` bit budget `installedHierarchyBudget d a + (2 * w.reps) * maxHeadWidth`,
   and exact bit-for-bit agreement with `compiledRefine'` on every accepting good-tape step;
4. `idealLoop_contract` instantiates `StageLoop.Contract` over `blockStep` with strengthened
   invariants carrying `c.stage = canonicalStage c0.stage w.ell c.phase`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.ReplayStep

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open BlockFlow.BlockInstance BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Spec
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim BlockFlow.Ipm.Start
open BlockFlow.Ipm.Nonlinear BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Impl.Services
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.Compose
open BlockFlow.Word.Program.RefineRegion.SetupValid
open BlockFlow.Word.Program.RefineRegion.BillBounds
open BlockFlow.Word.Program.RefineRegion.FineValid
open BlockFlow.Word.Program.RefineRegion.RefineCostCore
open BlockFlow.Word.Program.RefineRegion.RefineCost
open BlockFlow.Word.Program.RefineRegion.StageBounds
open BlockFlow.Word.Program.RefineRegion.ReplayHelpers
open scoped ENNReal

/-! ## 1. Unforgotten `familyDraw` (exact replay + reliability + `rows_nodup`) -/

/-- Binary hierarchy draw returning the exact `Option (Sampling.Family (I.n + I.m))` before
forgetting row element order via `familyCuts`. -/
noncomputable def familyDraw {I : BlockInstance} (d : Problem I) (a : ℕ) (X : I.Coord → ℝ) :
    Method BinaryReplay.Ret (Option (Impl.Sampling.Family (I.n + I.m))) :=
  (Impl.Hierarchy.roundedBuilderReal (splitGraph I.G)
    (fun e => (numerators d X e : ℝ)) (cutSize d.R) (a + 1)).link Tape.Installed.bitReduction

theorem familyDraw_within {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (hX : InRange I d.R X) :
    (familyDraw d a X).Within (fun _ => 1) (Tape.Installed.installedHierarchyBudget d a) := by
  let e := hX.envelope d.data.two_le d.size
  have h := Impl.Hierarchy.roundedBuilderM_within (V := ℝ)
    (fun D z => pure (BlockFlow.Approx.gridFloorReal D z))
    (splitGraph I.G) (fun e => (numerators d X e : ℝ)) (cutSize d.R) (a + 1) 1
    (fun _ _ => Method.within_pure _ _) e.vertices e.edges
  exact Tape.Installed.lower_within h

theorem roundedBuilderReal_ensures_nodup {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ) (B a : ℕ) :
    (Impl.Hierarchy.roundedBuilderReal G c B a).Ensures
      (fun of => ∀ f : Impl.Sampling.Family n, of = some f →
        ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) := by
  unfold Impl.Hierarchy.roundedBuilderReal Impl.Hierarchy.roundedBuilderM
  rw [Method.ensures_bind]
  have top : ∀ {A : Type} (p : Method (Impl.Level.Ret ℝ) A) (P : A → Prop),
      (∀ x, P x) → p.Ensures P := by
    intro A p P h
    induction p with
    | done x => exact h x
    | call q k ih => exact fun x => ih x
  refine top _ _ fun s => ?_
  rw [Method.ensures_pure]
  intro f hf k
  obtain rfl := Option.some.inj hf
  exact (Impl.Hierarchy.refinementDataPlan s).value.rows_nodup
    (Buckets.row (Impl.Hierarchy.refinementDataPlan s).value.family.rows k)
    (by simp [Buckets.row, Impl.Hierarchy.RefinementData.family])

theorem familyDraw_ensures_nodup {I : BlockInstance} (d : Problem I) (a : ℕ) (X : I.Coord → ℝ) :
    (familyDraw d a X).Ensures
      (fun of => ∀ f : Impl.Sampling.Family (I.n + I.m), of = some f →
        ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) := by
  unfold familyDraw
  have h0 := roundedBuilderReal_ensures_nodup (splitGraph I.G)
    (fun e => (numerators d X e : ℝ)) (cutSize d.R) (a + 1)
  have hlink : ∀ {A : Type} (p : Method (Impl.Level.Ret ℝ) A) (P : A → Prop),
      p.Ensures P → (p.link Tape.Installed.bitReduction).Ensures P := by
    intro A p P hp
    have ensures_thenDo : ∀ {B C : Type} (m : Method BinaryReplay.Ret B)
        (g : B → Method BinaryReplay.Ret C) (Q : C → Prop),
        (∀ x, (g x).Ensures Q) → (Method.thenDo g m).Ensures Q := by
      intro B C m g Q hg
      induction m with
      | done x => exact hg x
      | call _ _ ih => exact fun y => ih y
    induction p with
    | done x => exact hp
    | call q k ih =>
      exact ensures_thenDo _ _ _ fun y => ih y (hp y)
  exact hlink _ _ h0

private theorem ensures_mem_support {Q : Type} {R : Q → Type} {A : Type}
    (prov : ∀ q, PMF (R q)) (p : Method R A) (P : A → Prop) (hp : p.Ensures P) :
    ∀ y ∈ (p.interpret prov).support, P y := by
  induction p with
  | done x =>
    intro y hy
    have heq : y = x := by
      by_contra hne
      have h0 : (PMF.pure x) y = 0 := by rw [PMF.pure_apply, if_neg hne]
      exact hy h0
    exact heq ▸ hp
  | call q k ih =>
    intro y hy
    change y ∈ ((prov q).bind (fun a => (k a).interpret prov)).support at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨a, _, hy'⟩ := hy
    exact ih a (hp a) y hy'

theorem familyDraw_reliable {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (hX : InRange I d.R X) :
    Almost ((familyDraw d a X).interpret BinaryReplay.fair)
      (fun of => ∃ f : Impl.Sampling.Family (I.n + I.m),
        of = some f ∧
        CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I X)
          (Tape.Installed.familyCuts (some f)) (cutQuality d.R a) (cutOverlap d.R) ∧
        ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup)
      (cutRisk d.R a) := by
  let e := hX.envelope d.data.two_le d.size
  let c : Fin (I.m + I.m) → ℝ := fun j => (numerators d X j : ℝ)
  let B := cutSize d.R
  let p : BlockFlow.Approx.Level.Params (splitGraph I.G) c :=
    ⟨Fin.val, (B : ℝ) + 1, by positivity,
      fun j => by
        change (1 : ℝ) ≤ (numerators d X j : ℝ)
        exact_mod_cast (numerator_bounds d X hX j).1,
      fun j => by
        change (numerators d X j : ℝ) ≤ (cutSize d.R : ℝ) + 1
        exact_mod_cast (numerator_bounds d X hX j).2.2.2,
      1 / ((B : ℝ) + 1) ^ Approx.Level.gameExponent (a + 1), by positivity⟩
  have h1 : Almost ((familyDraw d a X).interpret BinaryReplay.fair)
      (BlockFlow.Impl.Services.Constructed (splitGraph I.G)
        (fun e => dyadicScale d.R ^ 25 * splitWeights I X e) B (a + 1))
      (cutRisk d.R a) := by
    unfold familyDraw
    rw [Tape.Installed.lower_law]
    exact approx_builder_almost p B (a + 1) ⟨e.base, e.vertices, e.edges, le_rfl, rfl⟩ rfl
      (fun j => (numerator_bounds d X hX j).2.1)
      (fun j => (numerator_bounds d X hX j).2.2.1)
  have hnd := ensures_mem_support BinaryReplay.fair (familyDraw d a X) _
    (familyDraw_ensures_nodup d a X)
  refine h1.monoOn ?_
  rintro y hy ⟨cuts, xs, rfl, hr, hc⟩
  refine ⟨⟨cuts.length, xs⟩, rfl, ?_, hnd _ hy _ rfl⟩
  rw [Tape.Installed.familyCuts_eq hr]
  exact BlockFlow.Approx.Level.unscale e.scale_pos hc

theorem familyDraw_replay {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let W := Native.Hierarchy.width ell (a + 1)
    let controls : Native.Hierarchy.Prepare.Controls :=
      ((cutSize d.R, Approx.Level.gameExponent (a + 1), ell, inputDenom ell, 2 ^ W), N)
    let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
    let hIn : Native.Hierarchy.Prepare.Input := (controls, raw, List.ofFn (numerators d X), xs, i)
    ∃ (f : Impl.Sampling.Family (I.n + I.m)) (j : ℕ),
      j ≤ N ∧
      Prepare.invoke hIn = ((1, Impl.Hierarchy.DriverWords.familyWords f, j), hIn) ∧
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) ∧
      BinaryReplay.run xs (familyDraw d a X) i = (some f, i + j) := by
  intro ell N W controls raw hIn
  let ws := BinaryReplay.window xs i N
  let env := hX.envelope d.data.two_le d.size
  have hadeq := Native.Hierarchy.adequate ell (a + 1) env.vertices env.edges
  have hu : ∀ e, numerators d X e ≤ cutSize d.R + 1 :=
    fun e => (numerator_bounds d X hX e).2.2.2
  obtain ⟨f, j, hr, hg⟩ := Native.Hierarchy.graph_replay (splitGraph I.G) (numerators d X)
    ell (a + 1) W ws 0 hadeq hu
  rw [Native.Hierarchy.rational_replay] at hr
  have hrun_ws : BinaryReplay.run ws (familyDraw d a X) 0 = (some f, j) := by
    have he := congrArg (fun z => (z.1.join, z.2)) hr
    exact he
  have hw := familyDraw_within d a X hX
  have hcnt := BinaryReplay.run_count ws (familyDraw d a X) 0 N hw
  rw [hrun_ws] at hcnt
  have hrun_xs : BinaryReplay.run xs (familyDraw d a X) i = (some f, i + j) := by
    rw [BinaryReplay.run_window (familyDraw d a X) xs i N hw]
    change ((BinaryReplay.run ws (familyDraw d a X) 0).1,
      i + (BinaryReplay.run ws (familyDraw d a X) 0).2) = _
    rw [hrun_ws]
  have hnd : ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup := by
    have h0 := BinaryReplay.sound (familyDraw_ensures_nodup d a X)
      ((xs.drop i).map BinaryReplay.digit)
    rw [← BinaryReplay.run_value, hrun_xs] at h0
    exact h0 f rfl
  have hsrc := Native.Hierarchy.Prepare.source d a X xs i
  change (Native.Hierarchy.Prepare.output hIn).2 = Native.Hierarchy.graphInput (splitGraph I.G)
    (numerators d X) (cutSize d.R) (a + 1) ell W ws 0 at hsrc
  have hinv : Native.Hierarchy.Prepare.invoke hIn =
      ((1, Impl.Hierarchy.DriverWords.familyWords f, j), hIn) := by
    change (BlockFlow.MaxFlow.WordFlow.Installed.graph (Native.Hierarchy.Prepare.output hIn).2, hIn) = _
    rw [hsrc]
    exact Prod.ext hg rfl
  exact ⟨f, j, by omega, hinv, hnd, hrun_xs⟩

/-! ## 2. Tape segment / bit-encoding identity -/

/-- On any binary tape `xs = bits.map Fin.val`, `FlagRetry.segment xs pos N` agrees bit-for-bit
with `BitWords.encode (fun t => BinaryReplay.read xs (pos + t.val))` (including zero padding
past the end of `xs`). -/
theorem segment_eq_encode_read (bits : List (Fin 2)) (pos N : ℕ) :
    let xs := bits.map Fin.val
    Engine.FlagRetry.segment xs pos N =
      Engine.BitWords.encode (fun t : Fin N => BinaryReplay.read xs (pos + t.val)) := by
  intro xs
  apply List.ext_getElem
  · simp [Engine.FlagRetry.segment, Engine.BitWords.encode]
  · intro k hk1 hk2
    have hkN : k < N := by simpa [Engine.FlagRetry.segment] using hk1
    simp only [Engine.FlagRetry.segment, Engine.BitWords.encode, List.getElem_map,
      List.getElem_range, List.getElem_ofFn]
    unfold BinaryReplay.read BinaryReplay.digit
    rw [Nat.add_comm k pos]
    by_cases hlt : pos + k < bits.length
    · have hlt' : pos + k < xs.length := by simpa [xs] using hlt
      rw [List.getD_eq_getElem _ _ hlt']
      have hval : xs[pos + k]'hlt' = (bits[pos + k]'hlt).val := by simp [xs]
      rw [List.getElem?_eq_getElem hlt', Option.getD_some, hval]
      have h2 : (bits[pos + k]'hlt).val < 2 := (bits[pos + k]'hlt).isLt
      have hmod : (bits[pos + k]'hlt).val % 2 = (bits[pos + k]'hlt).val := Nat.mod_eq_of_lt h2
      simp [hmod]
    · have hge : xs.length ≤ pos + k := by simpa [xs] using Nat.le_of_not_lt hlt
      rw [List.getD_eq_default _ _ hge, List.getElem?_eq_none hge]
      simp

theorem reservedOutput_eq_encode_read {Ctx : Type}
    (g : Trial.Head Ctx × List ℕ → Mutable × ℕ) (head : Trial.Head Ctx)
    (attempts width pos : ℕ) (bits : List (Fin 2)) :
    let xs := bits.map Fin.val
    let b : Fin (attempts * width) → Fin 2 := fun t => BinaryReplay.read xs (pos + t.val)
    (Engine.FlagRetry.reservedOutput g ((head, attempts, width), (pos, xs))).1 =
      (Engine.FlagRetry.reservedOutput g
        ((head, attempts, width), (0, Engine.BitWords.encode b))).1 := by
  intro xs b
  change Engine.FlagRetry.run g (Engine.FlagRetry.cutInput ((head, attempts, width), (pos, xs))) =
    Engine.FlagRetry.run g
      (Engine.FlagRetry.cutInput ((head, attempts, width), (0, Engine.BitWords.encode b)))
  congr 1
  unfold Engine.FlagRetry.cutInput
  dsimp only
  congr 3
  rw [segment_eq_encode_read bits pos (attempts * width)]
  apply List.ext_getElem
  · simp [Engine.FlagRetry.segment, Engine.BitWords.encode]
  · intro k hk1 hk2
    have hkN : k < attempts * width := by simpa [Engine.BitWords.encode] using hk1
    simp only [Engine.FlagRetry.segment, Engine.BitWords.encode, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, add_zero]
    rw [List.getD_eq_getElem _ _ (by simp [Engine.BitWords.encode, hkN])]
    simp [Engine.BitWords.encode, b, xs]

/-! ## 3. Readout layout matching `DriverWords.familyWords f` and deterministic `Live` step -/

/-- Build an `IpmIn ℕ I.n I.m I.J f.count I.K` whose `cuts` are the exact `Buckets.row f.rows k`
lists, while keeping `m.layout`'s `tail`, `head`, `inc`! -/
def familyLayout {I : BlockInstance} {L : ℕ} (base : IpmIn ℕ I.n I.m I.J L I.K)
    (f : Impl.Sampling.Family (I.n + I.m)) : IpmIn ℕ I.n I.m I.J f.count I.K where
  tail := base.tail
  head := base.head
  group := base.group
  groupSize := base.groupSize
  blockOf := base.blockOf
  blockInv := base.blockInv
  inc := base.inc
  members := base.members
  cuts := fun k => Buckets.row f.rows k
  coeff := base.coeff
  flow := base.flow
  slack := base.slack
  load := base.load
  yBal := base.yBal
  yCap := base.yCap
  yLoad := base.yLoad
  cFlow := base.cFlow
  cSlack := base.cSlack
  cLoad := base.cLoad
  tau := base.tau
  w := base.w
  alpha := base.alpha
  h := base.h
  mu := base.mu
  sDemand := base.sDemand
  cap := base.cap

theorem familyLayout_cuts_toFinset {I : BlockInstance} {L : ℕ}
    (base : IpmIn ℕ I.n I.m I.J L I.K) (f : Impl.Sampling.Family (I.n + I.m))
    (j : Fin (Tape.Installed.familyCuts (some f)).length) :
    ((familyLayout base f).cuts
      ⟨j.val, by simpa [Tape.Installed.familyCuts] using j.isLt⟩).toFinset =
      (Tape.Installed.familyCuts (some f)).get j := by
  simp [familyLayout, Tape.Installed.familyCuts, Buckets.row, List.get_eq_getElem]

theorem readoutInput_eq_sourceInput {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier : ℕ) (w : WideSeeds)
    {num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1}
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {static : Exit.Static} {params : Exit.Params} {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    (c : BlockCursor (ci.inst.joinWith ci.net.startFlow num))
    (q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J)
    (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    {L : ℕ} (mlay : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J L
      (ci.inst.joinWith ci.net.startFlow num).K)
    (htail : mlay.tail = (ci.inst.joinWith ci.net.startFlow num).G.tail)
    (hhead : mlay.head = (ci.inst.joinWith ci.net.startFlow num).G.head)
    (pOut : Params.Output) (hα_pos : 0 < pOut.stepAlpha.2) (hh_pos : 0 < pOut.stepH.2)
    (y : Mutable) (xs : List ℕ) (i : ℕ) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let S := pointGrid (ci.toParsed Rpub) w
    let st := Loop.sourceState base static params w.ell S cfg ci.store { c with point := q } xs i
    let cuts := Impl.Hierarchy.DriverWords.familyWords f
    let rIn : StageRegion.ReadoutInput :=
      (cfg.readoutStatic, st.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
        extractPrimalWords' I.m I.J y, extractPriceWords' cuts.1.length I.J y)
    rIn = StageRegion.Readout.sourceInput (familyLayout mlay f) q S pOut.n
      ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hα_pos⟩
      ⟨pOut.stepH.1, pOut.stepH.2, hh_pos⟩
      (BlockFlow.Word.primalWords I y) (BlockFlow.Word.priceWords I f.count y) := by
  intro I S st cuts rIn
  have hcuts_len : cuts.1.length = f.count := by
    simp only [cuts, Impl.Hierarchy.DriverWords.familyWords, Segments.encode]
    have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
      intro b ls; induction ls generalizing b with
      | nil => rfl
      | cons _ _ ih => simp [Segments.endsFrom, ih]
    rw [hends, List.length_ofFn]
  have hstatic : cfg.readoutStatic = StageRegion.Readout.sourceStatic (familyLayout mlay f) := by
    rw [hcfg.readoutStatic]
    unfold StageRegion.Readout.sourceStatic familyLayout
    congr 1; apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, htail, hhead, hcfg.base_tail, hcfg.base_head]
  have hcuts_eq : cuts = Segments.encode (CutEventsWords.sourceMembers (familyLayout mlay f)) := by
    rfl
  have hprimal : extractPrimalWords' I.m I.J y = List.ofFn (BlockFlow.Word.primalWords I y) := by
    apply List.ext_getElem
    · simp only [extractPrimalWords', List.length_map, List.length_range, List.length_ofFn]; omega
    · intro k hk1 hk2
      simp only [extractPrimalWords', BlockFlow.Word.primalWords, List.getElem_map,
        List.getElem_range, List.getElem_ofFn]
  have hprice : extractPriceWords' cuts.1.length I.J y =
      List.ofFn (BlockFlow.Word.priceWords I f.count y) := by
    apply List.ext_getElem
    · simp only [extractPriceWords', List.length_map, List.length_range, List.length_ofFn,
        hcuts_len]
    · intro k hk1 hk2
      simp only [extractPriceWords', BlockFlow.Word.priceWords, List.getElem_map,
        List.getElem_range, List.getElem_ofFn]
  dsimp only [rIn]
  unfold StageRegion.Readout.sourceInput StageWords.encodeFraction
  rw [hstatic, hprimal, hprice, hcuts_eq]
  rfl

private theorem updatePlan_cast_L {I : BlockInstance} {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (q : PointData I.n I.m I.J) (lay₁ : IpmIn ℕ I.n I.m I.J L₁ I.K)
    (lay₂ : IpmIn ℕ I.n I.m I.J L₂ I.K)
    (hlay : lay₁.tail = lay₂.tail ∧ lay₁.head = lay₂.head ∧ lay₁.inc = lay₂.inc ∧
      lay₁.group = lay₂.group ∧ lay₁.groupSize = lay₂.groupSize ∧
      lay₁.blockOf = lay₂.blockOf ∧ lay₁.blockInv = lay₂.blockInv ∧
      lay₁.members = lay₂.members ∧
      (∀ k : Fin L₁, lay₁.cuts k = lay₂.cuts ⟨k.val, hL ▸ k.isLt⟩) ∧
      lay₁.coeff = lay₂.coeff ∧ lay₁.flow = lay₂.flow ∧ lay₁.slack = lay₂.slack ∧
      lay₁.load = lay₂.load ∧ lay₁.yBal = lay₂.yBal ∧ lay₁.yCap = lay₂.yCap ∧
      lay₁.yLoad = lay₂.yLoad ∧ lay₁.cFlow = lay₂.cFlow ∧ lay₁.cSlack = lay₂.cSlack ∧
      lay₁.cLoad = lay₂.cLoad ∧ lay₁.tau = lay₂.tau ∧ lay₁.w = lay₂.w ∧
      lay₁.alpha = lay₂.alpha ∧ lay₁.h = lay₂.h ∧ lay₁.mu = lay₂.mu ∧
      lay₁.sDemand = lay₂.sDemand ∧ lay₁.cap = lay₂.cap)
    (S grid : ℕ) (α h : Fraction) (y : Mutable) :
    (updatePlan q lay₁ S grid α h
      (BlockFlow.Word.primalWords I y) (BlockFlow.Word.priceWords I L₁ y)).value =
      (updatePlan q lay₂ S grid α h
        (BlockFlow.Word.primalWords I y) (BlockFlow.Word.priceWords I L₂ y)).value := by
  subst hL
  have heq : lay₁ = lay₂ := by
    cases lay₁; cases lay₂
    simp only [IpmIn.mk.injEq] at hlay ⊢
    rcases hlay with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, funext hc, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [heq]

/-- Deterministic `Live` preservation for one accepted trial output `y` routed through
`updatePlan` on `familyLayout mlay f` with fractions `pOut.stepAlpha`, `pOut.stepH`. -/
theorem readout_live_step {I : BlockInstance} (d : Problem I) (a : ℕ) {τ : ℝ} {C S : ℕ}
    (hτ : StartTau I d.f0 d.L d.R τ) (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ))
    {c : BlockCursor I} {q : PointData I.n I.m I.J} {r : ℕ} (hr : c.left = r + 1)
    (hc : BlockFlow.Word.Live d τ C S c) (hq : BlockFlow.Word.TrimReady d τ C S c q)
    (f : Impl.Sampling.Family (I.n + I.m))
    (hgood : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (q.primal S))
      (Tape.Installed.familyCuts (some f)) (cutQuality d.R a) (cutOverlap d.R))
    (layout : IpmIn ℕ I.n I.m I.J f.count I.K)
    (htail : layout.tail = I.G.tail) (hhead : layout.head = I.G.head)
    (hinc : ∀ v e, e ∈ layout.inc v ↔ layout.tail e = v ∨ layout.head e = v)
    (hcuts : ∀ j : Fin (Tape.Installed.familyCuts (some f)).length,
      (layout.cuts ⟨j.val, by simpa [Tape.Installed.familyCuts] using j.isLt⟩).toFinset =
        (Tape.Installed.familyCuts (some f)).get j)
    (grid : ℕ) (hgrid : 0 < grid) (α h : Fraction)
    (hα_eq : α.model = (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood).params.alpha)
    (hh_eq : h.model = (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood).params.h)
    (hres : (2 * cutOverlap d.R + 1) *
      ((α * h).num * S * S * ⌊(grid : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound
        (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood))⌋₊) ≤ C)
    (y : Mutable)
    (hpass : BlockFlow.Algo.Passes
      (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood).saddle
      (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood).params.eta
      (observe (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood).saddle grid y))
    (hprice : ∀ j : Fin (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood).saddle.p,
      magnitude (FixedGrid.normalize (Storage.read y.1.2.1 j.val).1) ≤
        ⌊(grid : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound
          (liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood))⌋₊) :
    let nextPt := (updatePlan q layout S grid α h
      (BlockFlow.Word.primalWords I y) (BlockFlow.Word.priceWords I f.count y)).value
    BlockFlow.Word.Live d τ C S (c.advance r nextPt) := by
  intro nextPt
  let call := liveCall d a hτ C S hc hq (Tape.Installed.familyCuts (some f)) hgood
  have hB : (0 : ℝ) < dyadicScale d.R := by unfold dyadicScale; positivity
  have hS0 : 0 < S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (pow_pos hB 260) hS
    exact_mod_cast this
  have hfc_len : (Tape.Installed.familyCuts (some f)).length = f.count := by
    simp [Tape.Installed.familyCuts]
  -- Cast `layout` to index by `(familyCuts (some f)).length` (equal to `f.count`).
  let cuts := Tape.Installed.familyCuts (some f)
  let lay' : IpmIn ℕ I.n I.m I.J cuts.length I.K :=
    { tail := layout.tail
      head := layout.head
      group := layout.group
      groupSize := layout.groupSize
      blockOf := layout.blockOf
      blockInv := layout.blockInv
      inc := layout.inc
      members := layout.members
      cuts := fun j => layout.cuts ⟨j.val, hfc_len ▸ j.isLt⟩
      coeff := layout.coeff
      flow := layout.flow
      slack := layout.slack
      load := layout.load
      yBal := layout.yBal
      yCap := layout.yCap
      yLoad := layout.yLoad
      cFlow := layout.cFlow
      cSlack := layout.cSlack
      cLoad := layout.cLoad
      tau := layout.tau
      w := layout.w
      alpha := layout.alpha
      h := layout.h
      mu := layout.mu
      sDemand := layout.sDemand
      cap := layout.cap }
  have hnext_eq : nextPt =
      ((priceMovePlan q lay' S grid (α * h) (BlockFlow.Word.priceWords I cuts.length y)).value.primalMovePlan
        grid h (BlockFlow.Word.primalWords I y)).value := by
    change (updatePlan q layout S grid α h
      (BlockFlow.Word.primalWords I y) (BlockFlow.Word.priceWords I f.count y)).value =
      (updatePlan q lay' S grid α h
        (BlockFlow.Word.primalWords I y) (BlockFlow.Word.priceWords I cuts.length y)).value
    exact updatePlan_cast_L hfc_len.symm q layout lay'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ S grid α h y
  have hmargin := refine_accepted_margin34_with d.curvature d.connected d.edges d.eps_pos d.eps_le
    call.trimmedInv call.centerCost call.cuts call.quality call.reply.property.cover
    call.reply.property.quality call.params call.valid call.hyp
    (observe call.saddle grid y).1 (observe call.saddle grid y).2 hpass
  set z := observe call.saddle grid y
  set t := refineResultNum call.t call.cuts call.params z.1 z.2
  set moved0 := (priceMovePlan q lay' S grid (α * h) (BlockFlow.Word.priceWords I cuts.length y)).value
  have hprimal : moved0.primal S = q.primal S := by
    funext i
    unfold PointData.primal
    rw [show moved0 = (priceMovePlan q lay' S grid (α * h)
      (BlockFlow.Word.priceWords I cuts.length y)).value from rfl, priceMovePlan_primal]
  have hx : ∀ i, nextPt.primal S i ≤ t.X i ∧ t.X i - nextPt.primal S i < 1 / (S : ℝ) := by
    intro i
    rw [hnext_eq]
    have h1 := PointData.primalMovePlan_bounds moved0 S grid hS0 hgrid h (BlockFlow.Word.primalWords I y) i
    have he : BlockFlow.Ipm.Saddle.moved I (moved0.primal S) h.model
        (fun i => FixedGrid.value grid (BlockFlow.Word.primalWords I y (numC I i))) = t.X := by
      rw [hprimal, hh_eq]
      have ev : (fun i => FixedGrid.value grid (BlockFlow.Word.primalWords I y (numC I i))) =
          fun i => z.1 (Ipm.Saddle.coordNum I i) := by
        funext j; rfl
      rw [ev]; rfl
    dsimp only at h1
    rw [he] at h1
    exact h1
  have hprices : ∀ i, |t.y i - nextPt.prices S i| ≤ (2 * (cutOverlap d.R : ℝ) + 1) / S := by
    intro i
    have h1 := priceMovePlan_error q cuts lay' hinc htail hhead hcuts
      (D := cutOverlap d.R) hgood.overlap S grid hS0 hgrid α h
      (BlockFlow.Word.priceWords I cuts.length y) i
    have ev : (fun j => FixedGrid.value grid
        (BlockFlow.Word.priceWords I cuts.length y (numP I cuts.length j))) =
        fun j => z.2 (Ipm.Saddle.cutNum I cuts.length j) := by
      funext j
      unfold BlockFlow.Word.priceWords FixedGrid.value
      rw [raw_normalize]
      rfl
    rw [ev, hα_eq, hh_eq] at h1
    have he : nextPt.prices S i = moved0.prices S i := by
      rw [hnext_eq]
      unfold PointData.prices
      rw [PointData.primalMovePlan_prices]
    rw [he]
    exact h1
  have hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε c.phase (r + 1)
      (cursorModel d τ S c) := by
    rw [← hr]; exact hc.active
  have hΓ : t.Γ = (cursorModel d τ S c).Γ / 2 := by
    have htΓ : t.Γ = 5 * (scheduleAt d τ).gamma c.left / 10 := rfl
    have hcΓ : (cursorModel d τ S c).Γ = (scheduleAt d τ).gamma c.left := rfl
    rw [htΓ, hcΓ]; ring
  have hov_le : (cutOverlap d.R : ℝ) ≤ dyadicScale d.R ^ 8 := by
    have h1 := cutOverlap_le d.data.two_le
    have h2 := scaleBits_pos d.data.two_le
    have hp : ∀ n, 1 ≤ n → 112 * n ≤ 256 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n _ ih => rw [pow_succ]; omega
    have h3 := h1.trans (hp _ h2)
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm 8, pow_mul] at h3
    unfold dyadicScale; exact_mod_cast h3
  have hnext := rounded_refine_inv d hτ hs (show t.st = (cursorModel d τ S c).st from rfl) hΓ
    hmargin.1 hmargin.2 hS hov_le nextPt hx hprices
  have hg : t.Γ = (scheduleAt d τ).gamma r := hnext.gamma_eq
  refine ⟨?_, hc.stage, ?_⟩
  · change ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε c.phase r
      (nextPt.model S ((scheduleAt d τ).stage c.phase) ((scheduleAt d τ).gamma r))
    rw [← hg]; exact hnext
  · change nextPt.PriceBound (priceAllowance (scheduleAt d τ) C c.phase r)
    have hpr_words : ∀ j : Fin (cuts.length + I.J),
        magnitude (BlockFlow.Word.priceWords I cuts.length y j) ≤
          ⌊(grid : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound call)⌋₊ := fun j =>
      hprice (finCongr (Ipm.Saddle.card_cut I cuts.length) j)
    have hbound := priceMovePlan_magnitude q cuts lay' hcuts (D := cutOverlap d.R)
      hgood.overlap hq.price S grid (α * h) (BlockFlow.Word.priceWords I cuts.length y) hpr_words
    have hle : r + 1 ≤ (scheduleAt d τ).refinements := by
      rw [← hr]; exact hc.active.refinements_le
    intro i
    rw [hnext_eq, PointData.primalMovePlan_prices]
    refine (hbound i).trans ?_
    rw [hr]
    exact (Nat.add_le_add_left hres _).trans (priceAllowance_refine _ C c.phase r hle)

/-! ## 4. Ideal single-refinement method `idealRefine` and `StageLoop.Contract` -/

/-- Exact bundle of fixed parameters for one Stage 1 instance. -/
structure ReplayCtx (Store : Type) where
  ci : CoreInstance Store
  hm : 1 ≤ ci.net.m
  Rpub : ℕ
  hR2 : 2 ≤ Rpub
  hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub
  hRcurv : ci.L ≤ Rpub
  a : ℕ
  A_setup : ℕ
  C_w : ℕ
  w : WideSeeds
  hw : SeedsValid a A_setup C_w Rpub ci.κ ci.W₀ w
  num : ci.inst.G.Hub ≃ Fin (collapseGraph
    (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1
  base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
    (ci.inst.joinWith ci.net.startFlow num).m
    (ci.inst.joinWith ci.net.startFlow num).J 0
    (ci.inst.joinWith ci.net.startFlow num).K
  static : Exit.Static
  params : Exit.Params
  cfg : SolverCfg
  c0 : BlockCursor (ci.inst.joinWith ci.net.startFlow num)
  hLay : BlockFlow.Word.BlockLayout base (pointGrid (ci.toParsed Rpub) w)
  hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a w base cfg
  hStage0 : StageWordsBounded c0.stage (2 ^ (20 * w.ell + 20))
  hLive0 : ∀ C_price, BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
    (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
    C_price (pointGrid (ci.toParsed Rpub) w) c0
  hRank0 : (scheduleAt (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
    (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)).rank
    c0.phase c0.left = w.fuel

namespace ReplayCtx

variable {Store : Type} (rc : ReplayCtx Store)

noncomputable abbrev I : BlockInstance := rc.ci.inst.joinWith rc.ci.net.startFlow rc.num
noncomputable abbrev d : Problem rc.I :=
  joinedProblem rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
noncomputable abbrev τ : ℝ := certTau rc.d.L rc.ci.net.U
abbrev S : ℕ := pointGrid (rc.ci.toParsed rc.Rpub) rc.w
abbrev C_price : ℕ := priceReserveCap rc.A_setup (cutDegree rc.a) rc.w.ell

theorem c0_initial : rc.c0.phase = .penalty 0 ∧ rc.c0.left = 169 * rc.w.ell := by
  have h1 := rc.hRank0
  rw [rc.hw.fuel_eq] at h1
  exact rank_eq_fuel_imp_initial rc.d rc.τ rc.w.ell rc.hw.ell_eq rc.c0.phase rc.c0.left
    (rc.hLive0 0).active.refinements_le h1

theorem S_ge_B260 : dyadicScale rc.d.R ^ 260 ≤ (rc.S : ℝ) := by
  have hS_eq : rc.S = rc.ci.net.U ^ 2 * rc.w.B ^ 260 := by
    unfold ReplayCtx.S pointGrid CoreInstance.toParsed ParsedCore.U; ring
  rw [hS_eq]
  have hU1 : 1 ≤ rc.ci.net.U ^ 2 := Nat.one_le_pow 2 _ (by exact_mod_cast rc.ci.valid.U_pos)
  have hB : (rc.w.B : ℝ) = dyadicScale rc.d.R := by
    rw [rc.hw.B_eq]; unfold dyadicScale; push_cast
    change (2 : ℝ) ^ rc.w.ell = (2 : ℝ) ^ scaleBits (rc.Rpub : ℝ)
    rw [← rc.hw.ell_eq]
  push_cast
  rw [hB]
  have h1 : (1 : ℝ) ≤ (rc.ci.net.U : ℝ) ^ 2 := by exact_mod_cast hU1
  have hpos : (0 : ℝ) ≤ dyadicScale rc.d.R ^ 260 := by unfold dyadicScale; positivity
  nlinarith

theorem S_ge_sharpGrid : sharpGrid rc.d.R ≤ rc.S := by
  have hS_eq : rc.S = rc.ci.net.U ^ 2 * rc.w.B ^ 260 := by
    unfold ReplayCtx.S pointGrid CoreInstance.toParsed ParsedCore.U; ring
  rw [hS_eq]
  have hU1 : 1 ≤ rc.ci.net.U ^ 2 := Nat.one_le_pow 2 _ (by exact_mod_cast rc.ci.valid.U_pos)
  have hsh : sharpGrid rc.d.R ≤ 2 ^ (260 * rc.w.ell) := by
    unfold sharpGrid gridAt
    change 2 ^ (240 * scaleBits (rc.Rpub : ℝ)) ≤ 2 ^ (260 * rc.w.ell)
    rw [← rc.hw.ell_eq]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hB260 : rc.w.B ^ 260 = 2 ^ (260 * rc.w.ell) := by
    rw [rc.hw.B_eq, ← pow_mul, Nat.mul_comm]
  rw [hB260]
  exact hsh.trans (Nat.le_mul_of_pos_left _ hU1)

theorem valid_phase_bounds (p : Phase) (hp : (scheduleAt rc.d rc.τ).Valid p) :
    match p with | .penalty k => k ≤ 8 * rc.w.ell | .objective k => k ≤ 12 * rc.w.ell := by
  have hell : scaleBits rc.d.R = rc.w.ell := rc.hw.ell_eq.symm
  cases p with
  | penalty k =>
    change k ≤ 8 * scaleBits rc.d.R at hp
    change k ≤ 8 * rc.w.ell; omega
  | objective k =>
    change k ≤ 12 * scaleBits rc.d.R at hp
    change k ≤ 12 * rc.w.ell; omega

theorem canonicalStage_bounded_of_shape {c : BlockCursor rc.I}
    (hs : Shape rc.d rc.τ c) (hst : c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase) :
    StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) := by
  rw [hst]
  have hp : match c.phase with
      | .penalty k => k ≤ 8 * rc.w.ell | .objective k => k ≤ 12 * rc.w.ell := by
    have hell : scaleBits rc.d.R = rc.w.ell := rc.hw.ell_eq.symm
    have hv := hs.valid
    cases hph : c.phase with
    | penalty k => rw [hph] at hv; change k ≤ 8 * scaleBits rc.d.R at hv; omega
    | objective k => rw [hph] at hv; change k ≤ 12 * scaleBits rc.d.R at hv; omega
  exact canonicalStage_bounded rc.hStage0 c.phase hp

end ReplayCtx

/-- Guard condition for a valid refinement step on family `f`. -/
def IdealStepCond {Store : Type} (rc : ReplayCtx Store) (c : BlockCursor rc.I)
    (q : PointData rc.I.n rc.I.m rc.I.J) (f : Impl.Sampling.Family (rc.I.n + rc.I.m)) : Prop :=
  BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c ∧
  BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q ∧
  CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
    (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) ∧
  (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) ∧
  (∃ r, c.left = r + 1) ∧
  c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase

/-- Acceptance condition checked on a returned trial mutable `y`. -/
def IdealAccCond {Store : Type} (rc : ReplayCtx Store) (c : BlockCursor rc.I)
    (q : PointData rc.I.n rc.I.m rc.I.J) (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
    (h : IdealStepCond rc c q f) (y : Mutable) : Prop :=
  let cw := Impl.Hierarchy.DriverWords.familyWords f
  let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
  let call := BlockFlow.Word.liveCall rc.d rc.a
    (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
    rc.C_price rc.S h.1 h.2.1 (Tape.Installed.familyCuts (some f)) h.2.2.1
  (0 < pOut.stepAlpha.2 ∧ 0 < pOut.stepH.2) ∧
  BlockFlow.Algo.Passes call.saddle call.params.eta (observe call.saddle pOut.n y) ∧
  (∀ j : Fin call.saddle.p,
    magnitude (FixedGrid.normalize (Storage.read y.1.2.1 j.val).1) ≤
      ⌊(pOut.n : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound call)⌋₊) ∧
  (∃ mlay : IpmIn ℕ rc.I.n rc.I.m rc.I.J call.cuts.length rc.I.K,
    mlay.tail = rc.I.G.tail ∧ mlay.head = rc.I.G.head ∧
    ∀ v e, e ∈ mlay.inc v ↔ mlay.tail e = v ∨ mlay.head e = v)

/-- Pure post-processing of one trial outcome on bits `bits`. -/
noncomputable def idealPost {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (rc : ReplayCtx Store) (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J)
    (f : Impl.Sampling.Family (rc.I.n + rc.I.m)) (h : IdealStepCond rc c q f)
    (bits : Fin ((2 * rc.w.reps) *
      ((setupBuild (rc.ci.store, mkSetupWords'
        (Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
          rc.ci.store { c with point := q } [] 0)
        (Impl.Hierarchy.DriverWords.familyWords f)
        (Params.params (mkParamsInput' rc.cfg
          (Impl.Hierarchy.DriverWords.familyWords f).1.length c.left)))).2).width) → Fin 2) :
    FiniteMeter (Option (PointData rc.I.n rc.I.m rc.I.J)) := by
  classical
  let cw := Impl.Hierarchy.DriverWords.familyWords f
  let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
  let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
    rc.ci.store { c with point := q } [] 0
  let head := (setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2
  exact
    match Engine.FlagRetry.observeFlag
        (Engine.FlagRetry.reservedOutput
          (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
          ((head, 2 * rc.w.reps, head.width), (0, Engine.BitWords.encode bits))).1 with
    | none => ⟨none, ⟨3, 0, 0⟩⟩
    | some y =>
      if hacc : IdealAccCond rc c q f h y then
        let mlay := hacc.2.2.2.choose
        let nextPt := (updatePlan q (familyLayout mlay f) rc.S pOut.n
          ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hacc.1.1⟩
          ⟨pOut.stepH.1, pOut.stepH.2, hacc.1.2⟩
          (BlockFlow.Word.primalWords rc.I y) (BlockFlow.Word.priceWords rc.I f.count y)).value
        ⟨some nextPt, ⟨3, 0, 0⟩⟩
      else
        ⟨none, ⟨3, 0, 0⟩⟩

/-- The unforgotten ideal single-refinement method, parameterized by `setupBuild` and `E`.
Uses the exact same `f`, `pOut`, `sWords`, `head`, `FlagRetry.reservedOutput`, and `updatePlan`
as `compiledRefine' E setupBuild`, with an internal `Passes ∧ priceCap` check so every accepting
good-tape run deterministically preserves `Live` and agrees bit-for-bit with `compiledRefine'`. -/
noncomputable def idealRefine {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (rc : ReplayCtx Store) : BlockRefine rc.I StoredTape.Ret :=
  fun c q => by
    classical
    exact
      if hX : InRange rc.I rc.d.R (q.primal rc.S) then do
        let of ← familyDraw rc.d rc.a (q.primal rc.S)
        match of with
        | none => pure ⟨none, ⟨2, 0, 0⟩⟩
        | some f =>
          if h : IdealStepCond rc c q f then
            let cw := Impl.Hierarchy.DriverWords.familyWords f
            let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
            let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
              rc.ci.store { c with point := q } [] 0
            let head := (setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2
            let bits ← BlockFlow.Word.drawBits ((2 * rc.w.reps) * head.width)
            pure (idealPost E setupBuild rc c q f h bits)
          else
            pure ⟨none, ⟨2, 0, 0⟩⟩
      else
        pure ⟨none, ⟨1, 0, 0⟩⟩

/-- Note that `mkSetupWords'` does NOT depend on the tape `(xs, i)` of `Loop.sourceState`. -/
theorem mkSetupWords'_tape_indep {Store : Type} {I : BlockInstance} {L : ℕ}
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : SolverCfg) (store : Store) (c : BlockCursor I)
    (xs₁ xs₂ : List ℕ) (i₁ i₂ : ℕ) (cuts : Setup.CutWords) (pOut : Params.Output) :
    mkSetupWords' (Loop.sourceState base static params ell S cfg store c xs₁ i₁) cuts pOut =
      mkSetupWords' (Loop.sourceState base static params ell S cfg store c xs₂ i₂) cuts pOut :=
  rfl

/-- `idealRefine` satisfies the width bound whenever every valid `(Live, TrimReady, SparseGuarantee)`
call has `head.width ≤ maxHeadWidth`. -/
theorem idealRefine_within {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (rc : ReplayCtx Store) (maxHeadWidth : ℕ)
    (hW : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m)),
      c.left = r + 1 →
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q →
      CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) →
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      ((setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2).width ≤ maxHeadWidth) :
    ∀ c q, (idealRefine E setupBuild rc c q).Within (fun _ => 1)
      (Tape.Installed.installedHierarchyBudget rc.d rc.a + (2 * rc.w.reps) * maxHeadWidth) := by
  intro c q
  unfold idealRefine
  by_cases hX : InRange rc.I rc.d.R (q.primal rc.S)
  · rw [dif_pos hX]
    refine (familyDraw_within rc.d rc.a (q.primal rc.S) hX).bind (fun of => ?_)
    cases of with
    | none => exact Method.within_pure _ _
    | some f =>
      dsimp only
      by_cases h : IdealStepCond rc c q f
      · rw [dif_pos h]
        obtain ⟨r, hr⟩ := h.2.2.2.2.1
        have hwl := hW c q r f hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2
        have hmul : (2 * rc.w.reps) * _ ≤ (2 * rc.w.reps) * maxHeadWidth :=
          Nat.mul_le_mul_left _ hwl
        exact ((BlockFlow.Word.drawBits_within _).mono hmul).bind (m := 0)
          (fun _ => Method.within_pure _ _)
      · rw [dif_neg h]
        exact Method.within_pure _ _
  · rw [dif_neg hX]
    exact Method.within_pure _ _

set_option maxHeartbeats 800000 in
/-- `idealRefine` satisfies `Almost` progress with risk `cutRisk d.R a + (1 / 4) ^ w.reps`! -/
theorem idealRefine_almost {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (copyCtx : VerifiedRegion (fun x : Setup.FullCtx Store => (x, x)))
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
    (resReg : VerifiedRegion
      (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
    (rc : ReplayCtx Store)
    (A_p : ℕ) (hAp_le : A_p ≤ rc.A_setup)
    (hParBnd : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size))
    (hBundle : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let sWords := mkSetupWords' st cw pOut
      let head := (setupBuild (rc.ci.store, sWords)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a
        (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
        rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
      ∃ m : BlockFlow.Word.Mount rc.d (Setup.FullCtx Store) call (ci_blockWidth rc.ci rc.num),
        m.n = pOut.n ∧
        head = Trial.headOf m.ctx (m.mounted (Residual.residualF E)) m.slot ∧
        m.Valid (Residual.residualF E) ∧
        Trial.Reads (Setup.liftProvider E) head m.oracle ∧
        m.layout.tail = rc.I.G.tail ∧
        m.layout.head = rc.I.G.head ∧
        (∀ v e, e ∈ m.layout.inc v ↔ m.layout.tail e = v ∨ m.layout.head e = v) ∧
        (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
        (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2)) :
    ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ),
      c.left = r + 1 →
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      Almost ((idealRefine E setupBuild rc c q).interpret StoredTape.provide)
        (fun z => ∃ p, z.value = some p ∧
          BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S (c.advance r p) ∧
          (c.advance r p).stage = canonicalStage rc.c0.stage rc.w.ell (c.advance r p).phase)
        (cutRisk rc.d.R rc.a + ENNReal.ofReal ((1 / 4 : ℝ) ^ rc.w.reps)) := by
  intro c q r hr hLive hTrim hst
  have hτ := startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
  have hX := BlockFlow.Word.trimReady_inRange rc.d rc.τ hτ hr hLive hTrim
  have hStage := rc.canonicalStage_bounded_of_shape hLive.shape hst
  unfold idealRefine
  rw [dif_pos hX, Method.interpret_bind]
  refine Almost.bind (familyDraw_reliable rc.d rc.a (q.primal rc.S) hX) ?_
  intro of _ hof
  obtain ⟨f, rfl, hsg, hnd⟩ := hof
  dsimp only
  have hcond : IdealStepCond rc c q f := ⟨hLive, hTrim, hsg, hnd, ⟨r, hr⟩, hst⟩
  rw [dif_pos hcond]
  set cw := Impl.Hierarchy.DriverWords.familyWords f
  set pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
  set st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
    rc.ci.store { c with point := q } [] 0
  set head := (setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2
  set call := BlockFlow.Word.liveCall rc.d rc.a hτ rc.C_price rc.S hLive hTrim
    (Tape.Installed.familyCuts (some f)) hsg
  obtain ⟨m, hm_n, hhead_eq, hmValid, hreads, hm_tail, hm_head, hm_inc, hα, hh⟩ :=
    hBundle c q r f hr hLive hTrim hsg hnd hStage
  have hreads' : Trial.Reads (Setup.liftProvider E)
      (Trial.headOf m.ctx (m.mounted (Residual.residualF E)) m.slot) m.oracle := by
    rw [← hhead_eq]
    exact hreads
  have hlaw := BlockFlow.Word.compiledCall_of_call rc.d copyCtx liftProv resReg
    (c := call) (hk := ci_blockWidth rc.ci rc.num) m.ctx
    (n := m.n) (enough := m.enough) (response := m.response)
    (approximate := m.approximate) (words := m.words) (slot := m.slot) (g := m.oracle)
    hmValid.ready hreads' hmValid.bounded
    rc.w.reps call.cuts.length m.h m.alpha m.layout
  -- Transport `hlaw` along `drawBits_law`!
  rw [Method.interpret_bind]
  have hdl := BlockFlow.Word.drawBits_law ((2 * rc.w.reps) * head.width)
  have hbind : ((BlockFlow.Word.drawBits ((2 * rc.w.reps) * head.width)).interpret
        StoredTape.provide).bind
      (fun bits => (pure (idealPost E setupBuild rc c q f hcond bits) :
        Method StoredTape.Ret _).interpret StoredTape.provide) =
      (PMF.uniformOfFintype (Fin ((2 * rc.w.reps) * head.width) → Fin 2)).map
        (idealPost E setupBuild rc c q f hcond) := by
    rw [hdl]; rfl
  change Almost (((BlockFlow.Word.drawBits ((2 * rc.w.reps) * head.width)).interpret
        StoredTape.provide).bind
      (fun bits => (pure (idealPost E setupBuild rc c q f hcond bits) :
        Method StoredTape.Ret _).interpret StoredTape.provide)) _ _
  rw [hbind]
  apply Almost.map
  have hlaw' : Almost (PMF.uniformOfFintype (Fin ((2 * rc.w.reps) * head.width) → Fin 2))
      (fun bits => ∃ y,
        Engine.FlagRetry.observeFlag
          (Engine.FlagRetry.reservedOutput
            (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
            ((head, 2 * rc.w.reps, head.width), (0, Engine.BitWords.encode bits))).1 = some y ∧
        BlockFlow.Algo.Passes call.saddle call.params.eta (observe call.saddle pOut.n y) ∧
        ∀ j : Fin call.saddle.p,
          magnitude (FixedGrid.normalize (Storage.read y.1.2.1 j.val).1) ≤
            ⌊(pOut.n : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound call)⌋₊)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ rc.w.reps)) := by
    dsimp only [BlockFlow.Word.compiledCall] at hlaw
    have hhead_eq' : head = Trial.headOf m.ctx
        (CallSetup.mountApprox call (ci_blockWidth rc.ci rc.num) m.n m.enough m.response
          m.approximate m.words m.slot m.oracle fun z => Residual.residualF E (m.ctx, z))
        m.slot := hhead_eq
    rw [← hhead_eq', hm_n] at hlaw
    exact hlaw
  refine hlaw'.monoOn ?_
  rintro bits _ ⟨y, hy, hpass, hpr⟩
  have hacc : IdealAccCond rc c q f hcond y :=
    ⟨⟨hα.1, hh.1⟩, hpass, hpr, ⟨m.layout, hm_tail, hm_head, hm_inc⟩⟩
  have hpost : idealPost E setupBuild rc c q f hcond bits =
      ⟨some (updatePlan q (familyLayout hacc.2.2.2.choose f) rc.S pOut.n
        ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hacc.1.1⟩
        ⟨pOut.stepH.1, pOut.stepH.2, hacc.1.2⟩
        (BlockFlow.Word.primalWords rc.I y) (BlockFlow.Word.priceWords rc.I f.count y)).value,
        ⟨3, 0, 0⟩⟩ := by
    unfold idealPost
    dsimp only
    change (match Engine.FlagRetry.observeFlag
        (Engine.FlagRetry.reservedOutput
          (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
          ((head, 2 * rc.w.reps, head.width), (0, Engine.BitWords.encode bits))).1 with
      | none => _ | some y' => _) = _
    rw [hy]
    dsimp only
    rw [dif_pos hacc]
  rw [hpost]
  set mlay := hacc.2.2.2.choose
  have hmlay_spec := hacc.2.2.2.choose_spec
  set αF : Fraction := ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hacc.1.1⟩
  set hF : Fraction := ⟨pOut.stepH.1, pOut.stepH.2, hacc.1.2⟩
  set nextPt := (updatePlan q (familyLayout mlay f) rc.S pOut.n αF hF
    (BlockFlow.Word.primalWords rc.I y) (BlockFlow.Word.priceWords rc.I f.count y)).value
  refine ⟨nextPt, rfl, ?_, hst⟩
  have hcutsLen : cw.1.length = (Tape.Installed.familyCuts (some f)).length := by
    simp only [cw, Impl.Hierarchy.DriverWords.familyWords, Segments.encode,
      Tape.Installed.familyCuts, List.length_map, Vector.length_toList]
    have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
      intro b ls; induction ls generalizing b with
      | nil => rfl
      | cons _ _ ih => simp [Segments.endsFrom, ih]
    rw [hends, List.length_ofFn]
  have hres : (2 * cutOverlap rc.d.R + 1) *
      ((αF * hF).num * rc.S * rc.S *
        ⌊(pOut.n : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound call)⌋₊) ≤ rc.C_price := by
    have h0 := callReads_reserve rc.ci rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
      rc.a rc.A_setup A_p rc.C_w rc.w rc.hw hAp_le hParBnd rc.num rc.hcfg
      hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
    have hnum_eq : (αF * hF).num = pOut.stepAlpha.1 * pOut.stepH.1 := rfl
    have hpIn_eq : mkParamsInput' rc.cfg (Tape.Installed.familyCuts (some f)).length c.left =
        mkParamsInput' rc.cfg cw.1.length c.left := by rw [hcutsLen]
    rw [hpIn_eq] at h0
    rw [hnum_eq]
    exact h0
  have hgrid_pos : 0 < pOut.n := by
    rw [← hm_n]
    exact lt_of_lt_of_le (by positivity) m.enough
  exact readout_live_step rc.d rc.a hτ rc.S_ge_B260 hr hLive hTrim f hsg
    (familyLayout mlay f) hmlay_spec.1 hmlay_spec.2.1 hmlay_spec.2.2
    (familyLayout_cuts_toFinset mlay f) pOut.n hgrid_pos αF hF
    hα.2.symm hh.2.symm hres y hpass hpr

set_option maxHeartbeats 800000 in
/-- Exact bit-for-bit replay of `idealRefine` against `compiledRefine' E setupBuild` whenever
`idealRefine` accepts on a binary tape `xs = bits.map Fin.val`! Also deterministically proves
`Live` on the resulting cursor `c.advance r p` and exposes the exact `(f, SparseGuarantee)`! -/
theorem idealRefine_replay_good {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (rc : ReplayCtx Store)
    (A_p : ℕ) (hAp_le : A_p ≤ rc.A_setup)
    (hParBnd : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size))
    (hBundle_eq : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let sWords := mkSetupWords' st cw pOut
      let head := (setupBuild (rc.ci.store, sWords)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a
        (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
        rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
      head.ctx.1.1 = rc.ci.store ∧
      0 < pOut.n ∧
      (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
      (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2))
    (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
    (hr : c.left = r + 1)
    (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
    (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
    (hst : c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase)
    (bits : List (Fin 2)) (i : ℕ) (p : PointData rc.I.n rc.I.m rc.I.J)
    (hrun : (BinaryReplay.run (bits.map Fin.val) (idealRefine E setupBuild rc c q) i).1.value =
      some p) :
    let xs := bits.map Fin.val
    let state := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
      rc.ci.store { c with point := q } xs i
    let nextOff := (BinaryReplay.run xs (idealRefine E setupBuild rc c q) i).2
    (∃ f : Impl.Sampling.Family (rc.I.n + rc.I.m),
      CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) ∧
      (Prepare.invoke (rc.cfg.hierControls, rc.cfg.hierGraph,
        splitNumerators' rc.I.m rc.S rc.cfg.B25 state.1.2.1.1, xs, i)).1.2.1 =
          Impl.Hierarchy.DriverWords.familyWords f) ∧
    BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S (c.advance r p) ∧
    (c.advance r p).stage = canonicalStage rc.c0.stage rc.w.ell (c.advance r p).phase ∧
    compiledRefine' E setupBuild state =
      (1, Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := p } xs nextOff) := by
  intro xs state nextOff
  have hτ := startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
  have hX := BlockFlow.Word.trimReady_inRange rc.d rc.τ hτ hr hLive hTrim
  have hStage := rc.canonicalStage_bounded_of_shape hLive.shape hst
  -- Replay `familyDraw` to get exact `f` and `j`!
  obtain ⟨f, j, hj, hinv, hnd, hfam⟩ := familyDraw_replay rc.d rc.a (q.primal rc.S) hX xs i
  -- Unfold `idealRefine` on `(xs, i)`!
  have hrun' := hrun
  change (BinaryReplay.run xs (idealRefine E setupBuild rc c q) i).1.value = some p at hrun'
  unfold idealRefine at hrun'
  rw [dif_pos hX, BinaryReplay.run_bind, hfam] at hrun'
  dsimp only at hrun'
  -- Extract `hcond` (since `dif_neg` would give `none = some p`)!
  have hcond : IdealStepCond rc c q f := by
    by_contra hc
    rw [dif_neg hc] at hrun'
    change (none : Option _) = some p at hrun'
    cases hrun'
  have hsg := hcond.2.2.1
  rw [dif_pos hcond, BinaryReplay.run_bind, BlockFlow.Word.drawBits_run] at hrun'
  dsimp only at hrun'
  set cw := Impl.Hierarchy.DriverWords.familyWords f
  set pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
  set st0 := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
    rc.ci.store { c with point := q } [] 0
  set head := (setupBuild (rc.ci.store, mkSetupWords' st0 cw pOut)).2
  set b : Fin ((2 * rc.w.reps) * head.width) → Fin 2 :=
    fun t => BinaryReplay.read xs (i + j + t.val)
  -- Compute `nextOff = i + j + (2 * rc.w.reps) * head.width` BEFORE unfolding `idealPost`!
  have hnextOff : nextOff = i + j + (2 * rc.w.reps) * head.width := by
    change (BinaryReplay.run xs (idealRefine E setupBuild rc c q) i).2 = _
    unfold idealRefine
    rw [dif_pos hX, BinaryReplay.run_bind, hfam]
    dsimp only
    rw [dif_pos hcond, BinaryReplay.run_bind, BlockFlow.Word.drawBits_run]
    rfl
  change (idealPost E setupBuild rc c q f hcond b).value = some p at hrun'
  unfold idealPost at hrun'
  dsimp only at hrun'
  -- Extract `some y` and `hacc` from `hrun'`!
  generalize hobs : Engine.FlagRetry.observeFlag
      (Engine.FlagRetry.reservedOutput
        (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
        ((head, 2 * rc.w.reps, head.width), (0, Engine.BitWords.encode b))).1 = obs at hrun'
  cases obs with
  | none =>
    change (none : Option _) = some p at hrun'
    cases hrun'
  | some y =>
    dsimp only at hrun'
    set call := BlockFlow.Word.liveCall rc.d rc.a hτ rc.C_price rc.S hLive hTrim
      (Tape.Installed.familyCuts (some f)) hsg
    have hacc : IdealAccCond rc c q f hcond y := by
      by_contra ha
      rw [dif_neg ha] at hrun'
      change (none : Option _) = some p at hrun'
      cases hrun'
    rw [dif_pos hacc] at hrun'
    have hp_eq : p = (updatePlan q (familyLayout hacc.2.2.2.choose f) rc.S pOut.n
        ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hacc.1.1⟩
        ⟨pOut.stepH.1, pOut.stepH.2, hacc.1.2⟩
        (BlockFlow.Word.primalWords rc.I y) (BlockFlow.Word.priceWords rc.I f.count y)).value := by
      simpa using (Option.some.inj hrun').symm
    -- Match `Prepare.invoke` input of `compiledRefine'` with `hinv`!
    have hS_pos : 0 < rc.S := by
      have : (0 : ℝ) < rc.S := lt_of_lt_of_le (by unfold dyadicScale; positivity) rc.S_ge_B260
      exact_mod_cast this
    have hB_r : (rc.w.B : ℝ) = dyadicScale rc.d.R := by
      rw [rc.hw.B_eq]; unfold dyadicScale; push_cast
      change (2 : ℝ) ^ rc.w.ell = (2 : ℝ) ^ scaleBits (rc.Rpub : ℝ)
      rw [← rc.hw.ell_eq]
    have h25 : (rc.cfg.B25 : ℝ) = dyadicScale rc.d.R ^ 25 := by
      rw [rc.hcfg.B25]; push_cast; rw [hB_r]
    have h10 : (rc.cfg.B10 : ℝ) = dyadicScale rc.d.R ^ 10 := by
      rw [rc.hcfg.B10]; push_cast; rw [hB_r]
    have hrg : rangeGuardOK' rc.S rc.cfg.B25 rc.cfg.B10 state.1.2.1.1 = true :=
      rangeGuardOK_of_inRange rc.d hS_pos h25 h10 q hX
    have hsplit : splitNumerators' rc.I.m rc.S rc.cfg.B25 state.1.2.1.1 =
        List.ofFn (numerators rc.d (q.primal rc.S)) :=
      splitNumerators_eq_ofFn rc.d hS_pos h25 q
    have hctrl : rc.cfg.hierControls =
        ((cutSize rc.d.R, Approx.Level.gameExponent (rc.a + 1), scaleBits rc.d.R,
          inputDenom (scaleBits rc.d.R),
          2 ^ Native.Hierarchy.width (scaleBits rc.d.R) (rc.a + 1)),
          Tape.Installed.installedHierarchyBudget rc.d rc.a) := by
      rw [rc.hcfg.hierControls]
      simp only [rc.hw.ell_eq, cutSize, inputDenom]
      exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl)))) rfl
    have hgraph : rc.cfg.hierGraph =
        NaturalIncidence.Endpoint.finiteInput rc.I.G.tail rc.I.G.head := rc.hcfg.hierGraph
    have hinv_eq : Prepare.invoke (rc.cfg.hierControls, rc.cfg.hierGraph,
        splitNumerators' rc.I.m rc.S rc.cfg.B25 state.1.2.1.1, xs, i) =
        ((1, cw, j), (rc.cfg.hierControls, rc.cfg.hierGraph,
          splitNumerators' rc.I.m rc.S rc.cfg.B25 state.1.2.1.1, xs, i)) := by
      rw [hctrl, hgraph, hsplit]; exact hinv
    -- Extract bundle properties (`head.ctx.1.1 = rc.ci.store`, `pOut.n > 0`, `alpha`, `h`)!
    obtain ⟨hstore_eq, hgrid_pos, hα, hh⟩ := hBundle_eq c q r f hr hLive hTrim hsg hnd hStage
    -- Prove `Live` on `c.advance r p`!
    have hlive_next : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S (c.advance r p) := by
      rw [hp_eq]
      set mlay := hacc.2.2.2.choose
      have hmlay_spec := hacc.2.2.2.choose_spec
      set αF : Fraction := ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hacc.1.1⟩
      set hF : Fraction := ⟨pOut.stepH.1, pOut.stepH.2, hacc.1.2⟩
      have hcutsLen : cw.1.length = (Tape.Installed.familyCuts (some f)).length := by
        simp only [cw, Impl.Hierarchy.DriverWords.familyWords, Segments.encode,
          Tape.Installed.familyCuts, List.length_map, Vector.length_toList]
        have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
          intro b ls; induction ls generalizing b with
          | nil => rfl
          | cons _ _ ih => simp [Segments.endsFrom, ih]
        rw [hends, List.length_ofFn]
      have hres : (2 * cutOverlap rc.d.R + 1) *
          ((αF * hF).num * rc.S * rc.S *
            ⌊(pOut.n : ℝ) * cutoff (BlockFlow.Ipm.Nonlinear.Refine.initialBound call)⌋₊) ≤ rc.C_price := by
        have h0 := callReads_reserve rc.ci rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
          rc.a rc.A_setup A_p rc.C_w rc.w rc.hw hAp_le hParBnd rc.num rc.hcfg
          hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
        have hnum_eq : (αF * hF).num = pOut.stepAlpha.1 * pOut.stepH.1 := rfl
        have hpIn_eq : mkParamsInput' rc.cfg (Tape.Installed.familyCuts (some f)).length c.left =
            mkParamsInput' rc.cfg cw.1.length c.left := by rw [hcutsLen]
        rw [hpIn_eq] at h0
        rw [hnum_eq]
        exact h0
      exact readout_live_step rc.d rc.a hτ rc.S_ge_B260 hr hLive hTrim f hsg
        (familyLayout mlay f) hmlay_spec.1 hmlay_spec.2.1 hmlay_spec.2.2
        (familyLayout_cuts_toFinset mlay f) pOut.n hgrid_pos αF hF
        hα.2.symm hh.2.symm hres y hacc.2.1 hacc.2.2.1
    -- Prove exact equality of `compiledRefine' E setupBuild state`!
    have hcomp : compiledRefine' E setupBuild state =
        (1, Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
          rc.ci.store { c with point := p } xs nextOff) := by
      unfold compiledRefine'
      have hm_cfg : rc.cfg.setupStatic.1.2.1 = rc.I.m :=
        congrArg (fun z => z.2.1) rc.hcfg.static_dims
      have hJ_cfg : rc.cfg.setupStatic.1.2.2.1 = rc.I.J :=
        congrArg (fun z => z.2.2.1) rc.hcfg.static_dims
      have hreps_cfg : rc.cfg.reps = rc.w.reps := rc.hcfg.reps
      have hinv_eq' : Prepare.invoke (rc.cfg.hierControls, rc.cfg.hierGraph,
          splitNumerators' rc.I.m rc.S rc.cfg.B25
            (encodeBlockCursor { c with point := q }).2.1.1, xs, i) =
          ((1, cw, j), (rc.cfg.hierControls, rc.cfg.hierGraph,
            splitNumerators' rc.I.m rc.S rc.cfg.B25
              (encodeBlockCursor { c with point := q }).2.1.1, xs, i)) := hinv_eq
      dsimp only [state, Loop.sourceState]
      rw [hm_cfg, hJ_cfg, hreps_cfg]
      change (if rangeGuardOK' rc.S rc.cfg.B25 rc.cfg.B10 state.1.2.1.1 then _ else _) = _
      rw [if_pos hrg]
      rw [hinv_eq']
      dsimp only
      rw [if_pos rfl]
      have hsw_eq : mkSetupWords' state cw pOut = mkSetupWords' st0 cw pOut := rfl
      dsimp only [pOut, st0, head] at hsw_eq ⊢
      have hseg_eq := reservedOutput_eq_encode_read
        (Trial.attempt (Setup.liftProvider E) (Residual.residualF E)) head
        (2 * rc.w.reps) head.width (i + j) bits
      dsimp only [xs, b] at hseg_eq
      change (match Engine.FlagRetry.observeFlag
          (Engine.FlagRetry.reservedOutput
            (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
            ((head, 2 * rc.w.reps, head.width), (i + j, xs))).1 with
        | none => _
        | some y' => _) = _
      rw [hseg_eq, hobs]
      dsimp only
      have hhead_store : (setupBuild (rc.ci.store, mkSetupWords' state cw pOut)).2.ctx.1.1 =
          rc.ci.store := by
        rw [hsw_eq]; exact hstore_eq
      have hhead_off : i + j + 2 * rc.w.reps *
          (setupBuild (rc.ci.store, mkSetupWords' state cw pOut)).2.width = nextOff := by
        rw [hsw_eq, hnextOff]
      -- Match `StageRegion.Readout.output rIn = StageWords.encodePoint p`!
      set mlay := hacc.2.2.2.choose
      have hmlay_spec := hacc.2.2.2.choose_spec
      have hrIn := readoutInput_eq_sourceInput rc.ci rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
        rc.a rc.w (static := rc.static) (params := rc.params) rc.hcfg c q f mlay
        hmlay_spec.1 hmlay_spec.2.1 pOut hacc.1.1 hacc.1.2 y xs i
      have hout := StageRegion.Readout.source_output (familyLayout mlay f) q hmlay_spec.2.2
        rc.S pOut.n ⟨pOut.stepAlpha.1, pOut.stepAlpha.2, hacc.1.1⟩
        ⟨pOut.stepH.1, pOut.stepH.2, hacc.1.2⟩
        (BlockFlow.Word.primalWords rc.I y) (BlockFlow.Word.priceWords rc.I f.count y)
      change (1, ((encodeBlockCursor { c with point := q }).1,
        StageRegion.Readout.output (rc.cfg.readoutStatic, state.1.2.1, cw,
          (rc.S, pOut.n, pOut.stepAlpha, pOut.stepH),
          extractPrimalWords' rc.I.m rc.I.J y, extractPriceWords' cw.1.length rc.I.J y),
        (encodeBlockCursor { c with point := q }).2.2),
        (xs, i + j + 2 * rc.w.reps *
          (setupBuild (rc.ci.store, mkSetupWords' state cw pOut)).2.width),
        Trim.sourceStatic rc.base, ((rc.w.ell, rc.S), rc.static, rc.params), rc.cfg,
        (setupBuild (rc.ci.store, mkSetupWords' state cw pOut)).2.ctx.1.1) = _
      rw [hhead_store, hhead_off, hrIn, hout, ← hp_eq]
      rfl
    refine ⟨⟨f, hsg, by rw [hinv_eq]⟩, hlive_next, hst, hcomp⟩

/-! ## 5. Instantiating `StageLoop.Contract` with `canonicalStage` invariant -/

/-- `StageLoop.Contract` for `blockStep` over `idealRefine` and `Exit.blockExitWords`,
carrying `c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase` in both `bounded` and `live`. -/
theorem idealLoop_contract {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (copyCtx : VerifiedRegion (fun x : Setup.FullCtx Store => (x, x)))
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
    (resReg : VerifiedRegion
      (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
    (rc : ReplayCtx Store) (A_exit : ℕ)
    (hFix : Exit.Fixed rc.d E rc.ci.family (joinedBlockView rc.ci rc.num)
      rc.ci.κ rc.ci.W₀ rc.ci.queryWork rc.ci.queryExp rc.ci.store rc.static rc.params rc.S)
    (maxHeadWidth : ℕ)
    (hW : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m)),
      c.left = r + 1 →
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q →
      CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) →
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      ((setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2).width ≤ maxHeadWidth)
    (A_p : ℕ) (hAp_le : A_p ≤ rc.A_setup)
    (hParBnd : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size))
    (hBundle : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let sWords := mkSetupWords' st cw pOut
      let head := (setupBuild (rc.ci.store, sWords)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a
        (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
        rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
      ∃ m : BlockFlow.Word.Mount rc.d (Setup.FullCtx Store) call (ci_blockWidth rc.ci rc.num),
        m.n = pOut.n ∧
        head = Trial.headOf m.ctx (m.mounted (Residual.residualF E)) m.slot ∧
        m.Valid (Residual.residualF E) ∧
        Trial.Reads (Setup.liftProvider E) head m.oracle ∧
        m.layout.tail = rc.I.G.tail ∧
        m.layout.head = rc.I.G.head ∧
        (∀ v e, e ∈ m.layout.inc v ↔ m.layout.tail e = v ∨ m.layout.head e = v) ∧
        (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
        (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2)) :
    let step := blockStep rc.base rc.S rc.w.ell (idealRefine E setupBuild rc)
      (Exit.blockExitWords E rc.ci.store rc.static rc.params rc.S A_exit rc.ci.queryWork)
    let bounded : BlockCursor rc.I → Prop :=
      fun c => Shape rc.d rc.τ c ∧ c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase
    let live : BlockCursor rc.I → Prop :=
      fun c => BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c ∧
        c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase
    let bits := Tape.Installed.installedHierarchyBudget rc.d rc.a +
      (2 * rc.w.reps) * maxHeadWidth
    let risk := cutRisk rc.d.R rc.a + ENNReal.ofReal ((1 / 4 : ℝ) ^ rc.w.reps)
    ∃ work : FiniteWork,
      StageLoop.Contract step bounded live
        (fun c => (scheduleAt rc.d rc.τ).rank c.phase c.left)
        (Exit.CertWords rc.d rc.static rc.params) work bits risk := by
  intro step bounded live bits risk
  have hτ := startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
  have hell : rc.w.ell = scaleBits rc.d.R := rc.hw.ell_eq
  let exit := Exit.blockExitWords (I := rc.I) E rc.ci.store rc.static rc.params rc.S A_exit
    rc.ci.queryWork
  have hex_sound : exit.Sound rc.d rc.τ (Exit.CertWords rc.d rc.static rc.params) :=
    Exit.blockExitWords_sound hFix
  have hex_corr : exit.Correct rc.d rc.τ rc.C_price rc.S
      (Exit.CertWords rc.d rc.static rc.params) :=
    Exit.blockExitWords_correct hτ hFix
  -- Bound the synthetic `exit.cost` on any cursor (it is `Exit.exitWork A_exit rc.ci.queryWork ...`,
  -- which is finite on `Shape`, or we just use a dummy uniform bound `E_dummy` since `work` is existential!).
  -- Wait: `blockStep` uses `exit.cost` which depends on `c.point`! To avoid bounding `exit.cost`,
  -- notice `StageLoop.Contract` only needs `exit.Bounded` to bound `z.work ≤ work`!
  -- Actually `Exit.blockExitWords` sets `cost := Exit.exitWork A_exit T (mkCall ...)` which ONLY
  -- depends on `static`, `params`, `I.n`, `I.m`, `I.J`, `I.K` — NOT on `c.point` or `c.stage`!
  -- Let's check `Exit.exitWork` — it is independent of `c.point` and `c.stage`!
  let E_exit := Exit.exitWork A_exit rc.ci.queryWork (Exit.baseCall rc.static rc.params)
  have hex_bnd : exit.Bounded rc.d rc.τ E_exit := by
    intro k p st _ _
    exact le_rfl
  let B_ref : FiniteWork := ⟨3, 0, 0⟩
  have href_within := idealRefine_within E setupBuild rc maxHeadWidth hW
  have href_work : ∀ c q, (idealRefine E setupBuild rc c q).Ensures (fun z => z.work ≤ B_ref) := by
    intro c q
    have top : ∀ {A : Type} (m : Method StoredTape.Ret A) (P : A → Prop),
        (∀ x, P x) → m.Ensures P := by
      intro A m P h
      induction m with
      | done x => exact h x
      | call _ _ ih => exact fun x => ih x
    unfold idealRefine
    by_cases hX : InRange rc.I rc.d.R (q.primal rc.S)
    · rw [dif_pos hX, Method.ensures_bind]
      refine top _ _ fun of => ?_
      cases of with
      | none => rw [Method.ensures_pure]; exact ⟨by change 2 ≤ 3; omega, le_rfl, le_rfl⟩
      | some f =>
        dsimp only
        by_cases h : IdealStepCond rc c q f
        · rw [dif_pos h, Method.ensures_bind]
          refine top _ _ fun bits => ?_
          rw [Method.ensures_pure]
          unfold idealPost; dsimp only
          cases Engine.FlagRetry.observeFlag _ with
          | none => exact ⟨le_rfl, le_rfl, le_rfl⟩
          | some y =>
            dsimp only
            split_ifs <;> exact ⟨le_rfl, le_rfl, le_rfl⟩
        · rw [dif_neg h, Method.ensures_pure]; exact ⟨by change 2 ≤ 3; omega, le_rfl, le_rfl⟩
    · rw [dif_neg hX, Method.ensures_pure]; exact ⟨by change 1 ≤ 3; omega, le_rfl, le_rfl⟩
  refine ⟨actionBill rc.I rc.w.ell E_exit B_ref, ?_, ?_, ?_, ?_, ?_⟩
  · -- `budget`
    intro c hc
    cases hl : c.left with
    | zero => simp only [step, blockStep, hl]; exact Method.within_pure _ _
    | succ r =>
      cases hq : (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).value with
      | none => simp only [step, blockStep, hl, hq]; exact Method.within_pure _ _
      | some q =>
        simp only [step, blockStep, hl, hq]
        exact (href_within c q).bind (m := 0) (fun _ => Method.within_pure _ _)
  · -- `cost` + `continues bounded`
    intro c hc
    have ht := blockTrim_cost rc.d rc.base (S := rc.S) hell rc.hLay.members c.point
    cases hl : c.left with
    | zero =>
      simp only [step, blockStep, hl, Method.ensures_pure]
      have hz := boundary_cost rc.d rc.τ hell hex_bnd c hc.1
      have hsh : continues (Shape rc.d rc.τ) (boundaryPlan rc.w.ell exit c).value := by
        unfold boundaryPlan
        cases hp : c.phase with
        | penalty k =>
          have hst_p : StageRep rc.d rc.τ c.stage (.penalty k) := by rw [← hp]; exact hc.1.stage
          by_cases hk : k < 8 * rc.w.ell
          · simp only [if_pos hk, Charged.thenDo_value, Charged.pay_value, continues]
            exact ⟨by change k + 1 ≤ 8 * scaleBits rc.d.R; rw [← hell]; omega,
              by change 169 * rc.w.ell ≤ 169 * scaleBits rc.d.R; rw [← hell],
              stageRep_halve rc.d rc.τ c.stage k hst_p⟩
          · simp only [if_neg hk, Charged.thenDo_value, Charged.pay_value, continues]
            exact ⟨by change 0 ≤ 12 * scaleBits rc.d.R; omega,
              by change 169 * rc.w.ell ≤ 169 * scaleBits rc.d.R; rw [← hell],
              stageRep_drop rc.d rc.τ c.stage k hst_p⟩
        | objective k =>
          have hst_o : StageRep rc.d rc.τ c.stage (.objective k) := by rw [← hp]; exact hc.1.stage
          simp only [Charged.thenDo_value]
          cases (exit c.point c.stage).value with
          | some _ => trivial
          | none =>
            dsimp only
            by_cases hk : k < 12 * rc.w.ell
            · simp only [if_pos hk, Charged.thenDo_value, Charged.pay_value, continues]
              exact ⟨by change k + 1 ≤ 12 * scaleBits rc.d.R; rw [← hell]; omega,
                by change 169 * rc.w.ell ≤ 169 * scaleBits rc.d.R; rw [← hell],
                stageRep_double rc.d rc.τ c.stage k hst_o⟩
            · simp only [if_neg hk, Charged.pay_value, continues]
      have hp_bnd : match c.phase with
          | .penalty k => k ≤ 8 * rc.w.ell | .objective k => k ≤ 12 * rc.w.ell := by
        have hv := hc.1.valid
        cases hph : c.phase with
        | penalty k => rw [hph] at hv; change k ≤ 8 * scaleBits rc.d.R at hv; omega
        | objective k => rw [hph] at hv; change k ≤ 12 * scaleBits rc.d.R at hv; omega
      have hcan := boundaryPlan_canonicalStage rc.c0.stage rc.w.ell exit c hp_bnd hc.2
      refine ⟨⟨by change 1 ≤ 2 + B_ref.structural; omega, Nat.zero_le _,
        by change (boundaryPlan rc.w.ell exit c).cost ≤
          trimBill rc.I.m rc.w.ell + boundaryBill rc.I.n rc.I.m rc.I.J E_exit + B_ref.integer; omega⟩,
        ?_⟩
      cases hb : (boundaryPlan rc.w.ell exit c).value with
      | inl c' => rw [hb] at hsh hcan; exact ⟨hsh, hcan⟩
      | inr _ => trivial
    | succ r =>
      cases hq : (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).value with
      | none =>
        simp only [step, blockStep, hl, hq, Method.ensures_pure]
        refine ⟨⟨by change 1 ≤ 2 + B_ref.structural; omega, Nat.zero_le _, ?_⟩, trivial⟩
        change (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).cost ≤
          trimBill rc.I.m rc.w.ell + boundaryBill rc.I.n rc.I.m rc.I.J E_exit + B_ref.integer
        omega
      | some q =>
        simp only [step, blockStep, hl, hq, Method.ensures_bind, Method.ensures_pure]
        refine (href_work c q).weaken fun z hz => ?_
        refine ⟨FiniteWork.add_le_add ⟨le_rfl, le_rfl,
          by change (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).cost ≤
            trimBill rc.I.m rc.w.ell + boundaryBill rc.I.n rc.I.m rc.I.J E_exit; omega⟩ hz, ?_⟩
        simp only [FiniteMeter.prepend, FiniteMeter.map]
        cases z.value with
        | none => trivial
        | some p => exact ⟨hc.1.advance rc.d rc.τ hl p, hc.2⟩
  · -- `safe`
    intro c hc
    cases hl : c.left with
    | zero =>
      simp only [step, blockStep, hl, Method.ensures_pure]
      intro a ha
      unfold boundaryPlan at ha
      cases hp : c.phase with
      | penalty k =>
        rw [hp] at ha
        dsimp only at ha
        by_cases hk : k < 8 * rc.w.ell <;> simp [hk] at ha
      | objective k =>
        rw [hp] at ha
        simp only [Charged.thenDo_value] at ha
        cases he : (exit c.point c.stage).value with
        | none =>
          rw [he] at ha; dsimp only at ha
          by_cases hk : k < 12 * rc.w.ell <;> simp [hk] at ha
        | some y =>
          rw [he] at ha
          obtain rfl := Option.some.inj (Sum.inr.inj ha)
          have hkv : k ≤ (scheduleAt rc.d rc.τ).doublings := by
            have hv := hc.1.valid; rw [hp] at hv; exact hv
          exact hex_sound k c.point c.stage hkv (by rw [← hp]; exact hc.1.stage) y he
    | succ r =>
      cases hq : (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).value with
      | none => simp only [step, blockStep, hl, hq, Method.ensures_pure]; intro _ ha; cases ha
      | some q =>
        simp only [step, blockStep, hl, hq, Method.ensures_bind, Method.ensures_pure]
        refine (href_work c q).weaken fun z _ a ha => ?_
        simp only [FiniteMeter.prepend, FiniteMeter.map] at ha
        cases hz : z.value <;> rw [hz] at ha <;> cases ha
  · -- `positive`
    intro c _
    exact (scheduleAt rc.d rc.τ).rank_pos _ _
  · -- `progress`
    intro c hc
    cases hl : c.left with
    | zero =>
      have hp := boundary_correct rc.d rc.τ hτ hell hex_corr c hl hc.1
      have hp_bnd : match c.phase with
          | .penalty k => k ≤ 8 * rc.w.ell | .objective k => k ≤ 12 * rc.w.ell := by
        have hv := hc.1.shape.valid
        cases hph : c.phase with
        | penalty k => rw [hph] at hv; change k ≤ 8 * scaleBits rc.d.R at hv; omega
        | objective k => rw [hph] at hv; change k ≤ 12 * scaleBits rc.d.R at hv; omega
      have hcan := boundaryPlan_canonicalStage rc.c0.stage rc.w.ell exit c hp_bnd hc.2
      simp only [step, blockStep, hl]
      change Almost (PMF.pure (⟨(boundaryPlan rc.w.ell exit c).value,
        ⟨1, 0, (boundaryPlan rc.w.ell exit c).cost⟩⟩ : FiniteMeter (BlockMove rc.I _))) _ _
      apply Almost.pure_of
      cases hb : (boundaryPlan rc.w.ell exit c).value with
      | inl c' =>
        rw [hb] at hp hcan
        exact ⟨⟨hp.1, hcan⟩, hp.2⟩
      | inr o =>
        rw [hb] at hp
        exact hp
    | succ r =>
      obtain ⟨q, hq, hready⟩ := blockTrim_ready rc.d rc.τ rc.base hτ hell rc.S_ge_sharpGrid
        rc.hLay c hc.1
      simp only [step, blockStep, hl, hq, Method.interpret_bind]
      apply Almost.map
      refine (idealRefine_almost E setupBuild copyCtx liftProv resReg rc A_p hAp_le hParBnd
        hBundle c q r hl hc.1 hready hc.2).monoOn ?_
      intro z _ hz
      obtain ⟨p, hp, hlive, hst⟩ := hz
      simp only [FiniteMeter.prepend, FiniteMeter.map, hp, StopTape.progress]
      refine ⟨⟨hlive, hst⟩, ?_⟩
      change (scheduleAt rc.d rc.τ).rank c.phase r < (scheduleAt rc.d rc.τ).rank c.phase c.left
      rw [hl]
      exact Nat.lt_of_succ_le ((scheduleAt rc.d rc.τ).rank_refine c.phase r).le

end BlockFlow.Word.Program.RefineRegion.ReplayStep
