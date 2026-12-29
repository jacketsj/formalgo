import BlockFlow.Word.Program.RefineRegion.Compose
import BlockFlow.Word.Program.RefineRegion.HierPoly
import BlockFlow.Word.BlockStep.Region
import BlockFlow.Word.Residual
import BlockFlow.Ipm.Nonlinear.Size.Parameters
import BlockFlow.Ipm.Nonlinear.Cache.Live.Source
import BlockFlow.Impl.Hierarchy.DriverReplay

/-!
# WP6 helper: `liftProviderRegion`, `Params.Reads`, `Setup.Represents`, `Setup.Fine`, `Residual.Fine`

Discharges every mathematical and scale-word precondition of `Params`, `Setup.setup_region`,
`BlockStep.blockStep_region`, `Residual.mount_valid`, and `Refine.CallReads` from `SeedsValid`,
`CfgValid`, `StageWordsBounded`, `Live`, `TrimReady`, and `SparseGuarantee`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.SetupValid

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open Engine.FixedGrid.Storage (Mutable)
open Engine.RationalWords (encode decode)
open Engine.FlagRetry.Glue
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open BlockFlow.BlockInstance BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.SaddleSystem BlockFlow.Rbcd.BlockSolver
open BlockFlow.MaxFlow.WordFlow.Installed
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open BlockFlow.Ipm.PriceRep
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.Primitives
open BlockFlow.Word.Program.RefineRegion.Compose
open BlockFlow.Word.Program.RefineRegion.HierPoly

/-! ## 1. Lifted block-step provider region with linked `stepWork` cost bound -/

private noncomputable def wired {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {g : A → B} (w : Wire g) (h : w.order.Nodup) : VerifiedRegion g :=
  VerifiedRegion.action g (w.region h).code

/-- Lift a compiled `BlockStep.provider` region from `Ctx S` to `Setup.FullCtx S = Ctx S × ResWords`
with exact cost `prov.plan.cost (Setup.inner y) + 2`, preserving the linked `solve` region from
`BlockStep.blockStep_region E`. -/
theorem liftProvider_with_solve {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [Layout.MetricBound Store] (E : Evaluator Store) :
    ∃ (liftProv : VerifiedRegion
        (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
      (solve : VerifiedRegion (fun y : Store × BlockStep.Packet => (y, BlockStep.answer E y.1 y.2)))
      (A_bs e_bs A_g e_g : ℕ),
      (∀ (F : Eval.Family) (s : Store) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
        Implements E F s κ W₀ T Hx →
        ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
          (k : ℕ), BlockWidth I k →
        ∀ {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
          (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ), c.saddle.Dom r →
          (∑ a, |r a|) + ∑ j, |v j| < Rbcd.Budget.cutoff (initialBound c) →
        ∀ (x : BlockStep.Packet), BlockStep.Gathered c k i order r v x →
          ((src c i order).loads = true → 0 < l →
            ∃ (B : Fin F.K) (hw : F.width B = l),
              BlockStep.Calls (S := Store) (F := F) c k κ W₀ i B
                (order.trans (finCongr hw.symm)) r v x) →
        ∀ w : ℕ, x.Bounded w →
          solve.plan.cost (s, x) ≤ BlockStep.stepWork A_bs e_bs (T x.width x.bits) x w) ∧
      (∀ y w, BlockStep.GatherBounded w (Setup.inner y) →
        liftProv.plan.cost y ≤ solve.plan.cost (y.1.1.1, BlockStep.packetAt (Setup.inner y)) +
          A_g * (BlockStep.blockSize (Setup.inner y) + 1) *
            (w + 2 ^ (BlockStep.packetAt (Setup.inner y)).fuelH + 1) ^ e_g + 2) := by
  obtain ⟨solve, A_bs, e_bs, hsolve⟩ := BlockStep.blockStep_region E
  obtain ⟨prov, A_g, e_g, hprov⟩ := BlockStep.Region.gather_region E solve
  let wIn : Wire (fun y : Setup.FullCtx Store × TickWords.Selected =>
      ((y.1.1, y.2), y.1.2)) :=
    let w := Wire.id _
    (w.fst.fst.pair w.snd).pair w.fst.snd
  let wOut : Wire (fun z : ((BlockStep.Ctx Store × TickWords.Selected) × List Parts) ×
      Setup.ResWords =>
      (((z.1.1.1, z.2), z.1.1.2), z.1.2)) :=
    let w := Wire.id _
    ((w.fst.fst.fst.pair w.snd).pair w.fst.fst.snd).pair w.fst.snd
  let liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)) :=
    (((wired wIn (by unfold wIn; lwires)).thenDo (prov.first Setup.ResWords)).thenDo
      (wired wOut (by unfold wOut; lwires))).congr (fun _ => rfl)
  refine ⟨liftProv, solve, A_bs, e_bs, A_g, e_g, hsolve, fun y w hb => ?_⟩
  have hc : liftProv.plan.cost y = 1 + prov.plan.cost (Setup.inner y) + 1 := rfl
  have hp := hprov (Setup.inner y) w hb
  have hst : (Setup.inner y).1.1 = y.1.1.1 := rfl
  rw [hst] at hp
  omega

/-! ## 2. Basic arithmetic & bit-width helpers -/

theorem signedRatio_fits_of_int_frac {a : ℤ} {b w : ℕ} (hb : 0 < b)
    (ha : a.natAbs ≤ 2 ^ w) (hb' : b ≤ 2 ^ w) :
    SignedRatio.Fits (encode ((a : ℚ) / b)) w := by
  have hmul : ((a : ℚ) / b).num * (b : ℤ) = a * ((a : ℚ) / b).den := by
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hd0 : (((a : ℚ) / b).den : ℚ) ≠ 0 := by exact_mod_cast ((a : ℚ) / b).den_pos.ne'
    have h1 : (((a : ℚ) / b).num : ℚ) / ((a : ℚ) / b).den = (a : ℚ) / b := Rat.num_div_den _
    have h2 : (((a : ℚ) / b).num : ℚ) * b = (a : ℚ) * ((a : ℚ) / b).den := by
      field_simp [hb0, hd0] at h1 ⊢; linarith
    exact_mod_cast h2
  have hnat : ((a : ℚ) / b).num.natAbs * b = a.natAbs * ((a : ℚ) / b).den := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hnum : ((a : ℚ) / b).num.natAbs ≤ a.natAbs := by
    have hcop : Nat.Coprime ((a : ℚ) / b).num.natAbs ((a : ℚ) / b).den := ((a : ℚ) / b).reduced
    have hdvd : ((a : ℚ) / b).num.natAbs ∣ a.natAbs :=
      hcop.dvd_of_dvd_mul_right ⟨b, by rw [Nat.mul_comm, hnat, Nat.mul_comm]⟩
    by_cases ha0 : a.natAbs = 0
    · have : a = 0 := Int.natAbs_eq_zero.mp ha0
      simp [this]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd
  have hden : ((a : ℚ) / b).den ≤ b := by
    have hcop : Nat.Coprime ((a : ℚ) / b).den ((a : ℚ) / b).num.natAbs := ((a : ℚ) / b).reduced.symm
    have hdvd : ((a : ℚ) / b).den ∣ b :=
      hcop.dvd_of_dvd_mul_right ⟨a.natAbs, by rw [Nat.mul_comm, hnat, Nat.mul_comm]⟩
    exact Nat.le_of_dvd hb hdvd
  refine ⟨?_, hden.trans hb'⟩
  rw [Engine.RationalWords.encode_magnitude]
  exact hnum.trans ha

theorem signedRatio_fits_of_frac {a b w : ℕ} (hb : 0 < b) (ha : a ≤ 2 ^ w) (hb' : b ≤ 2 ^ w) :
    SignedRatio.Fits (encode ((a : ℚ) / b)) w := by
  have hi : ((a : ℚ) / b) = (((a : ℤ) : ℚ) / b) := by push_cast; rfl
  rw [hi]
  exact signedRatio_fits_of_int_frac hb (by simpa using ha) hb'

theorem signedRatio_fits_of_parts {p : Parts} {S w : ℕ} (hS : 0 < S)
    (hp : magnitude p ≤ 2 ^ w) (hS' : S ≤ 2 ^ w) :
    SignedRatio.Fits (encode (((p.1 : ℚ) - p.2) / S)) w := by
  have hi : (((p.1 : ℚ) - p.2) / S) = ((((p.1 : ℤ) - p.2 : ℤ) : ℚ) / S) := by push_cast; rfl
  rw [hi]
  refine signedRatio_fits_of_int_frac hS ?_ hS'
  have : ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ p.1 + p.2 := by omega
  exact this.trans hp

theorem signedRatio_fits_mono {r : Ratio} {w₁ w₂ : ℕ} (h : SignedRatio.Fits r w₁) (hle : w₁ ≤ w₂) :
    SignedRatio.Fits r w₂ :=
  ⟨h.num.trans (Nat.pow_le_pow_right (by norm_num) hle),
    h.den.trans (Nat.pow_le_pow_right (by norm_num) hle)⟩

theorem nat_size_le_of_le_pow {a b : ℕ} (h : a ≤ 2 ^ b) : Nat.size a ≤ b + 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Nat.size_le]
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self b))

/-! ## 3. Range guard, split numerators, and `Prepare.invoke` `Nodup` -/

theorem rangeGuardOK_of_inRange {I : BlockInstance} (d : Problem I) {S B25 B10 : ℕ}
    (hS : 0 < S) (h25 : (B25 : ℝ) = dyadicScale d.R ^ 25) (h10 : (B10 : ℝ) = dyadicScale d.R ^ 10)
    (q : PointData I.n I.m I.J) (hX : InRange I d.R (q.primal S)) :
    rangeGuardOK' S B25 B10 (StageWords.encodePoint q).1 = true := by
  have hwords := (Word.inRange_words d hS h25 h10 q).mp hX
  unfold rangeGuardOK' StageWords.encodePoint
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  refine decide_eq_true ?_
  by_cases h1 : i.val < I.m
  · have heq : i = Fin.castAdd (I.m + I.J) ⟨i.val, h1⟩ := Fin.ext rfl
    rw [heq, primalRead, Fin.addCases_left]
    exact hwords (.inl ⟨i.val, h1⟩)
  · by_cases h2 : i.val < I.m + I.m
    · have heq : i = Fin.natAdd I.m (Fin.castAdd I.J ⟨i.val - I.m, by omega⟩) :=
        Fin.ext (by simp; omega)
      rw [heq, primalRead, Fin.addCases_right, Fin.addCases_left]
      exact hwords (.inr (.inl ⟨i.val - I.m, by omega⟩))
    · have heq : i = Fin.natAdd I.m (Fin.natAdd I.m ⟨i.val - 2 * I.m, by omega⟩) :=
        Fin.ext (by simp; omega)
      rw [heq, primalRead, Fin.addCases_right, Fin.addCases_right]
      exact hwords (.inr (.inr ⟨i.val - 2 * I.m, by omega⟩))

theorem splitNumerators_eq_ofFn {I : BlockInstance} (d : Problem I) {S B25 : ℕ}
    (_ : 0 < S) (h25 : (B25 : ℝ) = dyadicScale d.R ^ 25)
    (q : PointData I.n I.m I.J) :
    splitNumerators' I.m S B25 (StageWords.encodePoint q).1 =
      List.ofFn (numerators d (q.primal S)) := by
  apply List.ext_getElem
  · simp [splitNumerators']; omega
  · intro idx hi hj
    have hidx : idx < I.m + I.m := by simpa using hj
    let e : Fin (I.m + I.m) := ⟨idx, hidx⟩
    simp only [splitNumerators', List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hread : Coordinates.read (StageWords.encodePoint q).1 idx = q.splitNum e := by
      have he' : idx < I.m + (I.m + I.J) := by omega
      change Coordinates.read (List.ofFn (primalRead q)) idx = q.splitNum e
      have h1 : Coordinates.read (List.ofFn (primalRead q)) idx = primalRead q ⟨idx, he'⟩ := by
        simp [Coordinates.read, he']
      rw [h1]
      by_cases hm : idx < I.m
      · have hfin : (⟨idx, he'⟩ : Fin (I.m + (I.m + I.J))) = Fin.castAdd (I.m + I.J) ⟨idx, hm⟩ :=
          Fin.ext rfl
        rw [hfin, primalRead, Fin.addCases_left]
        simp [PointData.splitNum, hm, e]
      · have hfin : (⟨idx, he'⟩ : Fin (I.m + (I.m + I.J))) =
            Fin.natAdd I.m (Fin.castAdd I.J ⟨idx - I.m, by omega⟩) := Fin.ext (by simp; omega)
        rw [hfin, primalRead, Fin.addCases_right, Fin.addCases_left]
        simp [PointData.splitNum, hm, e]
    rw [hread]
    change B25 * q.splitNum e / S = numerators d (q.primal S) e
    by_cases hm : idx < I.m
    · have heq : e = Fin.castAdd I.m ⟨idx, hm⟩ := Fin.ext rfl
      rw [heq, (Word.numerators_words d h25 q ⟨idx, hm⟩).1]
      simp [PointData.splitNum, hm]
    · have heq : e = Fin.natAdd I.m ⟨idx - I.m, by omega⟩ := Fin.ext (by simp [e]; omega)
      rw [heq, (Word.numerators_words d h25 q ⟨idx - I.m, by omega⟩).2]
      simp [PointData.splitNum]

private theorem roundedBuilderRat_rows_nodup {N M : ℕ} (G : Digraph N M) (a : Fin M → ℚ)
    (B r : ℕ) (xs : List ℕ) (i j : ℕ) (f : Impl.Sampling.Family N)
    (hr : Impl.Level.Replay.run xs (Impl.Hierarchy.roundedBuilderRat G a B r) i =
      (some (some f), j)) :
    ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup := by
  unfold Impl.Hierarchy.roundedBuilderRat Impl.Hierarchy.roundedBuilderM at hr
  cases hpre : Impl.Level.Replay.run xs
      (Impl.Hierarchy.roundedPrefixM (fun D z => pure (Approx.gridFloorRat D z))
        G a B (Approx.Level.gameExponent r)) i with
  | mk o j' =>
    cases o with
    | none =>
      rw [Impl.Level.Replay.failure xs hpre] at hr
      simp at hr
    | some s =>
      rw [Impl.Level.Replay.bind xs hpre, Impl.Level.Replay.done] at hr
      have hf : (Impl.Hierarchy.refinementDataPlan s).value.family = f := by
        simpa using congrArg Prod.fst hr
      subst hf
      intro k
      exact (Impl.Hierarchy.refinementDataPlan s).value.rows_nodup
        (Buckets.row (Impl.Hierarchy.refinementDataPlan s).value.family.rows k) (by
          simp [Buckets.row, Impl.Hierarchy.RefinementData.family])

/-- `Prepare.invoke` on any valid `InRange` input returns flag `1` and duplicate-free cut slices. -/
theorem invoke_flag_and_nodup {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let W := Native.Hierarchy.width ell (a + 1)
    let controls : Prepare.Controls :=
      ((cutSize d.R, Approx.Level.gameExponent (a + 1), ell, inputDenom ell, 2 ^ W), N)
    let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
    let hIn : Prepare.Input := (controls, raw, List.ofFn (numerators d X), xs, i)
    ∃ (f : Impl.Sampling.Family (I.n + I.m)) (j : ℕ),
      j ≤ N ∧
      Prepare.invoke hIn = ((1, Impl.Hierarchy.DriverWords.familyWords f, j), hIn) ∧
      (∀ k : Fin f.count, (Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) k.val).Nodup) ∧
      BinaryReplay.run xs ((approximationSource d a).draw X hX) i =
        (Tape.Installed.familyCuts (some f), i + j) := by
  intro ell N W controls raw hIn
  obtain ⟨f, j, hj, hinv, hrun⟩ := Prepare.invoke_correct d a X hX xs i
  let ws := BinaryReplay.window xs i N
  let env := hX.envelope d.data.two_le d.size
  have hadeq := Native.Hierarchy.adequate ell (a + 1) env.vertices env.edges
  have hu : ∀ e, numerators d X e ≤ BlockFlow.Impl.Online.bound ell + 1 :=
    fun e => (numerator_bounds d X hX e).2.2.2
  obtain ⟨f₁, j₁, hr₁, hg₁⟩ := Native.Hierarchy.graph_replay (splitGraph I.G) (numerators d X)
    ell (a + 1) W ws 0 hadeq hu
  have hnd₁ := roundedBuilderRat_rows_nodup (splitGraph I.G) (fun e => (numerators d X e : ℚ))
    (BlockFlow.Impl.Online.bound ell) (a + 1) ws 0 j₁ f₁ hr₁
  have hsrc := Prepare.source d a X xs i
  change (Prepare.output hIn).2 = Native.Hierarchy.graphInput (splitGraph I.G)
    (numerators d X) (BlockFlow.Impl.Online.bound ell) (a + 1) ell W ws 0 at hsrc
  have hfw_eq : Impl.Hierarchy.DriverWords.familyWords f =
      Impl.Hierarchy.DriverWords.familyWords f₁ := by
    have h1 : graph (Prepare.output hIn).2 = (1, Impl.Hierarchy.DriverWords.familyWords f, j) :=
      congrArg Prod.fst hinv
    have h2 : graph (Prepare.output hIn).2 = (1, Impl.Hierarchy.DriverWords.familyWords f₁, j₁) := by
      rw [hsrc]; exact hg₁
    have h3 := congrArg (fun z => z.2.1) (h1.symm.trans h2)
    exact h3
  have hlen : f.count = f₁.count := by
    have h1 := congrArg (fun z => z.1.length) hfw_eq
    simpa [Impl.Hierarchy.DriverWords.familyWords, Segments.encode] using h1
  refine ⟨f, j, hj, hinv, fun k => ?_, hrun⟩
  rw [hfw_eq]
  have hk₁ : k.val < f₁.count := hlen ▸ k.isLt
  unfold Impl.Hierarchy.DriverWords.familyWords
  rw [Segments.slice_encode (by simp [hk₁])]
  simp only [List.getElem_ofFn]
  exact List.Nodup.map Fin.val_injective (hnd₁ ⟨k.val, hk₁⟩)

/-! ## 4. `Params.Reads`, `pIn.size`, and `Setup.Represents` -/

theorem params_reads_of_cfg {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {C_price : ℕ} {c : BlockCursor (ci.inst.joinWith ci.net.startFlow num)}
    {q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J}
    (hLive : BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c)
    (hTrim : BlockFlow.Word.TrimReady (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c q)
    (cuts : List (Finset (Fin ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))))
    (hgood : CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      cuts (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ))) :
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    let τ := certTau d.L ci.net.U
    let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim cuts hgood
    Params.Reads call ci.arity (mkParamsInput' cfg cuts.length c.left) := by
  intro d τ call
  have hps := hcfg.paramsStatic
  have hell : w.ell = scaleBits d.R := hw.ell_eq
  refine
    { B := by simp [mkParamsInput', Params.Input.B, hps, hw.B_eq, hell]
      m := by simp [mkParamsInput', Params.Input.m, hps]; rfl
      J := by simp [mkParamsInput', Params.Input.J, hps]; rfl
      K := by simp [mkParamsInput', Params.Input.K, hps]; rfl
      cuts := by simp [mkParamsInput', Params.Input.cuts, hps]; rfl
      budget := by
        change 5 * (scheduleAt d τ).gamma c.left = 5 * d.schedule.gamma c.left
        rfl
      left := hLive.active.refinements_le
      quality := by
        simp [mkParamsInput', Params.Input.quality, hps]
        exact hw.quality_eq.symm
      overlap := by
        simp [mkParamsInput', Params.Input.overlap, hps]
        exact hw.overlap_eq
      k := by simp [mkParamsInput', Params.Input.k, hps]
      L := by
        simp only [mkParamsInput', Params.Input.L, hps]
        exact ⟨ci.Lden_pos, rfl⟩
      eps := by
        simp only [mkParamsInput', Params.Input.eps, hps]
        exact ⟨by exact_mod_cast ci.valid.U_pos, rfl⟩ }

/-- Bit-size bound on `pIn := mkParamsInput' cfg cuts.length c.left`. -/
theorem params_size_le {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {cutsLen left : ℕ}
    (hcuts : cutsLen ≤ (cutOverlap (Rpub : ℝ)) * ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hleft : left ≤ 169 * w.ell) :
    (mkParamsInput' cfg cutsLen left).size ≤
      20 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) := by
  have hps := hcfg.paramsStatic
  have hell : w.ell = scaleBits (Rpub : ℝ) := hw.ell_eq
  have hR_le_B : Rpub ≤ w.B := by
    rw [hw.B_eq, hell]
    have h1 : (Rpub : ℝ) ≤ (2 : ℝ) ^ scaleBits (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
    exact_mod_cast h1
  have hB1 : 1 ≤ w.B := by rw [hw.B_eq]; exact Nat.one_le_two_pow
  have h2R : (2 : ℝ) ≤ Rpub := by exact_mod_cast hR2
  have hqual_le : w.quality ≤ 2 ^ (cutDegree a_hier * w.ell) := by
    have h1 : cutQuality (Rpub : ℝ) a_hier ≤ dyadicScale (Rpub : ℝ) ^ cutDegree a_hier :=
      cutQuality_pow h2R a_hier
    rw [← hw.quality_eq] at h1
    have h2 : (dyadicScale (Rpub : ℝ) : ℝ) ^ cutDegree a_hier =
        ((2 ^ (cutDegree a_hier * w.ell) : ℕ) : ℝ) := by
      unfold dyadicScale
      rw [← hell, ← pow_mul, mul_comm w.ell]
      push_cast; rfl
    rw [h2] at h1
    exact_mod_cast h1
  have hov_le : w.overlap ≤ 2 ^ (cutDegree a_hier * w.ell) := by
    have h1 : (cutOverlap (Rpub : ℝ) : ℝ) ≤ dyadicScale (Rpub : ℝ) ^ cutDegree a_hier :=
      cutOverlap_pow h2R a_hier
    rw [← hw.overlap_eq] at h1
    have h2 : (dyadicScale (Rpub : ℝ) : ℝ) ^ cutDegree a_hier =
        ((2 ^ (cutDegree a_hier * w.ell) : ℕ) : ℝ) := by
      unfold dyadicScale
      rw [← hell, ← pow_mul, mul_comm w.ell]
      push_cast; rfl
    rw [h2] at h1
    exact_mod_cast h1
  have hLden : ci.Lden ≤ w.B ^ 2 := by
    have hU : ci.net.U ≤ w.B := (show ci.net.U ≤ Rpub by omega).trans hR_le_B
    exact ci.Lden_le.trans (Nat.pow_le_pow_left hU 2)
  have hLnum : ci.Lnum ≤ w.B ^ 3 := by
    have h1 : (ci.Lnum : ℝ) / ci.Lden ≤ Rpub := hRcurv
    have h2 : (ci.Lnum : ℝ) ≤ (Rpub : ℝ) * ci.Lden :=
      (div_le_iff₀ (by exact_mod_cast ci.Lden_pos)).mp h1
    have h3 : ci.Lnum ≤ Rpub * ci.Lden := by exact_mod_cast h2
    calc ci.Lnum ≤ Rpub * ci.Lden := h3
      _ ≤ w.B * w.B ^ 2 := Nat.mul_le_mul hR_le_B hLden
      _ = w.B ^ 3 := by ring
  have hJ : ci.J ≤ ci.net.m := by
    have hcard := Fintype.card_le_of_surjective ci.group ci.onto
    simpa only [Fintype.card_fin] using hcard
  have hk_le : ci.arity ≤ ci.net.m := by
    unfold CoreInstance.arity Formalgo.Algorithms.BlockConvexFlow.Word.blockArity
    refine max_le hm ?_
    refine Finset.sup_le fun B _ => ?_
    calc (Formalgo.Algorithms.BlockConvexFlow.Word.members ci.block B).card
        ≤ Fintype.card (Fin ci.J) := Finset.card_le_univ _
      _ = ci.J := Fintype.card_fin _
      _ ≤ ci.net.m := hJ
  have hIn : (ci.inst.joinWith ci.net.startFlow num).n ≤ ci.net.n :=
    ci.inst.G.joinedWith_size num hm
  have hcuts_pow : cutsLen ≤ 2 ^ ((cutDegree a_hier + 1) * w.ell) := by
    have hnm : (ci.inst.joinWith ci.net.startFlow num).n +
        (ci.inst.joinWith ci.net.startFlow num).m ≤ w.B :=
      (show _ ≤ Rpub by change _ + ci.net.m ≤ Rpub; omega).trans hR_le_B
    calc cutsLen ≤ cutOverlap (Rpub : ℝ) *
          ((ci.inst.joinWith ci.net.startFlow num).n +
            (ci.inst.joinWith ci.net.startFlow num).m) := hcuts
      _ = w.overlap * ((ci.inst.joinWith ci.net.startFlow num).n +
            (ci.inst.joinWith ci.net.startFlow num).m) := by rw [hw.overlap_eq]
      _ ≤ 2 ^ (cutDegree a_hier * w.ell) * 2 ^ w.ell :=
          Nat.mul_le_mul hov_le (hw.B_eq ▸ hnm)
      _ = 2 ^ ((cutDegree a_hier + 1) * w.ell) := by
          rw [← pow_add]; congr 1; ring
  set E := (A_setup + 10) * (cutDegree a_hier + 1) * (w.ell + 1) with hEdef
  have hpow : ∀ t, t ≤ E → 2 ^ t ≤ 2 ^ E := fun t ht => Nat.pow_le_pow_right (by norm_num) ht
  have h10_le : 10 * (cutDegree a_hier + 1) * (w.ell + 1) ≤ E :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h10w : 10 * (w.ell + 1) ≤ E :=
    le_trans (by
      have := Nat.mul_le_mul_left 10 (show 1 ≤ cutDegree a_hier + 1 by omega)
      simpa using Nat.mul_le_mul_right (w.ell + 1) this) h10_le
  have hle_E : ∀ x : ℕ, x ≤ w.B → x ≤ 2 ^ E := fun x hx =>
    hx.trans (hw.B_eq ▸ hpow w.ell (by omega))
  have hB3 : w.B ^ 3 ≤ 2 ^ E := by
    rw [hw.B_eq, ← pow_mul]
    exact hpow (w.ell * 3) (by omega)
  have hfl : w.floorScale ≤ 2 ^ E := by
    rw [hw.floorScale_eq]
    exact hpow (A_setup * (cutDegree a_hier + 1) * w.ell)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega))
  have hcd_le : (cutDegree a_hier + 1) * w.ell ≤ E := by
    have h1 : 1 * (cutDegree a_hier + 1) * w.ell ≤ E :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    simpa using h1
  have hleft_le : left ≤ 2 ^ E := by
    have h3 : w.ell + 1 ≤ 2 ^ w.ell := by
      induction w.ell with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have h1 : 169 * w.ell ≤ 2 ^ (10 * (w.ell + 1)) := by
      calc 169 * w.ell ≤ 1024 * (w.ell + 1) := by omega
        _ = 2 ^ 10 * (w.ell + 1) := by norm_num
        _ ≤ 2 ^ 10 * 2 ^ w.ell := Nat.mul_le_mul_left _ h3
        _ = 2 ^ (10 + w.ell) := (pow_add 2 10 w.ell).symm
        _ ≤ 2 ^ (10 * (w.ell + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (hleft.trans h1).trans (hpow _ h10w)
  have hsum :
      w.B + w.floorScale + ci.net.m + ci.J + ci.K + cutsLen + left + w.quality + w.overlap +
        ci.arity + ci.Lnum + ci.Lden + ci.net.eps + ci.net.U ≤ 2 ^ (E + 4) := by
    have h1 : w.B ≤ 2 ^ E := hle_E w.B le_rfl
    have h2 : ci.net.m ≤ 2 ^ E := hle_E ci.net.m ((show ci.net.m ≤ Rpub by omega).trans hR_le_B)
    have h3 : ci.J ≤ 2 ^ E := hle_E ci.J ((hJ.trans (by omega : ci.net.m ≤ Rpub)).trans hR_le_B)
    have h4 : ci.K ≤ 2 ^ E := hle_E ci.K ((show ci.K ≤ Rpub by omega).trans hR_le_B)
    have h5 : cutsLen ≤ 2 ^ E := hcuts_pow.trans (hpow _ hcd_le)
    have h6 : w.quality ≤ 2 ^ E :=
      hqual_le.trans (hpow _ ((Nat.mul_le_mul_right _ (by omega)).trans hcd_le))
    have h7 : w.overlap ≤ 2 ^ E :=
      hov_le.trans (hpow _ ((Nat.mul_le_mul_right _ (by omega)).trans hcd_le))
    have h8 : ci.arity ≤ 2 ^ E := hle_E ci.arity ((hk_le.trans (by omega)).trans hR_le_B)
    have h9 : ci.Lnum ≤ 2 ^ E := hLnum.trans hB3
    have h10 : ci.Lden ≤ 2 ^ E := hLden.trans (le_trans (Nat.pow_le_pow_right hB1 (by norm_num)) hB3)
    have h11 : ci.net.eps ≤ 2 ^ E :=
      hle_E ci.net.eps ((ci.valid.eps_le.trans (by omega : ci.net.U ≤ Rpub)).trans hR_le_B)
    have h12 : ci.net.U ≤ 2 ^ E := hle_E ci.net.U ((show ci.net.U ≤ Rpub by omega).trans hR_le_B)
    have h16 : 2 ^ (E + 4) = 16 * 2 ^ E := by rw [pow_add]; ring
    omega
  have hsz : (mkParamsInput' cfg cutsLen left).size ≤ E + 6 := by
    unfold Params.Input.size
    simp only [mkParamsInput', Params.Input.B, Params.Input.m, Params.Input.J, Params.Input.K,
      Params.Input.cuts, Params.Input.left, Params.Input.quality, Params.Input.overlap,
      Params.Input.k, Params.Input.L, Params.Input.eps, Params.Input.floorScale, hps]
    have := nat_size_le_of_le_pow hsum
    omega
  have hE_le : E + 6 ≤ 20 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) := by
    have h1 : E ≤ 1 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) := by
      rw [hEdef]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 100 ≤ 1 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) := by
      have ha : 100 ≤ 1 * (A_setup + 100) := by omega
      have hb : 100 * 1 ≤ 1 * (A_setup + 100) * (cutDegree a_hier + 1) :=
        Nat.mul_le_mul ha (by omega)
      have hc : 100 * 1 * 1 ≤ 1 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) :=
        Nat.mul_le_mul hb (by omega)
      omega
    have h3 : 20 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) =
        20 * (1 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1)) := by ring
    omega
  omega

theorem ci_blockWidth {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) :
    BlockWidth (ci.inst.joinWith ci.net.startFlow num) ci.arity := by
  refine ⟨le_max_left _ _, fun b => ?_⟩
  change (Finset.univ.filter fun j : Fin ci.J => ci.block j = b).card ≤
    max 1 (Finset.univ.sup fun B => (Formalgo.Algorithms.BlockConvexFlow.Word.members ci.block B).card)
  exact (Finset.le_sup (f := fun B =>
    (Formalgo.Algorithms.BlockConvexFlow.Word.members ci.block B).card) (Finset.mem_univ b)).trans
    (le_max_right _ _)

theorem ci_arity_le_m {Store : Type} (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) :
    ci.arity ≤ (ci.inst.joinWith ci.net.startFlow num).m := by
  have hJ : ci.J ≤ ci.net.m := by
    have hcard := Fintype.card_le_of_surjective ci.group ci.onto
    simpa only [Fintype.card_fin] using hcard
  change max 1 (Finset.univ.sup fun B =>
    (Formalgo.Algorithms.BlockConvexFlow.Word.members ci.block B).card) ≤ ci.net.m
  refine max_le hm (Finset.sup_le fun B _ => ?_)
  calc (Formalgo.Algorithms.BlockConvexFlow.Word.members ci.block B).card
      ≤ Fintype.card (Fin ci.J) := Finset.card_le_univ _
    _ = ci.J := Fintype.card_fin _
    _ ≤ ci.net.m := hJ

/-- `Setup.Represents call sWords` holds on every valid call built by `mkSetupWords'`. -/
theorem setup_represents {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {static : Exit.Static} {params : Exit.Params}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {C_price : ℕ} {c : BlockCursor (ci.inst.joinWith ci.net.startFlow num)}
    {q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J}
    (hLive : BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c)
    (hTrim : BlockFlow.Word.TrimReady (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c q)
    (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hgood : CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      (Tape.Installed.familyCuts (some f)) (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
    (hnodup : ∀ j : Fin f.count,
      (Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) j.val).Nodup)
    (xs : List ℕ) (i : ℕ) (pOut : Params.Output) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    let τ := certTau d.L ci.net.U
    let S := pointGrid (ci.toParsed Rpub) w
    let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price S hLive hTrim (Tape.Installed.familyCuts (some f)) hgood
    let st := Loop.sourceState base static params w.ell S cfg ci.store { c with point := q } xs i
    Setup.Represents call (mkSetupWords' st (Impl.Hierarchy.DriverWords.familyWords f) pOut) := by
  intro I d τ S call st
  have hS_pos : 0 < S := by
    unfold S pointGrid
    have hU : 0 < (ci.toParsed Rpub).U := by
      change 0 < ci.net.U
      exact_mod_cast ci.valid.U_pos
    have hB : 0 < w.B := by rw [hw.B_eq]; exact Nat.two_pow_pos _
    positivity
  have hpr_read : ∀ idx : Fin (I.m + (I.m + I.J)),
      Coordinates.read (StageWords.encodePoint q).1 idx.val = primalRead q idx := fun idx => by
    change (List.ofFn (primalRead q))[idx.val]?.getD 0 = primalRead q idx
    rw [List.getElem?_ofFn, dif_pos idx.isLt, Option.getD_some]
  have hpc_read : ∀ idx : Fin (I.n + (I.m + I.J)),
      Coordinates.read (StageWords.encodePoint q).2 idx.val = priceRead q idx := fun idx => by
    change (List.ofFn (priceRead q))[idx.val]?.getD (0, 0) = priceRead q idx
    rw [List.getElem?_ofFn, dif_pos idx.isLt, Option.getD_some]
  have hn_eq : cfg.setupStatic.1.1 = I.n := congrArg Prod.fst hcfg.static_dims
  have hm_eq : cfg.setupStatic.1.2.1 = I.m := congrArg (fun z => z.2.1) hcfg.static_dims
  have hJ_eq : cfg.setupStatic.1.2.2.1 = I.J := congrArg (fun z => z.2.2.1) hcfg.static_dims
  have hstage_tau := hLive.stage.1
  have hstage_c := hLive.stage.2
  have hflow : ∀ e : Fin I.m,
      call.t.X (.inl e) =
        (((List.range cfg.setupStatic.1.2.1).map
            (Coordinates.read (StageWords.encodePoint q).1)).getD e.val 0 : ℝ) / S := by
    intro e
    have he : e.val < cfg.setupStatic.1.2.1 := by rw [hm_eq]; exact e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he,
      Option.map_some, Option.getD_some]
    have h1 := hpr_read (Fin.castAdd (I.m + I.J) e)
    rw [Fin.val_castAdd, primalRead, Fin.addCases_left] at h1
    change ((q.flow[e.val] : ℕ) : ℝ) / S = _
    rw [h1]
  have hslack : ∀ e : Fin I.m,
      call.t.X (.inr (.inl e)) =
        (((List.range cfg.setupStatic.1.2.1).map
            (fun i => Coordinates.read (StageWords.encodePoint q).1
              (cfg.setupStatic.1.2.1 + i))).getD e.val 0 : ℝ) / S := by
    intro e
    have he : e.val < cfg.setupStatic.1.2.1 := by rw [hm_eq]; exact e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he,
      Option.map_some, Option.getD_some, hm_eq]
    have h1 := hpr_read (Fin.natAdd I.m (Fin.castAdd I.J e))
    rw [Fin.val_natAdd, Fin.val_castAdd, primalRead, Fin.addCases_right, Fin.addCases_left] at h1
    change ((q.slack[e.val] : ℕ) : ℝ) / S = _
    rw [h1]
  have hload : ∀ j : Fin I.J,
      call.t.X (.inr (.inr j)) =
        (((List.range cfg.setupStatic.1.2.2.1).map
            (fun j => Coordinates.read (StageWords.encodePoint q).1
              (2 * cfg.setupStatic.1.2.1 + j))).getD j.val 0 : ℝ) / S := by
    intro j
    have hj : j.val < cfg.setupStatic.1.2.2.1 := by rw [hJ_eq]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, hm_eq]
    have h1 := hpr_read (Fin.natAdd I.m (Fin.natAdd I.m j))
    have hidx : (Fin.natAdd I.m (Fin.natAdd I.m j)).val = 2 * I.m + j.val := by simp; omega
    rw [hidx, primalRead, Fin.addCases_right, Fin.addCases_right] at h1
    change ((q.load[j.val] : ℕ) : ℝ) / S = _
    rw [h1]
  have hyBal : ∀ v : Fin I.n,
      call.s.y (.inl v) =
        value S (((List.range cfg.setupStatic.1.1).map
          (Coordinates.read (StageWords.encodePoint q).2)).getD v.val default) := by
    intro v
    have hv : v.val < cfg.setupStatic.1.1 := by rw [hn_eq]; exact v.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
      Option.map_some, Option.getD_some]
    have h1 := hpc_read (Fin.castAdd (I.m + I.J) v)
    rw [Fin.val_castAdd, priceRead, Fin.addCases_left] at h1
    change value S (q.yBal[v.val]) = _
    rw [h1]
  have hyCap : ∀ e : Fin I.m,
      call.s.y (.inr (.inl e)) =
        value S (((List.range cfg.setupStatic.1.2.1).map
          (fun i => Coordinates.read (StageWords.encodePoint q).2
            (cfg.setupStatic.1.1 + i))).getD e.val default) := by
    intro e
    have he : e.val < cfg.setupStatic.1.2.1 := by rw [hm_eq]; exact e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he,
      Option.map_some, Option.getD_some, hn_eq]
    have h1 := hpc_read (Fin.natAdd I.n (Fin.castAdd I.J e))
    rw [Fin.val_natAdd, Fin.val_castAdd, priceRead, Fin.addCases_right, Fin.addCases_left] at h1
    change value S (q.yCap[e.val]) = _
    rw [h1]
  have hyLoad : ∀ j : Fin I.J,
      call.s.y (.inr (.inr j)) =
        value S (((List.range cfg.setupStatic.1.2.2.1).map
          (fun j => Coordinates.read (StageWords.encodePoint q).2
            (cfg.setupStatic.1.1 + cfg.setupStatic.1.2.1 + j))).getD j.val default) := by
    intro j
    have hj : j.val < cfg.setupStatic.1.2.2.1 := by rw [hJ_eq]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, hn_eq, hm_eq]
    have h1 := hpc_read (Fin.natAdd I.n (Fin.natAdd I.m j))
    have hidx : (Fin.natAdd I.n (Fin.natAdd I.m j)).val = I.n + I.m + j.val := by simp; omega
    rw [hidx, priceRead, Fin.addCases_right, Fin.addCases_right] at h1
    change value S (q.yLoad[j.val]) = _
    rw [h1]
  let penFlow := List.ofFn (fun e : Fin I.m => StageWords.encodeFraction (c.stage.flow[e.val]'(e.isLt)))
  let penSlack := List.ofFn (fun e : Fin I.m => StageWords.encodeFraction (c.stage.slack[e.val]'(e.isLt)))
  let penLoad := List.ofFn (fun j : Fin I.J => StageWords.encodeFraction (c.stage.load[j.val]'(j.isLt)))
  let pen := penFlow ++ penSlack ++ penLoad
  have hlin : ∀ a : I.Coord, 0 < (pen.getD (numC I a).val (0, 0)).2 ∧
      ((scheduleAt d τ).stage c.phase).c a = Setup.frac (pen.getD (numC I a).val (0, 0)) := by
    intro a
    rw [← hstage_c a]
    rcases a with e | (e | j)
    · have he : (numC I (.inl e)).val = e.val := rfl
      have hget : pen.getD e.val (0, 0) = StageWords.encodeFraction (c.stage.flow[e.val]'(e.isLt)) := by
        rw [List.getD_eq_getElem?_getD]
        change (penFlow ++ penSlack ++ penLoad)[e.val]?.getD (0, 0) = _
        rw [List.getElem?_append_left (by simp [penFlow, penSlack]; omega),
          List.getElem?_append_left (by simp [penFlow])]
        simp [penFlow, e.isLt]
      rw [he, hget]
      exact ⟨(c.stage.flow[e.val]'(e.isLt)).den_pos, rfl⟩
    · have he : (numC I (.inr (.inl e))).val = I.m + e.val := rfl
      have hget : pen.getD (I.m + e.val) (0, 0) =
          StageWords.encodeFraction (c.stage.slack[e.val]'(e.isLt)) := by
        rw [List.getD_eq_getElem?_getD]
        change (penFlow ++ penSlack ++ penLoad)[I.m + e.val]?.getD (0, 0) = _
        rw [List.getElem?_append_left (by simp [penFlow, penSlack]),
          List.getElem?_append_right (by simp [penFlow])]
        have hlen : penFlow.length = I.m := List.length_ofFn
        rw [hlen, Nat.add_sub_cancel_left]
        simp [penSlack, e.isLt]
      rw [he, hget]
      exact ⟨(c.stage.slack[e.val]'(e.isLt)).den_pos, rfl⟩
    · have hj : (numC I (.inr (.inr j))).val = I.m + (I.m + j.val) := rfl
      have hget : pen.getD (I.m + (I.m + j.val)) (0, 0) =
          StageWords.encodeFraction (c.stage.load[j.val]'(j.isLt)) := by
        rw [List.getD_eq_getElem?_getD]
        change (penFlow ++ penSlack ++ penLoad)[I.m + (I.m + j.val)]?.getD (0, 0) = _
        rw [List.getElem?_append_right (by simp [penFlow, penSlack])]
        have hlen : (penFlow ++ penSlack).length = I.m + I.m := by simp [penFlow, penSlack]
        rw [hlen, show I.m + (I.m + j.val) - (I.m + I.m) = j.val by omega]
        simp [penLoad, j.isLt]
      rw [hj, hget]
      exact ⟨(c.stage.load[j.val]'(j.isLt)).den_pos, rfl⟩
  refine
    { dims := hcfg.static_dims
      ends := hcfg.static_ends
      blocks := hcfg.static_blocks
      inc_length := hcfg.static_inc_length
      inc := hcfg.static_inc
      denom_pos := hcfg.static_denom_pos
      coeff := hcfg.static_coeff
      demand := hcfg.static_demand
      cap := hcfg.static_cap
      grid_pos := hS_pos
      lengths := by
        simp only [mkSetupWords', Setup.Words.point, List.length_map, List.length_range]
        exact ⟨hm_eq, hm_eq, hJ_eq, hn_eq, hm_eq, hJ_eq⟩
      flow := hflow
      slack := hslack
      load := hload
      yBal := hyBal
      yCap := hyCap
      yLoad := hyLoad
      tau := ⟨c.stage.tau.den_pos, hstage_tau.symm⟩
      linear_length := by
        change pen.length = I.m + (I.m + I.J)
        simp [pen, penFlow, penSlack, penLoad]
      linear := hlin
      cuts_length := by
        have hcuts_def : call.cuts = Tape.Installed.familyCuts (some f) := rfl
        rw [hcuts_def]
        simp [mkSetupWords', Setup.Words.cuts, Impl.Hierarchy.DriverWords.familyWords,
          Segments.encode, Tape.Installed.familyCuts]
      cuts := fun j => by
        have hcuts_def : call.cuts = Tape.Installed.familyCuts (some f) := rfl
        have hlen : call.cuts.length = f.count := by
          rw [hcuts_def]
          simp [Tape.Installed.familyCuts]
        have hj : j.val < f.count := hlen ▸ j.isLt
        have hslice : Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) j.val =
            (Buckets.row f.rows ⟨j.val, hj⟩).map Fin.val := by
          unfold Impl.Hierarchy.DriverWords.familyWords
          rw [Segments.slice_encode (by simp [hj])]
          simp
        refine ⟨hnodup ⟨j.val, hj⟩, fun v hv => ?_, fun v => ?_⟩
        · change v ∈ Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) j.val at hv
          rw [hslice] at hv
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
          exact u.isLt
        · change v.val ∈ Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) j.val ↔ _
          rw [hslice, List.mem_map]
          have hget : call.cuts.get j = (Buckets.row f.rows ⟨j.val, hj⟩).toFinset := by
            simp only [List.get_eq_getElem, hcuts_def, Tape.Installed.familyCuts,
              List.getElem_map, Vector.getElem_toList, Buckets.row]
          rw [hget]
          constructor
          · rintro ⟨u, hu, huv⟩
            have hvu : v = u := Fin.ext huv.symm
            subst hvu
            exact List.mem_toFinset.mpr hu
          · intro hv
            exact ⟨v, List.mem_toFinset.mp hv, rfl⟩ }

end BlockFlow.Word.Program.RefineRegion.SetupValid
