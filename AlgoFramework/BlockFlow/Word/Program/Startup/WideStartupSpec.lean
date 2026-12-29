import BlockFlow.Word.Program.Startup.WideStartupRegion
import BlockFlow.Word.Program.Startup.CheckPrep
import BlockFlow.Word.Controller

/-! # Correctness specification of Stage 1 `wideStartup`

Proves every mathematical conjunct of `Startup.wideStartup_spec`:
- exact equality with `StageRegion.Loop.sourceState`,
- `BlockLayout base S`,
- every field of `CfgValid` (packaged as `CfgBundle`),
- `Exit.Fixed`, `ExitStaticMatch` with `wideCheckPrep`, `collapse = List.range I.n`,
- `∀ C_price, Live d τ C_price S c0` via `Controller.first_live`,
- `StageWordsBounded c0.stage (2 ^ (20 * w.ell + 20))`,
- `(scheduleAt d τ).rank c0.phase c0.left = w.fuel` via `Controller.first_rank`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.WideStartupSpec

open Engine Engine.Library Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Start BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.StartupImpl.Collapse
open BlockFlow.Word.Program.StartupImpl.Tables
open BlockFlow.Word.Program.StartupImpl.ExitBuild
open BlockFlow.Word.Program.StartupImpl.CheckPrep
open BlockFlow.Word.Program.StartupImpl.WideStartup

/-! ## 1. `loadRawBuild` exactness & bounds -/

private theorem read_nat_set (xs : List ℕ) (i j v : ℕ) (hi : i < xs.length) :
    Coordinates.read (xs.set i v) j = if j = i then v else Coordinates.read xs j := by
  unfold Coordinates.read
  by_cases h : j = i
  · subst h; rw [if_pos rfl, List.getElem?_set_self hi]; rfl
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

private theorem read_nat_rep0 (n i : ℕ) : Coordinates.read (List.replicate n 0) i = 0 := by
  unfold Coordinates.read
  by_cases h : i < n <;> simp [h]

theorem loadRawBuild_spec {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ) :
    let lr := loadRawBuild (ci.toParsed Rpub)
    lr.length = ci.J ∧
    (∀ j : Fin ci.J,
      Coordinates.read lr j.val =
        ∑ e ∈ Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j),
          ci.coeff e * shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val)) ∧
    (∀ j : Fin ci.J, 0 < Coordinates.read lr j.val) ∧
    (∀ j : Fin ci.J, Coordinates.read lr j.val ≤ ci.net.m * (ci.net.U ^ 2 * (2 * ci.net.U ^ 2))) := by
  set x := ci.toParsed Rpub
  have hfold : ∀ r ≤ ci.net.m,
      let acc := (List.range r).foldl (loadRawStep x) (List.replicate ci.J 0)
      acc.length = ci.J ∧
      ∀ j : Fin ci.J,
        Coordinates.read acc j.val =
          ∑ e ∈ Finset.univ.filter (fun e : Fin ci.net.m => e.val < r ∧ ci.group e = j),
            ci.coeff e * shiftedStartNum (Coordinates.read x.edges e.val) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun j => by simp [read_nat_rep0]⟩
    | succ r ih =>
      intro hr
      obtain ⟨hlen, hsum⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (loadRawStep x) (List.replicate ci.J 0)
      have hr' : r < ci.net.m := by omega
      let er : Fin ci.net.m := ⟨r, hr'⟩
      have hread_er : Coordinates.read x.edges r =
          (((ci.net.tail er).val, (ci.net.head er).val),
           (((ci.net.lower er).toNat, (-ci.net.lower er).toNat),
            ((ci.net.upper er).toNat, (-ci.net.upper er).toNat),
            ((ci.net.start er).toNat, (-ci.net.start er).toNat)),
           (ci.group er).val, ci.coeff er) := by
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp only [x, CoreInstance.toParsed, ParsedCore.edges, List.length_ofFn]; exact hr')]
        simp [x, CoreInstance.toParsed, ParsedCore.edges, er]
      have hgrp_er : (Coordinates.read x.edges r).2.2.1 = (ci.group er).val := by rw [hread_er]
      have hcoeff_er : (Coordinates.read x.edges r).2.2.2 = ci.coeff er := by rw [hread_er]
      unfold loadRawStep; dsimp only
      have hlt : (Coordinates.read x.edges r).2.2.1 < x.J := by
        rw [hgrp_er]; exact (ci.group er).isLt
      rw [if_pos hlt]
      refine ⟨by simp [hlen], fun j => ?_⟩
      rw [read_nat_set acc _ j.val _ (by rw [hlen, hgrp_er]; exact (ci.group er).isLt)]
      rw [hgrp_er, hcoeff_er]
      have hfilt : Finset.univ.filter (fun e : Fin ci.net.m => e.val < r + 1 ∧ ci.group e = j) =
          if ci.group er = j then
            insert er (Finset.univ.filter (fun e : Fin ci.net.m => e.val < r ∧ ci.group e = j))
          else
            Finset.univ.filter (fun e : Fin ci.net.m => e.val < r ∧ ci.group e = j) := by
        split_ifs with hgj
        · ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨he1, he2⟩
            by_cases hre : e = er
            · exact Or.inl hre
            · right; have : e.val ≠ r := fun h => hre (Fin.ext h); exact ⟨by omega, he2⟩
          · rintro (rfl | ⟨he1, he2⟩)
            · exact ⟨Nat.lt_succ_self _, hgj⟩
            · exact ⟨by omega, he2⟩
        · ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨he1, he2⟩
            have hne : e ≠ er := fun h => hgj (h ▸ he2)
            have : e.val ≠ r := fun h => hne (Fin.ext h)
            exact ⟨by omega, he2⟩
          · intro ⟨he1, he2⟩; exact ⟨by omega, he2⟩
      rw [hfilt]
      by_cases hje : j.val = (ci.group er).val
      · have hje' : ci.group er = j := Fin.ext hje.symm
        rw [if_pos hje, if_pos hje', Finset.sum_insert (by simp [er]), ← hje', hsum (ci.group er), add_comm]
      · have hje' : ci.group er ≠ j := fun h => hje (congrArg Fin.val h).symm
        rw [if_neg hje, if_neg hje', hsum j]
  obtain ⟨hlen, hsum0⟩ := hfold ci.net.m le_rfl
  have hsum : ∀ j : Fin ci.J,
      Coordinates.read (loadRawBuild x) j.val =
        ∑ e ∈ Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j),
          ci.coeff e * shiftedStartNum (Coordinates.read x.edges e.val) := by
    intro j
    have h := hsum0 j
    have heq : Finset.univ.filter (fun e : Fin ci.net.m => e.val < ci.net.m ∧ ci.group e = j) =
        Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j) := by
      ext e; simp [e.isLt]
    rw [heq] at h
    exact h
  refine ⟨hlen, hsum, fun j => ?_, fun j => ?_⟩
  · obtain ⟨e0, he0⟩ := ci.onto j
    have hmem : e0 ∈ Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0⟩
    have hpos_e0 : 0 < ci.coeff e0 * shiftedStartNum (Coordinates.read x.edges e0.val) := by
      have h1 : 0 < ci.coeff e0 := ci.coeff_pos e0
      have h2 : 0 < shiftedStartNum (Coordinates.read x.edges e0.val) := by
        have hs : (shiftedStartNum (Coordinates.read x.edges e0.val) : ℤ) =
            ci.net.start e0 - ci.net.lower e0 := shiftedStartNum_eq ci Rpub e0
        have hint := (ci.valid.interior e0).1
        omega
      exact Nat.mul_pos h1 h2
    rw [hsum j]
    exact lt_of_lt_of_le hpos_e0
      (Finset.single_le_sum (f := fun e => ci.coeff e * shiftedStartNum (Coordinates.read x.edges e.val))
        (fun _ _ => Nat.zero_le _) hmem)
  · rw [hsum j]
    have hterm : ∀ e : Fin ci.net.m,
        ci.coeff e * shiftedStartNum (Coordinates.read x.edges e.val) ≤
          ci.net.U ^ 2 * (2 * ci.net.U ^ 2) := by
      intro e
      apply Nat.mul_le_mul (ci.coeff_le e)
      have hs : (shiftedStartNum (Coordinates.read x.edges e.val) : ℤ) =
          ci.net.start e - ci.net.lower e := shiftedStartNum_eq ci Rpub e
      have hlo := (ci.valid.interior e).1
      have hhi := (ci.valid.interior e).2
      have hlo_b := ci.valid.lower_small e
      have hhi_b := ci.valid.upper_small e
      have h1 : ci.net.upper e ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) :=
        Int.le_natAbs.trans (by exact_mod_cast hhi_b)
      have h2 : -((ci.net.U ^ 2 : ℕ) : ℤ) ≤ ci.net.lower e := by
        have : ((ci.net.lower e).natAbs : ℤ) ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlo_b
        omega
      have h3 : (shiftedStartNum (Coordinates.read x.edges e.val) : ℤ) ≤
          ((2 * ci.net.U ^ 2 : ℕ) : ℤ) := by push_cast at h1 h2 ⊢; omega
      exact_mod_cast h3
    calc ∑ e ∈ Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j),
          ci.coeff e * shiftedStartNum (Coordinates.read x.edges e.val)
        ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j),
          (ci.net.U ^ 2 * (2 * ci.net.U ^ 2)) := Finset.sum_le_sum fun e _ => hterm e
      _ = (Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j)).card *
          (ci.net.U ^ 2 * (2 * ci.net.U ^ 2)) := by simp
      _ ≤ ci.net.m * (ci.net.U ^ 2 * (2 * ci.net.U ^ 2)) := by
          apply Nat.mul_le_mul_right
          calc (Finset.univ.filter (fun e : Fin ci.net.m => ci.group e = j)).card
              ≤ (Finset.univ : Finset (Fin ci.net.m)).card := Finset.card_filter_le _ _
            _ = ci.net.m := by simp

theorem loadRawBuild_val {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (j : Fin ci.J) :
    ((Coordinates.read (loadRawBuild (ci.toParsed Rpub)) j.val : ℕ) : ℝ) / ((ci.net.U : ℝ) ^ 2) =
      (ci.inst.joinWith ci.net.startFlow num).load ci.net.startFlow j := by
  rw [(loadRawBuild_spec ci Rpub).2.1 j]
  unfold BlockInstance.load
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have hs := shiftedStartNum_eq ci Rpub e
  have hsR : (shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℝ) =
      (ci.net.start e : ℝ) - (ci.net.lower e : ℝ) := by exact_mod_cast hs
  rw [hsR]
  have hUpos : (0 : ℝ) < ci.net.U := ci.valid.U_pos
  change ((ci.coeff e : ℝ) * ((ci.net.start e : ℝ) - ci.net.lower e)) / (ci.net.U : ℝ) ^ 2 =
    ((ci.coeff e : ℝ) / ci.net.U) * ((ci.net.start e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U)
  field_simp [hUpos.ne']

/-! ## 2. Bucket flatten equality for `Trim.sourceStatic base` -/

private theorem bucket_flatten_eq (K N : ℕ) (keys : List ℕ)
    (hkeys : ∀ i < N, Coordinates.read keys i < K) :
    (bucketBuild (K, N, keys)).2.2 =
      (List.ofFn fun b : Fin K =>
        (List.range N).filter (fun i => decide (Coordinates.read keys i = b.val))).flatten := by
  obtain ⟨hcntL, hoffL, hflatL, hbkt⟩ := bucketBuild_spec K N keys hkeys
  set bkt := bucketBuild (K, N, keys)
  -- Show by induction on `r ≤ K` that `bkt.2.2.take (∑ b' < r, cnt[b'])` equals the flatten of the first `r` buckets
  have htake : ∀ r ≤ K,
      bkt.2.2.take (∑ b' ∈ Finset.range r, Coordinates.read bkt.1 b') =
        ((List.range r).map fun b =>
          (List.range N).filter (fun i => decide (Coordinates.read keys i = b))).flatten := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr' : r < K := by omega
      obtain ⟨hbcnt, hboff, hbmap⟩ := hbkt r hr'
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, ← ih (by omega)]
      set off := ∑ b' ∈ Finset.range r, Coordinates.read bkt.1 b'
      set cnt := Coordinates.read bkt.1 r
      have htot_le : off + cnt ≤ N := by
        have hsum_eq : ∑ b' ∈ Finset.range (r + 1), Coordinates.read bkt.1 b' = off + cnt :=
          Finset.sum_range_succ _ _
        -- `off + cnt ≤ ∑ b' < K, cnt[b'] = N`
        have hsumK : ∑ b' ∈ Finset.range K, Coordinates.read bkt.1 b' = N := by
          have hcard : ∑ b' ∈ Finset.range K,
              ((List.range N).filter (fun i => decide (Coordinates.read keys i = b'))).length =
              N := by
            have hbi : ∀ b' ∈ Finset.range K,
                ((List.range N).filter (fun i => decide (Coordinates.read keys i = b'))).length =
                (Finset.univ.filter (fun i : Fin N => Coordinates.read keys i.val = b')).card := by
              intro b' _
              have hfin : (List.finRange N).map Fin.val = List.range N := by
                apply List.ext_getElem <;> simp
              rw [← hfin, List.filter_map, List.length_map]
              dsimp only [Function.comp_def]
              have hnd : ((List.finRange N).filter (fun i : Fin N => decide (Coordinates.read keys i.val = b'))).Nodup :=
                (List.nodup_finRange N).filter _
              rw [← List.toFinset_card_of_nodup hnd]
              congr 1; ext i; simp
            rw [Finset.sum_congr rfl hbi]
            have hpart := Finset.card_eq_sum_card_fiberwise
              (s := (Finset.univ : Finset (Fin N))) (t := Finset.range K)
              (f := fun i : Fin N => Coordinates.read keys i.val)
              (fun i _ => Finset.mem_range.mpr (hkeys i.val i.isLt))
            simpa using hpart.symm
          rw [← hcard]
          apply Finset.sum_congr rfl
          intro b' hb'
          exact (hbkt b' (Finset.mem_range.mp hb')).1
        rw [← hsum_eq, ← hsumK]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)
      have hlen_bkt : bkt.2.2.length = N := hflatL
      apply List.ext_getElem
      · simp [hlen_bkt, htot_le, Nat.min_eq_left, hbcnt]
        omega
      · intro i hi1 hi2
        rw [List.getElem_take]
        have hi_lt : i < off + cnt := by
          have : i < min (off + cnt) bkt.2.2.length := by simpa using hi1
          omega
        by_cases hio : i < off
        · have hlen1 : (bkt.2.2.take off).length = off := by
            rw [List.length_take, hlen_bkt]; omega
          rw [List.getElem_append_left (by omega), List.getElem_take]
        · have hlen1 : (bkt.2.2.take off).length = off := by
            rw [List.length_take, hlen_bkt]; omega
          have hsub_lt : i - off < cnt := by omega
          have happ : (bkt.2.2.take off ++
              (List.range N).filter (fun j => decide (Coordinates.read keys j = r)))[i]'hi2 =
              ((List.range N).filter (fun j => decide (Coordinates.read keys j = r)))[i - off]'(by rw [← hbcnt]; exact hsub_lt) := by
            rw [List.getElem_append_right (by omega)]
            congr 1; rw [hlen1]
          rw [happ]
          have hmap_eq : ((List.range N).filter (fun j => decide (Coordinates.read keys j = r)))[i - off]'(by rw [← hbcnt]; exact hsub_lt) =
              Coordinates.read bkt.2.2 (off + (i - off)) := by
            have := congrArg (fun l => l[i - off]?) hbmap
            rw [List.getElem?_eq_getElem (by simp [hsub_lt]), List.getElem_map, List.getElem_range,
              List.getElem?_eq_getElem (by rw [← hbcnt]; exact hsub_lt)] at this
            have hval := Option.some.inj this
            rw [hboff] at hval
            exact hval.symm
          rw [hmap_eq]
          have hidx : off + (i - off) = i := by omega
          rw [hidx]
          unfold Coordinates.read
          rw [List.getElem?_eq_getElem (by rw [hlen_bkt]; omega)]
          rfl
  have hsumK : ∑ b' ∈ Finset.range K, Coordinates.read bkt.1 b' = N := by
    have hcard : ∑ b' ∈ Finset.range K,
        ((List.range N).filter (fun i => decide (Coordinates.read keys i = b'))).length = N := by
      have hbi : ∀ b' ∈ Finset.range K,
          ((List.range N).filter (fun i => decide (Coordinates.read keys i = b'))).length =
          (Finset.univ.filter (fun i : Fin N => Coordinates.read keys i.val = b')).card := by
        intro b' _
        have hfin : (List.finRange N).map Fin.val = List.range N := by
          apply List.ext_getElem <;> simp
        rw [← hfin, List.filter_map, List.length_map]
        dsimp only [Function.comp_def]
        have hnd : ((List.finRange N).filter (fun i : Fin N => decide (Coordinates.read keys i.val = b'))).Nodup :=
          (List.nodup_finRange N).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext i; simp
      rw [Finset.sum_congr rfl hbi]
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin N))) (t := Finset.range K)
        (f := fun i : Fin N => Coordinates.read keys i.val)
        (fun i _ => Finset.mem_range.mpr (hkeys i.val i.isLt))
      simpa using hpart.symm
    rw [← hcard]
    apply Finset.sum_congr rfl
    intro b' hb'
    exact (hbkt b' (Finset.mem_range.mp hb')).1
  have h1 := htake K le_rfl
  rw [hsumK, List.take_of_length_le (by rw [hflatL])] at h1
  rw [h1]
  congr 1
  apply List.ext_getElem <;> simp

/-! ## 3. Concrete `base`, `p0`, `st0`, `c0` and `CfgBundle` -/

/-- Exact bundle of all 22 `CfgValid` fields, avoiding circular dependency on `Startup.lean`. -/
structure CfgBundle {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (Rpub : ℕ) (a_hier : ℕ) (w : WideSeeds)
    (base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K)
    (cfg : SolverCfg) : Prop where
  B25 : cfg.B25 = w.B ^ 25
  B10 : cfg.B10 = w.B ^ 10
  reps : cfg.reps = w.reps
  hierControls : cfg.hierControls =
    ((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), w.ell,
      BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom w.ell,
      2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width w.ell (a_hier + 1)),
     Tape.Installed.installedHierarchyBudget d a_hier)
  hierGraph : cfg.hierGraph =
    NaturalIncidence.Endpoint.finiteInput
      (ci.inst.joinWith ci.net.startFlow num).G.tail
      (ci.inst.joinWith ci.net.startFlow num).G.head
  paramsStatic : cfg.paramsStatic =
    ((w.B, ci.net.m, ci.J, ci.K), (w.quality, w.overlap, ci.arity),
     (ci.Lnum, ci.Lden), (ci.net.eps, ci.net.U), w.floorScale)
  readoutStatic : cfg.readoutStatic = StageRegion.Readout.sourceStatic base
  base_tail : base.tail = (ci.inst.joinWith ci.net.startFlow num).G.tail
  base_head : base.head = (ci.inst.joinWith ci.net.startFlow num).G.head
  stepScales : cfg.stepScales =
    ((w.unit, w.Z, 4 * w.unit),
     (w.unit, Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388),
     (w.Z, w.Z), 64 * w.Z ^ 2)
  resScales : cfg.resScales =
    ((w.Z, w.Z), (w.Z ^ 7, w.Z, w.Z), (4 * w.unit, w.Z ^ 4, 4 * w.unit))
  fineScales : cfg.fineScales = ((w.unit, w.Z, 4 * w.unit), w.Z ^ 2)
  static_dims : cfg.setupStatic.1 =
    ((ci.inst.joinWith ci.net.startFlow num).n,
     (ci.inst.joinWith ci.net.startFlow num).m,
     (ci.inst.joinWith ci.net.startFlow num).J,
     (ci.inst.joinWith ci.net.startFlow num).K)
  static_ends : cfg.setupStatic.2.1 = List.ofFn fun e =>
    (((ci.inst.joinWith ci.net.startFlow num).G.tail e).val,
     ((ci.inst.joinWith ci.net.startFlow num).G.head e).val,
     ((ci.inst.joinWith ci.net.startFlow num).group e).val)
  static_blocks : cfg.setupStatic.2.2.1 = List.ofFn fun j =>
    ((ci.inst.joinWith ci.net.startFlow num).block j).val
  static_inc_length : cfg.setupStatic.2.2.2.1.1.length =
    (ci.inst.joinWith ci.net.startFlow num).n
  static_inc : ∀ v : Fin (ci.inst.joinWith ci.net.startFlow num).n,
    (Segments.slice cfg.setupStatic.2.2.2.1 v.val).Nodup ∧
    (∀ e ∈ Segments.slice cfg.setupStatic.2.2.2.1 v.val,
      e < (ci.inst.joinWith ci.net.startFlow num).m) ∧
    ∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      e.val ∈ Segments.slice cfg.setupStatic.2.2.2.1 v.val ↔
        (ci.inst.joinWith ci.net.startFlow num).G.tail e = v ∨
        (ci.inst.joinWith ci.net.startFlow num).G.head e = v
  static_inc_flat_len : cfg.setupStatic.2.2.2.1.2.length ≤
    2 * (ci.inst.joinWith ci.net.startFlow num).m
  static_inc_ends_le : ∀ a ∈ cfg.setupStatic.2.2.2.1.1,
    a ≤ 2 * (ci.inst.joinWith ci.net.startFlow num).m
  static_inc_flat_lt : ∀ e ∈ cfg.setupStatic.2.2.2.1.2,
    e < (ci.inst.joinWith ci.net.startFlow num).m
  static_denom_pos : 0 < cfg.setupStatic.2.2.2.2.1
  static_denom_le : cfg.setupStatic.2.2.2.2.1 ≤ 2 ^ (10 * w.ell + 10)
  static_coeff : cfg.setupStatic.2.2.2.2.2.1.length =
      (ci.inst.joinWith ci.net.startFlow num).m ∧
    ∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      FixedGrid.value cfg.setupStatic.2.2.2.2.1
        (cfg.setupStatic.2.2.2.2.2.1.getD e.val default) =
          (ci.inst.joinWith ci.net.startFlow num).coeff e
  static_coeff_le : ∀ p ∈ cfg.setupStatic.2.2.2.2.2.1,
    p.1 ≤ 2 ^ (10 * w.ell + 10) ∧ p.2 ≤ 2 ^ (10 * w.ell + 10)
  static_demand : cfg.setupStatic.2.2.2.2.2.2.1.length =
      (ci.inst.joinWith ci.net.startFlow num).n ∧
    ∀ v : Fin (ci.inst.joinWith ci.net.startFlow num).n,
      FixedGrid.value cfg.setupStatic.2.2.2.2.1
        (cfg.setupStatic.2.2.2.2.2.2.1.getD v.val default) =
          (ci.inst.joinWith ci.net.startFlow num).shiftedDemand v
  static_demand_le : ∀ p ∈ cfg.setupStatic.2.2.2.2.2.2.1,
    p.1 ≤ 2 ^ (10 * w.ell + 10) ∧ p.2 ≤ 2 ^ (10 * w.ell + 10)
  static_cap : cfg.setupStatic.2.2.2.2.2.2.2.length =
      (ci.inst.joinWith ci.net.startFlow num).m ∧
    ∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      FixedGrid.value cfg.setupStatic.2.2.2.2.1
        (cfg.setupStatic.2.2.2.2.2.2.2.getD e.val default) =
          (ci.inst.joinWith ci.net.startFlow num).cap e
  static_cap_le : ∀ p ∈ cfg.setupStatic.2.2.2.2.2.2.2,
    p.1 ≤ 2 ^ (10 * w.ell + 10) ∧ p.2 ≤ 2 ^ (10 * w.ell + 10)


private theorem mem_set_or_ws {α : Type} (l : List α) (i : ℕ) (x y : α)
    (hy : y ∈ l.set i x) : y ∈ l ∨ y = x := by
  induction l generalizing i with
  | nil => simp at hy
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hy
      rcases hy with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a h)
    | succ j =>
      simp only [List.set_cons_succ, List.mem_cons] at hy
      rcases hy with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih j h with h1 | rfl
        · exact Or.inl (List.mem_cons_of_mem a h1)
        · exact Or.inr rfl

private theorem list_set_sum_le_ws (l : List ℕ) (i : ℕ) :
    (l.set i (Coordinates.read l i + 1)).sum ≤ l.sum + 1 := by
  induction l generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero =>
      have hr : Coordinates.read (a :: rest) 0 = a := rfl
      rw [hr]; simp; omega
    | succ j =>
      have hr : Coordinates.read (a :: rest) (j + 1) = Coordinates.read rest j := rfl
      rw [hr, List.set_cons_succ, List.sum_cons, List.sum_cons]
      have := ih j; omega

private theorem incBuild_entry_bounds (env : IncIn) (hm : 1 ≤ env.2.1) :
    (∀ a ∈ (incBuild env).1, a ≤ 2 * env.2.1) ∧
    (∀ e ∈ (incBuild env).2, e < env.2.1) := by
  have hcntStep : ∀ (c : List ℕ) (r : ℕ), c.length = env.1 →
      (incCountStep env c r).length = env.1 ∧ (incCountStep env c r).sum ≤ c.sum + 2 := by
    intro c r hl
    unfold incCountStep
    dsimp only
    set uv := Coordinates.read env.2.2 r
    set c1 := if uv.1 < env.1 then c.set uv.1 (Coordinates.read c uv.1 + 1) else c
    have hc1 : c1.length = env.1 ∧ c1.sum ≤ c.sum + 1 := by
      dsimp only [c1]; split_ifs
      · exact ⟨by simp [hl], list_set_sum_le_ws c uv.1⟩
      · exact ⟨hl, by omega⟩
    split_ifs
    · exact ⟨by simp [hc1.1], (list_set_sum_le_ws c1 uv.2).trans (by omega)⟩
    · exact ⟨hc1.1, by omega⟩
  have hcnt : ∀ r ≤ env.2.1,
      let c := (List.range r).foldl (incCountStep env) (List.replicate env.1 0)
      c.length = env.1 ∧ c.sum ≤ 2 * r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      obtain ⟨hl, hs⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hl', hs'⟩ := hcntStep _ r hl
      exact ⟨hl', by omega⟩
  obtain ⟨hcL0, hcS0⟩ := hcnt env.2.1 le_rfl
  have hcL : (incCounts env).length = env.1 := hcL0
  have hcS : (incCounts env).sum ≤ 2 * env.2.1 := hcS0
  have hpref : ∀ r ≤ env.1,
      let p := (List.range r).foldl (incPrefixStep (incCounts env))
        (0, List.replicate env.1 0, List.replicate env.1 0)
      p.1 = ((incCounts env).take r).sum ∧ ∀ e ∈ p.2.2, e ≤ p.1 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun e he => ?_⟩
      simp at he
      omega
    | succ r ih =>
      intro hr
      obtain ⟨hs, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set p := (List.range r).foldl (incPrefixStep (incCounts env))
        (0, List.replicate env.1 0, List.replicate env.1 0)
      have hstep : incPrefixStep (incCounts env) p r =
          (p.1 + Coordinates.read (incCounts env) r, p.2.1.set r p.1,
           p.2.2.set r (p.1 + Coordinates.read (incCounts env) r)) := rfl
      rw [hstep]
      have hread : Coordinates.read (incCounts env) r = (incCounts env)[r]'(by rw [hcL]; omega) := by
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by rw [hcL]; omega)]; rfl
      have htake : ((incCounts env).take (r + 1)).sum =
          ((incCounts env).take r).sum + Coordinates.read (incCounts env) r := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hcL]; omega), Option.toList_some,
          List.sum_append, List.sum_singleton, hread]
      refine ⟨by omega, fun e he => ?_⟩
      rcases mem_set_or_ws _ _ _ _ he with h1 | rfl
      · exact (hb e h1).trans (by omega)
      · exact le_rfl
  obtain ⟨hpS, hpB⟩ := hpref env.1 le_rfl
  have htot : (incPrefix env.1 (incCounts env)).1 ≤ 2 * env.2.1 := by
    change ((List.range env.1).foldl (incPrefixStep (incCounts env))
      (0, List.replicate env.1 0, List.replicate env.1 0)).1 ≤ 2 * env.2.1
    rw [hpS, List.take_of_length_le (by rw [hcL])]; exact hcS
  have hends : ∀ a ∈ (incBuild env).1, a ≤ 2 * env.2.1 :=
    fun a ha => (hpB a ha).trans htot
  have hscatStep : ∀ (s : List ℕ × List ℕ) (r : ℕ), r < env.2.1 →
      (∀ e ∈ s.2, e < env.2.1) → ∀ e ∈ (incScatterStep env s r).2, e < env.2.1 := by
    intro s r hr hb
    unfold incScatterStep
    dsimp only
    set uv := Coordinates.read env.2.2 r
    set s1 := if uv.1 < env.1 then
      (s.1.set uv.1 (Coordinates.read s.1 uv.1 + 1), s.2.set (Coordinates.read s.1 uv.1) r)
      else s
    have hs1 : ∀ e ∈ s1.2, e < env.2.1 := by
      dsimp only [s1]; split_ifs
      · intro e he
        rcases mem_set_or_ws _ _ _ _ he with h1 | rfl
        · exact hb e h1
        · exact hr
      · exact hb
    split_ifs
    · intro e he
      rcases mem_set_or_ws _ _ _ _ he with h1 | rfl
      · exact hs1 e h1
      · exact hr
    · exact hs1
  have hscat : ∀ r ≤ env.2.1,
      let s := (List.range r).foldl (incScatterStep env)
        ((incPrefix env.1 (incCounts env)).2.1,
         List.replicate (incPrefix env.1 (incCounts env)).1 0)
      ∀ e ∈ s.2, e < env.2.1 := by
    intro r
    induction r with
    | zero =>
      intro _ _ e he
      rcases List.mem_replicate.mp he with ⟨_, rfl⟩
      omega
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hscatStep _ r (by omega) (ih (by omega))
  exact ⟨hends, hscat env.2.1 le_rfl⟩

private theorem read_parsedEdge {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    (e : Fin ci.net.m) :
    Coordinates.read (ci.toParsed Rpub).edges e.val =
      (((ci.net.tail e).val, (ci.net.head e).val),
       (((ci.net.lower e).toNat, (-ci.net.lower e).toNat),
        ((ci.net.upper e).toNat, (-ci.net.upper e).toNat),
        ((ci.net.start e).toNat, (-ci.net.start e).toNat)),
       (ci.group e).val, ci.coeff e) := by
  unfold Coordinates.read
  rw [List.getElem?_eq_getElem
    (by simp only [CoreInstance.toParsed, ParsedCore.edges, List.length_ofFn]; exact e.isLt)]
  simp [CoreInstance.toParsed, ParsedCore.edges]

private theorem shiftedStartNum_pos {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    (e : Fin ci.net.m) :
    0 < shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) := by
  have h1 := shiftedStartNum_eq ci Rpub e
  have h2 := (ci.valid.interior e).1
  omega

private theorem shiftedSlackNum_pos {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    (e : Fin ci.net.m) :
    0 < shiftedSlackNum (Coordinates.read (ci.toParsed Rpub).edges e.val) := by
  have h1 := shiftedSlackNum_eq ci Rpub e
  have h2 := (ci.valid.interior e).2
  omega

private theorem shiftedStartNum_le_2U2 {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    (e : Fin ci.net.m) :
    shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) ≤ 2 * ci.net.U ^ 2 := by
  have hs := shiftedStartNum_eq ci Rpub e
  have hhi := (ci.valid.interior e).2
  have hlo_b := ci.valid.lower_small e
  have hhi_b := ci.valid.upper_small e
  have h1 : ci.net.upper e ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast hhi_b)
  have h2 : -((ci.net.U ^ 2 : ℕ) : ℤ) ≤ ci.net.lower e := by
    have : ((ci.net.lower e).natAbs : ℤ) ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlo_b
    omega
  have h3 : (shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℤ) ≤
      ((2 * ci.net.U ^ 2 : ℕ) : ℤ) := by push_cast at h1 h2 ⊢; omega
  exact_mod_cast h3

private theorem shiftedSlackNum_le_2U2 {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    (e : Fin ci.net.m) :
    shiftedSlackNum (Coordinates.read (ci.toParsed Rpub).edges e.val) ≤ 2 * ci.net.U ^ 2 := by
  have hs := shiftedSlackNum_eq ci Rpub e
  have hlo := (ci.valid.interior e).1
  have hlo_b := ci.valid.lower_small e
  have hhi_b := ci.valid.upper_small e
  have h1 : ci.net.upper e ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast hhi_b)
  have h2 : -((ci.net.U ^ 2 : ℕ) : ℤ) ≤ ci.net.lower e := by
    have : ((ci.net.lower e).natAbs : ℤ) ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlo_b
    omega
  have h3 : (shiftedSlackNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℤ) ≤
      ((2 * ci.net.U ^ 2 : ℕ) : ℤ) := by push_cast at h1 h2 ⊢; omega
  exact_mod_cast h3

private theorem capRawNum_le_2U2 {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    (e : Fin ci.net.m) :
    capRawNum (Coordinates.read (ci.toParsed Rpub).edges e.val) ≤ 2 * ci.net.U ^ 2 := by
  have hcap := capRawNum_eq ci Rpub e
  have hlo_b := ci.valid.lower_small e
  have hhi_b := ci.valid.upper_small e
  have h1 : ci.net.upper e ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast hhi_b)
  have h2 : -((ci.net.U ^ 2 : ℕ) : ℤ) ≤ ci.net.lower e := by
    have : ((ci.net.lower e).natAbs : ℤ) ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlo_b
    omega
  have h3 : (capRawNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℤ) ≤
      ((2 * ci.net.U ^ 2 : ℕ) : ℤ) := by push_cast at h1 h2 ⊢; omega
  exact_mod_cast h3

private noncomputable def mkStartupBase {Store : Type} (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (w : WideSeeds) :
    IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K :=
  let I := ci.inst.joinWith ci.net.startFlow num
  { tail := I.G.tail
    head := I.G.head
    group := I.group
    groupSize := I.groupSize
    blockOf := I.block
    blockInv := fun _ => I.group ⟨0, hm⟩
    inc := fun _ => []
    members := fun j => (List.finRange I.m).filter (fun e => decide (I.group e = j))
    cuts := fun i => Fin.elim0 i
    coeff := fun e => ci.coeff e * ci.net.U * w.B ^ 260
    flow := fun _ => 0
    slack := fun _ => 0
    load := fun _ => 0
    yBal := fun _ => 0
    yCap := fun _ => 0
    yLoad := fun _ => 0
    cFlow := fun _ => 0
    cSlack := fun _ => 0
    cLoad := fun _ => 0
    tau := 0
    w := fun _ => 0
    alpha := 0
    h := 0
    mu := 0
    sDemand := fun _ => 0
    cap := fun _ => 0 }

private noncomputable def mkStartupPoint {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (w : WideSeeds) :
    PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J :=
  let I := ci.inst.joinWith ci.net.startFlow num
  let x := ci.toParsed Rpub
  { flow := Vector.ofFn fun e =>
      shiftedStartNum (Coordinates.read x.edges e.val) * ci.net.U * w.B ^ 260
    slack := Vector.ofFn fun e =>
      shiftedSlackNum (Coordinates.read x.edges e.val) * ci.net.U * w.B ^ 260
    load := Vector.ofFn fun j => Coordinates.read (loadRawBuild x) j.val * w.B ^ 260
    yBal := Vector.replicate I.n (0, 0)
    yCap := Vector.replicate I.m (0, 0)
    yLoad := Vector.replicate I.J (0, 0) }

private noncomputable def mkStartupStage {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) :
    BlockStage (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J :=
  let I := ci.inst.joinWith ci.net.startFlow num
  let x := ci.toParsed Rpub
  have hLnumPos : 0 < ci.Lnum := lt_of_lt_of_le ci.Lden_pos ci.L_one_le
  have hUpos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  { tau := ⟨ci.Lden, 10 * ci.Lnum * (1 + ci.net.U),
      Nat.mul_pos (Nat.mul_pos (by omega) hLnumPos) (by omega)⟩
    flow := Vector.ofFn fun e =>
      ⟨ci.net.U, shiftedStartNum (Coordinates.read x.edges e.val), shiftedStartNum_pos ci Rpub e⟩
    slack := Vector.ofFn fun e =>
      ⟨ci.net.U, shiftedSlackNum (Coordinates.read x.edges e.val), shiftedSlackNum_pos ci Rpub e⟩
    load := Vector.ofFn fun j =>
      ⟨I.groupSize j * (ci.net.U * ci.net.U), Coordinates.read (loadRawBuild x) j.val,
       (loadRawBuild_spec ci Rpub).2.2.1 j⟩ }

private theorem ws_sourceState_eq {Store : Type} (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (w : WideSeeds) (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (xs : List ℕ)
    (num : ci.inst.G.Hub ≃ Fin (collapseSpecFn
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    (hcol : ∀ u : Fin ci.net.n,
      (collapseSpecFn
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).2.getD u.val 0 =
        (ci.inst.G.collapseWith num u).val)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (hdR : d.R = (Rpub : ℝ)) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let τ := certTau d.L ci.net.U
    let S := ci.net.U * ci.net.U * w.B ^ 260
    let x := ci.toParsed Rpub
    let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
    let base := mkStartupBase ci hm num w
    let static := exitStaticBuild (x, w.B ^ 120, I.n, jEdges, List.range I.n)
    let params := exitParamsFromBP x w (bPowers w.B)
    let cfg := (wideStartupBody (x, w)).2.2.2
    let c0 : BlockCursor I :=
      ⟨.penalty 0, (scheduleAt d τ).refinements, mkStartupPoint ci Rpub num w, mkStartupStage ci Rpub num⟩
    wideStartupImpl (x, w, ci.store, xs) =
      ((w.fuel, w.metricCap),
        Loop.sourceState base static params w.ell S cfg ci.store c0 xs 0) := by
  intro I τ S x jEdges base static params cfg c0
  have hraw : rawGraph x = (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val)) :=
    rawGraph_eq ci Rpub
  have hrun : collapseRun (rawGraph x) =
      collapseSpecFn (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val)) := by
    rw [hraw, collapseRun_eq]
  have hjEdges : joinedEdgesOf x (collapseSpecFn
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).2 = jEdges :=
    joinedEdgesOf_eq ci Rpub num _ hcol
  set edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  have hedgeGrps_read : ∀ (e : ℕ) (he : e < I.m),
      Coordinates.read edgeGrps e = (I.group ⟨e, he⟩).val := by
    intro e he
    unfold Coordinates.read
    rw [List.getElem?_eq_getElem (by simp only [edgeGrps, List.length_map, List.length_range]; exact he),
      List.getElem_map, List.getElem_range]
    dsimp only [Option.getD_some]
    rw [read_parsedEdge ci Rpub ⟨e, he⟩]; rfl
  have hedgeGrps_lt : ∀ e < I.m, Coordinates.read edgeGrps e < I.J := by
    intro e he; rw [hedgeGrps_read e he]; exact (I.group ⟨e, he⟩).isLt
  obtain ⟨hgbCntL, _, _, hgbSpec⟩ := bucketBuild_spec I.J I.m edgeGrps hedgeGrps_lt
  have hgrpFilter_eq : ∀ j : Fin I.J,
      (List.range I.m).filter (fun i => decide (Coordinates.read edgeGrps i = j.val)) =
        ((List.finRange I.m).filter (fun e => decide (I.group e = j))).map Fin.val := by
    intro j
    have hfin : (List.finRange I.m).map Fin.val = List.range I.m := by
      apply List.ext_getElem <;> simp
    rw [← hfin, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e _
    simp [hedgeGrps_read e.val e.isLt, Fin.ext_iff]
  have hgrpSize_eq : ∀ j : Fin I.J,
      ((List.finRange I.m).filter (fun e => decide (I.group e = j))).length = I.groupSize j := by
    intro j
    have hnd : ((List.finRange I.m).filter (fun e => decide (I.group e = j))).Nodup :=
      (List.nodup_finRange I.m).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    unfold BlockInstance.groupSize
    congr 1; ext e; simp
  have hgbCnt_read : ∀ j : Fin I.J,
      Coordinates.read (bucketBuild (I.J, I.m, edgeGrps)).1 j.val = I.groupSize j := by
    intro j
    rw [(hgbSpec j.val j.isLt).1, hgrpFilter_eq j, List.length_map, hgrpSize_eq j]
  unfold wideStartupImpl Loop.sourceState
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))))
  · -- `encodeBlockCursor c0`
    unfold encodeBlockCursor StageWords.encodePoint encodeBlockStage
    have href : (scheduleAt d τ).refinements = 169 * w.ell := by
      change 169 * BlockFlow.Gen.scaleBits d.R = 169 * w.ell
      rw [hdR, hEll]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl href.symm)) (Prod.ext ?_ ?_)
    · -- `PointWords`
      refine Prod.ext ?_ ?_
      · -- `primal`
        apply List.ext_getElem
        · simp only [wideStartupBody, List.length_map, List.length_range, List.length_ofFn]
          change 2 * ci.net.m + ci.J = ci.net.m + (ci.net.m + ci.J); omega
        · intro i hi1 hi2
          have hi : i < I.m + (I.m + I.J) := by simpa using hi2
          simp only [wideStartupBody, List.getElem_map, List.getElem_range, List.getElem_ofFn]
          change (if i < I.m then shiftedStartNum (Coordinates.read x.edges i) * ci.net.U * w.B ^ 260
            else if i < 2 * I.m then shiftedSlackNum (Coordinates.read x.edges (i - I.m)) * ci.net.U * w.B ^ 260
            else Coordinates.read (loadRawBuild x) (i - 2 * I.m) * w.B ^ 260) =
            primalRead (mkStartupPoint ci Rpub num w) ⟨i, hi⟩
          unfold primalRead
          by_cases h1 : i < I.m
          · rw [if_pos h1]
            have hcast : (⟨i, hi⟩ : Fin (I.m + (I.m + I.J))) = Fin.castAdd (I.m + I.J) ⟨i, h1⟩ := by
              ext; rfl
            rw [hcast, Fin.addCases_left]
            simp only [mkStartupPoint, Vector.getElem_ofFn]; rfl
          · rw [if_neg h1]
            have hnat : (⟨i, hi⟩ : Fin (I.m + (I.m + I.J))) =
                Fin.natAdd I.m ⟨i - I.m, by omega⟩ := by ext; simp; omega
            rw [hnat, Fin.addCases_right]
            by_cases h2 : i < 2 * I.m
            · rw [if_pos h2]
              have hcast2 : (⟨i - I.m, by omega⟩ : Fin (I.m + I.J)) =
                  Fin.castAdd I.J ⟨i - I.m, by omega⟩ := by ext; rfl
              rw [hcast2, Fin.addCases_left]
              simp only [mkStartupPoint, Vector.getElem_ofFn]; rfl
            · rw [if_neg h2]
              have hnat2 : (⟨i - I.m, by omega⟩ : Fin (I.m + I.J)) =
                  Fin.natAdd I.m ⟨i - 2 * I.m, by omega⟩ := by ext; simp; omega
              rw [hnat2, Fin.addCases_right]
              simp only [mkStartupPoint, Vector.getElem_ofFn]; rfl
      · -- `prices`
        apply List.ext_getElem
        · change (List.replicate ((collapseRun (rawGraph x)).1 + x.m + x.J) (0, 0)).length = _
          rw [hrun, List.length_replicate, List.length_ofFn]
          change I.n + ci.net.m + ci.J = I.n + (ci.net.m + ci.J); omega
        · intro i hi1 hi2
          simp only [wideStartupBody, List.getElem_replicate, List.getElem_ofFn]
          have hi : i < I.n + (I.m + I.J) := by simpa using hi2
          change (0, 0) = priceRead (mkStartupPoint ci Rpub num w) ⟨i, hi⟩
          unfold priceRead
          by_cases h1 : i < I.n
          · have hcast : (⟨i, hi⟩ : Fin (I.n + (I.m + I.J))) = Fin.castAdd (I.m + I.J) ⟨i, h1⟩ := by
              ext; rfl
            rw [hcast, Fin.addCases_left]; simp [mkStartupPoint]
          · have hnat : (⟨i, hi⟩ : Fin (I.n + (I.m + I.J))) =
                Fin.natAdd I.n ⟨i - I.n, by omega⟩ := by ext; simp; omega
            rw [hnat, Fin.addCases_right]
            by_cases h2 : i < I.n + I.m
            · have hcast2 : (⟨i - I.n, by omega⟩ : Fin (I.m + I.J)) =
                  Fin.castAdd I.J ⟨i - I.n, by omega⟩ := by ext; rfl
              rw [hcast2, Fin.addCases_left]; simp [mkStartupPoint]
            · have hnat2 : (⟨i - I.n, by omega⟩ : Fin (I.m + I.J)) =
                  Fin.natAdd I.m ⟨i - (I.n + I.m), by omega⟩ := by ext; simp; omega
              rw [hnat2, Fin.addCases_right]; simp [mkStartupPoint]
    · -- `BlockStageWords`
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · apply List.ext_getElem
        · simp only [wideStartupBody, List.length_map, List.length_range, List.length_ofFn]; rfl
        · intro i hi1 hi2
          simp only [wideStartupBody, List.getElem_map, List.getElem_range, List.getElem_ofFn,
            c0, mkStartupStage, StageWords.encodeFraction, Vector.getElem_ofFn]; rfl
      · apply List.ext_getElem
        · simp only [wideStartupBody, List.length_map, List.length_range, List.length_ofFn]; rfl
        · intro i hi1 hi2
          simp only [wideStartupBody, List.getElem_map, List.getElem_range, List.getElem_ofFn,
            c0, mkStartupStage, StageWords.encodeFraction, Vector.getElem_ofFn]; rfl
      · apply List.ext_getElem
        · simp only [wideStartupBody, List.length_map, List.length_range, List.length_ofFn]; rfl
        · intro i hi1 hi2
          have hj : i < I.J := by simpa using hi2
          simp only [wideStartupBody, List.getElem_map, List.getElem_range, List.getElem_ofFn,
            c0, mkStartupStage, StageWords.encodeFraction, Vector.getElem_ofFn]
          change (Coordinates.read (bucketBuild (I.J, I.m, edgeGrps)).1 i * (ci.net.U * ci.net.U),
            Coordinates.read (loadRawBuild x) i) = _
          rw [hgbCnt_read ⟨i, hj⟩]
  · -- `Trim.sourceStatic base`
    unfold Trim.sourceStatic
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · apply List.ext_getElem
      · simp only [wideStartupBody, List.length_map, List.length_range, List.length_ofFn]; rfl
      · intro i hi1 hi2
        have he : i < I.m := by simpa using hi2
        simp only [wideStartupBody, List.getElem_map, List.getElem_range, List.getElem_ofFn]
        change (Coordinates.read x.edges i).2.2.2 * ci.net.U * w.B ^ 260 = base.coeff ⟨i, he⟩
        rw [read_parsedEdge ci Rpub ⟨i, he⟩]; rfl
    · apply List.ext_getElem
      · simp only [wideStartupBody, List.length_map, List.length_range, List.length_ofFn]; rfl
      · intro i hi1 hi2
        have he : i < I.m := by simpa using hi2
        simp only [wideStartupBody, List.getElem_map, List.getElem_range, List.getElem_ofFn]
        change (Coordinates.read x.edges i).2.2.1 = (I.group ⟨i, he⟩).val
        rw [read_parsedEdge ci Rpub ⟨i, he⟩]; rfl
    · apply List.ext_getElem
      · change (bucketBuild (I.J, I.m, edgeGrps)).1.length = _; rw [hgbCntL, List.length_ofFn]
      · intro j hj1 hj2
        have hj : j < I.J := by simpa using hj2
        have hj1' : j < (bucketBuild (I.J, I.m, edgeGrps)).1.length := by rw [hgbCntL]; exact hj
        have hget : (bucketBuild (I.J, I.m, edgeGrps)).1[j]'hj1' =
            Coordinates.read (bucketBuild (I.J, I.m, edgeGrps)).1 j := by
          unfold Coordinates.read; rw [List.getElem?_eq_getElem hj1']; rfl
        change (bucketBuild (I.J, I.m, edgeGrps)).1[j]'hj1' = _
        rw [hget, hgbCnt_read ⟨j, hj⟩, List.getElem_ofFn]
        exact (hgrpSize_eq ⟨j, hj⟩).symm
    · change (bucketBuild (I.J, I.m, edgeGrps)).2.2 = _
      rw [bucket_flatten_eq I.J I.m edgeGrps hedgeGrps_lt]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_ofFn]; rfl
      · intro j hj1 hj2
        have hj : j < I.J := by simpa using hj2
        simp only [List.getElem_ofFn]
        exact hgrpFilter_eq ⟨j, hj⟩
  · -- `BoundaryEnv`
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change exitStaticBuild (x, w.B ^ 120, (collapseRun (rawGraph x)).1,
      joinedEdgesOf x (collapseRun (rawGraph x)).2, List.range (collapseRun (rawGraph x)).1) = static
    rw [hrun, hjEdges]; rfl

private theorem ws_cfgBundle {Store : Type} (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (a_hier : ℕ) (w : WideSeeds)
    (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hB : w.B = 2 ^ w.ell)
    (hHierBudget : w.hierBudget =
      BlockFlow.Impl.Hierarchy.hierarchyPolynomial (cutSize (Rpub : ℝ)) (a_hier + 1))
    (hHierWidth : w.hierWidthPow =
      2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width w.ell (a_hier + 1))
    (hHierGame : w.hierGameExp = BlockFlow.Approx.Level.gameExponent (a_hier + 1))
    (num : ci.inst.G.Hub ≃ Fin (collapseSpecFn
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    (hcol : ∀ u : Fin ci.net.n,
      (collapseSpecFn
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).2.getD u.val 0 =
        (ci.inst.G.collapseWith num u).val)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (hdR : d.R = (Rpub : ℝ)) :
    CfgBundle ci num d Rpub a_hier w (mkStartupBase ci hm num w)
      (wideStartupBody (ci.toParsed Rpub, w)).2.2.2 := by
  let I := ci.inst.joinWith ci.net.startFlow num
  let x := ci.toParsed Rpub
  let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
  have hraw : rawGraph x = (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val)) :=
    rawGraph_eq ci Rpub
  have hrun : collapseRun (rawGraph x) =
      collapseSpecFn (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val)) := by
    rw [hraw, collapseRun_eq]
  have hcfg_jEdges : joinedEdgesOf x (collapseRun (rawGraph x)).2 = jEdges := by
    rw [hrun]
    exact joinedEdgesOf_eq ci Rpub num _ hcol
  have hcfg_k : (collapseRun (rawGraph x)).1 = I.n := by rw [hrun]; rfl
  have hUpos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have hRleB : Rpub ≤ w.B := by
    have hle : (Rpub : ℝ) ≤ BlockFlow.Gen.dyadicScale (Rpub : ℝ) :=
      BlockFlow.Gen.le_dyadicScale (Rpub : ℝ)
    have hdy : BlockFlow.Gen.dyadicScale (Rpub : ℝ) = (w.B : ℝ) := by
      change (2 : ℝ) ^ BlockFlow.Gen.scaleBits (Rpub : ℝ) = (w.B : ℝ)
      rw [← hEll, hB]; norm_cast
    rw [hdy] at hle
    exact_mod_cast hle
  have hU_le_B : ci.net.U ≤ w.B := (show ci.net.U ≤ Rpub by omega).trans hRleB
  have hm_le_B : ci.net.m ≤ w.B := (show ci.net.m ≤ Rpub by omega).trans hRleB
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hB3_le : 2 * w.B ^ 3 ≤ 2 ^ (10 * w.ell + 10) := by
    have : 2 * w.B ^ 3 = 2 ^ (3 * w.ell + 1) := by
      rw [hB, ← pow_mul, Nat.mul_comm w.ell 3, pow_succ, mul_comm]
    rw [this]; exact hpow_mono (by omega)
  have hB2_le : 2 * w.B ^ 2 ≤ 2 ^ (10 * w.ell + 10) := by
    have : 2 * w.B ^ 2 = 2 ^ (2 * w.ell + 1) := by
      rw [hB, ← pow_mul, Nat.mul_comm w.ell 2, pow_succ, mul_comm]
    rw [this]; exact hpow_mono (by omega)
  have hinc_spec := incBuild_spec I.n I.m jEdges (fun e he => by
    have hget : Coordinates.read jEdges e = ((I.G.tail ⟨e, he⟩).val, (I.G.head ⟨e, he⟩).val) := by
      unfold Coordinates.read
      rw [List.getElem?_eq_getElem (by simp only [jEdges, List.length_ofFn]; exact he)]
      simp [jEdges]
    rw [hget]
    exact ⟨(I.G.tail ⟨e, he⟩).isLt, (I.G.head ⟨e, he⟩).isLt⟩)
  have hdem1_spec := demandBuild_spec ci Rpub num 1
  have hdem1_val := demandBuild_value ci Rpub num (by omega : 0 < 1)
  refine
    { B25 := rfl
      B10 := rfl
      reps := rfl
      hierControls := by
        unfold SolverCfg.hierControls wideStartupBody bPowers
        dsimp only
        rw [hcfg_k]
        have hcs : w.B ^ 35 = cutSize (Rpub : ℝ) := by
          unfold cutSize; rw [← hEll, hB, ← pow_mul, Nat.mul_comm]
        have hid : w.B ^ 25 = BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom w.ell := by
          unfold BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom
          rw [hB, ← pow_mul, Nat.mul_comm]
        have hbud : w.hierBudget * (1 + (I.n + ci.net.m) + 2 * (ci.net.m + ci.net.m)) =
            Tape.Installed.installedHierarchyBudget d a_hier := by
          unfold Tape.Installed.installedHierarchyBudget
          rw [hdR, hHierBudget]; rfl
        change ((w.B ^ 35, w.hierGameExp, w.ell, w.B ^ 25, w.hierWidthPow),
          w.hierBudget * (1 + (I.n + ci.net.m) + 2 * (ci.net.m + ci.net.m))) = _
        rw [hcs, hHierGame, hid, hHierWidth, hbud]
      hierGraph := by
        unfold SolverCfg.hierGraph wideStartupBody NaturalIncidence.Endpoint.finiteInput
        dsimp only
        rw [hcfg_k, hcfg_jEdges]; rfl
      paramsStatic := rfl
      readoutStatic := by
        unfold SolverCfg.readoutStatic StageRegion.Readout.sourceStatic wideStartupBody
        dsimp only
        rw [hcfg_k, hcfg_jEdges]; rfl
      base_tail := rfl
      base_head := rfl
      stepScales := rfl
      resScales := rfl
      fineScales := rfl
      static_dims := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_k]; rfl
      static_ends := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_jEdges]
        apply List.ext_getElem
        · simp only [List.length_map, List.length_range, List.length_ofFn]; rfl
        · intro i hi1 hi2
          have he : i < I.m := by simpa using hi2
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          have huv : Coordinates.read jEdges i = ((I.G.tail ⟨i, he⟩).val, (I.G.head ⟨i, he⟩).val) := by
            unfold Coordinates.read
            rw [List.getElem?_eq_getElem (by simp only [jEdges, List.length_ofFn]; exact he)]
            simp [jEdges]
          rw [huv, read_parsedEdge ci Rpub ⟨i, he⟩]; rfl
      static_blocks := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only
        apply List.ext_getElem
        · simp only [List.length_map, List.length_range, List.length_ofFn]; rfl
        · intro j hj1 hj2
          have hj : j < I.J := by simpa using hj2
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          unfold Coordinates.read
          rw [List.getElem?_eq_getElem
            (by simp only [CoreInstance.toParsed, ParsedCore.blocks, List.length_ofFn]; exact hj)]
          simp [CoreInstance.toParsed, ParsedCore.blocks]; rfl
      static_inc_length := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_k, hcfg_jEdges]
        exact hinc_spec.1
      static_inc := fun v => by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_k, hcfg_jEdges]
        obtain ⟨hnd, hlt, hiff⟩ := hinc_spec.2.2 v
        refine ⟨hnd, hlt, fun e => ?_⟩
        change e.val ∈ Segments.slice (incBuild (I.n, I.m, jEdges)) v.val ↔ _
        rw [hiff e]
        have huv : Coordinates.read jEdges e.val = ((I.G.tail e).val, (I.G.head e).val) := by
          unfold Coordinates.read
          rw [List.getElem?_eq_getElem (by simp only [jEdges, List.length_ofFn]; exact e.isLt)]
          simp [jEdges]
        rw [huv, Fin.ext_iff, Fin.ext_iff]
      static_inc_flat_len := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_k, hcfg_jEdges]
        exact hinc_spec.2.1
      static_inc_ends_le := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_k, hcfg_jEdges]
        exact (incBuild_entry_bounds (I.n, I.m, jEdges) hm).1
      static_inc_flat_lt := by
        unfold SolverCfg.setupStatic wideStartupBody; dsimp only; rw [hcfg_k, hcfg_jEdges]
        exact (incBuild_entry_bounds (I.n, I.m, jEdges) hm).2
      static_denom_pos := hUpos
      static_denom_le := hU_le_B.trans (by rw [hB]; exact hpow_mono (by omega))
      static_coeff := ⟨by
          unfold SolverCfg.setupStatic wideStartupBody; dsimp only
          simp only [List.length_map, List.length_range]; rfl,
        fun e => by
          unfold SolverCfg.setupStatic wideStartupBody; dsimp only
          have hget : (((List.range x.m).map fun i => ((Coordinates.read x.edges i).2.2.2, 0)).getD e.val default) =
              (ci.coeff e, 0) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact e.isLt),
              List.getElem_map, List.getElem_range, Option.getD_some, read_parsedEdge ci Rpub e]
          rw [hget]
          unfold FixedGrid.value FixedGrid.raw
          simp [CoreInstance.inst, NetData.problem, CoreInstance.partition]; rfl⟩
      static_coeff_le := fun p hp => by
        unfold SolverCfg.setupStatic wideStartupBody at hp; dsimp only at hp
        rw [List.mem_map] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        have he : i < I.m := List.mem_range.mp hi
        rw [read_parsedEdge ci Rpub ⟨i, he⟩]
        refine ⟨?_, Nat.zero_le _⟩
        change ci.coeff ⟨i, he⟩ ≤ 2 ^ (10 * w.ell + 10)
        have h1 : ci.coeff ⟨i, he⟩ ≤ ci.net.U ^ 2 := ci.coeff_le ⟨i, he⟩
        have h2 : ci.net.U ^ 2 ≤ w.B ^ 2 := Nat.pow_le_pow_left hU_le_B 2
        omega
      static_demand := ⟨by
          unfold SolverCfg.setupStatic wideStartupBody; dsimp only
          rw [hcfg_k, hcfg_jEdges]
          exact hdem1_spec.1,
        fun v => by
          unfold SolverCfg.setupStatic wideStartupBody; dsimp only
          rw [hcfg_k, hcfg_jEdges]
          have hget : (demandBuild (I.n, x.m, x.edges, jEdges, 1)).getD v.val default =
              Coordinates.read (demandBuild (I.n, x.m, x.edges, jEdges, 1)) v.val := by
            rw [List.getD_eq_getElem?_getD]; rfl
          rw [hget]
          have hv := hdem1_val v
          rw [mul_one] at hv
          exact hv⟩
      static_demand_le := fun p hp => by
        unfold SolverCfg.setupStatic wideStartupBody at hp; dsimp only at hp
        rw [hcfg_k, hcfg_jEdges] at hp
        rw [List.mem_iff_getElem] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        have hlen : (demandBuild (I.n, x.m, x.edges, jEdges, 1)).length = I.n := hdem1_spec.1
        have hv : i < I.n := by rw [← hlen]; exact hi
        have hread : (demandBuild (I.n, x.m, x.edges, jEdges, 1))[i]'hi =
            Coordinates.read (demandBuild (I.n, x.m, x.edges, jEdges, 1)) i := by
          unfold Coordinates.read; rw [List.getElem?_eq_getElem hi]; rfl
        rw [hread]
        have hbd : (Coordinates.read (demandBuild (I.n, x.m, x.edges, jEdges, 1)) i).1 ≤
              1 * (I.m * (2 * ci.net.U ^ 2)) ∧
            (Coordinates.read (demandBuild (I.n, x.m, x.edges, jEdges, 1)) i).2 ≤
              1 * (I.m * (2 * ci.net.U ^ 2)) := hdem1_spec.2.2.2 ⟨i, hv⟩
        have hbound : 1 * (I.m * (2 * ci.net.U ^ 2)) ≤ 2 * w.B ^ 3 := by
          have hU2 : ci.net.U ^ 2 ≤ w.B ^ 2 := Nat.pow_le_pow_left hU_le_B 2
          have : I.m * (2 * ci.net.U ^ 2) ≤ w.B * (2 * w.B ^ 2) :=
            Nat.mul_le_mul hm_le_B (Nat.mul_le_mul_left 2 hU2)
          calc 1 * (I.m * (2 * ci.net.U ^ 2)) = I.m * (2 * ci.net.U ^ 2) := one_mul _
            _ ≤ w.B * (2 * w.B ^ 2) := this
            _ = 2 * w.B ^ 3 := by ring
        exact ⟨hbd.1.trans (hbound.trans hB3_le), hbd.2.trans (hbound.trans hB3_le)⟩
      static_cap := ⟨by
          unfold SolverCfg.setupStatic wideStartupBody; dsimp only
          simp only [List.length_map, List.length_range]; rfl,
        fun e => by
          unfold SolverCfg.setupStatic wideStartupBody; dsimp only
          have hget : (((List.range x.m).map fun i => (capRawNum (Coordinates.read x.edges i), 0)).getD e.val default) =
              (capRawNum (Coordinates.read x.edges e.val), 0) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact e.isLt),
              List.getElem_map, List.getElem_range, Option.getD_some]
          rw [hget]
          unfold FixedGrid.value FixedGrid.raw
          have hcapR : (capRawNum (Coordinates.read x.edges e.val) : ℝ) =
              (ci.net.upper e : ℝ) - (ci.net.lower e : ℝ) := by exact_mod_cast capRawNum_eq ci Rpub e
          change ((capRawNum (Coordinates.read x.edges e.val) : ℝ) - (0 : ℕ)) / ci.net.U =
            (ci.net.upper e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U
          rw [Nat.cast_zero, sub_zero, hcapR, sub_div]⟩
      static_cap_le := fun p hp => by
        unfold SolverCfg.setupStatic wideStartupBody at hp; dsimp only at hp
        rw [List.mem_map] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        have he : i < I.m := List.mem_range.mp hi
        refine ⟨?_, Nat.zero_le _⟩
        change capRawNum (Coordinates.read (ci.toParsed Rpub).edges i) ≤ 2 ^ (10 * w.ell + 10)
        have hcap_le : capRawNum (Coordinates.read (ci.toParsed Rpub).edges i) ≤ 2 * ci.net.U ^ 2 :=
          capRawNum_le_2U2 ci Rpub ⟨i, he⟩
        have hU2 : ci.net.U ^ 2 ≤ w.B ^ 2 := Nat.pow_le_pow_left hU_le_B 2
        omega }

private theorem ws_first_live {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k)
    (w : WideSeeds) (hB : w.B = 2 ^ w.ell)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (hdF0 : d.f0 = ci.net.startFlow) (hdL : d.L = ci.L)
    (hStartTau : StartTau (ci.inst.joinWith ci.net.startFlow num) d.f0 d.L d.R (certTau d.L ci.net.U))
    (C_price : ℕ) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let τ := certTau d.L ci.net.U
    let S := ci.net.U * ci.net.U * w.B ^ 260
    BlockFlow.Word.Live d τ C_price S
      ⟨.penalty 0, (scheduleAt d τ).refinements, mkStartupPoint ci Rpub num w, mkStartupStage ci Rpub num⟩ := by
  intro I τ S
  have hUposR : (0 : ℝ) < ci.net.U := ci.valid.U_pos
  have hBpos : 0 < w.B := by rw [hB]; positivity
  have hLnumPos : 0 < ci.Lnum := lt_of_lt_of_le ci.Lden_pos ci.L_one_le
  have hloadSpec := loadRawBuild_spec ci Rpub
  apply BlockFlow.Word.first_live d τ hStartTau (mkStartupPoint ci Rpub num w) (mkStartupStage ci Rpub num)
  · -- `StageRep d τ st0 (.penalty 0)`
    refine ⟨?_, fun i => ?_⟩
    · change (ci.Lden : ℝ) / ((10 * ci.Lnum * (1 + ci.net.U) : ℕ) : ℝ) = certTau d.L ci.net.U
      unfold certTau
      rw [hdL]
      change (ci.Lden : ℝ) / ((10 * ci.Lnum * (1 + ci.net.U) : ℕ) : ℝ) =
        1 / (10 * ((ci.Lnum : ℝ) / ci.Lden) * (1 + ci.net.U))
      have hLdenR : (0 : ℝ) < ci.Lden := by exact_mod_cast ci.Lden_pos
      have hLnumR : (0 : ℝ) < ci.Lnum := by exact_mod_cast hLnumPos
      push_cast
      field_simp [hLdenR.ne', hLnumR.ne']
    · rcases i with e | (e | j)
      · simp only [BlockStage.coeff, mkStartupStage, Vector.getElem_ofFn, Fraction.model,
          scheduleAt, chosenScheduleAt, Schedule.stage, startStageAt, BlockInstance.mult,
          liftStart, BlockInstance.mkCoord]
        rw [pow_zero, div_one, hdF0]
        have hsR : (shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℝ) =
            (ci.net.start e : ℝ) - ci.net.lower e := by exact_mod_cast shiftedStartNum_eq ci Rpub e
        have hposR : (0 : ℝ) < (ci.net.start e : ℝ) - ci.net.lower e := by
          have := (ci.valid.interior e).1; exact_mod_cast (show (0 : ℤ) < ci.net.start e - ci.net.lower e by omega)
        rw [hsR]
        change (ci.net.U : ℝ) / ((ci.net.start e : ℝ) - ci.net.lower e) =
          1 / ((ci.net.start e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U)
        field_simp [hUposR.ne', hposR.ne']
      · simp only [BlockStage.coeff, mkStartupStage, Vector.getElem_ofFn, Fraction.model,
          scheduleAt, chosenScheduleAt, Schedule.stage, startStageAt, BlockInstance.mult,
          liftStart, BlockInstance.mkCoord]
        rw [pow_zero, div_one, hdF0]
        have hsR : (shiftedSlackNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℝ) =
            (ci.net.upper e : ℝ) - ci.net.start e := by exact_mod_cast shiftedSlackNum_eq ci Rpub e
        have hposR : (0 : ℝ) < (ci.net.upper e : ℝ) - ci.net.start e := by
          have := (ci.valid.interior e).2; exact_mod_cast (show (0 : ℤ) < ci.net.upper e - ci.net.start e by omega)
        rw [hsR]
        change (ci.net.U : ℝ) / ((ci.net.upper e : ℝ) - ci.net.start e) =
          1 / ((ci.net.upper e : ℝ) / ci.net.U - (ci.net.start e : ℝ) / ci.net.U)
        field_simp [hUposR.ne', hposR.ne']
      · simp only [BlockStage.coeff, mkStartupStage, Vector.getElem_ofFn, Fraction.model,
          scheduleAt, chosenScheduleAt, Schedule.stage, startStageAt, BlockInstance.mult,
          liftStart, BlockInstance.mkCoord]
        rw [pow_zero, div_one, hdF0, ← loadRawBuild_val ci Rpub num j]
        have hlrPos : (0 : ℝ) < (Coordinates.read (loadRawBuild (ci.toParsed Rpub)) j.val : ℕ) := by
          exact_mod_cast hloadSpec.2.2.1 j
        push_cast
        field_simp [hUposR.ne', hlrPos.ne']
  · -- `p0.primal S = liftStart I d.f0`
    funext i
    rcases i with e | (e | j)
    · simp only [PointData.primal, PointData.primalNum, GridBracket.point, mkStartupPoint,
        Vector.getElem_ofFn, liftStart, BlockInstance.mkCoord]
      rw [hdF0]
      have hsR : (shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℝ) =
          (ci.net.start e : ℝ) - ci.net.lower e := by exact_mod_cast shiftedStartNum_eq ci Rpub e
      dsimp only [S]; push_cast; rw [hsR]
      change ((ci.net.start e : ℝ) - ci.net.lower e) * ci.net.U * (w.B : ℝ) ^ 260 /
          ((ci.net.U : ℝ) * ci.net.U * (w.B : ℝ) ^ 260) =
        (ci.net.start e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U
      have hB260' : (w.B : ℝ) ^ 260 ≠ 0 := by positivity
      field_simp [hUposR.ne', hB260']
    · simp only [PointData.primal, PointData.primalNum, GridBracket.point, mkStartupPoint,
        Vector.getElem_ofFn, liftStart, BlockInstance.mkCoord]
      rw [hdF0]
      have hsR : (shiftedSlackNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℝ) =
          (ci.net.upper e : ℝ) - ci.net.start e := by exact_mod_cast shiftedSlackNum_eq ci Rpub e
      dsimp only [S]; push_cast; rw [hsR]
      change ((ci.net.upper e : ℝ) - ci.net.start e) * ci.net.U * (w.B : ℝ) ^ 260 /
          ((ci.net.U : ℝ) * ci.net.U * (w.B : ℝ) ^ 260) =
        (ci.net.upper e : ℝ) / ci.net.U - (ci.net.start e : ℝ) / ci.net.U
      have hB260' : (w.B : ℝ) ^ 260 ≠ 0 := by positivity
      field_simp [hUposR.ne', hB260']
    · simp only [PointData.primal, PointData.primalNum, GridBracket.point, mkStartupPoint,
        Vector.getElem_ofFn, liftStart, BlockInstance.mkCoord]
      rw [hdF0, ← loadRawBuild_val ci Rpub num j]
      dsimp only [S]; push_cast
      have hB260' : (w.B : ℝ) ^ 260 ≠ 0 := by positivity
      field_simp [hUposR.ne', hB260']
  · intro i
    rcases i with v | (e | j) <;>
      simp [PointData.prices, PointData.priceNum, mkStartupPoint, FixedGrid.value, FixedGrid.raw]
  · intro i
    rcases i with v | (e | j) <;>
      simp [PointData.priceNum, mkStartupPoint, FixedGrid.magnitude]

private theorem ws_stageWords_bounded {Store : Type} (ci : CoreInstance Store)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k)
    (w : WideSeeds) (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ)) (hB : w.B = 2 ^ w.ell) :
    let st0 := mkStartupStage ci Rpub num
    st0.tau.num ≤ 2 ^ (20 * w.ell + 20) ∧ st0.tau.den ≤ 2 ^ (20 * w.ell + 20) ∧
    (∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      st0.flow[e.val].num ≤ 2 ^ (20 * w.ell + 20) ∧ st0.flow[e.val].den ≤ 2 ^ (20 * w.ell + 20)) ∧
    (∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      st0.slack[e.val].num ≤ 2 ^ (20 * w.ell + 20) ∧ st0.slack[e.val].den ≤ 2 ^ (20 * w.ell + 20)) ∧
    (∀ j : Fin (ci.inst.joinWith ci.net.startFlow num).J,
      st0.load[j.val].num ≤ 2 ^ (20 * w.ell + 20) ∧ st0.load[j.val].den ≤ 2 ^ (20 * w.ell + 20)) := by
  intro st0
  have hRleB : Rpub ≤ w.B := by
    have hle : (Rpub : ℝ) ≤ BlockFlow.Gen.dyadicScale (Rpub : ℝ) :=
      BlockFlow.Gen.le_dyadicScale (Rpub : ℝ)
    have hdy : BlockFlow.Gen.dyadicScale (Rpub : ℝ) = (w.B : ℝ) := by
      change (2 : ℝ) ^ BlockFlow.Gen.scaleBits (Rpub : ℝ) = (w.B : ℝ)
      rw [← hEll, hB]; norm_cast
    rw [hdy] at hle
    exact_mod_cast hle
  have hBge2 : 2 ≤ w.B := hR2.trans hRleB
  have hB1 : 1 ≤ w.B := by omega
  have hU_le_B : ci.net.U ≤ w.B := (show ci.net.U ≤ Rpub by omega).trans hRleB
  have hm_le_B : ci.net.m ≤ w.B := (show ci.net.m ≤ Rpub by omega).trans hRleB
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h20B5 : 20 * w.B ^ 5 ≤ 2 ^ (20 * w.ell + 20) := by
    have h1 : 20 * w.B ^ 5 ≤ 2 ^ 5 * w.B ^ 5 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 5 * w.B ^ 5 = 2 ^ (5 * w.ell + 5) := by
      rw [hB, ← pow_mul, Nat.mul_comm w.ell 5, ← pow_add, Nat.add_comm]
    exact h1.trans (by rw [h2]; exact hpow_mono (by omega))
  have hBpow : ∀ a ≤ 5, w.B ^ a ≤ w.B ^ 5 := fun a ha => Nat.pow_le_pow_right hB1 ha
  have hLden_le : ci.Lden ≤ w.B ^ 2 := ci.Lden_le.trans (Nat.pow_le_pow_left hU_le_B 2)
  have hLnum_le : ci.Lnum ≤ w.B ^ 3 := by
    have hLle : (ci.Lnum : ℝ) / ci.Lden ≤ (Rpub : ℝ) := hRcurv
    have hLdenR : (0 : ℝ) < ci.Lden := by exact_mod_cast ci.Lden_pos
    have h1 : (ci.Lnum : ℝ) ≤ (Rpub : ℝ) * ci.Lden := (div_le_iff₀ hLdenR).mp hLle
    have h2 : ci.Lnum ≤ Rpub * ci.Lden := by exact_mod_cast h1
    calc ci.Lnum ≤ Rpub * ci.Lden := h2
      _ ≤ w.B * w.B ^ 2 := Nat.mul_le_mul hRleB hLden_le
      _ = w.B ^ 3 := by ring
  have hloadSpec := loadRawBuild_spec ci Rpub
  refine ⟨?_, ?_, fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · change ci.Lden ≤ 2 ^ (20 * w.ell + 20)
    have := hBpow 2 (by omega); omega
  · change 10 * ci.Lnum * (1 + ci.net.U) ≤ 2 ^ (20 * w.ell + 20)
    have h1U : 1 + ci.net.U ≤ 2 * w.B := by omega
    have hprod : 10 * ci.Lnum * (1 + ci.net.U) ≤ 20 * w.B ^ 4 := by
      calc 10 * ci.Lnum * (1 + ci.net.U)
          ≤ 10 * w.B ^ 3 * (2 * w.B) := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hLnum_le) h1U
        _ = 20 * w.B ^ 4 := by ring
    have := hBpow 4 (by omega); omega
  · simp only [st0, mkStartupStage, Vector.getElem_ofFn]
    have := hBpow 1 (by omega); simp only [pow_one] at this; omega
  · simp only [st0, mkStartupStage, Vector.getElem_ofFn]
    have hle := shiftedStartNum_le_2U2 ci Rpub e
    have hU2 : ci.net.U ^ 2 ≤ w.B ^ 2 := Nat.pow_le_pow_left hU_le_B 2
    have := hBpow 2 (by omega); omega
  · simp only [st0, mkStartupStage, Vector.getElem_ofFn]
    have := hBpow 1 (by omega); simp only [pow_one] at this; omega
  · simp only [st0, mkStartupStage, Vector.getElem_ofFn]
    have hle := shiftedSlackNum_le_2U2 ci Rpub e
    have hU2 : ci.net.U ^ 2 ≤ w.B ^ 2 := Nat.pow_le_pow_left hU_le_B 2
    have := hBpow 2 (by omega); omega
  · simp only [st0, mkStartupStage, Vector.getElem_ofFn, Fin.eta]
    have hgs : (ci.inst.joinWith ci.net.startFlow num).groupSize j ≤ ci.net.m := by
      unfold BlockInstance.groupSize
      exact (Finset.card_filter_le _ _).trans (by simp; rfl)
    have hU2 : ci.net.U * ci.net.U ≤ w.B ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hU_le_B hU_le_B
    have hprod : (ci.inst.joinWith ci.net.startFlow num).groupSize j * (ci.net.U * ci.net.U) ≤ w.B ^ 3 := by
      calc (ci.inst.joinWith ci.net.startFlow num).groupSize j * (ci.net.U * ci.net.U)
          ≤ w.B * w.B ^ 2 := Nat.mul_le_mul (hgs.trans hm_le_B) hU2
        _ = w.B ^ 3 := by ring
    have := hBpow 3 (by omega); omega
  · simp only [st0, mkStartupStage, Vector.getElem_ofFn]
    have hlr := hloadSpec.2.2.2 j
    have hU2 : ci.net.U ^ 2 ≤ w.B ^ 2 := Nat.pow_le_pow_left hU_le_B 2
    have hprod : ci.net.m * (ci.net.U ^ 2 * (2 * ci.net.U ^ 2)) ≤ 2 * w.B ^ 5 := by
      calc ci.net.m * (ci.net.U ^ 2 * (2 * ci.net.U ^ 2))
          ≤ w.B * (w.B ^ 2 * (2 * w.B ^ 2)) :=
            Nat.mul_le_mul hm_le_B (Nat.mul_le_mul hU2 (Nat.mul_le_mul_left 2 hU2))
        _ = 2 * w.B ^ 5 := by ring
    exact hlr.trans (hprod.trans (by omega))

theorem wideStartup_spec_aux {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier : ℕ) (w : WideSeeds)
    (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hB : w.B = 2 ^ w.ell) (hκ : ci.κ ≤ (2 : ℝ) ^ w.kappaBits)
    (hκp : w.kappaPow = 2 ^ w.kappaBits) (hW0 : w.widthBase = ci.W₀)
    (hHierBudget : w.hierBudget =
      BlockFlow.Impl.Hierarchy.hierarchyPolynomial (cutSize (Rpub : ℝ)) (a_hier + 1))
    (hHierWidth : w.hierWidthPow =
      2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width w.ell (a_hier + 1))
    (hHierGame : w.hierGameExp = BlockFlow.Approx.Level.gameExponent (a_hier + 1))
    (hFuel : w.fuel = (8 * w.ell + 12 * w.ell + 1) * (169 * w.ell + 1) + 169 * w.ell + 1)
    (xs : List ℕ)
    (num : ci.inst.G.Hub ≃ Fin (collapseSpecFn
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    (hcol : ∀ u : Fin ci.net.n,
      (collapseSpecFn
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).2.getD u.val 0 =
        (ci.inst.G.collapseWith num u).val)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (hdF0 : d.f0 = ci.net.startFlow)
    (hdL : d.L = ci.L) (hdR : d.R = (Rpub : ℝ)) (hdε : d.ε = ci.net.ε) (hdδ : d.δ = ci.net.δ)
    (hStartTau : StartTau (ci.inst.joinWith ci.net.startFlow num) d.f0 d.L d.R (certTau d.L ci.net.U)) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let τ := certTau d.L ci.net.U
    let S := ci.net.U * ci.net.U * w.B ^ 260
    ∃ (base : IpmIn ℕ I.n I.m I.J 0 I.K) (static : Exit.Static) (params : Exit.Params)
      (cfg : SolverCfg) (c0 : BlockCursor I),
      wideStartupImpl (ci.toParsed Rpub, w, ci.store, xs) =
        ((w.fuel, w.metricCap),
          Loop.sourceState base static params w.ell S cfg ci.store c0 xs 0) ∧
      BlockFlow.Word.BlockLayout base S ∧
      CfgBundle ci num d Rpub a_hier w base cfg ∧
      Exit.Fixed d E ci.family
        ⟨ci.view.count, ci.view.member, ci.view.injective, ci.view.covers, ci.view.cost⟩
        ci.κ ci.W₀ ci.queryWork ci.queryExp ci.store static params S ∧
      Exit.collapse (Exit.baseCall static params) = List.range I.n ∧
      ExitStaticMatch static (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
      params = exitParamsFromBP (ci.toParsed Rpub) w (bPowers w.B) ∧
      params = (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
      (∀ C_price : ℕ, BlockFlow.Word.Live d τ C_price S c0) ∧
      (c0.stage.tau.num ≤ 2 ^ (20 * w.ell + 20) ∧ c0.stage.tau.den ≤ 2 ^ (20 * w.ell + 20) ∧
        (∀ e : Fin I.m, c0.stage.flow[e.val].num ≤ 2 ^ (20 * w.ell + 20) ∧
          c0.stage.flow[e.val].den ≤ 2 ^ (20 * w.ell + 20)) ∧
        (∀ e : Fin I.m, c0.stage.slack[e.val].num ≤ 2 ^ (20 * w.ell + 20) ∧
          c0.stage.slack[e.val].den ≤ 2 ^ (20 * w.ell + 20)) ∧
        (∀ j : Fin I.J, c0.stage.load[j.val].num ≤ 2 ^ (20 * w.ell + 20) ∧
          c0.stage.load[j.val].den ≤ 2 ^ (20 * w.ell + 20))) ∧
      (scheduleAt d τ).rank c0.phase c0.left = w.fuel ∧
      static.1.1 = I.n ∧ static.1.2.1 = I.m := by
  intro I τ S
  let x := ci.toParsed Rpub
  let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
  let base := mkStartupBase ci hm num w
  let static := exitStaticBuild (x, w.B ^ 120, I.n, jEdges, List.range I.n)
  let params := exitParamsFromBP x w (bPowers w.B)
  let cfg := (wideStartupBody (x, w)).2.2.2
  let c0 : BlockCursor I :=
    ⟨.penalty 0, (scheduleAt d τ).refinements, mkStartupPoint ci Rpub num w, mkStartupStage ci Rpub num⟩
  have hraw : rawGraph x = (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val)) :=
    rawGraph_eq ci Rpub
  have hrun : collapseRun (rawGraph x) =
      collapseSpecFn (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val)) := by
    rw [hraw, collapseRun_eq]
  have hjEdges : joinedEdgesOf x (collapseSpecFn
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).2 = jEdges :=
    joinedEdgesOf_eq ci Rpub num _ hcol
  have hUposR : (0 : ℝ) < ci.net.U := ci.valid.U_pos
  have hBpos : 0 < w.B := by rw [hB]; positivity
  have hB260posR : (0 : ℝ) < (w.B : ℝ) ^ 260 := pow_pos (by exact_mod_cast hBpos) 260
  refine ⟨base, static, params, cfg, c0,
    ws_sourceState_eq ci hm Rpub w hEll xs num hcol d hdR,
    ?_,
    ws_cfgBundle ci hm Rpub hR2 hRdims a_hier w hEll hB hHierBudget hHierWidth hHierGame num hcol d hdR,
    exitParams_fixed E ci num d Rpub hdR hdε hdδ hR2 hRdims hE w hEll hB hκ hκp hW0
      (List.range I.n) (fun v hv => List.mem_range.mp hv),
    rfl,
    ?_,
    rfl,
    rfl,
    fun C_price => ws_first_live ci Rpub num w hB d hdF0 hdL hStartTau C_price,
    ws_stageWords_bounded ci Rpub hR2 hRdims hRcurv num w hEll hB,
    by rw [hFuel]; exact BlockFlow.Word.first_rank d τ (by rw [hdR]; exact hEll),
    rfl,
    rfl⟩
  · -- `BlockLayout base S`
    refine ⟨fun j => ⟨(List.nodup_finRange I.m).filter _, fun e => by simp [base, mkStartupBase]; rfl⟩,
      rfl, fun e => ?_⟩
    have hpt : GridBracket.point S (base.coeff e) = I.coeff e := by
      unfold GridBracket.point
      change ((ci.coeff e * ci.net.U * w.B ^ 260 : ℕ) : ℝ) / ((ci.net.U * ci.net.U * w.B ^ 260 : ℕ) : ℝ) =
        (ci.coeff e : ℝ) / ci.net.U
      push_cast
      field_simp [hUposR.ne', hB260posR.ne']
    rw [hpt, sub_self, abs_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · -- `ExitStaticMatch`
    change ExitStaticMatch (exitStaticBuild (x, w.B ^ 120, I.n, jEdges, List.range I.n))
      (exitStaticBuild (x, w.B ^ 120, (collapseRun (rawGraph x)).1,
        joinedEdgesOf x (collapseRun (rawGraph x)).2, (collapseRun (rawGraph x)).2))
    rw [hrun, hjEdges]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BlockFlow.Word.Program.StartupImpl.WideStartupSpec
