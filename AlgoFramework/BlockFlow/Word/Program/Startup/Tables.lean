import BlockFlow.Word.Program.Types
import BlockFlow.Word.Program.Startup.CollapseSpec
import Engine.RetainedFold
import Engine.PlanAllocation
import Engine.Tabulate
import Engine.Coordinates
import Engine.FixedGridInteger
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork

/-! # Reusable compiled table builders for WP6 startup & check-prep

1. `bPowers` / `zPowers`: O(1)-step `VerifiedRegion`s computing all fixed constant powers of
   `w.B` and `w.Z` needed for `mkExitParams`, `mkStepScales`, `mkResScales`, `mkFineScales`,
   `pointGrid`, `exitGrid`, and `CfgValid`.
2. `bucketBuild` / `bucketRegion`: O(K + N + 1) counting-sort bucket builder producing
   `(counts, offsets, flatMembers)` in strictly ascending index order (used for both
   `Exit.Static.{directory, members}` and `TrimStatic.{sizes, members}`).
3. `incBuild` / `incRegion`: O(k + m + 1) deduplicating incidence builder in `Segments` form
   `(ends, flat)`, skipping duplicate entries on self-loops so every slice is `Nodup` and
   `flat.length ≤ 2 * m` (used for `Setup.StaticWords.inc`).
4. `exitStaticBuild` / `exitStaticRegion`: O(k + m + J + K + 1) builder for `Exit.Static`,
   shared verbatim by `wideStartup` (with `collapse = List.range k`) and `wideCheckPrep`
   (with `collapse = col`), making `ExitStaticMatch` hold by `rfl`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.Tables

open Engine Engine.Library Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Word BlockFlow.Word.Program

/-! ## 1. Fixed constant powers of `B` and `Z` (O(1) composed squaring steps) -/

/-- All fixed powers of `B`: `(B2, B4, B10, B20, B25, B35, B100, B101, B120, B161, B260, B272)`. -/
abbrev BPowers :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)

def bPowers (B : ℕ) : BPowers :=
  ((B ^ 2, B ^ 4, B ^ 10, B ^ 20),
   (B ^ 25, B ^ 35, B ^ 100, B ^ 101),
   (B ^ 120, B ^ 161, B ^ 260, B ^ 272))

private def bStep1 (B : ℕ) : ℕ × ℕ × ℕ := (B, B * B, (B * B) * (B * B))
private def bStep2 (z : ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
  let b10 := z.2.2 * z.2.2 * z.2.1
  (z, b10, b10 * b10)
private def bStep3 (z : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) :
    ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) :=
  let b25 := z.2.2 * z.1.2.2 * z.1.1
  let b35 := b25 * z.2.1
  let b40 := z.2.2 * z.2.2
  (z, b25, b35, b40)
private def bStep4 (z : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) :
    (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) :=
  let b80 := z.2.2.2 * z.2.2.2
  let b100 := b80 * z.1.2.2
  let b101 := b100 * z.1.1.1
  (z, b100, b101, b100 * z.1.2.2)
private def bStep5 (z : (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) :
    BPowers :=
  let b := z.1.1.1.1
  let b2 := z.1.1.1.2.1
  let b4 := z.1.1.1.2.2
  let b10 := z.1.1.2.1
  let b20 := z.1.1.2.2
  let b25 := z.1.2.1
  let b35 := z.1.2.2.1
  let b40 := z.1.2.2.2
  let b100 := z.2.1
  let b101 := z.2.2.1
  let b120 := z.2.2.2
  let b161 := b120 * b40 * b
  let b240 := b120 * b120
  let b260 := b240 * b20
  let b272 := b260 * b10 * b2
  ((b2, b4, b10, b20), (b25, b35, b100, b101), (b120, b161, b260, b272))

private theorem bSteps_eq (B : ℕ) : bStep5 (bStep4 (bStep3 (bStep2 (bStep1 B)))) = bPowers B := by
  unfold bStep5 bStep4 bStep3 bStep2 bStep1 bPowers
  refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
    (Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

private noncomputable def bStep1R := verified_moving_action(bStep1)
private noncomputable def bStep2R := verified_moving_action(bStep2)
private noncomputable def bStep3R := verified_moving_action(bStep3)
private noncomputable def bStep4R := verified_moving_action(bStep4)
private noncomputable def bStep5R := verified_moving_action(bStep5)

noncomputable def bPowersRegion : VerifiedRegion bPowers :=
  ((((bStep1R.thenDo bStep2R).thenDo bStep3R).thenDo bStep4R).thenDo bStep5R).congr bSteps_eq

theorem bPowersRegion_cost (B : ℕ) : bPowersRegion.plan.cost B = 5 := rfl

/-- Fixed powers of `Z`: `(Z2, Z4, Z7, Z388)`. -/
abbrev ZPowers := ℕ × ℕ × ℕ × ℕ

def zPowers (Z : ℕ) : ZPowers := (Z ^ 2, Z ^ 4, Z ^ 7, Z ^ 388)

private def zStep1 (Z : ℕ) : ℕ × ℕ × ℕ := (Z, Z * Z, (Z * Z) * (Z * Z))
private def zStep2 (z : ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
  let z7 := z.2.2 * z.2.1 * z.1
  let z16 := (z.2.2 * z.2.2) * (z.2.2 * z.2.2)
  (z, z7, z16)
private def zStep3 (z : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ :=
  let z32 := z.2.2 * z.2.2
  let z64 := z32 * z32
  (z, z64)
private def zStep4 (z : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ :=
  let z128 := z.2 * z.2
  let z256 := z128 * z128
  (z, z256)
private def zStep5 (z : (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) : ZPowers :=
  let z2 := z.1.1.1.2.1
  let z4 := z.1.1.1.2.2
  let z7 := z.1.1.2.1
  let z64 := z.1.2
  let z128 := z64 * z64
  let z256 := z.2
  let z388 := z256 * z128 * z4
  (z2, z4, z7, z388)

private theorem zSteps_eq (Z : ℕ) : zStep5 (zStep4 (zStep3 (zStep2 (zStep1 Z)))) = zPowers Z := by
  unfold zStep5 zStep4 zStep3 zStep2 zStep1 zPowers
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private noncomputable def zStep1R := verified_moving_action(zStep1)
private noncomputable def zStep2R := verified_moving_action(zStep2)
private noncomputable def zStep3R := verified_moving_action(zStep3)
private noncomputable def zStep4R := verified_moving_action(zStep4)
private noncomputable def zStep5R := verified_moving_action(zStep5)

noncomputable def zPowersRegion : VerifiedRegion zPowers :=
  ((((zStep1R.thenDo zStep2R).thenDo zStep3R).thenDo zStep4R).thenDo zStep5R).congr zSteps_eq

theorem zPowersRegion_cost (Z : ℕ) : zPowersRegion.plan.cost Z = 5 := rfl

/-! ## 2. Counting-sort bucket builder (`O(K + N + 1)`) -/

abbrev BucketIn := ℕ × ℕ × List ℕ
abbrev BucketOut := List ℕ × List ℕ × List ℕ

def bucketCountStep (env : BucketIn) (cnt : List ℕ) (i : ℕ) : List ℕ :=
  let k := Coordinates.read env.2.2 i
  if k < env.1 then cnt.set k (Coordinates.read cnt k + 1) else cnt

def bucketCounts (env : BucketIn) : List ℕ :=
  (List.range env.2.1).foldl (bucketCountStep env) (List.replicate env.1 0)

def bucketPrefixStep (cnt : List ℕ) (s : ℕ × List ℕ) (b : ℕ) : ℕ × List ℕ :=
  (s.1 + Coordinates.read cnt b, s.2.set b s.1)

def bucketOffsets (K : ℕ) (cnt : List ℕ) : List ℕ :=
  ((List.range K).foldl (bucketPrefixStep cnt) (0, List.replicate K 0)).2

def bucketScatterStep (env : BucketIn) (s : List ℕ × List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  let k := Coordinates.read env.2.2 i
  if k < env.1 then
    let pos := Coordinates.read s.1 k
    (s.1.set k (pos + 1), s.2.set pos i)
  else s

def bucketBuild (env : BucketIn) : BucketOut :=
  let cnt := bucketCounts env
  let off := bucketOffsets env.1 cnt
  let cur := (List.range env.1).map (Coordinates.read off)
  let flat := ((List.range env.2.1).foldl (bucketScatterStep env)
    (cur, List.replicate env.2.1 0)).2
  (cnt, off, flat)

private def bucketCountPlan : Algorithm (fun env : BucketIn => (env, bucketCounts env)) :=
  (Algorithm.appendRowsNat (fun env : BucketIn => env.1) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping bucketCountStep).prepare
      (fun z : BucketIn × List ℕ => (z.1.2.1, z.1, z.2)))

private def bucketPrefixPlan :
    Algorithm (fun z : BucketIn × List ℕ => (z, bucketOffsets z.1.1 z.2)) :=
  ((Algorithm.appendRowsNat (fun z : BucketIn × List ℕ => z.1.1) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping (fun (z : BucketIn × List ℕ) s b => bucketPrefixStep z.2 s b)).prepare
      (fun w : (BucketIn × List ℕ) × List ℕ => (w.1.1.1, w.1, (0, w.2))))).map
    (fun w => (w.1, w.2.2))

private def bucketScatterPlan :
    Algorithm (fun z : (BucketIn × List ℕ) × List ℕ =>
      (z.1.2, z.2, ((List.range z.1.1.2.1).foldl (bucketScatterStep z.1.1)
        ((List.range z.1.1.1).map (Coordinates.read z.2), List.replicate z.1.1.2.1 0)).2)) :=
  (((Algorithm.fillRows (fun z : (BucketIn × List ℕ) × List ℕ => z.1.1.1)
      (fun z b => Coordinates.read z.2 b)).thenDo
    (Algorithm.appendRowsNat (fun w : ((BucketIn × List ℕ) × List ℕ) × List ℕ => w.1.1.1.2.1)
      (fun _ => 0))).thenDo
    ((Algorithm.rangeFoldKeeping (fun (z : (BucketIn × List ℕ) × List ℕ) s i =>
        bucketScatterStep z.1.1 s i)).prepare
      (fun w : (((BucketIn × List ℕ) × List ℕ) × List ℕ) × List ℕ =>
        (w.1.1.1.1.2.1, w.1.1, (w.1.2, w.2))))).map
    (fun w => (w.1.1.2, w.1.2, w.2.2))

def bucketPlan : Algorithm bucketBuild :=
  ((bucketCountPlan.thenDo bucketPrefixPlan).thenDo bucketScatterPlan).congr (fun _ => rfl)

def bucketFee (env : BucketIn) : ℕ :=
  12 * env.1 + 12 * env.2.1 + 30

theorem bucketPlan_cost (env : BucketIn) : bucketPlan.cost env ≤ bucketFee env := by
  change ((env.1 + 1 + (1 + (2 * env.2.1 + 3 + 1))) +
    ((env.1 + 1 + (1 + (2 * env.1 + 3 + 1))) + 1)) +
    (((env.1 + 1 + (2 * env.1 + 3) + (env.2.1 + 1)) +
      (1 + (2 * env.2.1 + 3 + 1))) + 1) ≤ bucketFee env
  unfold bucketFee
  omega

private local instance : Growth bucketFee := by
  unfold bucketFee; infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def bucketCode := compile_moving_region(bucketPlan.kernel)

noncomputable def bucketRegion : VerifiedRegion bucketBuild :=
  VerifiedRegion.ofBound bucketPlan bucketCode bucketFee bucketPlan_cost

theorem bucketRegion_cost (env : BucketIn) :
    bucketRegion.plan.cost env ≤ 12 * env.1 + 12 * env.2.1 + 30 := by
  rw [bucketRegion, VerifiedRegion.ofBound_cost]
  rfl

/-! ### Correctness of `bucketBuild` -/

private theorem read_rep0 (n i : ℕ) : Coordinates.read (List.replicate n 0) i = 0 := by
  unfold Coordinates.read
  by_cases h : i < n <;> simp [h]

private theorem read_set_at (xs : List ℕ) (i j v : ℕ) (hi : i < xs.length) :
    Coordinates.read (xs.set i v) j = if j = i then v else Coordinates.read xs j := by
  unfold Coordinates.read
  by_cases h : j = i
  · subst h; rw [if_pos rfl, List.getElem?_set_self hi]; rfl
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

private theorem bucketCounts_spec (K N : ℕ) (keys : List ℕ)
    (hkeys : ∀ i < N, Coordinates.read keys i < K) :
    (bucketCounts (K, N, keys)).length = K ∧
    ∀ b < K, Coordinates.read (bucketCounts (K, N, keys)) b =
      ((List.range N).filter (fun i => decide (Coordinates.read keys i = b))).length := by
  suffices h : ∀ r ≤ N,
      let cnt := (List.range r).foldl (bucketCountStep (K, N, keys)) (List.replicate K 0)
      cnt.length = K ∧
      ∀ b < K, Coordinates.read cnt b =
        ((List.range r).filter (fun i => decide (Coordinates.read keys i = b))).length from
    h N le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨by simp, fun b _ => by simp [read_rep0]⟩
  | succ r ih =>
    intro hr
    obtain ⟨hlen, hval⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cnt := (List.range r).foldl (bucketCountStep (K, N, keys)) (List.replicate K 0)
    have hkr : Coordinates.read keys r < K := hkeys r (by omega)
    unfold bucketCountStep
    dsimp only
    rw [if_pos hkr]
    refine ⟨by simp [hlen], fun b hb => ?_⟩
    rw [read_set_at cnt _ b _ (by rw [hlen]; exact hkr), List.filter_append]
    by_cases hkb : b = Coordinates.read keys r
    · subst hkb
      rw [if_pos rfl, hval _ hb]
      simp
    · rw [if_neg hkb, hval b hb]
      have hne : Coordinates.read keys r ≠ b := Ne.symm hkb
      simp [hne]

private theorem bucketOffsets_spec (K : ℕ) (cnt : List ℕ) :
    (bucketOffsets K cnt).length = K ∧
    (∀ b < K, Coordinates.read (bucketOffsets K cnt) b =
      ∑ b' ∈ Finset.range b, Coordinates.read cnt b') ∧
    ((List.range K).foldl (bucketPrefixStep cnt) (0, List.replicate K 0)).1 =
      ∑ b' ∈ Finset.range K, Coordinates.read cnt b' := by
  suffices h : ∀ r ≤ K,
      let st := (List.range r).foldl (bucketPrefixStep cnt) (0, List.replicate K 0)
      st.1 = ∑ b' ∈ Finset.range r, Coordinates.read cnt b' ∧
      st.2.length = K ∧
      ∀ b < r, Coordinates.read st.2 b = ∑ b' ∈ Finset.range b, Coordinates.read cnt b' by
    obtain ⟨h1, h2, h3⟩ := h K le_rfl
    exact ⟨h2, h3, h1⟩
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨by simp, by simp, fun b hb => by omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range r).foldl (bucketPrefixStep cnt) (0, List.replicate K 0)
    unfold bucketPrefixStep
    dsimp only
    refine ⟨by rw [Finset.sum_range_succ, h1], by simp [h2], fun b hb => ?_⟩
    rw [read_set_at st.2 r b st.1 (by rw [h2]; omega)]
    by_cases hbr : b = r
    · subst hbr; rw [if_pos rfl, h1]
    · rw [if_neg hbr]; exact h3 b (by omega)

theorem bucketBuild_spec (K N : ℕ) (keys : List ℕ)
    (hkeys : ∀ i < N, Coordinates.read keys i < K) :
    let res := bucketBuild (K, N, keys)
    res.1.length = K ∧
    res.2.1.length = K ∧
    res.2.2.length = N ∧
    (∀ b < K,
      let items := (List.range N).filter (fun i => decide (Coordinates.read keys i = b))
      Coordinates.read res.1 b = items.length ∧
      Coordinates.read res.2.1 b =
        ∑ b' ∈ Finset.range b, Coordinates.read res.1 b' ∧
      (List.range (Coordinates.read res.1 b)).map
        (fun t => Coordinates.read res.2.2 (Coordinates.read res.2.1 b + t)) = items) := by
  intro res
  obtain ⟨hcnt_len, hcnt_val⟩ := bucketCounts_spec K N keys hkeys
  obtain ⟨hoff_len, hoff_val, hsum_all⟩ := bucketOffsets_spec K (bucketCounts (K, N, keys))
  set cnt := bucketCounts (K, N, keys)
  set off := bucketOffsets K cnt
  have hcur_init : (List.range K).map (Coordinates.read off) = off := by
    apply List.ext_getElem
    · simp [hoff_len]
    · intro i hi hj
      simp [Coordinates.read, List.getElem?_eq_getElem hj]
  -- Prove the total count equals `N`
  have hsum_cnt : (∑ b' ∈ Finset.range K, Coordinates.read cnt b') = N := by
    have h1 : (∑ b' ∈ Finset.range K, Coordinates.read cnt b') =
        ∑ b' ∈ Finset.range K,
          ((Finset.range N).filter (fun i => Coordinates.read keys i = b')).card := by
      apply Finset.sum_congr rfl
      intro b' hb'
      rw [hcnt_val b' (Finset.mem_range.mp hb')]
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1; ext i; simp
    rw [h1, ← Finset.card_eq_sum_card_fiberwise (f := Coordinates.read keys)
      (s := Finset.range N) (t := Finset.range K) (fun i hi =>
        Finset.mem_range.mpr (hkeys i (Finset.mem_range.mp hi)))]
    simp
  -- Disjoint bucket intervals: for `b < K`, `off[b] + cnt[b] ≤ N` and `off[b1] + cnt[b1] ≤ off[b2]` for `b1 < b2`.
  have hoff_mono : ∀ b₁ b₂, b₁ < b₂ → b₂ < K →
      Coordinates.read off b₁ + Coordinates.read cnt b₁ ≤ Coordinates.read off b₂ := by
    intro b₁ b₂ hlt hb₂
    rw [hoff_val b₁ (by omega), hoff_val b₂ hb₂, ← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hoff_end_le : ∀ b < K, Coordinates.read off b + Coordinates.read cnt b ≤ N := by
    intro b hb
    rw [hoff_val b hb, ← Finset.sum_range_succ, ← hsum_cnt]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  -- Scatter induction on `r ≤ N`
  let itemsOf (r b : ℕ) : List ℕ :=
    (List.range r).filter (fun i => decide (Coordinates.read keys i = b))
  have hscat : ∀ r ≤ N,
      let st := (List.range r).foldl (bucketScatterStep (K, N, keys))
        (off, List.replicate N 0)
      st.1.length = K ∧
      st.2.length = N ∧
      (∀ b < K, Coordinates.read st.1 b = Coordinates.read off b + (itemsOf r b).length) ∧
      (∀ b < K, ∀ t (ht : t < (itemsOf r b).length),
        Coordinates.read st.2 (Coordinates.read off b + t) = (itemsOf r b)[t]'ht) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨hoff_len, by simp, fun b _ => by simp [itemsOf], fun b _ t ht => by simp [itemsOf] at ht⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range r).foldl (bucketScatterStep (K, N, keys)) (off, List.replicate N 0)
      have hkr : Coordinates.read keys r < K := hkeys r (by omega)
      set k := Coordinates.read keys r
      unfold bucketScatterStep
      dsimp only
      rw [if_pos hkr]
      have hitems_le : (itemsOf r k).length + 1 ≤ Coordinates.read cnt k := by
        rw [hcnt_val k hkr]
        have hsub : itemsOf (r + 1) k = itemsOf r k ++ [r] := by
          simp [itemsOf, List.range_succ, List.filter_append, show Coordinates.read keys r = k from rfl]
        have hle : (itemsOf (r + 1) k).length ≤
            ((List.range N).filter (fun i => decide (Coordinates.read keys i = k))).length := by
          have : List.range N = List.range (r + 1) ++ (List.range (N - (r + 1))).map (· + (r + 1)) := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi hj
              by_cases h1 : i < r + 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]; simp; omega
          rw [this, List.filter_append, List.length_append]
          exact Nat.le_add_right _ _
        rw [hsub, List.length_append] at hle
        simpa using hle
      have hpos_eq : Coordinates.read st.1 k = Coordinates.read off k + (itemsOf r k).length :=
        h3 k hkr
      have hpos_lt : Coordinates.read st.1 k < st.2.length := by
        rw [h2, hpos_eq]
        have := hoff_end_le k hkr
        omega
      refine ⟨by simp [h1], by simp [h2], fun b hb => ?_, fun b hb t ht => ?_⟩
      · rw [read_set_at st.1 k b _ (by rw [h1]; exact hkr)]
        by_cases hbk : b = k
        · rcases hbk with rfl
          rw [if_pos rfl, h3 k hb]
          simp [itemsOf, List.range_succ, List.filter_append, show Coordinates.read keys r = k from rfl]
          omega
        · rw [if_neg hbk, h3 b hb]
          have hne : k ≠ b := Ne.symm hbk
          simp [itemsOf, List.range_succ, List.filter_append, show Coordinates.read keys r = k from rfl, hne]
      · rw [read_set_at st.2 (Coordinates.read st.1 k) _ r hpos_lt]
        by_cases hbk : b = k
        · rcases hbk with rfl
          have hsub : itemsOf (r + 1) k = itemsOf r k ++ [r] := by
            simp [itemsOf, List.range_succ, List.filter_append, show Coordinates.read keys r = k from rfl]
          by_cases ht_last : t = (itemsOf r k).length
          · subst ht_last
            rw [hpos_eq, if_pos rfl]
            simp [hsub]
          · have ht_lt : t < (itemsOf r k).length := by
              rw [hsub, List.length_append, List.length_singleton] at ht; omega
            rw [hpos_eq, if_neg (by omega), h4 k hb t ht_lt]
            simp [hsub, List.getElem_append_left ht_lt]
        · have hsub : itemsOf (r + 1) b = itemsOf r b := by
            have hne : k ≠ b := Ne.symm hbk
            simp [itemsOf, List.range_succ, List.filter_append, k, hne]
          have ht_lt : t < (itemsOf r b).length := by rwa [hsub] at ht
          have ht_cnt : (itemsOf r b).length ≤ Coordinates.read cnt b := by
            rw [hcnt_val b hb]
            have : List.range N = List.range r ++ (List.range (N - r)).map (· + r) := by
              apply List.ext_getElem
              · simp; omega
              · intro i hi hj
                by_cases h1 : i < r
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · rw [List.getElem_append_right (by simp; omega)]; simp; omega
            rw [this, List.filter_append, List.length_append]
            exact Nat.le_add_right _ _
          have hne_pos : Coordinates.read off b + t ≠ Coordinates.read st.1 k := by
            rw [hpos_eq]
            rcases lt_or_gt_of_ne hbk with hlt | hgt
            · have := hoff_mono b k hlt hkr; omega
            · have := hoff_mono k b hgt hb; omega
          rw [if_neg hne_pos, h4 b hb t ht_lt]
          simp [hsub]
  obtain ⟨_, hflat_len, _, hflat_val⟩ := hscat N le_rfl
  refine ⟨hcnt_len, hoff_len, ?_, fun b hb => ?_⟩
  · change ((List.range N).foldl (bucketScatterStep (K, N, keys))
      ((List.range K).map (Coordinates.read off), List.replicate N 0)).2.length = N
    rw [hcur_init]; exact hflat_len
  · refine ⟨hcnt_val b hb, hoff_val b hb, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]; exact hcnt_val b hb
    · intro t ht1 ht2
      simp only [List.getElem_map, List.getElem_range]
      change Coordinates.read ((List.range N).foldl (bucketScatterStep (K, N, keys))
        ((List.range K).map (Coordinates.read off), List.replicate N 0)).2
        (Coordinates.read off b + t) = _
      rw [hcur_init]
      exact hflat_val b hb t ht2

/-! ## 3. Self-loop-deduplicating incidence builder (`O(k + m + 1)`) -/

abbrev IncIn := ℕ × ℕ × List (ℕ × ℕ)
abbrev IncOut := List ℕ × List ℕ

def incCountStep (env : IncIn) (cnt : List ℕ) (e : ℕ) : List ℕ :=
  let uv := Coordinates.read env.2.2 e
  let cnt1 := if uv.1 < env.1 then cnt.set uv.1 (Coordinates.read cnt uv.1 + 1) else cnt
  if uv.2 ≠ uv.1 ∧ uv.2 < env.1 then cnt1.set uv.2 (Coordinates.read cnt1 uv.2 + 1) else cnt1

def incCounts (env : IncIn) : List ℕ :=
  (List.range env.2.1).foldl (incCountStep env) (List.replicate env.1 0)

def incPrefixStep (cnt : List ℕ) (s : ℕ × List ℕ × List ℕ) (v : ℕ) :
    ℕ × List ℕ × List ℕ :=
  let c := Coordinates.read cnt v
  let nxt := s.1 + c
  (nxt, s.2.1.set v s.1, s.2.2.set v nxt)

def incPrefix (k : ℕ) (cnt : List ℕ) : ℕ × List ℕ × List ℕ :=
  (List.range k).foldl (incPrefixStep cnt) (0, List.replicate k 0, List.replicate k 0)

def incScatterStep (env : IncIn) (s : List ℕ × List ℕ) (e : ℕ) : List ℕ × List ℕ :=
  let uv := Coordinates.read env.2.2 e
  let s1 :=
    if uv.1 < env.1 then
      let p1 := Coordinates.read s.1 uv.1
      (s.1.set uv.1 (p1 + 1), s.2.set p1 e)
    else s
  if uv.2 ≠ uv.1 ∧ uv.2 < env.1 then
    let p2 := Coordinates.read s1.1 uv.2
    (s1.1.set uv.2 (p2 + 1), s1.2.set p2 e)
  else s1

def incBuild (env : IncIn) : IncOut :=
  let cnt := incCounts env
  let pre := incPrefix env.1 cnt
  let flat := ((List.range env.2.1).foldl (incScatterStep env)
    (pre.2.1, List.replicate pre.1 0)).2
  (pre.2.2, flat)

private def incCountPlan : Algorithm (fun env : IncIn => (env, incCounts env)) :=
  (Algorithm.appendRowsNat (fun env : IncIn => env.1) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping incCountStep).prepare
      (fun z : IncIn × List ℕ => (z.1.2.1, z.1, z.2)))

private def incPrefixPlan :
    Algorithm (fun z : IncIn × List ℕ => (z.1, incPrefix z.1.1 z.2)) :=
  (((Algorithm.appendRowsNat (fun z : IncIn × List ℕ => z.1.1) (fun _ => 0)).thenDo
      (Algorithm.appendRowsNat (fun w : (IncIn × List ℕ) × List ℕ => w.1.1.1) (fun _ => 0))).thenDo
    ((Algorithm.rangeFoldKeeping (fun (z : IncIn × List ℕ) s v => incPrefixStep z.2 s v)).prepare
      (fun w : ((IncIn × List ℕ) × List ℕ) × List ℕ =>
        (w.1.1.1.1, w.1.1, (0, w.1.2, w.2))))).map
    (fun w => (w.1.1, w.2))

private def incScatterPlan :
    Algorithm (fun z : IncIn × (ℕ × List ℕ × List ℕ) =>
      (z.2.2.2, ((List.range z.1.2.1).foldl (incScatterStep z.1)
        (z.2.2.1, List.replicate z.2.1 0)).2)) :=
  ((Algorithm.appendRowsNat (fun z : IncIn × (ℕ × List ℕ × List ℕ) => z.2.1) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping (fun (z : IncIn × List ℕ) s e => incScatterStep z.1 s e)).prepare
      (fun w : (IncIn × (ℕ × List ℕ × List ℕ)) × List ℕ =>
        (w.1.1.2.1, (w.1.1, w.1.2.2.2), (w.1.2.2.1, w.2))))).map
    (fun w => (w.1.2, w.2.2))

def incPlan : Algorithm incBuild :=
  ((incCountPlan.thenDo incPrefixPlan).thenDo incScatterPlan).congr (fun _ => rfl)

private theorem incCountStep_sum_le (env : IncIn) (cnt : List ℕ) (e : ℕ) (hlen : cnt.length = env.1) :
    (incCountStep env cnt e).length = env.1 ∧
    (∑ v ∈ Finset.range env.1, Coordinates.read (incCountStep env cnt e) v) ≤
      (∑ v ∈ Finset.range env.1, Coordinates.read cnt v) + 2 := by
  unfold incCountStep
  dsimp only
  set uv := Coordinates.read env.2.2 e
  have step1 : ∀ (a : List ℕ) (idx : ℕ), a.length = env.1 →
      (if idx < env.1 then a.set idx (Coordinates.read a idx + 1) else a).length = env.1 ∧
      (∑ v ∈ Finset.range env.1, Coordinates.read
        (if idx < env.1 then a.set idx (Coordinates.read a idx + 1) else a) v) ≤
        (∑ v ∈ Finset.range env.1, Coordinates.read a v) + 1 := by
    intro a idx ha
    by_cases hlt : idx < env.1
    · rw [if_pos hlt]
      refine ⟨by simp [ha], ?_⟩
      have hsum : (∑ v ∈ Finset.range env.1,
          Coordinates.read (a.set idx (Coordinates.read a idx + 1)) v) =
          ∑ v ∈ Finset.range env.1, (Coordinates.read a v + if v = idx then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [read_set_at a idx v _ (by rw [ha]; exact hlt)]
        split_ifs with hv_eq
        · subst hv_eq; omega
        · omega
      rw [hsum, Finset.sum_add_distrib]
      have hmem : idx ∈ Finset.range env.1 := Finset.mem_range.mpr hlt
      simp [Finset.sum_ite_eq', hmem]
    · rw [if_neg hlt]
      exact ⟨ha, Nat.le_add_right _ _⟩
  obtain ⟨hl1, hs1⟩ := step1 cnt uv.1 hlen
  set cnt1 := if uv.1 < env.1 then cnt.set uv.1 (Coordinates.read cnt uv.1 + 1) else cnt
  by_cases h2 : uv.2 ≠ uv.1 ∧ uv.2 < env.1
  · rw [if_pos h2]
    obtain ⟨hl2, hs2⟩ := step1 cnt1 uv.2 hl1
    rw [if_pos h2.2] at hl2 hs2
    exact ⟨hl2, hs2.trans (by omega)⟩
  · rw [if_neg h2]
    exact ⟨hl1, hs1.trans (by omega)⟩

private theorem incPrefix_tot_le (env : IncIn) : (incPrefix env.1 (incCounts env)).1 ≤ 2 * env.2.1 := by
  have hsum_cnt : (∑ v ∈ Finset.range env.1, Coordinates.read (incCounts env) v) ≤ 2 * env.2.1 := by
    suffices h : ∀ r ≤ env.2.1,
        let cnt := (List.range r).foldl (incCountStep env) (List.replicate env.1 0)
        cnt.length = env.1 ∧ (∑ v ∈ Finset.range env.1, Coordinates.read cnt v) ≤ 2 * r from
      (h env.2.1 le_rfl).2
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      simp [read_rep0]
    | succ r ih =>
      intro hr
      obtain ⟨hl, hs⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hl', hs'⟩ := incCountStep_sum_le env _ r hl
      exact ⟨hl', hs'.trans (by omega)⟩
  have hpre : ∀ r ≤ env.1,
      ((List.range r).foldl (incPrefixStep (incCounts env))
        (0, List.replicate env.1 0, List.replicate env.1 0)).1 =
      ∑ v ∈ Finset.range r, Coordinates.read (incCounts env) v := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [incPrefixStep]
      rw [ih (by omega), Finset.sum_range_succ]
  rw [incPrefix, hpre env.1 le_rfl]
  exact hsum_cnt

def incFee (env : IncIn) : ℕ :=
  12 * env.1 + 12 * env.2.1 + 30

theorem incPlan_cost (env : IncIn) : incPlan.cost env ≤ incFee env := by
  have htot := incPrefix_tot_le env
  change ((env.1 + 1 + (1 + (2 * env.2.1 + 3 + 1))) +
    (((env.1 + 1 + (env.1 + 1)) + (1 + (2 * env.1 + 3 + 1))) + 1)) +
    (((incPrefix env.1 (incCounts env)).1 + 1 + (1 + (2 * env.2.1 + 3 + 1))) + 1) ≤ incFee env
  unfold incFee
  omega

private local instance : Growth incFee := by
  unfold incFee; infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def incCode := compile_moving_region(incPlan.kernel)

noncomputable def incRegion : VerifiedRegion incBuild :=
  VerifiedRegion.ofBound incPlan incCode incFee incPlan_cost

theorem incRegion_cost (env : IncIn) :
    incRegion.plan.cost env ≤ 12 * env.1 + 12 * env.2.1 + 30 := by
  rw [incRegion, VerifiedRegion.ofBound_cost]
  rfl

/-! ### Correctness of `incBuild` -/

theorem incBuild_spec (k m : ℕ) (edges : List (ℕ × ℕ))
    (hedges : ∀ e < m, (Coordinates.read edges e).1 < k ∧ (Coordinates.read edges e).2 < k) :
    let res := incBuild (k, m, edges)
    res.1.length = k ∧
    res.2.length ≤ 2 * m ∧
    ∀ v : Fin k,
      (Segments.slice res v.val).Nodup ∧
      (∀ e ∈ Segments.slice res v.val, e < m) ∧
      ∀ e : Fin m, e.val ∈ Segments.slice res v.val ↔
        (Coordinates.read edges e.val).1 = v.val ∨ (Coordinates.read edges e.val).2 = v.val := by
  intro res
  let incAt (r v : ℕ) : List ℕ :=
    (List.range r).filter (fun e =>
      decide ((Coordinates.read edges e).1 = v ∨ (Coordinates.read edges e).2 = v))
  have hcnt : (incCounts (k, m, edges)).length = k ∧
      ∀ v < k, Coordinates.read (incCounts (k, m, edges)) v = (incAt m v).length := by
    suffices h : ∀ r ≤ m,
        let cnt := (List.range r).foldl (incCountStep (k, m, edges)) (List.replicate k 0)
        cnt.length = k ∧ ∀ v < k, Coordinates.read cnt v = (incAt r v).length from
      h m le_rfl
    intro r
    induction r with
    | zero => intro _; exact ⟨by simp, fun v _ => by simp [read_rep0, incAt]⟩
    | succ r ih =>
      intro hr
      obtain ⟨hl, hv⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cnt := (List.range r).foldl (incCountStep (k, m, edges)) (List.replicate k 0)
      obtain ⟨hu1, hu2⟩ := hedges r (by omega)
      unfold incCountStep
      dsimp only
      rw [if_pos hu1]
      set uv := Coordinates.read edges r
      set cnt1 := cnt.set uv.1 (Coordinates.read cnt uv.1 + 1)
      have hl1 : cnt1.length = k := by simp [cnt1, hl]
      by_cases hne : uv.2 ≠ uv.1
      · rw [if_pos ⟨hne, hu2⟩]
        refine ⟨by simp [hl1], fun v hv' => ?_⟩
        rw [read_set_at cnt1 uv.2 v _ (by rw [hl1]; exact hu2)]
        have hstep : incAt (r + 1) v = incAt r v ++ (if uv.1 = v ∨ uv.2 = v then [r] else []) := by
          unfold incAt
          rw [List.range_succ, List.filter_append]
          by_cases hmem : uv.1 = v ∨ uv.2 = v
          · rw [if_pos hmem]; simp [uv, hmem]
          · rw [if_neg hmem]; simp [uv, hmem]
        change _ = (incAt (r + 1) v).length
        rw [hstep]
        by_cases hv2 : v = uv.2
        · subst hv2
          rw [if_pos rfl, read_set_at cnt uv.1 uv.2 _ (by rw [hl]; exact hu1), if_neg hne,
            hv _ hu2, if_pos (Or.inr rfl)]
          simp
        · rw [if_neg hv2, read_set_at cnt uv.1 v _ (by rw [hl]; exact hu1)]
          by_cases hv1 : v = uv.1
          · subst hv1
            rw [if_pos rfl, hv _ hu1, if_pos (Or.inl rfl)]
            simp
          · rw [if_neg hv1, hv v hv', if_neg (by intro h; rcases h with h | h <;> omega)]
            simp
      · have heq : uv.2 = uv.1 := Classical.not_not.mp hne
        rw [if_neg (by intro h; exact hne h.1)]
        refine ⟨hl1, fun v hv' => ?_⟩
        have hstep : incAt (r + 1) v = incAt r v ++ (if uv.1 = v ∨ uv.2 = v then [r] else []) := by
          unfold incAt
          rw [List.range_succ, List.filter_append]
          by_cases hmem : uv.1 = v ∨ uv.2 = v
          · rw [if_pos hmem]; simp [uv, hmem]
          · rw [if_neg hmem]; simp [uv, hmem]
        change _ = (incAt (r + 1) v).length
        rw [hstep, read_set_at cnt uv.1 v _ (by rw [hl]; exact hu1)]
        by_cases hv1 : v = uv.1
        · subst hv1
          rw [if_pos rfl, hv _ hu1, if_pos (Or.inl rfl)]
          simp
        · rw [if_neg hv1, hv v hv', if_neg (by intro h; rcases h with h | h <;> omega)]
          simp
  set cnt := incCounts (k, m, edges)
  have hpre : ∀ r ≤ k,
      let st := (List.range r).foldl (incPrefixStep cnt)
        (0, List.replicate k 0, List.replicate k 0)
      st.1 = ∑ v ∈ Finset.range r, Coordinates.read cnt v ∧
      st.2.1.length = k ∧
      st.2.2.length = k ∧
      (∀ v < r, Coordinates.read st.2.1 v = ∑ v' ∈ Finset.range v, Coordinates.read cnt v') ∧
      (∀ v < r, Coordinates.read st.2.2 v = ∑ v' ∈ Finset.range (v + 1), Coordinates.read cnt v') := by
    intro r
    induction r with
    | zero => intro _; exact ⟨by simp, by simp, by simp, fun _ h => by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range r).foldl (incPrefixStep cnt) (0, List.replicate k 0, List.replicate k 0)
      unfold incPrefixStep
      dsimp only
      refine ⟨by rw [Finset.sum_range_succ, h1], by simp [h2], by simp [h3], fun v hv => ?_, fun v hv => ?_⟩
      · rw [read_set_at st.2.1 r v _ (by rw [h2]; omega)]
        by_cases hvr : v = r
        · subst hvr; rw [if_pos rfl, h1]
        · rw [if_neg hvr]; exact h4 v (by omega)
      · rw [read_set_at st.2.2 r v _ (by rw [h3]; omega)]
        by_cases hvr : v = r
        · subst hvr; rw [if_pos rfl, Finset.sum_range_succ, h1]
        · rw [if_neg hvr]; exact h5 v (by omega)
  obtain ⟨htot_eq, hoff_len, hends_len, hoff_val, hends_val⟩ := hpre k le_rfl
  set pre := incPrefix k cnt
  have htot_eq' : pre.1 = ∑ v ∈ Finset.range k, Coordinates.read cnt v := htot_eq
  have hoff_len' : pre.2.1.length = k := hoff_len
  have hends_len' : pre.2.2.length = k := hends_len
  have hoff_val' : ∀ v < k, Coordinates.read pre.2.1 v = ∑ v' ∈ Finset.range v, Coordinates.read cnt v' := hoff_val
  have hends_val' : ∀ v < k, Coordinates.read pre.2.2 v = ∑ v' ∈ Finset.range (v + 1), Coordinates.read cnt v' := hends_val
  have htot_le : pre.1 ≤ 2 * m := incPrefix_tot_le (k, m, edges)
  have hoff_mono : ∀ v₁ v₂, v₁ < v₂ → v₂ < k →
      Coordinates.read pre.2.1 v₁ + Coordinates.read cnt v₁ ≤ Coordinates.read pre.2.1 v₂ := by
    intro v₁ v₂ hlt hv₂
    rw [hoff_val' v₁ (by omega), hoff_val' v₂ hv₂, ← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hoff_end_le : ∀ v < k, Coordinates.read pre.2.1 v + Coordinates.read cnt v ≤ pre.1 := by
    intro v hv
    rw [hoff_val' v hv, ← Finset.sum_range_succ, htot_eq']
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hinc_le : ∀ r ≤ m, ∀ v < k, (incAt r v).length ≤ Coordinates.read cnt v := by
    intro r hr v hv
    rw [hcnt.2 v hv]
    have hsplit : List.range m = List.range r ++ (List.range (m - r)).map (· + r) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi hj
        by_cases h1 : i < r
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    unfold incAt
    rw [hsplit, List.filter_append, List.length_append]
    exact Nat.le_add_right _ _
  have hscat : ∀ r ≤ m,
      let st := (List.range r).foldl (incScatterStep (k, m, edges))
        (pre.2.1, List.replicate pre.1 0)
      st.1.length = k ∧
      st.2.length = pre.1 ∧
      (∀ v < k, Coordinates.read st.1 v = Coordinates.read pre.2.1 v + (incAt r v).length) ∧
      (∀ v < k, ∀ t (ht : t < (incAt r v).length),
        Coordinates.read st.2 (Coordinates.read pre.2.1 v + t) = (incAt r v)[t]'ht) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨hoff_len, by simp, fun v _ => by simp [incAt], fun v _ t ht => by simp [incAt] at ht⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range r).foldl (incScatterStep (k, m, edges)) (pre.2.1, List.replicate pre.1 0)
      obtain ⟨hu1, hu2⟩ := hedges r (by omega)
      set uv := Coordinates.read edges r
      have hinc_succ : ∀ v, incAt (r + 1) v = incAt r v ++ (if uv.1 = v ∨ uv.2 = v then [r] else []) := by
        intro v
        unfold incAt
        rw [List.range_succ, List.filter_append]
        by_cases hm : uv.1 = v ∨ uv.2 = v
        · rw [if_pos hm]; simp [uv, hm]
        · rw [if_neg hm]; simp [uv, hm]
      have hinc_lt_cnt : ∀ v < k, (uv.1 = v ∨ uv.2 = v) → (incAt r v).length + 1 ≤ Coordinates.read cnt v := by
        intro v hv hmem
        have hle := hinc_le (r + 1) hr v hv
        rw [hinc_succ v, if_pos hmem, List.length_append, List.length_singleton] at hle
        exact hle
      unfold incScatterStep
      dsimp only
      rw [if_pos hu1]
      set p1 := Coordinates.read st.1 uv.1
      set cur1 := st.1.set uv.1 (p1 + 1)
      set fl1 := st.2.set p1 r
      have hp1_eq : p1 = Coordinates.read pre.2.1 uv.1 + (incAt r uv.1).length := h3 uv.1 hu1
      have hp1_lt : p1 < st.2.length := by
        rw [h2, hp1_eq]
        have := hinc_lt_cnt uv.1 hu1 (Or.inl rfl)
        have := hoff_end_le uv.1 hu1
        omega
      have hcur1_len : cur1.length = k := by simp [cur1, h1]
      have hfl1_len : fl1.length = pre.1 := by simp [fl1, h2]
      by_cases hne : uv.2 ≠ uv.1
      · rw [if_pos ⟨hne, hu2⟩]
        set p2 := Coordinates.read cur1 uv.2
        have hp2_eq : p2 = Coordinates.read pre.2.1 uv.2 + (incAt r uv.2).length := by
          change Coordinates.read (st.1.set uv.1 (p1 + 1)) uv.2 = _
          rw [read_set_at st.1 uv.1 uv.2 _ (by rw [h1]; exact hu1), if_neg hne, h3 uv.2 hu2]
        have hp2_lt : p2 < fl1.length := by
          rw [hfl1_len, hp2_eq]
          have := hinc_lt_cnt uv.2 hu2 (Or.inr rfl)
          have := hoff_end_le uv.2 hu2
          omega
        refine ⟨by simp [hcur1_len], by simp [hfl1_len], fun v hv => ?_, fun v hv t ht => ?_⟩
        · rw [read_set_at cur1 uv.2 v _ (by rw [hcur1_len]; exact hu2)]
          by_cases hv2 : v = uv.2
          · subst hv2; rw [if_pos rfl, hp2_eq, hinc_succ uv.2, if_pos (Or.inr rfl)]; simp; omega
          · rw [if_neg hv2, read_set_at st.1 uv.1 v _ (by rw [h1]; exact hu1)]
            by_cases hv1 : v = uv.1
            · subst hv1; rw [if_pos rfl, hp1_eq, hinc_succ uv.1, if_pos (Or.inl rfl)]; simp; omega
            · rw [if_neg hv1, h3 v hv, hinc_succ v, if_neg (by intro h; rcases h with h | h <;> omega)]; simp
        · rw [read_set_at fl1 p2 _ r hp2_lt]
          by_cases hv2 : v = uv.2
          · subst hv2
            by_cases ht_last : t = (incAt r uv.2).length
            · subst ht_last; rw [hp2_eq, if_pos rfl]; simp [hinc_succ uv.2]
            · have ht_lt : t < (incAt r uv.2).length := by
                rw [hinc_succ uv.2, if_pos (Or.inr rfl), List.length_append] at ht; simp at ht; omega
              have hne1 : Coordinates.read pre.2.1 uv.2 + t ≠ p1 := by
                rw [hp1_eq]
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have := hoff_mono uv.2 uv.1 hlt hu1
                  have := hinc_le r (by omega) uv.2 hu2; omega
                · have := hoff_mono uv.1 uv.2 hgt hu2
                  have := hinc_lt_cnt uv.1 hu1 (Or.inl rfl); omega
              rw [hp2_eq, if_neg (by omega), read_set_at st.2 p1 _ r hp1_lt, if_neg hne1, h4 uv.2 hu2 t ht_lt]
              simp [hinc_succ uv.2, List.getElem_append_left ht_lt]
          · have hne2 : Coordinates.read pre.2.1 v + t ≠ p2 := by
              rw [hp2_eq]
              have ht_cnt : t < Coordinates.read cnt v := by
                have hle := hinc_le (r + 1) hr v hv; omega
              have h2_cnt : (incAt r uv.2).length < Coordinates.read cnt uv.2 := by
                have := hinc_lt_cnt uv.2 hu2 (Or.inr rfl); omega
              rcases lt_or_gt_of_ne hv2 with hlt | hgt
              · have := hoff_mono v uv.2 hlt hu2; omega
              · have := hoff_mono uv.2 v hgt hv; omega
            rw [if_neg hne2, read_set_at st.2 p1 _ r hp1_lt]
            by_cases hv1 : v = uv.1
            · subst hv1
              by_cases ht_last : t = (incAt r uv.1).length
              · subst ht_last; rw [hp1_eq, if_pos rfl]; simp [hinc_succ uv.1]
              · have ht_lt : t < (incAt r uv.1).length := by
                  rw [hinc_succ uv.1, if_pos (Or.inl rfl), List.length_append] at ht; simp at ht; omega
                rw [hp1_eq, if_neg (by omega), h4 uv.1 hu1 t ht_lt]
                simp [hinc_succ uv.1, List.getElem_append_left ht_lt]
            · have hne1 : Coordinates.read pre.2.1 v + t ≠ p1 := by
                rw [hp1_eq]
                have ht_cnt : t < Coordinates.read cnt v := by
                  have hle := hinc_le (r + 1) hr v hv; omega
                have h1_cnt : (incAt r uv.1).length < Coordinates.read cnt uv.1 := by
                  have := hinc_lt_cnt uv.1 hu1 (Or.inl rfl); omega
                rcases lt_or_gt_of_ne hv1 with hlt | hgt
                · have := hoff_mono v uv.1 hlt hu1; omega
                · have := hoff_mono uv.1 v hgt hv; omega
              have hsame : incAt (r + 1) v = incAt r v := by
                rw [hinc_succ v, if_neg (by intro h; rcases h with h | h <;> omega)]; simp
              have ht_lt : t < (incAt r v).length := by rwa [hsame] at ht
              rw [if_neg hne1, h4 v hv t ht_lt]
              simp [hsame]
      · have heq : uv.2 = uv.1 := Classical.not_not.mp hne
        rw [if_neg (by intro h; exact hne h.1)]
        refine ⟨hcur1_len, hfl1_len, fun v hv => ?_, fun v hv t ht => ?_⟩
        · rw [read_set_at st.1 uv.1 v _ (by rw [h1]; exact hu1)]
          by_cases hv1 : v = uv.1
          · subst hv1; rw [if_pos rfl, hp1_eq, hinc_succ uv.1, if_pos (Or.inl rfl)]; simp; omega
          · rw [if_neg hv1, h3 v hv, hinc_succ v, if_neg (by intro h; rcases h with h | h <;> omega)]; simp
        · rw [read_set_at st.2 p1 _ r hp1_lt]
          by_cases hv1 : v = uv.1
          · subst hv1
            by_cases ht_last : t = (incAt r uv.1).length
            · subst ht_last; rw [hp1_eq, if_pos rfl]; simp [hinc_succ uv.1]
            · have ht_lt : t < (incAt r uv.1).length := by
                rw [hinc_succ uv.1, if_pos (Or.inl rfl), List.length_append] at ht; simp at ht; omega
              rw [hp1_eq, if_neg (by omega), h4 uv.1 hu1 t ht_lt]
              simp [hinc_succ uv.1, List.getElem_append_left ht_lt]
          · have hne1 : Coordinates.read pre.2.1 v + t ≠ p1 := by
              rw [hp1_eq]
              have ht_cnt : t < Coordinates.read cnt v := by
                have hle := hinc_le (r + 1) hr v hv; omega
              have h1_cnt : (incAt r uv.1).length < Coordinates.read cnt uv.1 := by
                have := hinc_lt_cnt uv.1 hu1 (Or.inl rfl); omega
              rcases lt_or_gt_of_ne hv1 with hlt | hgt
              · have := hoff_mono v uv.1 hlt hu1; omega
              · have := hoff_mono uv.1 v hgt hv; omega
            have hsame : incAt (r + 1) v = incAt r v := by
              rw [hinc_succ v, if_neg (by intro h; rcases h with h | h <;> omega)]; simp
            have ht_lt : t < (incAt r v).length := by rwa [hsame] at ht
            rw [if_neg hne1, h4 v hv t ht_lt]
            simp [hsame]
  obtain ⟨_, hflat_len, _, hflat_val⟩ := hscat m le_rfl
  have hres2_len : res.2.length = pre.1 := hflat_len
  refine ⟨hends_len', by rw [hres2_len]; exact htot_le, fun v => ?_⟩
  -- Prove `Segments.slice res v.val = incAt m v.val`!
  have hslice_eq : Segments.slice res v.val = incAt m v.val := by
    have hstart : Segments.start res v.val = Coordinates.read pre.2.1 v.val := by
      unfold Segments.start
      by_cases hv0 : v.val = 0
      · have hk0 : 0 < k := by have := v.isLt; omega
        rw [hv0, hoff_val' 0 hk0]; simp
      · have hprev : v.val - 1 < k := by have := v.isLt; omega
        change (if v.val = 0 then 0 else (res.1[v.val - 1]?).getD 0) = _
        rw [if_neg hv0]
        change Coordinates.read pre.2.2 (v.val - 1) = _
        rw [hends_val' (v.val - 1) hprev, hoff_val' v.val v.isLt,
          show v.val - 1 + 1 = v.val by omega]
    have hstop : Segments.stop res v.val = Coordinates.read pre.2.1 v.val + (incAt m v.val).length := by
      unfold Segments.stop
      change Coordinates.read pre.2.2 v.val = _
      rw [hends_val' v.val v.isLt, Finset.sum_range_succ, ← hoff_val' v.val v.isLt, hcnt.2 v.val v.isLt]
    have hsize : Segments.size res v.val = (incAt m v.val).length := by
      unfold Segments.size
      rw [hstop, hstart]
      omega
    have hbound : Coordinates.read pre.2.1 v.val + (incAt m v.val).length ≤ res.2.length := by
      rw [hres2_len, ← hcnt.2 v.val v.isLt]
      exact hoff_end_le v.val v.isLt
    unfold Segments.slice
    rw [hsize, hstart]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro t ht1 ht2
      rw [List.getElem_take, List.getElem_drop]
      have hlt : Coordinates.read pre.2.1 v.val + t < res.2.length := by omega
      have hread : Coordinates.read res.2 (Coordinates.read pre.2.1 v.val + t) =
          res.2[Coordinates.read pre.2.1 v.val + t]'hlt := by
        change (res.2[Coordinates.read pre.2.1 v.val + t]?).getD 0 = _
        rw [List.getElem?_eq_getElem hlt]
        rfl
      rw [← hread]
      exact hflat_val v.val v.isLt t ht2
  rw [hslice_eq]
  refine ⟨(List.nodup_range).filter _, ?_, ?_⟩
  · intro e he
    exact List.mem_range.mp (List.mem_filter.mp he).1
  · intro e
    simp [incAt, e.isLt]

end BlockFlow.Word.Program.StartupImpl.Tables
