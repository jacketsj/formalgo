import BlockFlow.Word.Applications.Multi.KCommMath

/-!
# WP7c: Compiled word-RAM solver for `T-k-commodity` (`Multi/KCommRegion.lean`)

Compiles and verifies:
1. `kCommHasNonzeroDemandRegion`: `O(k * n + 1)` region checking `1 ≤ m ∧ ∃ i v, demand i v ≠ 0`.
2. `kCommEmitHighRegion`: `O(k * (n + m) + 1)` region emitting the exact flat stream
   `Code.encode (PublicInput.encode (kCommToHigh x hm hdem))` via a single `OwnedTabulate`.
3. `tKCommodity (a : ℕ) : TKCommodity a`: composes the trivial shortcut and `kCommEmitHighRegion`
   with `highSolverRegion a` and lifts via `solvesNearLinear_of_region`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Setup
open BlockFlow.Word.Applications
open BlockFlow.Word.Applications.Direct

/-! ## 1. `O(k * n + 1)` nonzero-demand check -/

/-- State for scanning all `k * n` demands: `((rem, idx, found, n, m), raw)`. -/
private abbrev DemScanState := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ

private def demScanRem (s : DemScanState) : ℕ := s.1.1
private def demScanFlag (s : DemScanState) : ℕ := s.1.2.2.1

private def demScanStep (s : DemScanState) : DemScanState :=
  let rem := s.1.1
  let idx := s.1.2.1
  let n := s.1.2.2.2.1
  let m := s.1.2.2.2.2
  let raw := s.2
  let i := idx / n
  let v := idx % n
  let o := 9 + 4 * m + i * (1 + 3 * n) + 1 + 3 * v
  let nz := if raw.getD (o + 1) 0 + raw.getD (o + 2) 0 = 0 then 0 else 1
  ((rem - 1, idx + 1, nz, n, m), raw)

private noncomputable def demScanStepRegion : VerifiedRegion demScanStep :=
  verified_action(demScanStep)

private noncomputable def demScanProbe : CheckedProbe (Countdown.more demScanRem demScanFlag) :=
  compile_checked_probe(Countdown.more demScanRem demScanFlag)

private def demScanBound :
    IterationBound (Kernel.call demScanStep demScanStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h1221, h12221, h12222, h2⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hi, hf, hn, hm, hraw⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hnz : (if s.2.getD (9 + 4 * s.1.2.2.2.2 + s.1.2.1 / s.1.2.2.2.1 * (1 + 3 * s.1.2.2.2.1) +
        1 + 3 * (s.1.2.1 % s.1.2.2.2.1) + 1) 0 +
        s.2.getD (9 + 4 * s.1.2.2.2.2 + s.1.2.1 / s.1.2.2.2.1 * (1 + 3 * s.1.2.2.2.1) +
        1 + 3 * (s.1.2.1 % s.1.2.2.2.1) + 2) 0 = 0 then 0 else 1) < m + (k + 1) := by
      split_ifs <;> omega
    exact ⟨SizeOK.nat_iff.mpr (by unfold demScanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold demScanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr hnz, hn, hm, hraw⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hi, hf, hn, hm, hraw⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hi.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hf.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hn.widen (by omega), hm.widen (by omega)⟩⟩⟩⟩,
       hraw.widen (by omega)⟩

private instance : Growth demScanRem := by unfold demScanRem; infer_instance

private noncomputable def demScanLoopRegion :
    VerifiedRegion (Countdown.output demScanRem demScanFlag demScanStep) :=
  VerifiedRegion.countdown demScanRem demScanFlag demScanStep demScanStepRegion demScanProbe
    (fun _ _ => rfl) demScanBound

/-- Returns `1` iff `1 ≤ m` and some commodity demand is nonzero, else `0`. -/
def kCommIsNontrivial (raw : List ℕ) : ℕ :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  if m = 0 then 0
  else (Countdown.output demScanRem demScanFlag demScanStep ((k * n, 0, 0, n, m), raw)).1.2.2.1

private def kCommNtPrep (raw : List ℕ) : DemScanState :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  ((k * n, 0, 0, n, m), raw)

private def kCommNtFin (s : DemScanState) : ℕ :=
  if s.1.2.2.2.2 = 0 then 0 else s.1.2.2.1

private def kCommNtZero (raw : List ℕ) : ℕ × List ℕ := (0, raw)
private def kCommNtUnpack (s : DemScanState) : ℕ × List ℕ := (s.1.2.2.1, s.2)
private def kCommNtTest (raw : List ℕ) : Prop := raw.getD 4 0 = 0
private instance : DecidablePred kCommNtTest := fun raw => inferInstanceAs (Decidable (raw.getD 4 0 = 0))

private noncomputable def kCommNtProbe : CheckedProbe kCommNtTest :=
  compile_checked_probe(kCommNtTest)

/-- Returns `(kCommIsNontrivial raw, raw)` while retaining `raw` for region composition. -/
def kCommIsNontrivialPair (raw : List ℕ) : ℕ × List ℕ := (kCommIsNontrivial raw, raw)

private theorem demScan_snd (rem : ℕ) (s : DemScanState) :
    (Countdown.run demScanFlag demScanStep rem s).2 = s.2 := by
  induction rem generalizing s with
  | zero => rfl
  | succ rem ih =>
    simp only [Countdown.run]
    split_ifs
    · exact ih (demScanStep s)
    · rfl

/-- Compiled `O(k * n + 1)` region computing `kCommIsNontrivialPair`. -/
noncomputable def kCommIsNontrivialPairRegion : VerifiedRegion kCommIsNontrivialPair :=
  (VerifiedRegion.branch kCommNtTest kCommNtProbe
    (verified_action(kCommNtZero))
    (((verified_action(kCommNtPrep)).thenDo demScanLoopRegion).thenDo
      (verified_action(kCommNtUnpack)))).congr (fun raw => by
    unfold kCommIsNontrivialPair kCommIsNontrivial kCommNtTest kCommNtZero kCommNtPrep kCommNtUnpack
    dsimp only [Countdown.output, demScanRem]
    split_ifs
    · rfl
    · exact Prod.ext rfl (demScan_snd _ _))

theorem kCommIsNontrivialPairRegion_cost (raw : List ℕ) :
    kCommIsNontrivialPairRegion.plan.cost raw ≤ 3 * (raw.getD 5 0 * raw.getD 3 0) + 10 := by
  have hcharge : ∀ k s, Countdown.charge demScanFlag demScanStep (fun _ => 1) k s ≤ 3 * k + 1 := by
    intro k
    induction k with
    | zero => intro s; simp [Countdown.charge]
    | succ k ih =>
      intro s; simp only [Countdown.charge]
      split_ifs
      · have := ih (demScanStep s); omega
      · omega
  dsimp only [kCommIsNontrivialPairRegion, VerifiedRegion.congr, VerifiedRegion.branch,
    VerifiedRegion.thenDo, VerifiedRegion.action, Algorithm.congr, Algorithm.branchMetered,
    Algorithm.thenDo, Algorithm.act]
  split_ifs
  · omega
  · dsimp only [demScanLoopRegion, VerifiedRegion.countdown,
      Countdown.metered, demScanRem, kCommNtPrep, demScanStepRegion, VerifiedRegion.action,
      Algorithm.act]
    have h := hcharge (raw.getD 5 0 * raw.getD 3 0)
      ((raw.getD 5 0 * raw.getD 3 0, 0, 0, raw.getD 3 0, raw.getD 4 0), raw)
    omega

theorem kCommIsNontrivial_spec (d : KCommodityData) :
    let raw := Formalgo.Code.encode (Value := ℕ) d.sections
    (kCommIsNontrivial raw = 0 → d.m = 0 ∨ ∀ i v, d.demand i v = 0) ∧
    (kCommIsNontrivial raw ≠ 0 → 1 ≤ d.m ∧ ∃ i v, d.demand i v ≠ 0) := by
  intro raw
  have hhdr := kCommHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧ _ at hhdr
  unfold kCommIsNontrivial
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1]
  by_cases hm0 : d.m = 0
  · rw [if_pos hm0]
    exact ⟨fun _ => Or.inl hm0, fun h => absurd rfl h⟩
  · rw [if_neg hm0]
    have hm1 : 1 ≤ d.m := by omega
    have hn1 : 1 ≤ d.n := kComm_n_pos d hm1
    -- Induction on `rem`
    have hrun : ∀ (rem idx : ℕ), idx + rem = d.k * d.n →
        let fin := Countdown.run demScanFlag demScanStep rem ((rem, idx, 0, d.n, d.m), raw)
        (fin.1.2.2.1 = 0 → ∀ t, idx ≤ t → (ht : t < d.k * d.n) →
          d.demand ⟨t / d.n, kComm_div_lt hn1 ht⟩ ⟨t % d.n, Nat.mod_lt _ hn1⟩ = 0) ∧
        (fin.1.2.2.1 ≠ 0 → ∃ t, idx ≤ t ∧ ∃ (ht : t < d.k * d.n),
          d.demand ⟨t / d.n, kComm_div_lt hn1 ht⟩ ⟨t % d.n, Nat.mod_lt _ hn1⟩ ≠ 0) := by
      intro rem
      induction rem with
      | zero =>
        intro idx hsum
        simp only [Countdown.run]
        exact ⟨fun _ t h1 h2 => by omega, fun h => absurd rfl h⟩
      | succ rem ih =>
        intro idx hsum
        simp only [Countdown.run, demScanFlag, if_true]
        have hidx : idx < d.k * d.n := by omega
        let i0 : Fin d.k := ⟨idx / d.n, kComm_div_lt hn1 hidx⟩
        let v0 : Fin d.n := ⟨idx % d.n, Nat.mod_lt _ hn1⟩
        have hdem := kCommDemand_getD d i0 v0
        change raw.getD _ 0 = (d.demand i0 v0).toNat ∧ raw.getD _ 0 = (-d.demand i0 v0).toNat at hdem
        dsimp only [demScanStep]
        rw [hdem.1, hdem.2]
        by_cases hz : (d.demand i0 v0).toNat + (-d.demand i0 v0).toNat = 0
        · rw [if_pos hz]
          have hd0 : d.demand i0 v0 = 0 := by omega
          have hrec := ih (idx + 1) (by omega)
          refine ⟨fun h0 t ht1 ht2 => ?_, fun hne => ?_⟩
          · by_cases hteq : t = idx
            · subst hteq; exact hd0
            · exact hrec.1 h0 t (by omega) ht2
          · obtain ⟨t, ht1, ht2, htne⟩ := hrec.2 hne
            exact ⟨t, by omega, ht2, htne⟩
        · rw [if_neg hz]
          have hdne : d.demand i0 v0 ≠ 0 := by omega
          have hstop : (Countdown.run demScanFlag demScanStep rem
              ((rem, idx + 1, 1, d.n, d.m), raw)).1.2.2.1 = 1 := by
            cases rem with
            | zero => rfl
            | succ r => simp [Countdown.run, demScanFlag]
          simp only [Nat.add_sub_cancel, hstop]
          exact ⟨fun h => by omega, fun _ => ⟨idx, le_rfl, hidx, hdne⟩⟩
    have hfin := hrun (d.k * d.n) 0 (by omega)
    dsimp only [Countdown.output, demScanRem]
    refine ⟨fun h0 => Or.inr fun i v => ?_, fun hne => ⟨hm1, ?_⟩⟩
    · have ht := hfin.1 h0 (i.val * d.n + v.val) (Nat.zero_le _) (kComm_flat_lt i.isLt v.isLt)
      have hq : (i.val * d.n + v.val) / d.n = i.val := by
        rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn1, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hr : (i.val * d.n + v.val) % d.n = v.val := by
        rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      have hi : (⟨(i.val * d.n + v.val) / d.n, kComm_div_lt hn1 (kComm_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i :=
        Fin.ext hq
      have hv : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn1⟩ : Fin d.n) = v := Fin.ext hr
      rwa [hi, hv] at ht
    · obtain ⟨t, _, ht2, htne⟩ := hfin.2 hne
      exact ⟨⟨t / d.n, kComm_div_lt hn1 ht2⟩, ⟨t % d.n, Nat.mod_lt _ hn1⟩, htne⟩

/-! ## 2. Exact flat-stream emitter `kCommEmitHigh` (`O(k * (n + m) + 1)`) -/

/-- Packed scalar parameters for `kCommEmitHigh`:
`(n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h)`. -/
private abbrev KCommParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Total length of `Code.encode (Value := ℕ) (kCommHighData d hv hm).sections`. -/
def kCommHighLen (n m k : ℕ) : ℕ :=
  9 + 9 * (k * m) + (1 + 3 * (k * n)) + 4 + (1 + 3 * (k * m)) + (1 + 2 * m) + 15 * m + 5

/-- Closed-form `idx`-th word of `Code.encode (Value := ℕ) (kCommHighData d hv hm).sections`. -/
def kCommHighWord (x : List ℕ × KCommParams) (idx : ℕ) : ℕ :=
  let raw := x.1
  let n := x.2.1
  let m := x.2.2.1
  let k := x.2.2.2.1
  let S := x.2.2.2.2.2.1
  let U_h := x.2.2.2.2.2.2.1
  let eps_h := x.2.2.2.2.2.2.2.1
  let upper_h := x.2.2.2.2.2.2.2.2.1
  let pExp := x.2.2.2.2.2.2.2.2.2.1
  let hi_h := x.2.2.2.2.2.2.2.2.2.2
  let n_h := k * n
  let m_h := k * m
  let offDem := 9 + 9 * m_h
  let offBlkHdr := offDem + 1 + 3 * n_h
  let offGrp := offBlkHdr + 4
  let offBlk := offGrp + 1 + 3 * m_h
  let offCirc := offBlk + 1 + 2 * m
  let offHi := offCirc + 15 * m
  if idx < 9 then
    if idx = 0 then m + 7
    else if idx = 1 then 1
    else if idx = 2 then 5
    else if idx = 3 then n_h
    else if idx = 4 then m_h
    else if idx = 5 then U_h
    else if idx = 6 then eps_h
    else if idx = 7 then 1
    else m_h
  else if idx < offDem then
    let rel := idx - 9
    let e' := rel / 9
    let r := rel % 9
    let i := e' / m
    let e := e' % m
    if r = 0 then 8
    else if r = 1 then i * n + raw.getD (9 + 4 * e + 1) 0
    else if r = 2 then i * n + raw.getD (9 + 4 * e + 2) 0
    else if r = 3 then 0
    else if r = 4 then 0
    else if r = 5 then upper_h
    else if r = 6 then 0
    else if r = 7 then
      let so := 9 + 4 * m + k * (1 + 3 * n) + i * (1 + 3 * m) + 1 + 3 * e
      raw.getD (so + 1) 0 * S
    else 0
  else if idx < offBlkHdr then
    let rel := idx - offDem
    if rel = 0 then n_h
    else
      let v' := (rel - 1) / 3
      let r := (rel - 1) % 3
      let i := v' / n
      let v := v' % n
      let doff := 9 + 4 * m + i * (1 + 3 * n) + 1 + 3 * v
      if r = 0 then 2
      else if r = 1 then raw.getD (doff + 1) 0 * S
      else raw.getD (doff + 2) 0 * S
  else if idx < offGrp then
    let rel := idx - offBlkHdr
    if rel = 0 then 1
    else if rel = 1 then 2
    else m
  else if idx < offBlk then
    let rel := idx - offGrp
    if rel = 0 then m_h
    else
      let e' := (rel - 1) / 3
      let r := (rel - 1) % 3
      if r = 0 then 2
      else if r = 1 then e' % m
      else U_h
  else if idx < offCirc then
    let rel := idx - offBlk
    if rel = 0 then m
    else
      let e := (rel - 1) / 2
      let r := (rel - 1) % 2
      if r = 0 then 1 else e
  else if idx < offHi then
    let rel := idx - offCirc
    let e := rel / 15
    let r := rel % 15
    if r = 0 then 4
    else if r = 1 then 1
    else if r = 2 then 2
    else if r = 3 then 3
    else if r = 4 then 0
    else if r = 5 then e
    else if r = 6 then 0
    else if r = 7 then 3
    else if r = 8 then 1
    else if r = 9 then raw.getD (9 + 4 * e + 3) 0 * S
    else if r = 10 then 0
    else if r = 11 then 3
    else if r = 12 then 4
    else if r = 13 then 0
    else 1
  else
    let rel := idx - offHi
    if rel = 0 then 1
    else if rel = 1 then 3
    else if rel = 2 then pExp
    else if rel = 3 then 1
    else hi_h

private def kCommWordKeepFn (z : (List ℕ × KCommParams) × ℕ) :
    ((List ℕ × KCommParams) × ℕ) × ℕ :=
  (z, kCommHighWord z.1 z.2)

private noncomputable def kCommWordKeepRegion :
    VerifiedRegion (fun z : (List ℕ × KCommParams) × ℕ => (z, kCommHighWord z.1 z.2)) :=
  (verified_action(kCommWordKeepFn)).congr (fun _ => rfl)

private noncomputable def kCommWordKeepTree :
    InvariantProgram kCommWordKeepRegion.plan.kernel := .infer _

private noncomputable def kCommWordKeepBound :
    OutputBound (fun z : (List ℕ × KCommParams) × ℕ => (z, kCommHighWord z.1 z.2)) :=
  Classical.choice
    (kCommWordKeepRegion.code.outputBound (ht := kCommWordKeepRegion.growth)
      kCommWordKeepRegion.plan.correct)

private def kCommHighLenOf (x : List ℕ × KCommParams) : ℕ :=
  kCommHighLen x.2.1 x.2.2.1 x.2.2.2.1

private noncomputable def kCommTabPlan :
    Algorithm (fun x : List ℕ × KCommParams =>
      (x, (List.range (kCommHighLenOf x)).map (kCommHighWord x))) :=
  OwnedTabulate.plan kCommHighWord kCommWordKeepRegion.plan kCommHighLenOf

private instance : Growth kCommTabPlan.cost := by
  letI := kCommWordKeepRegion.growth
  change Growth (fun x : List ℕ × KCommParams =>
    kCommHighLenOf x + 1 +
      OwnedTabulate.traverseWork kCommHighWord kCommWordKeepRegion.plan kCommHighLenOf x)
  unfold OwnedTabulate.traverseWork kCommHighLenOf kCommHighLen
  infer_instance

private noncomputable def kCommTabTree : InvariantProgram kCommTabPlan.kernel :=
  OwnedTabulate.tree kCommHighWord kCommWordKeepRegion.plan kCommHighLenOf
    kCommWordKeepRegion.code kCommWordKeepTree kCommWordKeepBound

private noncomputable def kCommTabRegion :
    VerifiedRegion (fun x : List ℕ × KCommParams =>
      (x, (List.range (kCommHighLenOf x)).map (kCommHighWord x))) :=
  VerifiedRegion.ofPlan kCommTabPlan (compile_invariant_region(kCommTabTree))

/-- Pure function computing `Code.encode (PublicInput.encode (kCommToHigh x hm hdem))`. -/
def kCommEmitHigh (raw : List ℕ) : List ℕ :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let eps := raw.getD 7 0
  let clogM := (Arith.clogAndPow2 (m + 2)).1
  let M := (k + 1) * (m + 1) * U * U
  let S := 8 * M
  let U_h := S * U
  let eps_h := 4 * M * U
  let upper_h := 2 * k * U * U * U * U_h
  let pExp := 4 * (U / eps + 1) * (clogM + 1)
  let hi_h := 2 * k * U * U * U_h
  let params : KCommParams := (n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h)
  (List.range (kCommHighLen n m k)).map (kCommHighWord (raw, params))

private def kCommEmitPrep0 (raw : List ℕ) : ℕ × List ℕ := (raw.getD 4 0 + 2, raw)

private def kCommEmitPrep1 (z : (ℕ × ℕ) × List ℕ) : List ℕ × KCommParams :=
  let clogM := z.1.1
  let raw := z.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let eps := raw.getD 7 0
  let M := (k + 1) * (m + 1) * U * U
  let S := 8 * M
  let U_h := S * U
  let eps_h := 4 * M * U
  let upper_h := 2 * k * U * U * U * U_h
  let pExp := 4 * (U / eps + 1) * (clogM + 1)
  let hi_h := 2 * k * U * U * U_h
  (raw, (n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h))

/-- Compiled `O(k * (n + m) + log(m + 2) + 1)` region computing `kCommEmitHigh`. -/
noncomputable def kCommEmitHighRegion : VerifiedRegion kCommEmitHigh :=
  (((((verified_action(kCommEmitPrep0)).thenDo
    (Arith.clogAndPow2Region.first (List ℕ))).thenDo
    (verified_action(kCommEmitPrep1))).thenDo
    kCommTabRegion).thenDo
    (verified_action(fun z : (List ℕ × KCommParams) × List ℕ => z.2))).congr (fun _ => rfl)

theorem kCommEmitHighRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    kCommEmitHighRegion.plan.cost raw ≤
      6 * kCommHighLen n m k + 6 * Nat.log2 (m + 2) + 30 := by
  intro n m k
  have hc1 := Arith.clogAndPow2Region_cost (m + 2)
  have hc2 := ownedTabulate_action_cost kCommHighLenOf kCommHighWord kCommWordKeepRegion.plan
    (fun _ => rfl) (kCommEmitPrep1 (Arith.clogAndPow2 (m + 2), raw))
  change ((((1 + Arith.clogAndPow2Region.plan.cost (m + 2)) + 1) +
    kCommTabRegion.plan.cost (kCommEmitPrep1 (Arith.clogAndPow2 (m + 2), raw))) + 1) ≤ _
  have htab : kCommTabRegion.plan.cost (kCommEmitPrep1 (Arith.clogAndPow2 (m + 2), raw)) =
      6 * kCommHighLen n m k + 4 := hc2
  rw [htab]
  omega

private theorem int_mul_nat_toNat (z : ℤ) (s : ℕ) : (z * (s : ℤ)).toNat = z.toNat * s := by
  cases z with
  | ofNat a => rw [Int.ofNat_eq_natCast, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
  | negSucc a =>
    have h1 : (Int.negSucc a * (s : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (Int.negSucc_lt_zero a)) (Nat.cast_nonneg s)
    rw [Int.toNat_of_nonpos h1]; simp

/-- Exactness of `kCommEmitHigh`: emits `Code.encode (PublicInput.encode (kCommToHigh x hm hdem))`. -/
theorem kCommEmitHigh_eq (x : KCommodityInput) (hm : 1 ≤ x.1.m)
    (hdem : ∃ i v, x.1.demand i v ≠ 0) :
    kCommEmitHigh (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) =
      Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kCommToHigh x hm hdem)) := by
  set d := x.1
  set h := kCommHighData d x.2 hm
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hn : 1 ≤ d.n := kComm_n_pos d hm
  have hU : 1 ≤ d.U := kComm_U_pos x.2
  have hM : 1 ≤ kCommMult d := by
    unfold kCommMult
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hU)
  have hS : 1 ≤ kCommScale d := by unfold kCommScale; omega
  have hUh : 1 ≤ kCommUh d := Nat.mul_pos hS hU
  have hhdr := kCommHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧
    raw.getD 6 0 = d.U ∧ raw.getD 7 0 = d.eps at hhdr
  -- Expand the target `Code.encode h.sections` into concatenated pieces
  set S := kCommScale d
  set U_h := kCommUh d
  set eps_h := 4 * kCommMult d * d.U
  set upper_h := 2 * d.k * d.U ^ 3 * U_h
  set hi_h := 2 * d.k * d.U ^ 2 * U_h
  let secHdr : List ℕ := [d.m + 7, 1, 5, d.k * d.n, d.k * d.m, U_h, eps_h, 1, d.k * d.m]
  let secEdge : List ℕ := (List.ofFn h.toNetData.edgeRow).flatMap (fun r => r.length :: r)
  let secDem : List ℕ := encodeSec (List.ofFn fun v => NetData.signed (h.demand v))
  let secBlkHdr : List ℕ := [1, 2, d.m, d.m]
  let secGrp : List ℕ := encodeSec (List.ofFn fun e' : Fin h.m => [(h.group e').val, h.coeff e'])
  let secBlk : List ℕ := encodeSec (List.ofFn fun j : Fin h.J => [(h.block j).val])
  let secCirc : List ℕ :=
    (List.ofFn fun B : Fin h.K => circuitRows h.U (h.cost B).circuit).flatMap encodeSec
  let secHi : List ℕ := [1, 3, d.pExp, 1, hi_h]
  have htarget : Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kCommToHigh x hm hdem)) =
      secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi := by
    change Formalgo.Code.encode (Value := ℕ) h.sections = _
    rw [code_encode_sections]
    have hseclen : h.sections.length = d.m + 7 := by
      unfold HighData.sections CircData.sections NetData.sections
      simp [h, kCommHighData]
    rw [hseclen]
    unfold HighData.sections CircData.sections NetData.sections
    simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    dsimp only [secHdr, secEdge, secDem, secBlkHdr, secGrp, secBlk, secCirc, secHi]
    have h1 : encodeSec [[h.n, h.m, h.U, h.eps, h.delta]] = [1, 5, d.k * d.n, d.k * d.m, U_h, eps_h, 1] := rfl
    have h2 : encodeSec (List.ofFn h.toNetData.edgeRow) = (d.k * d.m) :: secEdge := by
      unfold encodeSec; simp [secEdge, h, kCommHighData]
    have h3 : encodeSec [[h.J, h.K]] = [1, 2, d.m, d.m] := rfl
    have h4 : encodeSec [[h.p, h.lo, h.hi]] = [1, 3, d.pExp, 1, hi_h] := rfl
    rw [h1, h2, h3, h4]
    simp [List.cons_append]; rfl
  have hlenHdr : secHdr.length = 9 := rfl
  have hlenEdge : secEdge.length = 9 * (d.k * d.m) := by
    have := flatMap_ofFn_uniform_length (w := 8) h.toNetData.edgeRow
      (fun e => by simp [NetData.edgeRow, NetData.signed])
    dsimp only [secEdge]; rw [this]; dsimp only [h, kCommHighData]; ring
  have hlenDem : secDem.length = 1 + 3 * (d.k * d.n) := by
    unfold secDem encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => by simp [NetData.signed])]
    dsimp only [h, kCommHighData]; ring
  have hlenBlkHdr : secBlkHdr.length = 4 := rfl
  have hlenGrp : secGrp.length = 1 + 3 * (d.k * d.m) := by
    unfold secGrp encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    dsimp only [h, kCommHighData]; ring
  have hlenBlk : secBlk.length = 1 + 2 * d.m := by
    unfold secBlk encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 1) _ (fun _ => rfl)]
    dsimp only [h, kCommHighData]; ring
  have hcirc_row (e : Fin d.m) :
      encodeSec (circuitRows h.U (h.cost e).circuit) =
        [4, 1, 2, 3, 0, e.val, 0, 3, 1, d.cap e * S, 0, 3, 4, 0, 1] := by
    dsimp only [h, kCommHighData, divBlockCost]
    rw [divCircuit_rows U_h hUh d.m e (d.cap e * S)]
    rfl
  have hlenCirc : secCirc.length = 15 * d.m := by
    dsimp only [secCirc]; rw [List.length_flatMap]
    have hmap : (List.ofFn fun B : Fin h.K => circuitRows h.U (h.cost B).circuit).map
        (fun s => (encodeSec s).length) = List.replicate d.m 15 := by
      apply List.ext_getElem
      · simp [h, kCommHighData]
      · intro idx _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        have hidx_m : idx < d.m := by simpa [h, kCommHighData] using h2
        exact congrArg List.length (hcirc_row ⟨idx, hidx_m⟩)
    rw [hmap, List.sum_replicate, smul_eq_mul]; ring
  have hlenHi : secHi.length = 5 := rfl
  have htarget_len :
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kCommToHigh x hm hdem))).length =
        kCommHighLen d.n d.m d.k := by
    rw [htarget]
    simp only [List.length_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp, hlenBlk,
      hlenCirc, hlenHi]
    unfold kCommHighLen; omega
  -- Compare element-by-element via `List.ext_getElem`
  have hlhs_eq : kCommEmitHigh raw =
      (List.range (kCommHighLen d.n d.m d.k)).map
        (kCommHighWord (raw, (d.n, d.m, d.k, d.U, S, U_h, eps_h, upper_h, d.pExp, hi_h))) := by
    change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧
      raw.getD 6 0 = d.U ∧ raw.getD 7 0 = d.eps at hhdr
    unfold kCommEmitHigh
    dsimp only
    rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2, Arith.clogAndPow2_fst]
    have hM_eq : (d.k + 1) * (d.m + 1) * d.U * d.U = kCommMult d := by
      unfold kCommMult; ring
    have hS_eq : 8 * ((d.k + 1) * (d.m + 1) * d.U * d.U) = S := by
      rw [hM_eq]; rfl
    have heps_eq : 4 * ((d.k + 1) * (d.m + 1) * d.U * d.U) * d.U = eps_h := by
      rw [hM_eq]
    have hp_eq : 4 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1) = d.pExp := rfl
    have htuple :
        (d.n, d.m, d.k, d.U, 8 * ((d.k + 1) * (d.m + 1) * d.U * d.U),
          8 * ((d.k + 1) * (d.m + 1) * d.U * d.U) * d.U,
          4 * ((d.k + 1) * (d.m + 1) * d.U * d.U) * d.U,
          2 * d.k * d.U * d.U * d.U * (8 * ((d.k + 1) * (d.m + 1) * d.U * d.U) * d.U),
          4 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1),
          2 * d.k * d.U * d.U * (8 * ((d.k + 1) * (d.m + 1) * d.U * d.U) * d.U)) =
        (d.n, d.m, d.k, d.U, S, U_h, eps_h, upper_h, d.pExp, hi_h) := by
      rw [hS_eq, heps_eq, hp_eq]
      have hSU : S * d.U = U_h := rfl
      rw [hSU]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (Prod.ext rfl (Prod.ext (by dsimp only [upper_h]; ring) (Prod.ext rfl (by dsimp only [hi_h]; ring)))))))))
    rw [htuple]
  change kCommEmitHigh raw = _
  rw [hlhs_eq]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, htarget_len]
  · intro idx hidx1 hidx2
    have hidx : idx < kCommHighLen d.n d.m d.k := by simpa using hidx1
    rw [List.getElem_map, List.getElem_range]
    -- Turn RHS `[idx]` into `.getD idx 0`
    have hrhs_getD :
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kCommToHigh x hm hdem)))[idx]'hidx2 =
        (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 := by
      rw [← List.getD_eq_getElem _ 0 hidx2]
      simp only [htarget]
    rw [hrhs_getD]
    set n_h := d.k * d.n
    set m_h := d.k * d.m
    set offDem := 9 + 9 * m_h
    set offBlkHdr := offDem + 1 + 3 * n_h
    set offGrp := offBlkHdr + 4
    set offBlk := offGrp + 1 + 3 * m_h
    set offCirc := offBlk + 1 + 2 * d.m
    set offHi := offCirc + 15 * d.m
    -- Helper: split `(a ++ b).getD k 0`
    have hget_append : ∀ (a b : List ℕ) (t : ℕ),
        (a ++ b).getD t 0 = if t < a.length then a.getD t 0 else b.getD (t - a.length) 0 := by
      intro a b t
      rw [List.getD_eq_getElem?_getD]
      split_ifs with hlt
      · rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      · rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    unfold kCommHighWord
    dsimp only
    by_cases h1 : idx < 9
    · rw [if_pos h1]
      have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
          secHdr.getD idx 0 := by
        simp only [List.append_assoc, hget_append, hlenHdr, h1, ↓reduceIte]
      rw [hsec]
      interval_cases idx <;> rfl
    · rw [if_neg h1]
      by_cases h2 : idx < offDem
      · rw [if_pos h2]
        have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
            secEdge.getD (idx - 9) 0 := by
          simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge]
          rw [if_neg h1, if_pos (by omega)]
        rw [hsec]
        set rel := idx - 9
        set e'Val := rel / 9
        set r := rel % 9
        have he'Lt : e'Val < m_h := by omega
        let e' : Fin h.m := ⟨e'Val, he'Lt⟩
        let i : Fin d.k := ⟨e'Val / d.m, kComm_div_lt hm he'Lt⟩
        let e : Fin d.m := ⟨e'Val % d.m, Nat.mod_lt _ hm⟩
        have hrel_eq : rel = e'.val * 9 + r := by
          dsimp only [e', e'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rel 9).symm
        have hr_lt : r < 9 := Nat.mod_lt rel (by decide)
        by_cases hr0 : r = 0
        · rw [if_pos hr0]
          have hidx0 : rel = e'.val * 9 := by omega
          rw [hidx0]
          -- At position `e' * 9` sits the row length `8`
          have hlen_at : ∀ (k : ℕ) (f : Fin k → List ℕ) (hw : ∀ a, (f a).length = 8) (a : Fin k),
              ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (a.val * 9) 0 = 8 := by
            intro k f hw a
            induction k with
            | zero => exact Fin.elim0 a
            | succ k ih =>
              rw [List.ofFn_succ, List.flatMap_cons]
              cases a using Fin.cases with
              | zero => simp [hw 0]
              | succ a' =>
                have hlen0 : ((f 0).length :: f 0).length = 9 := by simp [hw 0]
                rw [hget_append, hlen0, if_neg (by simp)]
                have hsub : (a'.val + 1) * 9 - 9 = a'.val * 9 := by omega
                simp only [Fin.val_succ, hsub]
                exact ih (fun z => f z.succ) (fun z => hw z.succ) a'
          exact (hlen_at _ h.toNetData.edgeRow (fun z => by simp [NetData.edgeRow, NetData.signed]) e').symm
        · rw [if_neg hr0]
          have hrel' : rel = e'.val * (8 + 1) + 1 + (r - 1) := by omega
          rw [hrel']
          have huni := flatMap_ofFn_uniform_getD (w := 8) h.toNetData.edgeRow
            (fun z => by simp [NetData.edgeRow, NetData.signed]) e' (r - 1) (by omega)
          change _ = ((List.ofFn h.toNetData.edgeRow).flatMap (fun row => row.length :: row)).getD
            (e'.val * (8 + 1) + 1 + (r - 1)) 0
          rw [huni]
          have hedg := kCommEdge_getD d e
          have hst := kCommStart_getD d i e
          change raw.getD (9 + 4 * e.val + 1) 0 = (d.tail e).val ∧
            raw.getD (9 + 4 * e.val + 2) 0 = (d.head e).val ∧ _ at hedg
          change raw.getD _ 0 = (d.start i e).toNat ∧ _ at hst
          have hst_pos : 1 ≤ d.start i e := x.2.start_pos i e
          have htoNat_mul : (d.start i e * (S : ℤ)).toNat = (d.start i e).toNat * S :=
            int_mul_nat_toNat (d.start i e) S
          have hneg_zero : (-(d.start i e * (S : ℤ))).toNat = 0 :=
            Int.toNat_of_nonpos (neg_nonpos.mpr
              (mul_nonneg (by omega : (0 : ℤ) ≤ d.start i e) (Nat.cast_nonneg S)))
          have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
          rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr
          · simp [hr, NetData.edgeRow, NetData.signed, h, kCommHighData, e']
            exact (List.getD_eq_getElem?_getD ..).symm.trans hedg.1
          · simp [hr, NetData.edgeRow, NetData.signed, h, kCommHighData, e']
            exact (List.getD_eq_getElem?_getD ..).symm.trans hedg.2.1
          · simp [hr, NetData.edgeRow, NetData.signed, h, kCommHighData]
          · simp [hr, NetData.edgeRow, NetData.signed, h, kCommHighData]
          · simp [hr, NetData.edgeRow, NetData.signed, h, kCommHighData, upper_h]
            have hz : (2 * (d.k : ℤ) * (d.U : ℤ) ^ 3 * (kCommUh d : ℤ)) =
                ((2 * d.k * d.U ^ 3 * kCommUh d : ℕ) : ℤ) := by push_cast; ring
            rw [hz, Int.toNat_natCast]
          · simp [hr, NetData.edgeRow, NetData.signed, h, kCommHighData]
            have hz : -(2 * (d.k : ℤ) * (d.U : ℤ) ^ 3 * (kCommUh d : ℤ)) ≤ 0 :=
              neg_nonpos.mpr (by positivity)
            rw [Int.toNat_of_nonpos hz]
          · rw [hr]
            simp only [if_neg (by decide : ¬ (7 = 1)), if_neg (by decide : ¬ (7 = 2)),
              if_neg (by decide : ¬ (7 = 3)), if_neg (by decide : ¬ (7 = 4)),
              if_neg (by decide : ¬ (7 = 5)), if_neg (by decide : ¬ (7 = 6)), if_pos rfl]
            change raw.getD _ 0 * S = (h.start e').toNat
            rw [hst.1]; exact htoNat_mul.symm
          · rw [hr]
            simp only [if_neg (by decide : ¬ (8 = 1)), if_neg (by decide : ¬ (8 = 2)),
              if_neg (by decide : ¬ (8 = 3)), if_neg (by decide : ¬ (8 = 4)),
              if_neg (by decide : ¬ (8 = 5)), if_neg (by decide : ¬ (8 = 6)),
              if_neg (by decide : ¬ (8 = 7))]
            change 0 = (-h.start e').toNat
            exact hneg_zero.symm
      · rw [if_neg h2]
        by_cases h3 : idx < offBlkHdr
        · rw [if_pos h3]
          have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
              secDem.getD (idx - offDem) 0 := by
            simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge, hlenDem]
            rw [if_neg h1, if_neg (by omega), if_pos (by omega)]
            congr 1; omega
          rw [hsec]
          set rel := idx - offDem
          by_cases hrel0 : rel = 0
          · rw [if_pos hrel0, hrel0]; simp [secDem, encodeSec, h, kCommHighData]
          · rw [if_neg hrel0]
            have hrel_lt : rel - 1 < 3 * n_h := by omega
            set v'Val := (rel - 1) / 3
            set r := (rel - 1) % 3
            have hv'Lt : v'Val < n_h := by omega
            let v' : Fin h.n := ⟨v'Val, hv'Lt⟩
            let i : Fin d.k := ⟨v'Val / d.n, kComm_div_lt hn hv'Lt⟩
            let v : Fin d.n := ⟨v'Val % d.n, Nat.mod_lt _ hn⟩
            have hsec_sub : secDem.getD rel 0 =
                ((List.ofFn fun u : Fin h.n => NetData.signed (h.demand u)).flatMap
                  (fun row => row.length :: row)).getD (rel - 1) 0 := by
              unfold secDem encodeSec
              conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
              rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
            rw [hsec_sub]
            have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
            have hrel_eq : rel - 1 = v'.val * 3 + r := by
              dsimp only [v', v'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 3).symm
            by_cases hr0 : r = 0
            · rw [if_pos hr0, show rel - 1 = v'.val * 3 by omega]
              have hlen_at : ∀ (k : ℕ) (f : Fin k → List ℕ) (hw : ∀ a, (f a).length = 2) (a : Fin k),
                  ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (a.val * 3) 0 = 2 := by
                intro k f hw a
                induction k with
                | zero => exact Fin.elim0 a
                | succ k ih =>
                  rw [List.ofFn_succ, List.flatMap_cons]
                  cases a using Fin.cases with
                  | zero => simp [hw 0]
                  | succ a' =>
                    have hlen0 : ((f 0).length :: f 0).length = 3 := by simp [hw 0]
                    rw [hget_append, hlen0, if_neg (by simp)]
                    have hsub : (a'.val + 1) * 3 - 3 = a'.val * 3 := by omega
                    simp only [Fin.val_succ, hsub]
                    exact ih (fun z => f z.succ) (fun z => hw z.succ) a'
              exact (hlen_at _ _ (fun _ => rfl) v').symm
            · rw [if_neg hr0, show rel - 1 = v'.val * (2 + 1) + 1 + (r - 1) by omega]
              rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) v' (r - 1) (by omega)]
              have hdemG := kCommDemand_getD d i v
              change raw.getD _ 0 = (d.demand i v).toNat ∧ raw.getD _ 0 = (-d.demand i v).toNat at hdemG
              have htoNat_pos : (d.demand i v * (S : ℤ)).toNat = (d.demand i v).toNat * S :=
                int_mul_nat_toNat (d.demand i v) S
              have htoNat_neg : (-(d.demand i v * (S : ℤ))).toNat = (-d.demand i v).toNat * S := by
                have hneg : -(d.demand i v * (S : ℤ)) = (-d.demand i v) * (S : ℤ) := by ring
                rw [hneg]
                exact int_mul_nat_toNat (-d.demand i v) S
              rcases (by omega : r = 1 ∨ r = 2) with hr | hr
              · rw [hr, if_pos rfl]
                change raw.getD _ 0 * S = (h.demand v').toNat
                rw [hdemG.1]; exact htoNat_pos.symm
              · rw [hr, if_neg (by decide : ¬ (2 = 1))]
                change raw.getD _ 0 * S = (-h.demand v').toNat
                rw [hdemG.2]; exact htoNat_neg.symm
        · rw [if_neg h3]
          by_cases h4 : idx < offGrp
          · rw [if_pos h4]
            have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
                secBlkHdr.getD (idx - offBlkHdr) 0 := by
              simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr]
              rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              congr 1; omega
            rw [hsec]
            have hrel_lt : idx - offBlkHdr < 4 := by omega
            generalize idx - offBlkHdr = rel at hrel_lt ⊢
            interval_cases rel <;> rfl
          · rw [if_neg h4]
            by_cases h5 : idx < offBlk
            · rw [if_pos h5]
              have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
                  secGrp.getD (idx - offGrp) 0 := by
                simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp]
                rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                congr 1; omega
              rw [hsec]
              set rel := idx - offGrp
              by_cases hrel0 : rel = 0
              · rw [if_pos hrel0, hrel0]; simp [secGrp, encodeSec, h, kCommHighData]
              · rw [if_neg hrel0]
                set e'Val := (rel - 1) / 3
                set r := (rel - 1) % 3
                have he'Lt : e'Val < m_h := by omega
                let e' : Fin h.m := ⟨e'Val, he'Lt⟩
                have hsec_sub : secGrp.getD rel 0 =
                    ((List.ofFn fun u : Fin h.m => [(h.group u).val, h.coeff u]).flatMap
                      (fun row => row.length :: row)).getD (rel - 1) 0 := by
                  unfold secGrp encodeSec
                  conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
                rw [hsec_sub]
                have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
                have hrel_eq : rel - 1 = e'.val * 3 + r := by
                  dsimp only [e', e'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 3).symm
                by_cases hr0 : r = 0
                · rw [if_pos hr0, show rel - 1 = e'.val * 3 by omega]
                  have hlen_at : ∀ (k : ℕ) (f : Fin k → List ℕ) (hw : ∀ a, (f a).length = 2) (a : Fin k),
                      ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (a.val * 3) 0 = 2 := by
                    intro k f hw a
                    induction k with
                    | zero => exact Fin.elim0 a
                    | succ k ih =>
                      rw [List.ofFn_succ, List.flatMap_cons]
                      cases a using Fin.cases with
                      | zero => simp [hw 0]
                      | succ a' =>
                        have hlen0 : ((f 0).length :: f 0).length = 3 := by simp [hw 0]
                        rw [hget_append, hlen0, if_neg (by simp)]
                        have hsub : (a'.val + 1) * 3 - 3 = a'.val * 3 := by omega
                        simp only [Fin.val_succ, hsub]
                        exact ih (fun z => f z.succ) (fun z => hw z.succ) a'
                  exact (hlen_at _ _ (fun _ => rfl) e').symm
                · rw [if_neg hr0, show rel - 1 = e'.val * (2 + 1) + 1 + (r - 1) by omega]
                  rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) e' (r - 1) (by omega)]
                  rcases (by omega : r = 1 ∨ r = 2) with hr | hr
                  · simp [hr, h, kCommHighData, e']
                  · simp [hr, h, kCommHighData, U_h]
            · rw [if_neg h5]
              by_cases h6 : idx < offCirc
              · rw [if_pos h6]
                have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
                    secBlk.getD (idx - offBlk) 0 := by
                  simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr,
                    hlenGrp, hlenBlk]
                  rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_pos (by omega)]
                  congr 1; omega
                rw [hsec]
                set rel := idx - offBlk
                by_cases hrel0 : rel = 0
                · rw [if_pos hrel0, hrel0]; simp [secBlk, encodeSec, h, kCommHighData]
                · rw [if_neg hrel0]
                  set eVal := (rel - 1) / 2
                  set r := (rel - 1) % 2
                  have heLt : eVal < d.m := by omega
                  let e : Fin h.J := ⟨eVal, heLt⟩
                  have hsec_sub : secBlk.getD rel 0 =
                      ((List.ofFn fun j : Fin h.J => [(h.block j).val]).flatMap
                        (fun row => row.length :: row)).getD (rel - 1) 0 := by
                    unfold secBlk encodeSec
                    conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
                  rw [hsec_sub]
                  have hr_lt : r < 2 := Nat.mod_lt _ (by decide)
                  have hrel_eq : rel - 1 = e.val * 2 + r := by
                    dsimp only [e, eVal, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 2).symm
                  by_cases hr0 : r = 0
                  · rw [if_pos hr0, show rel - 1 = e.val * 2 by omega]
                    have hlen_at : ∀ (k : ℕ) (f : Fin k → List ℕ) (hw : ∀ a, (f a).length = 1) (a : Fin k),
                        ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (a.val * 2) 0 = 1 := by
                      intro k f hw a
                      induction k with
                      | zero => exact Fin.elim0 a
                      | succ k ih =>
                        rw [List.ofFn_succ, List.flatMap_cons]
                        cases a using Fin.cases with
                        | zero => simp [hw 0]
                        | succ a' =>
                          have hlen0 : ((f 0).length :: f 0).length = 2 := by simp [hw 0]
                          rw [hget_append, hlen0, if_neg (by simp only [Fin.val_succ]; omega)]
                          have hsub : (a'.val + 1) * 2 - 2 = a'.val * 2 := by omega
                          simp only [Fin.val_succ, hsub]
                          exact ih (fun z => f z.succ) (fun z => hw z.succ) a'
                    exact (hlen_at _ _ (fun _ => rfl) e).symm
                  · rw [if_neg hr0, show rel - 1 = e.val * (1 + 1) + 1 + 0 by omega]
                    rw [flatMap_ofFn_uniform_getD (w := 1) _ (fun _ => rfl) e 0 (by decide)]
                    simp [h, kCommHighData, e]
              · rw [if_neg h6]
                by_cases h7 : idx < offHi
                · rw [if_pos h7]
                  have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
                      secCirc.getD (idx - offCirc) 0 := by
                    simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr,
                      hlenGrp, hlenBlk, hlenCirc]
                    rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                    congr 1; omega
                  rw [hsec]
                  set rel := idx - offCirc
                  set eVal := rel / 15
                  set r := rel % 15
                  have heLt : eVal < d.m := by omega
                  let e : Fin d.m := ⟨eVal, heLt⟩
                  have hr_lt : r < 15 := Nat.mod_lt _ (by decide)
                  have hrel_eq : rel = e.val * 15 + r := by
                    dsimp only [e, eVal, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rel 15).symm
                  have hcirc_get : secCirc.getD rel 0 =
                      ([4, 1, 2, 3, 0, e.val, 0, 3, 1, d.cap e * S, 0, 3, 4, 0, 1]).getD r 0 := by
                    rw [hrel_eq]
                    have hw15 : ∀ B : Fin h.K, (encodeSec (circuitRows h.U (h.cost B).circuit)).length = 15 :=
                      fun B => by rw [hcirc_row B]; rfl
                    have hfm := flatMap_ofFn_encodeSec_getD
                      (fun B : Fin h.K => circuitRows h.U (h.cost B).circuit) hw15 e r hr_lt
                    change ((List.ofFn fun B : Fin h.K => circuitRows h.U (h.cost B).circuit).flatMap
                      encodeSec).getD (e.val * 15 + r) 0 = _
                    rw [hfm, hcirc_row e]
                  rw [hcirc_get]
                  have hedg := kCommEdge_getD d e
                  change _ ∧ _ ∧ raw.getD (9 + 4 * e.val + 3) 0 = d.cap e at hedg
                  rw [hedg.2.2]
                  interval_cases r <;> rfl
                · rw [if_neg h7]
                  have hsec : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi).getD idx 0 =
                      secHi.getD (idx - offHi) 0 := by
                    simp only [List.append_assoc, hget_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr,
                      hlenGrp, hlenBlk, hlenCirc]
                    rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                    congr 1; omega
                  rw [hsec]
                  have hrel_lt : idx - offHi < 5 := by unfold kCommHighLen at hidx; omega
                  generalize idx - offHi = rel at hrel_lt ⊢
                  interval_cases rel <;> rfl

/-! ## 3. Full `T-k-commodity` theorem (`tKCommodity`) -/

private abbrev KCommBranchIn := (ℕ × List ℕ) × List ℕ
private def kCommBranchTest (z : KCommBranchIn) : Prop := z.1.1 = 0
private instance : DecidablePred kCommBranchTest := fun z => inferInstanceAs (Decidable (z.1.1 = 0))
private noncomputable def kCommBranchProbe : CheckedProbe kCommBranchTest :=
  compile_checked_probe(kCommBranchTest)

private def kCommTriv0 (z : KCommBranchIn) : ℕ × KCommBranchIn :=
  (z.1.2.getD 5 0 * z.1.2.getD 4 0, z)

private def kCommTriv1 (z : List (ℕ × ℕ) × KCommBranchIn) : ℕ × (List (ℕ × ℕ) × KCommBranchIn) :=
  (0, z)

private def kCommTriv2 (z : List (ℕ × ℕ) × (List (ℕ × ℕ) × KCommBranchIn)) : Output :=
  (1, 1, z.2.1, z.1)

private def kCommDropFlag (z : KCommBranchIn) : List ℕ × List ℕ := (z.1.2, z.2)

/-- **T-k-commodity:** `(1 + ε)`-approximate minimum-congestion `k`-commodity flow in
`Õ(k · (n + m) / ε)` word-RAM time. -/
theorem tKCommodity (a : ℕ) : TKCommodity a := by
  obtain ⟨highRun, R_high, C_tapeH, d_tapeH, C_costH, d_costH, _C_metH, _d_metH, hHigh⟩ :=
    highSolverRegion a
  let run : List ℕ × List ℕ → Output := fun inp =>
    if kCommIsNontrivial inp.1 = 0 then
      (1, 1, List.replicate (inp.1.getD 5 0 * inp.1.getD 4 0) (0, 0), [])
    else
      highRun (kCommEmitHigh inp.1, inp.2)
  let R_triv : VerifiedRegion (fun z : KCommBranchIn =>
      ((1, 1, List.replicate (z.1.2.getD 5 0 * z.1.2.getD 4 0) (0, 0), []) : Output)) :=
    (((((verified_action(kCommTriv0)).thenDo
      (zeroPairsRegion.first KCommBranchIn)).thenDo
      (verified_action(kCommTriv1))).thenDo
      (zeroPairsRegion.first (List (ℕ × ℕ) × KCommBranchIn))).thenDo
      (verified_action(kCommTriv2))).congr (fun _ => rfl)
  let R_nt : VerifiedRegion (fun z : KCommBranchIn =>
      highRun (kCommEmitHigh z.1.2, z.2)) :=
    (((verified_action(kCommDropFlag)).thenDo
      (kCommEmitHighRegion.first (List ℕ))).thenDo
      R_high).congr (fun _ => rfl)
  let R_reg : VerifiedRegion run :=
    ((kCommIsNontrivialPairRegion.first (List ℕ)).thenDo
      (VerifiedRegion.branch kCommBranchTest kCommBranchProbe R_triv R_nt)).congr (fun inp => by
        change (if kCommIsNontrivial inp.1 = 0 then _ else _) = run inp
        rfl)
  -- Scale ratio `logScale h ≤ C_log * logScale x` where `C_log = 45`
  let C_log : ℕ := 45
  have hlog_ratio : ∀ (x : KCommodityInput) (hm : 1 ≤ x.1.m) (hdem : ∃ i v, x.1.demand i v ≠ 0),
      logScale (kCommToHigh x hm hdem) ≤ C_log * logScale x := fun x hm hdem => by
    unfold logScale
    exact clog_le_mul_of_poly (kComm_R_two x) (kCommToHigh_R_poly x hm hdem)
  let C_tape : ℕ := 4 * C_tapeH * C_log ^ d_tapeH + 1
  let d_tape : ℕ := d_tapeH
  let C_cost : ℕ := 4 * C_costH * C_log ^ d_costH + 300
  let d_cost : ℕ := max d_costH 1
  refine solvesNearLinear_of_region R_reg C_tape d_tape C_cost d_cost 20 2 5
    kComm_size_pos kComm_R_two kComm_size_le_R
    (fun x => by
      have h1 := kComm_encode_len_bound x
      rw [pow_zero, Nat.mul_one] at h1
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ hlog1)))
    kComm_encode_metric_bound
    ?_ ?_ ?_ ?_
  · -- Soundness
    intro x xs hfl
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hspec := kCommIsNontrivial_spec x.1
    have hhdr := kCommHeader_getD x.1
    change raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m ∧ raw.getD 5 0 = x.1.k ∧
      raw.getD 6 0 = x.1.U ∧ raw.getD 7 0 = x.1.eps at hhdr
    dsimp only [run] at hfl ⊢
    split_ifs with hnt
    · rw [hhdr.2.1, hhdr.2.2.1]
      exact kComm_trivial_accepts x (hspec.1 hnt)
    · rw [if_neg hnt] at hfl
      obtain ⟨hm, hdem⟩ := hspec.2 hnt
      rw [kCommEmitHigh_eq x hm hdem] at hfl ⊢
      exact kCommToHigh_accepts x hm hdem _ ((hHigh (kCommToHigh x hm hdem)).1 xs hfl)
  · -- Binary flag
    intro x xs
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hspec := kCommIsNontrivial_spec x.1
    dsimp only [run]
    split_ifs with hnt
    · right; rfl
    · obtain ⟨hm, hdem⟩ := hspec.2 hnt
      rw [kCommEmitHigh_eq x hm hdem]
      exact (hHigh (kCommToHigh x hm hdem)).2.1 xs
  · -- Cost
    intro x xs
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hhdr := kCommHeader_getD x.1
    change raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m ∧ raw.getD 5 0 = x.1.k ∧
      raw.getD 6 0 = x.1.U ∧ raw.getD 7 0 = x.1.eps at hhdr
    have hspec := kCommIsNontrivial_spec x.1
    have hdims := kComm_dims_le_size x
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hlog_ge1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
    have hcost_nt := kCommIsNontrivialPairRegion_cost raw
    rw [hhdr.1, hhdr.2.2.1] at hcost_nt
    dsimp only [R_reg, R_triv, R_nt, VerifiedRegion.congr, VerifiedRegion.first, VerifiedRegion.branch,
      VerifiedRegion.thenDo, VerifiedRegion.action, Algorithm.congr, Algorithm.first,
      Algorithm.branchMetered, Algorithm.thenDo, Algorithm.act, kCommBranchTest,
      kCommIsNontrivialPair, kCommTriv0, kCommTriv1, kCommTriv2, kCommDropFlag]
    split_ifs with hnt
    · rw [hhdr.2.1, hhdr.2.2.1, zeroPairsRegion_cost, zeroPairsRegion_cost]
      have h1 : kCommIsNontrivialPairRegion.plan.cost raw +
          (1 + (1 + (6 * (x.1.k * x.1.m) + 5) + 1 + (6 * 0 + 5) + 1)) ≤
          300 * (PublicInput.size x + xs.length + 1) := by omega
      calc _ ≤ 300 * (PublicInput.size x + xs.length + 1) := h1
        _ ≤ C_cost * (PublicInput.size x + xs.length + 1) :=
            Nat.mul_le_mul_right _ (by dsimp only [C_cost]; omega)
        _ ≤ C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
            Nat.le_mul_of_pos_right _ hlog_ge1
    · obtain ⟨hm, hdem⟩ := hspec.2 hnt
      set h := kCommToHigh x hm hdem
      have hemit_c := kCommEmitHighRegion_cost raw
      rw [hhdr.1, hhdr.2.1, hhdr.2.2.1] at hemit_c
      have hlogm : Nat.log2 (x.1.m + 2) ≤ x.1.m + 2 := Nat.log2_le_self _
      have hlen_le : kCommHighLen x.1.n x.1.m x.1.k ≤ 35 * (PublicInput.size x + 1) := by
        unfold kCommHighLen; omega
      have hhigh_c := (hHigh h).2.2.1 xs
      rw [kCommEmitHigh_eq x hm hdem]
      have hsz_h : PublicInput.size h ≤ 4 * PublicInput.size x := kCommToHigh_size_le x hm hdem
      have hlog_h : logScale h ≤ C_log * logScale x := hlog_ratio x hm hdem
      have hhigh_scaled : R_high.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs) ≤
          (4 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
            (logScale x) ^ d_cost := by
        have hsum : PublicInput.size h + xs.length + 1 ≤
            4 * (PublicInput.size x + xs.length + 1) := by omega
        have hlp : (logScale h) ^ d_costH ≤ C_log ^ d_costH * (logScale x) ^ d_cost := by
          calc (logScale h) ^ d_costH
              ≤ (C_log * logScale x) ^ d_costH := Nat.pow_le_pow_left hlog_h _
            _ = C_log ^ d_costH * (logScale x) ^ d_costH := mul_pow _ _ _
            _ ≤ C_log ^ d_costH * (logScale x) ^ d_cost :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _))
        calc R_high.plan.cost _
            ≤ C_costH * (PublicInput.size h + xs.length + 1) * (logScale h) ^ d_costH := hhigh_c
          _ ≤ C_costH * (4 * (PublicInput.size x + xs.length + 1)) *
                (C_log ^ d_costH * (logScale x) ^ d_cost) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum) hlp
          _ = (4 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
                (logScale x) ^ d_cost := by ring
      have hpre_le : kCommIsNontrivialPairRegion.plan.cost raw +
          (1 + (1 + kCommEmitHighRegion.plan.cost raw)) ≤
          300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        have h0 : kCommIsNontrivialPairRegion.plan.cost raw +
            (1 + (1 + kCommEmitHighRegion.plan.cost raw)) ≤
            300 * (PublicInput.size x + xs.length + 1) := by omega
        exact h0.trans (Nat.le_mul_of_pos_right _ hlog_ge1)
      have hdist : C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
          (4 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
            (logScale x) ^ d_cost +
          300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        dsimp only [C_cost]; ring
      change kCommIsNontrivialPairRegion.plan.cost raw +
        (1 + (1 + kCommEmitHighRegion.plan.cost raw +
          R_high.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs))) ≤ _
      omega
  · -- Risk
    intro x N hN
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hspec := kCommIsNontrivial_spec x.1
    by_cases hnt : kCommIsNontrivial raw = 0
    · refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
      · have htf : tapeFraction N (fun _ => False) = 0 := by
          unfold tapeFraction; simp
        rw [htf]; simp only [Rat.cast_zero]; positivity
      · dsimp only [run]; rw [if_pos hnt]
    · obtain ⟨hm, hdem⟩ := hspec.2 hnt
      set h := kCommToHigh x hm hdem
      have hneed : C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH ≤ N := by
        have hsz_h := kCommToHigh_size_le x hm hdem
        have hlog_h := hlog_ratio x hm hdem
        have h1 : C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH ≤
            (4 * C_tapeH * C_log ^ d_tapeH) * PublicInput.size x * (logScale x) ^ d_tape := by
          calc C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH
              ≤ C_tapeH * (4 * PublicInput.size x) * (C_log * logScale x) ^ d_tapeH :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_h) (Nat.pow_le_pow_left hlog_h _)
            _ = C_tapeH * (4 * PublicInput.size x) * (C_log ^ d_tapeH * (logScale x) ^ d_tapeH) := by
                rw [mul_pow]
            _ = (4 * C_tapeH * C_log ^ d_tapeH) * PublicInput.size x * (logScale x) ^ d_tape := by
                dsimp only [d_tape]; ring
        refine h1.trans (le_trans ?_ hN)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_tape]; omega))
      obtain ⟨bad, hbad_frac, hbad_ok⟩ := (hHigh h).2.2.2.2 N hneed
      refine ⟨bad, ?_, fun bs hbs hnb => ?_⟩
      · refine hbad_frac.trans ?_
        have hRpos : (0 : ℝ) < (PublicInput.R x : ℝ) ^ a := by
          have : (0 : ℝ) < (PublicInput.R x : ℝ) := by exact_mod_cast (by have := kComm_R_two x; omega : 0 < PublicInput.R x)
          positivity
        have hRle : (PublicInput.R x : ℝ) ^ a ≤ (PublicInput.R h : ℝ) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast kCommToHigh_R_ge x hm hdem) a
        exact one_div_le_one_div_of_le hRpos hRle
      · dsimp only [run]
        rw [if_neg hnt, kCommEmitHigh_eq x hm hdem]
        exact hbad_ok bs hbs hnb

end BlockFlow.Word.Applications.Multi
