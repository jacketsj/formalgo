import BlockFlow.Word.Program.RefineRegion.CopyFullCtx
import BlockFlow.Word.Program.RefineRegion.HierPoly
import BlockFlow.Word.Setup
import BlockFlow.Word.Trial
import BlockFlow.Ipm.Nonlinear.Size.Leading

/-!
# WP6 helper: arbitrary-tape trial cost, reachable-state magnitude bounds, and `attemptBill`

Provides:
1. `trialRegion_cost_any_tape`: bounds `(Trial.trialRegion copyCtx answer evaluate).plan.cost`
   on an arbitrary tape `xs : List ℕ` and offset `pos : ℕ` by clamping via `Engine.BitWords.step`.
2. `attempt_cost_reachable`: refines `Trial.attempt_cost` so that the callback/evaluator bounds
   `hA`, `hF`, `hM` are only required on states `z` whose raw word magnitudes satisfy the
   explicit reachable-state bounds (`StateMagBound`).
3. `headCopy_cost_le`, `setup_volume_le`, and `attemptBill_poly` for assembling `refine_region`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

open private resident_act block_work run_halted attempt_arith from BlockFlow.Word.Trial

namespace BlockFlow.Word.Program.RefineRegion.TrialCost

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control MachineKit.Portable Formalgo Formalgo.Lib.IR
open BlockFlow.BlockInstance BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear.Words BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open BlockFlow.Word BlockFlow.Word.Trial BlockFlow.Word.Program.RefineRegion.CopyFullCtx
open Finset

/-! ## 1. Arbitrary-tape clamping for `Trial.trialRegion` -/

private theorem bitWords_word_congr {s₁ s₂ : BitWords.Slice} (b : ℕ)
    (hcap : s₁.2.2 = s₂.2.2)
    (hbits : ∀ j < b, min 1 (s₁.1.getD (j + s₁.2.1) 0) = min 1 (s₂.1.getD (j + s₂.2.1) 0)) :
    BitWords.word s₁ b = BitWords.word s₂ b := by
  unfold BitWords.word
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (∀ j ∈ l, min 1 (s₁.1.getD (j + s₁.2.1) 0) = min 1 (s₂.1.getD (j + s₂.2.1) 0)) →
      l.foldl (BitWords.step s₁) acc = l.foldl (BitWords.step s₂) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons j js ih =>
      intro acc hall
      simp only [List.foldl_cons]
      have hj : BitWords.step s₁ acc j = BitWords.step s₂ acc j := by
        unfold BitWords.step
        rw [hcap, hall j (List.mem_cons_self ..)]
      rw [hj]
      exact ih _ (fun j' hj' => hall j' (List.mem_cons_of_mem _ hj'))
  exact hfold (List.range b) 0 (fun j hj => hbits j (List.mem_range.mp hj))

/-- Clamping any `s : List ℕ` entrywise into `Fin 2` preserves `AttemptWords.drawList`. -/
theorem drawList_clamp (K b cap : ℕ) (s : List ℕ) :
    let row : Fin (K * 2 * b) → Fin 2 := fun j => ⟨min 1 (s.getD j.val 0), by omega⟩
    AttemptWords.drawList (K, b, cap, s) = AttemptWords.drawList (K, b, cap, BitWords.encode row) := by
  intro row
  unfold AttemptWords.drawList
  dsimp only
  suffices hbuild :
      BitWords.build (K * 2, b, cap, s) = BitWords.build (K * 2, b, cap, BitWords.encode row) by
    rw [hbuild]
  unfold BitWords.build
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < K * 2 := List.mem_range.mp hi
  unfold BitWords.entry
  refine bitWords_word_congr b rfl fun j hj => ?_
  change min 1 (s.getD (j + b * i) 0) = min 1 ((BitWords.encode row).getD (j + b * i) 0)
  have hlt : j + b * i < K * 2 * b := by
    have h1 : b * i + b ≤ b * (K * 2) := by
      have h2 : i + 1 ≤ K * 2 := hi'
      calc b * i + b = b * (i + 1) := by ring
        _ ≤ b * (K * 2) := Nat.mul_le_mul_left b h2
    rw [Nat.mul_comm b (K * 2)] at h1
    omega
  have hget : (BitWords.encode row).getD (j + b * i) 0 = min 1 (s.getD (j + b * i) 0) := by
    rw [List.getD_eq_getElem?_getD]
    have hlen : (BitWords.encode row).length = K * 2 * b := List.length_ofFn
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [BitWords.encode, List.getElem_ofFn, row]
  rw [hget]
  omega

/-- `AttemptWords.region.plan.cost` depends on the bit slice only through `AttemptWords.drawList`. -/
theorem attemptRegion_cost_congr {Ctx : Type} [MachineKit.Control.Layout Ctx]
    [Formalgo.Code Ctx ℕ] [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
    {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
    (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
    (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x)))
    (h : Trial.Head Ctx) (s₁ s₂ : List ℕ)
    (heq : AttemptWords.drawList (h.draws, h.bits, h.alphabet, s₁) =
      AttemptWords.drawList (h.draws, h.bits, h.alphabet, s₂)) :
    (attemptRegion answer evaluate).plan.cost (h, s₁) =
      (attemptRegion answer evaluate).plan.cost (h, s₂) := by
  have hloop : AttemptWords.loopState f (h, s₁) = AttemptWords.loopState f (h, s₂) := by
    unfold AttemptWords.loopState
    dsimp only
    change (ContextLoop.output f (h.ctx, Resident.init (h.fixed, h.fuel, Reset.reset h.initial,
      AttemptWords.drawList (h.draws, h.bits, h.alphabet, s₁)))).2 =
      (ContextLoop.output f (h.ctx, Resident.init (h.fixed, h.fuel, Reset.reset h.initial,
      AttemptWords.drawList (h.draws, h.bits, h.alphabet, s₂)))).2
    rw [heq]
  have hdw : AttemptWords.drawWork (h.draws, h.bits, h.alphabet, s₁) =
      AttemptWords.drawWork (h.draws, h.bits, h.alphabet, s₂) := rfl
  have hcost_eq : ∀ s : List ℕ, (attemptRegion answer evaluate).plan.cost (h, s) =
      1 + AttemptWords.drawWork (h.draws, h.bits, h.alphabet, s) + 1 +
      Reset.work h.initial + 1 + 1 + 1 +
      (ContextLoop.loopRegion answer).plan.cost (h.ctx, Resident.init
        (h.fixed, h.fuel, Reset.reset h.initial,
          AttemptWords.drawList (h.draws, h.bits, h.alphabet, s))) + 1 +
      (AttemptWords.afterRegion (F := F) evaluate).plan.cost
        ((h.ctx, (AttemptWords.loopState f (h, s)).2.2.1),
          ((AttemptWords.loopState f (h, s)).1,
            Resident.status (AttemptWords.loopState f (h, s)),
            h.2.2.2.2.1, h.2.2.2.2.2.1)) := fun _ => rfl
  rw [hcost_eq s₁, hcost_eq s₂, hdw, heq, hloop]

/-- All-path work of `Trial.trialRegion` on ANY tape `xs : List ℕ` and offset `pos : ℕ`. -/
theorem trialRegion_cost_any_tape {Ctx : Type} [MachineKit.Control.Layout Ctx]
    [Formalgo.Code Ctx ℕ] [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
    {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
    (copyCtx : VerifiedRegion (fun x : Ctx => (x, x)))
    (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
    (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x)))
    (h : Trial.Head Ctx) (r pos : ℕ) (xs : List ℕ) (bill : ℕ)
    (hbill : ∀ gs : Fin h.draws → Draw (2 ^ h.bits),
      (attemptRegion answer evaluate).plan.cost (h, rowBits h.bits h.draws gs) ≤ bill) :
    (trialRegion copyCtx answer evaluate).plan.cost ((h, 2 * r, h.width), (pos, xs)) ≤
      (2 * r) * ((headCopy copyCtx).plan.cost h + (3 * h.width + 12 + bill)) +
        3 * ((2 * r) * h.width) + 16 := by
  refine Engine.FlagRetry.reservedRegion_cost_le _ _ _ _ _ (fun i => ?_)
  set x : Engine.FlagRetry.Reserved (Trial.Head Ctx) := ((h, 2 * r, h.width), (pos, xs))
  change 3 * h.width + 12 +
    (attemptRegion answer evaluate).plan.cost
      (Engine.SlicedRetry.argument (Engine.FlagRetry.cutInput x) i) ≤ 3 * h.width + 12 + bill
  refine Nat.add_le_add_left ?_ _
  set s := Engine.SlicedRetry.slice (Engine.FlagRetry.cutInput x) i
  have harg : Engine.SlicedRetry.argument (Engine.FlagRetry.cutInput x) i = (h, s) := rfl
  rw [harg]
  let row : Fin (h.draws * 2 * h.bits) → Fin 2 := fun j => ⟨min 1 (s.getD j.val 0), by omega⟩
  have hclamp := drawList_clamp h.draws h.bits h.alphabet s
  rw [attemptRegion_cost_congr answer evaluate h s (BitWords.encode row) hclamp]
  have hrow : BitWords.encode row = rowBits h.bits h.draws (BitWords.draws h.draws h.bits row) := by
    unfold rowBits
    rw [Equiv.symm_apply_apply]
  rw [hrow]
  exact hbill (BitWords.draws h.draws h.bits row)

/-! ## 2. Reachable-state word-magnitude invariant & refined `attempt_cost` -/

/-- `Dyadic.inverse S cap p` always has `magnitude ≤ 2 * S * cap` when `0 < S`. -/
theorem inverse_magnitude_le {S : ℕ} (hS : 0 < S) (cap : ℕ) (p : Parts) :
    magnitude (Dyadic.inverse S cap p) ≤ 2 * S * cap := by
  unfold Dyadic.inverse Dyadic.signed
  have hmag : ∀ n, magnitude (if p.2 ≤ p.1 then (n, 0) else (0, n)) = n := by
    intro n; split_ifs <;> simp [magnitude]
  rw [hmag]
  unfold Dyadic.inverseMagnitude Dyadic.inverseLevel
  set m := magnitude (FixedGrid.normalize p)
  have hmod : m + S - m / S * S ≤ 2 * S := by
    have hdiv := Nat.div_add_mod m S
    have hlt := Nat.mod_lt m hS
    rw [Nat.mul_comm] at hdiv
    omega
  have hcp : Library.cappedPower (m / S) cap ≤ cap :=
    Library.cappedPower_le _ _
  have hmul : Library.cappedPower (m / S) cap * (m + S - m / S * S) ≤ cap * (2 * S) :=
    Nat.mul_le_mul hcp hmod
  calc Library.cappedPower (m / S) cap * (m + S - m / S * S) - S
      ≤ Library.cappedPower (m / S) cap * (m + S - m / S * S) := Nat.sub_le _ _
    _ ≤ cap * (2 * S) := hmul
    _ = 2 * S * cap := by ring

/-- At any live state `z`, the unsigned column cache weight `a.2.2` is bounded via `CacheRep`. -/
theorem cacheWeight_le {S : SaddleSystem} {D K n : ℕ} {t : Trial S D K}
    {q : Precision t} {a : BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout}
    (ha : Config q n a) {z : Mutable}
    (hz : Valid q n a (CacheRep q n) z) (hlive : z.1.2.2 < a.stop)
    (c : ColumnState) (hc : c ∈ z.1.2.1) :
    c.2.2 ≤ ⌈(n : ℝ) ^ 2 * (S.N + cutoff t.U + t.U)⌉₊ := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hjp : j < S.p := hz.1.1.columns ▸ hj
  let jf : Fin S.p := ⟨j, hjp⟩
  have hread : Storage.read z.1.2.1 jf.val = z.1.2.1[j]'hj := by
    simp [Storage.read, Coordinates.read, List.getElem?_eq_getElem hj, jf]
  have hw := hz.1.2.weight jf
  rw [hread] at hw
  have hsmall : (∑ u, |(observe S n z).1 u|) + ∑ l, |(observe S n z).2 l| < cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hlive) ((ha.stopped hz.1.1).mpr h)
  have hr : ∑ u, |(observe S n z).1 u| ≤ cutoff t.U := by
    linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => abs_nonneg ((observe S n z).2 l)]
  have hmb : ∀ i : Fin S.q, q.mag.system.mBlock i jf ≤ 1 := by
    intro i
    have h1 : q.mag.system.mBlock i jf ≤ S.mBlock i jf := q.mag.mBlock_le i jf
    have h2 : S.mBlock i jf ≤ ∑ u, |S.M u jf| := by
      unfold SaddleSystem.mBlock
      exact Finset.sum_le_univ_sum_of_nonneg fun u => abs_nonneg _
    exact h1.trans (h2.trans (S.col_sum jf))
  have hsum_b : ∑ i : Fin S.q, q.mag.system.bCoef (observe S n z).1 i ≤
      S.N + cutoff t.U + t.U := by
    have hbc : ∀ i : Fin S.q, q.mag.system.bCoef (observe S n z).1 i =
        S.bCoef (observe S n z).1 i := fun i => rfl
    simp only [hbc]
    have hfib : ∑ i : Fin S.q, S.bCoef (observe S n z).1 i =
        (S.N : ℝ) + ∑ u : Fin S.N, |(observe S n z).1 u| := by
      unfold SaddleSystem.bCoef
      rw [Finset.sum_add_distrib]
      congr 1
      · norm_cast
        exact (Finset.card_eq_sum_card_fiberwise (f := S.blk) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)
      · exact Finset.sum_fiberwise Finset.univ S.blk fun u => |(observe S n z).1 u|
    rw [hfib]
    have hU0 : 0 ≤ t.U := by linarith [t.initial.one_le]
    linarith
  have htot : Dot.weightValue n (z.1.2.1[j]'hj).2 ≤ S.N + cutoff t.U + t.U := by
    rw [hw]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hsum_b
    have hb0 : 0 ≤ q.mag.system.bCoef (observe S n z).1 i :=
      SaddleSystem.bCoef_nonneg_gen _ _ i
    simpa using mul_le_mul_of_nonneg_right (hmb i) hb0
  unfold Dot.weightValue at htot
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast ha.positive) 2
  have hmul : ((z.1.2.1[j]'hj).2.2 : ℝ) ≤ (n : ℝ) ^ 2 * (S.N + cutoff t.U + t.U) := by
    rw [div_le_iff₀ hn0] at htot
    linarith
  exact_mod_cast hmul.trans (Nat.le_ceil _)

/-- Reachable-state raw word magnitude invariant carried along `Resident.activeStep`. -/
def StateMagBound (n ptCap hFuel P b : ℕ) (z : Mutable) : Prop :=
  (∀ p ∈ z.1.1, magnitude p ≤ P) ∧
  (∀ a ∈ z.1.2.1, magnitude a.1 ≤ 2 * n * ptCap ∧ magnitude a.2.1 ≤ (hFuel - b) * (2 * n * P))

private theorem list_set_forall {α : Type} {Q : α → Prop} {l : List α} {i : ℕ} {v : α}
    (hl : ∀ x ∈ l, Q x) (hv : Q v) : ∀ x ∈ l.set i v, Q x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_set]
  split_ifs
  · exact hv
  · exact hl _ (List.getElem_mem (by simpa using hk))

private theorem foldl_set_forall {α β : Type} {Q : α → Prop} {f : β → ℕ × α}
    (l : List α) (us : List β) (hl : ∀ x ∈ l, Q x) (hu : ∀ u ∈ us, Q (f u).2) :
    ∀ x ∈ us.foldl (fun acc u => acc.set (f u).1 (f u).2) l, Q x := by
  induction us generalizing l with
  | nil => exact hl
  | cons u us ih =>
    simp only [List.foldl_cons]
    exact ih _ (list_set_forall hl (hu u (List.mem_cons_self ..)))
      (fun u' hu' => hu u' (List.mem_cons_of_mem _ hu'))

private theorem magnitude_of_canonical_bound {n : ℕ} (hn : 0 < n) {p : Parts} {B : ℝ}
    (hc : canonical p) (hval : |value n p| ≤ B) : magnitude p ≤ ⌈(n : ℝ) * B⌉₊ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (magnitude p : ℝ) = |raw p| := magnitude_eq_abs p hc
  have h2 : |raw p| / (n : ℝ) = |value n p| := by
    unfold value; rw [abs_div, abs_of_pos hn0]
  have h3 : (magnitude p : ℝ) ≤ (n : ℝ) * B := by
    rw [h1]
    have h4 := (div_le_iff₀ hn0).mp (h2.trans_le hval)
    linarith
  exact_mod_cast h3.trans (Nat.le_ceil _)

private theorem change_magnitude_le {S : SaddleSystem} {n P : ℕ} (hn : 0 < n)
    (i : Fin S.q) (slot : Fin S.N → ℕ) (j : Fin S.p) (z : Mutable) (ans : List Parts)
    (hz : ∀ p ∈ z.1.1, magnitude p ≤ P)
    (hans : ∀ v ∈ ans, magnitude v ≤ P) :
    magnitude (PatchBatch.change n ((Incident.column S n i slot j).2.2.map fun u =>
      (u.2.2, Storage.read z.1.1 u.1, Storage.read ans u.2.1))) ≤ 2 * n * P := by
  unfold PatchBatch.change Dot.totals
  dsimp only
  set rows := ((Incident.column S n i slot j).2.2.map fun u =>
      (u.2.2, Storage.read z.1.1 u.1, Storage.read ans u.2.1)).map fun u =>
      (u.1, (0, 0), sub u.2.2 u.2.1)
  have hcan := normalize_canonical (Dot.rawTotals n rows).1
  have hmag : (magnitude (FixedGrid.normalize (Dot.rawTotals n rows).1) : ℝ) =
      |raw (Dot.rawTotals n rows).1| := by
    rw [magnitude_eq_abs _ hcan, raw_normalize]
  have hraw : raw (Dot.rawTotals n rows).1 =
      ((Incident.rowSupport S i j).map fun c =>
        raw (truncateReal n (S.M c j)) *
          raw (sub (Storage.read ans (slot c)) (Storage.read z.1.1 c.val))).sum := by
    unfold Dot.rawTotals rows
    rw [Dot.fold_raw]
    simp only [raw, Nat.cast_zero, sub_self, zero_add, Incident.column, List.map_map,
      Function.comp_def]
  have hread_z (idx : ℕ) : |raw (Storage.read z.1.1 idx)| ≤ (P : ℝ) := by
    unfold Storage.read Coordinates.read
    cases he : z.1.1[idx]? with
    | none => simp [raw]
    | some p =>
      have h1 : |raw p| ≤ (magnitude p : ℝ) := by
        unfold raw magnitude
        have hp1 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
        have hp2 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> push_cast <;> linarith
      exact h1.trans (by exact_mod_cast hz p (List.mem_of_getElem? he))
  have hread_a (idx : ℕ) : |raw (Storage.read ans idx)| ≤ (P : ℝ) := by
    unfold Storage.read Coordinates.read
    cases he : ans[idx]? with
    | none => simp [raw]
    | some v =>
      have h1 : |raw v| ≤ (magnitude v : ℝ) := by
        unfold raw magnitude
        have hv1 : (0 : ℝ) ≤ v.1 := Nat.cast_nonneg _
        have hv2 : (0 : ℝ) ≤ v.2 := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> push_cast <;> linarith
      exact h1.trans (by exact_mod_cast hans v (List.mem_of_getElem? he))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm (c : Fin S.N) :
      |raw (truncateReal n (S.M c j)) *
        raw (sub (Storage.read ans (slot c)) (Storage.read z.1.1 c.val))| ≤
      |S.M c j| * (2 * (n : ℝ) * (P : ℝ)) := by
    rw [abs_mul, raw_sub]
    have htr : |raw (truncateReal n (S.M c j))| ≤ (n : ℝ) * |S.M c j| := by
      have h1 := (truncateReal_bound hn (S.M c j)).1
      unfold value at h1
      rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0] at h1
      linarith
    have hsub : |raw (Storage.read ans (slot c)) - raw (Storage.read z.1.1 c.val)| ≤ 2 * (P : ℝ) := by
      calc |raw (Storage.read ans (slot c)) - raw (Storage.read z.1.1 c.val)|
          ≤ |raw (Storage.read ans (slot c))| + |raw (Storage.read z.1.1 c.val)| := abs_sub _ _
        _ ≤ (P : ℝ) + (P : ℝ) := add_le_add (hread_a _) (hread_z _)
        _ = 2 * (P : ℝ) := by ring
    calc |raw (truncateReal n (S.M c j))| *
            |raw (Storage.read ans (slot c)) - raw (Storage.read z.1.1 c.val)|
        ≤ ((n : ℝ) * |S.M c j|) * (2 * (P : ℝ)) :=
          mul_le_mul htr hsub (abs_nonneg _) (mul_nonneg hn0.le (abs_nonneg _))
      _ = |S.M c j| * (2 * (n : ℝ) * (P : ℝ)) := by ring
  have hnd : (Incident.rowSupport S i j).Nodup := (List.nodup_finRange _).filter _
  have habs_le : (magnitude (FixedGrid.normalize (Dot.rawTotals n rows).1) : ℝ) ≤ (2 * n * P : ℕ) := by
    rw [hmag, hraw]
    have habs_sum : ∀ (l : List ℝ), |l.sum| ≤ (l.map abs).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp only [List.sum_cons, List.map_cons]; exact (abs_add_le _ _).trans (by linarith)
    have htri : |((Incident.rowSupport S i j).map fun c =>
        raw (truncateReal n (S.M c j)) *
          raw (sub (Storage.read ans (slot c)) (Storage.read z.1.1 c.val))).sum| ≤
        ((Incident.rowSupport S i j).map fun c => |S.M c j| * (2 * (n : ℝ) * (P : ℝ))).sum :=
      (habs_sum _).trans (by
        rw [List.map_map]
        exact List.sum_le_sum fun c _ => hterm c)
    refine htri.trans ?_
    rw [← List.sum_toFinset _ hnd, ← Finset.sum_mul]
    have hsumM : ∑ c ∈ (Incident.rowSupport S i j).toFinset, |S.M c j| ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (S.col_sum j)
    have h1 := mul_le_mul_of_nonneg_right hsumM (show (0 : ℝ) ≤ 2 * (n : ℝ) * (P : ℝ) by positivity)
    rw [one_mul] at h1
    push_cast
    exact h1
  exact_mod_cast habs_le

private theorem stateMagBound_step {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k} {Ctx : Type}
    {n : ℕ} {enough : 2 ^ CallSetup.bits c hk ≤ n} {response : Response c.saddle}
    {approximate : CallApprox c k (storedResponse c n response)}
    {words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n}
    {slot : LocalBlock.Slots c.saddle} {g : LocalBlock.Oracle} {F : Ctx × Mutable → List Parts}
    (ctx : Ctx)
    (l : CallSetup.ApproxLocal c hk)
    (hl : l = CallSetup.mountApprox c hk n enough response approximate words slot g
      (fun z => F (ctx, z)))
    (hb : AnswersBounded l g)
    {hFuel b : ℕ} {z : Mutable}
    (hz : Valid l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hlive : z.1.2.2 < l.layout.stop)
    (hsb : StateMagBound l.n l.table.1 hFuel ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊ b z)
    (opt : Fin (c.saddle.p + c.saddle.q))
    (hb_le : b ≤ hFuel)
    (hb_blk : c.saddle.p ≤ opt.val → 1 ≤ b) :
    let P := ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊
    let b' := if c.saddle.p ≤ opt.val then b - 1 else b
    StateMagBound l.n l.table.1 hFuel P b'
      ((handlers l.table l.n l.block).act l.layout c.saddle.p c.saddle.q z opt) := by
  subst hl
  set L := CallSetup.mountApprox c hk n enough response approximate words slot g
    (fun z => F (ctx, z))
  set P := ⌈(L.n : ℝ) * priceBound L.trial.U⌉₊
  have ha : Config L.precision L.n L.layout := Setup.config_with L.sample L.words
  induction opt using Fin.addCases with
  | left j =>
    have hlt : ¬ c.saddle.p ≤ (Fin.castAdd c.saddle.q j).val := by simp [j.isLt]
    dsimp only
    rw [if_neg hlt]
    unfold Handlers.act
    rw [Fin.addCases_left]
    -- `applyPrice` updates only `z.1.2.1` at `j` with `cachedPredict`, preserving `z.1.1` and `.2`
    change StateMagBound L.n L.table.1 hFuel P b
      (applyPrice (L.layout.shape c.saddle.p c.saddle.q) z (L.table.update L.n z j.val))
    have hdyn : (applyPrice (L.layout.shape c.saddle.p c.saddle.q) z
        (L.table.update L.n z j.val)).1 = setColumn z.1 (L.table.update L.n z j.val) := rfl
    have hpr : (setColumn z.1 (L.table.update L.n z j.val)).1 = z.1.1 := by
      unfold setColumn setColumnState; split_ifs <;> rfl
    refine ⟨by rw [hdyn, hpr]; exact hsb.1, ?_⟩
    rw [hdyn]
    unfold setColumn setColumnState
    split_ifs
    · refine list_set_forall hsb.2 ⟨?_, ?_⟩
      · exact inverse_magnitude_le ha.positive L.table.1 _
      · change magnitude (Storage.read z.1.2.1 j.val).2.1 ≤ (hFuel - b) * (2 * L.n * P)
        unfold Storage.read Coordinates.read
        cases he : z.1.2.1[j.val]? with
        | none => change magnitude (0, 0) ≤ _; simp [magnitude]
        | some col => exact (hsb.2 col (List.mem_of_getElem? he)).2
    · exact hsb.2
  | right i =>
    have hge : c.saddle.p ≤ (Fin.natAdd c.saddle.p i).val := by simp
    have hb1 : 1 ≤ b := hb_blk hge
    dsimp only
    rw [if_pos hge]
    unfold Handlers.act
    rw [Fin.addCases_right]
    have hbd := hb z hz hlive i
    have hansP : ∀ v ∈ g z i.val, magnitude v ≤ P := fun v hv =>
      magnitude_of_canonical_bound ha.positive (hbd.2 v hv).1 (hbd.2 v hv).2
    have hrows : Storage.read (LocalBlock.rowsWith c.saddle L.n slot (offsetWords L.words.primal))
        i.val = (Members.tableWith c.saddle i (slot i) (offsetWords L.words.primal),
          Incident.columns c.saddle L.n i (slot i)) := by
      simp [LocalBlock.rowsWith, Storage.read, Coordinates.read, i.isLt]
    have hblk_eq : L.block z i.val =
        LocalBlock.emit L.table L.n
          (Members.tableWith c.saddle i (slot i) (offsetWords L.words.primal),
            Incident.columns c.saddle L.n i (slot i)) z (g z i.val) := by
      change LocalBlock.emit L.table L.n
        (Storage.read (LocalBlock.rowsWith c.saddle L.n slot (offsetWords L.words.primal)) i.val)
        z (g z i.val) = _
      rw [hrows]
    have hdyn := Update.dynamic (L.layout.shape c.saddle.p c.saddle.q, i.val,
      (L.block z i.val).1, (L.block z i.val).2, z)
    have hprim_fold : ∀ (us : List Update.Entry) (d0 : Storage.Dynamic),
        (∀ p ∈ d0.1, magnitude p ≤ P) → (∀ u ∈ us, magnitude u.2 ≤ P) →
        (∀ p ∈ (Update.primals us d0).1, magnitude p ≤ P) ∧ (Update.primals us d0).2.1 = d0.2.1 := by
      intro us
      induction us with
      | nil => intro d0 h0 _; exact ⟨h0, rfl⟩
      | cons u us ih =>
        intro d0 h0 hu
        have hstep : (∀ p ∈ (Update.put d0 u).1, magnitude p ≤ P) ∧ (Update.put d0 u).2.1 = d0.2.1 := by
          unfold Update.put setPrimal
          split_ifs
          · exact ⟨list_set_forall h0 (hu u (List.mem_cons_self ..)), rfl⟩
          · exact ⟨h0, rfl⟩
        have hrest := ih (Update.put d0 u) hstep.1 (fun u' hu' => hu u' (List.mem_cons_of_mem _ hu'))
        exact ⟨hrest.1, hrest.2.trans hstep.2⟩
    have hcol_fold : ∀ (cs : List Updates.ColumnUpdate) (d0 : Storage.Dynamic)
        {Q : ColumnState → Prop},
        (∀ a ∈ d0.2.1, Q a) → (∀ u ∈ cs, Q (u.2.1, u.2.2.1)) →
        ∀ a ∈ (writeColumns (cs, d0)).2.1, Q a := by
      intro cs
      induction cs with
      | nil => intro d0 _ h0 _; exact h0
      | cons u cs ih =>
        intro d0 Q h0 hu
        have hstep : ∀ a ∈ (setColumn d0 u).2.1, Q a := by
          unfold setColumn setColumnState
          split_ifs
          · exact list_set_forall h0 (hu u (List.mem_cons_self ..))
          · exact h0
        exact ih (setColumn d0 u) hstep (fun u' hu' => hu u' (List.mem_cons_of_mem _ hu'))
    have hus_ok : ∀ u ∈ (L.block z i.val).1, magnitude u.2 ≤ P := by
      rw [hblk_eq]
      intro e he
      simp only [LocalBlock.emit, Members.writes, List.mem_map] at he
      obtain ⟨m, _, rfl⟩ := he
      unfold Storage.read Coordinates.read
      cases hv : (g z i.val)[m.2.1]? with
      | none => change magnitude (0, 0) ≤ P; simp [magnitude]
      | some v => exact hansP v (List.mem_of_getElem? hv)
    have hpr_step := hprim_fold (L.block z i.val).1 z.1 hsb.1 hus_ok
    change StateMagBound L.n L.table.1 hFuel P (b - 1)
      (Update.apply (L.layout.shape c.saddle.p c.saddle.q, i.val,
        (L.block z i.val).1, (L.block z i.val).2, z))
    unfold StateMagBound
    rw [hdyn]
    constructor
    · rw [writeColumns_primal]
      exact hpr_step.1
    · have hpatch_ok : ∀ u ∈ (L.block z i.val).2.1,
          magnitude u.2.1 ≤ 2 * L.n * L.table.1 ∧
            magnitude u.2.2.1.1 ≤ (hFuel - (b - 1)) * (2 * L.n * P) := by
        rw [hblk_eq]
        intro u hu
        simp only [LocalBlock.emit, blockBatchOutput, blockOutput, columnPatches,
          PatchBatch.output, Incident.items, List.mem_map] at hu
        obtain ⟨p1, ⟨p2, ⟨col, hcol_mem, rfl⟩, rfl⟩, rfl⟩ := hu
        dsimp only [columnPatch, Updates.columnUpdate, PatchBatch.patch, Incident.item,
          changeBlockCache]
        constructor
        · exact inverse_magnitude_le ha.positive L.table.1 _
        · have hold : magnitude (Storage.read z.1.2.1 col.1).2.1 ≤ (hFuel - b) * (2 * L.n * P) := by
            unfold Storage.read Coordinates.read
            cases he : z.1.2.1[col.1]? with
            | none => change magnitude (0, 0) ≤ _; simp [magnitude]
            | some c0 => exact (hsb.2 c0 (List.mem_of_getElem? he)).2
          have hcol_ex : ∃ j : Fin c.saddle.p, col = Incident.column c.saddle L.n i (slot i) j := by
            unfold Incident.columns at hcol_mem
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol_mem
            exact ⟨j, rfl⟩
          obtain ⟨j, rfl⟩ := hcol_ex
          have hd := change_magnitude_le ha.positive i (slot i) j z (g z i.val) hsb.1 hansP
          have hadd : ∀ p₁ p₂ : Parts, magnitude (FixedGrid.add p₁ p₂) ≤
              magnitude p₁ + magnitude p₂ := by
            intro p₁ p₂
            unfold FixedGrid.add
            exact (normalize_magnitude _).trans (by unfold magnitude; dsimp only; omega)
          have hstep : hFuel - b + 1 ≤ hFuel - (b - 1) := by omega
          calc magnitude (FixedGrid.add (Storage.read z.1.2.1
                (Incident.column c.saddle L.n i (slot i) j).1).2.1 _)
              ≤ (hFuel - b) * (2 * L.n * P) + 2 * L.n * P :=
                (hadd _ _).trans (Nat.add_le_add hold hd)
            _ = (hFuel - b + 1) * (2 * L.n * P) := by ring
            _ ≤ (hFuel - (b - 1)) * (2 * L.n * P) := Nat.mul_le_mul_right _ hstep
      exact hcol_fold (L.block z i.val).2.1 (Update.primals (L.block z i.val).1 z.1)
        (by rw [hpr_step.2]; exact fun a ha' => ⟨(hsb.2 a ha').1,
          (hsb.2 a ha').2.trans (Nat.mul_le_mul_right _ (by omega))⟩)
        hpatch_ok

private theorem resident_charge_bounded {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k} {Ctx : Type}
    [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ]
    (ctx : Ctx) {n : ℕ}
    {enough : 2 ^ CallSetup.bits c hk ≤ n} {response : Response c.saddle}
    {approximate : CallApprox c k (storedResponse c n response)}
    {words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n}
    {slot : LocalBlock.Slots c.saddle} {g : LocalBlock.Oracle}
    {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
    (l : CallSetup.ApproxLocal c hk)
    (hl : l = CallSetup.mountApprox c hk n enough response approximate words slot g
      (fun z => F (ctx, z)))
    (hr : l.Ready) (hreads : Reads f (headOf ctx l slot) g) (hb : AnswersBounded l g)
    (fee : Ctx × Selected → ℕ) (A : ℕ)
    (hA : ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
      z.1.2.2 < l.layout.stop →
      StateMagBound l.n l.table.1 (headOf ctx l slot).fuel
        ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊ 0 z →
      ∀ i : Fin c.saddle.q, ∀ fuel,
        fee (ctx, selectedAt (headOf ctx l slot).fixed z i.val fuel) ≤ A)
    (tape : List Resident.DrawWord) (xs : List (Draw (callPlan c k).D)) (i b : ℕ) (z : Mutable)
    (hb_le : b ≤ (headOf ctx l slot).fuel)
    (hlen : tape.length = i + xs.length)
    (htape : tape.drop i = xs.map (fun x => (x.1.val, x.2.val)))
    (hz : Valid l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hsb : StateMagBound l.n l.table.1 (headOf ctx l slot).fuel
      ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊ b z) :
    Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
        (Context.tickWork f fee ctx) xs.length
        ((headOf ctx l slot).fixed, (i, b, 0, tape.length), z, tape) ≤
      xs.length * (Resident.Loop.selectorFee (headOf ctx l slot).fixed +
          priceFee l.precision l.table l.layout + 24) +
        b * (A + TransactionWords.fee l.trial l.n k l.layout + 6 * k + 9 * l.trial.Lc + 60) + 1 ∧
    Valid l.precision l.n l.layout (CacheRep l.precision l.n)
      (Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx)) xs.length
        ((headOf ctx l slot).fixed, (i, b, 0, tape.length), z, tape)).2.2.1 ∧
    StateMagBound l.n l.table.1 (headOf ctx l slot).fuel
      ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊ 0
      (Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx)) xs.length
        ((headOf ctx l slot).fixed, (i, b, 0, tape.length), z, tape)).2.2.1 := by
  subst hl
  set L := CallSetup.mountApprox c hk n enough response approximate words slot g
    (fun z => F (ctx, z)) with hL
  set hFuel := (headOf ctx L slot).fuel with hhFuel
  set P := ⌈(L.n : ℝ) * priceBound L.trial.U⌉₊ with hP
  have ha : Config L.precision L.n L.layout := Setup.config_with L.sample L.words
  have hcorr := L.correct hr
  set env := L.layout.env c.saddle.p c.saddle.q (callPlan c k).D with henv
  set static : TickWords.Static := (headOf ctx L slot).fixed.2 with hstatic
  have hfixed : (headOf ctx L slot).fixed = (env, static) := rfl
  set Pf := Resident.Loop.selectorFee (headOf ctx L slot).fixed +
    priceFee L.precision L.table L.layout + 24 with hPf
  set Bf := A + TransactionWords.fee L.trial L.n k L.layout + 6 * k + 9 * L.trial.Lc + 60 with hBf
  have hsb_mono : ∀ {b₁ b₂ : ℕ} {z₀ : Mutable}, b₂ ≤ b₁ →
      StateMagBound L.n L.table.1 hFuel P b₁ z₀ →
      StateMagBound L.n L.table.1 hFuel P b₂ z₀ := fun hle h =>
    ⟨h.1, fun a ha' => ⟨(h.2 a ha').1,
      (h.2 a ha').2.trans (Nat.mul_le_mul_right _ (by omega))⟩⟩
  induction xs generalizing i b z with
  | nil =>
    exact ⟨by simp [Countdown.charge], hz, hsb_mono (Nat.zero_le b) hsb⟩
  | cons x xs ih =>
    have hlen' : tape.length = (i + 1) + xs.length := by
      rw [hlen, List.length_cons]; omega
    have hdraw : Storage.read tape i = (x.1.val, x.2.val) := by
      have h := congrArg (fun l => l[0]?) htape
      simp only [List.getElem?_drop, Nat.add_zero, List.map_cons, List.getElem?_cons_zero] at h
      simp [Storage.read, Coordinates.read, h]
    have htape' : tape.drop (i + 1) = xs.map (fun x => (x.1.val, x.2.val)) := by
      rw [← List.drop_drop, htape]; rfl
    set st : Resident.State := ((env, static), (i, b, 0, tape.length), z, tape) with hst
    set u := L.layout.packed c.saddle.p c.saddle.q z b x with hu
    set s : Selected := (CappedSelect.output u, static) with hs
    have hsel : select (Resident.request st) = s := by
      change (CappedSelect.output (env, b, z, Storage.read tape i), static) = s
      rw [hdraw]; rfl
    have hret : (CappedSelect.output u).2 = (env, z) :=
      L.layout.packed_retained c.saddle.p c.saddle.q z b x
    set ans := Answer.answer (Context.fix f ctx) s with hans
    set z' := TickWords.state (dispatch (s, ans)) with hz'
    have hstep : Resident.activeStep (Context.fix f ctx) st =
        ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
          z', tape) := by
      have hd := dispatch_retained (s, ans)
      unfold Resident.activeStep Resident.finish Answer.tick Answer.complete
      rw [hsel, ← hans, hd, ← hz']
      have ht : Resident.terminal (((CappedSelect.output u).1, env, z'), static) =
          Resident.terminal s := by
        unfold Resident.terminal; rw [hs]; dsimp only; rw [hret]
      have hw : (withState (s, ans) z').1 = (((CappedSelect.output u).1, env, z'), static) := by
        change (((CappedSelect.output u).1, (CappedSelect.output u).2.1, z'), static) = _
        rw [hret]
      rw [hw, ht]; rfl
    have hfuel := Resident.active_fuel_charge (f := Context.fix f ctx) st
    rw [hsel, hstep] at hfuel
    change (if Answer.activeBlock s then 1 else 0) + (CappedSelect.output u).1.2 = b at hfuel
    have hres := L.layout.packed_result c.saddle.p c.saddle.q z b x
    rw [← hu] at hres
    have henvs : s.1.2.1 = env := congrArg Prod.fst hret
    have hstate : s.1.2.2 = z := congrArg Prod.snd hret
    have hidle (hc : c.saddle.p + c.saddle.q ≤ (CappedSelect.output u).1.1) : z' = z := by
      have h := dispatch_idle (s, ans) (by
        change CappedSelect.options (CappedSelect.output u).2.1 ≤ (CappedSelect.output u).1.1
        rw [hret]; exact hc)
      rw [hz', h]; exact hstate
    have hlive (hc : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q) :
        z.1.2.2 < L.layout.stop := by
      refine lt_of_not_ge (fun hstop => ?_)
      rw [if_pos hstop] at hres
      have : (CappedSelect.output u).1.1 = c.saddle.p + c.saddle.q + 1 := by rw [hres]
      omega
    have hb'_eq : (CappedSelect.output u).1.2 =
        if c.saddle.p ≤ (CappedSelect.output u).1.1 ∧
            (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q
        then b - 1 else b := by
      have hab_iff : Answer.activeBlock s ↔
          c.saddle.p ≤ (CappedSelect.output u).1.1 ∧
            (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q := by
        unfold Answer.activeBlock; rw [henvs]; rfl
      by_cases hab : Answer.activeBlock s
      · rw [if_pos hab] at hfuel
        rw [if_pos (hab_iff.mp hab)]
        omega
      · rw [if_neg hab] at hfuel
        rw [if_neg (fun h => hab (hab_iff.mpr h))]
        omega
    have hnext_valid : Valid L.precision L.n L.layout (CacheRep L.precision L.n) z' := by
      by_cases hc : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q
      · have h := resident_act (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) z hz
          (hlive hc) ⟨_, hc⟩ u hret rfl
        change z' = _ at h; rw [h]
        exact hcorr.keep_valid ha hz (hlive hc) _
      · rw [hidle (by omega)]; exact hz
    have hnext_sb : StateMagBound L.n L.table.1 hFuel P (CappedSelect.output u).1.2 z' := by
      by_cases hc : (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q
      · have h := resident_act (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) z hz
          (hlive hc) ⟨_, hc⟩ u hret rfl
        change z' = _ at h; rw [h]
        have hstep_sb := stateMagBound_step ctx L rfl hb hz (hlive hc) hsb ⟨_, hc⟩
          hb_le (fun hge => by
            have hab : Answer.activeBlock s := by
              unfold Answer.activeBlock; rw [henvs]; exact ⟨hge, hc⟩
            rw [if_pos hab] at hfuel; omega)
        have hb'_eq' : (CappedSelect.output u).1.2 =
            if c.saddle.p ≤ (CappedSelect.output u).1.1 then b - 1 else b := by
          rw [hb'_eq]; split_ifs <;> omega
        rw [hb'_eq']
        exact hstep_sb
      · rw [hidle (by omega), hb'_eq, if_neg (by omega)]
        exact hsb
    have hb'_le : (CappedSelect.output u).1.2 ≤ hFuel := by rw [hb'_eq]; split_ifs <;> omega
    have hblock (hab : Answer.activeBlock s) :
        Context.tickWork f fee ctx st ≤ Resident.Loop.selectorFee (env, static) + Bf := by
      have hcode : c.saddle.p ≤ (CappedSelect.output u).1.1 ∧
          (CappedSelect.output u).1.1 < c.saddle.p + c.saddle.q := by
        have h := hab; unfold Answer.activeBlock at h; rw [henvs] at h; exact h
      have hlv := hlive hcode.2
      set j := (CappedSelect.output u).1.1 - c.saddle.p with hj
      have hjq : j < c.saddle.q := by omega
      have hsat : s = selectedAt (headOf ctx L slot).fixed z j (CappedSelect.output u).1.2 := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) hret) rfl
        change (CappedSelect.output u).1.1 = c.saddle.p + j; omega
      have hfee : fee (ctx, s) ≤ A := by
        rw [hsat]
        exact hA z hz hlv (hsb_mono (Nat.zero_le b) hsb) ⟨j, hjq⟩ _
      have hfs : f (ctx, s) = g z j := by rw [hsat]; exact hreads z j _
      have hbd := hb z hz hlv ⟨j, hjq⟩
      have hans' : ans = g z j := by
        rw [hans]; unfold Answer.answer; rw [if_pos hab]; unfold Context.fix
        rw [Resident.BoundedAnswer.output_live (fun s => f (ctx, s)) s L.trial ha.positive
          (by change s.1.2.1.2.2.2 = _; rw [henvs]; exact ha.stop)
          (by rw [hfs]; exact hbd.2)]
        exact hfs
      have hph : ¬priceHit (s, ans) := by
        unfold priceHit; change ¬(CappedSelect.output u).1.1 < s.1.2.1.1.1
        rw [henvs]; exact not_lt.mpr hcode.1
      have hbh : blockHit (s, ans) := by
        unfold blockHit; change (CappedSelect.output u).1.1 < CappedSelect.options s.1.2.1
        rw [henvs]; exact hcode.2
      have hsmall : (∑ a, |(observe c.saddle L.n z).1 a|) +
          ∑ a, |(observe c.saddle L.n z).2 a| < cutoff L.trial.U :=
        lt_of_not_ge (fun h => (not_le.mpr hlv) ((ha.stopped hz.1.1).mpr h))
      have hupd : ∀ a, |value L.n (Members.updated c.saddle ⟨j, hjq⟩ (slot ⟨j, hjq⟩) z (g z j) a)| ≤
          priceBound L.trial.U := by
        intro a
        have hY : 0 ≤ priceBound L.trial.U := zero_le_one.trans (Correction.lower L.trial)
        unfold Members.updated; split
        · unfold Storage.read Coordinates.read
          cases h : (g z j)[slot ⟨j, hjq⟩ a]? with
          | none => simpa [value, raw] using hY
          | some v => exact (hbd.2 v (List.mem_of_getElem? h)).2
        · have h1 : ∑ a, |(observe c.saddle L.n z).1 a| ≤ priceBound L.trial.U := by
            have h2 : 0 ≤ ∑ a, |(observe c.saddle L.n z).2 a| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith [L.trial.region.cover]
          exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans h1
      have hdim : (Setup.members c.saddle ⟨j, hjq⟩).length ≤ k := by
        have h : (c.saddle.blockDim ⟨j, hjq⟩ : ℝ) ≤ (k : ℝ) := L.trial.dim ⟨j, hjq⟩
        exact le_trans (le_of_eq (Setup.length_members _ _)) (Nat.cast_le.mp h)
      have hvol : ((Incident.columns c.saddle L.n ⟨j, hjq⟩ (slot ⟨j, hjq⟩)).map
          fun c => c.2.2.length).sum ≤ L.trial.Lc := by
        have h := IncidentWords.volume_ofCall_le c k hk _ L.approximate L.n ⟨j, hjq⟩
          (slot ⟨j, hjq⟩) z (g z j)
        rwa [IncidentWords.volume_of] at h
      have hwork : GlobalBlockTable.Transaction.work
          ((GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle L.n slot
            (offsetWords L.words.primal)), j), PriceTable.ofGrid L.trial L.n, L.n,
            L.layout.shape c.saddle.p c.saddle.q, z, g z j) ≤
          TransactionWords.fee L.trial L.n k L.layout + 3 * (k + 3 * L.trial.Lc) + 27 :=
        block_work (t := L.trial) L.sample L.words L.layout slot z (g z j) ⟨j, hjq⟩
          hdim hvol hsmall hupd
      have hargs : blockArgs (s, ans) = ((GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle L.n
          slot (offsetWords L.words.primal)), j), PriceTable.ofGrid L.trial L.n, L.n,
          L.layout.shape c.saddle.p c.saddle.q, z, g z j) := by
        unfold blockArgs blockIndex code TickWords.env TickWords.state
        change ((s.2.1, (CappedSelect.output u).1.1 - s.1.2.1.1.1), s.2.2.1, s.2.2.2,
          s.1.2.1.1, s.1.2.2, ans) = _
        rw [henvs, hstate, hans']; rfl
      have hd : dispatchWork (s, ans) = GlobalBlockTable.Transaction.work (blockArgs (s, ans)) + 4 := by
        simp [dispatchWork, hph, hbh]
      have hlen3 : (f (ctx, s)).length ≤ k := by rw [hfs]; exact hbd.1
      unfold Context.tickWork; dsimp only; rw [hsel, ← hans, if_pos hab, hd, hargs]
      change Resident.Loop.selectorFee (env, static) + _ + 2 ≤ _
      rw [hBf]; omega
    have hother (hab : ¬Answer.activeBlock s) :
        Context.tickWork f fee ctx st ≤ Resident.Loop.selectorFee (env, static) +
          priceFee L.precision L.table L.layout + 12 := by
      have hd : dispatchWork (s, ans) ≤ priceFee L.precision L.table L.layout + 6 := by
        unfold dispatchWork
        by_cases hph : priceHit (s, ans)
        · rw [if_pos hph]
          have hcp : (CappedSelect.output u).1.1 < c.saddle.p := by
            have h := hph; unfold priceHit at h
            change (CappedSelect.output u).1.1 < s.1.2.1.1.1 at h
            rwa [henvs] at h
          have hlv := hlive (by omega)
          have hp := priceProvider_cost_live ha hz.1 hlv L.table ⟨_, hcp⟩
          have hargs : priceArgs (s, ans) =
              ((L.table, L.n, z, (CappedSelect.output u).1.1),
                L.layout.shape c.saddle.p c.saddle.q) := by
            unfold priceArgs code TickWords.env TickWords.state
            change ((s.2.2.1, s.2.2.2, s.1.2.2, (CappedSelect.output u).1.1), s.1.2.1.1) = _
            rw [henvs, hstate]; rfl
          rw [hargs]; unfold PriceTransactionWords.work priceFee
          change priceProviderPlan.cost (L.table, L.n, z, (CappedSelect.output u).1.1) ≤ _ at hp
          dsimp only; omega
        · have hbh : ¬blockHit (s, ans) := fun h => hab ((Answer.active_iff s ans).mpr ⟨hph, h⟩)
          rw [if_neg hph, if_neg hbh]; omega
      unfold Context.tickWork; dsimp only; rw [hsel, ← hans, if_neg hab]
      change Resident.Loop.selectorFee (env, static) + _ + 2 ≤ _; omega
    have hprice : Context.tickWork f fee ctx st + 2 ≤
        Pf + (if Answer.activeBlock s then Bf else 0) := by
      rw [hPf, hfixed]
      by_cases hab : Answer.activeBlock s
      · rw [if_pos hab]; have h := hblock hab; omega
      · rw [if_neg hab]; have h := hother hab; omega
    have hfuel' : (if Answer.activeBlock s then Bf else 0) + (CappedSelect.output u).1.2 * Bf =
        b * Bf := by rw [← hfuel]; split <;> ring
    have ih' := ih (i + 1) (CappedSelect.output u).1.2 z' hlen' htape' hnext_valid hb'_le hnext_sb
    have hc0 : Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
        (Context.tickWork f fee ctx) (x :: xs).length st =
        Context.tickWork f fee ctx st + 2 + Countdown.charge Resident.status
          (Resident.activeStep (Context.fix f ctx)) (Context.tickWork f fee ctx) xs.length
          ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
            z', tape) := by
      rw [List.length_cons, Countdown.charge, if_pos (show Resident.status st = 0 from rfl), hstep]
    have hr0 : Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        (x :: xs).length st = Countdown.run Resident.status
          (Resident.activeStep (Context.fix f ctx)) xs.length
          ((env, static), (i + 1, (CappedSelect.output u).1.2, Resident.terminal s, tape.length),
            z', tape) := by
      rw [List.length_cons, Countdown.run, if_pos (show Resident.status st = 0 from rfl), hstep]
    change Countdown.charge _ _ _ (x :: xs).length st ≤ _ ∧
      Valid _ _ _ _ (Countdown.run _ _ (x :: xs).length st).2.2.1 ∧
      StateMagBound L.n L.table.1 hFuel P 0 (Countdown.run _ _ (x :: xs).length st).2.2.1
    rw [hc0, hr0, List.length_cons, Nat.add_mul, Nat.one_mul]
    by_cases hterm : Resident.terminal s = 0
    · have h1 : Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
          (Context.tickWork f fee ctx) xs.length ((env, static), (i + 1,
            (CappedSelect.output u).1.2, Resident.terminal s, tape.length), z', tape) ≤
          xs.length * Pf + (CappedSelect.output u).1.2 * Bf + 1 := by
        rw [hterm]; exact ih'.1
      refine ⟨by omega, ?_, ?_⟩
      · rw [hterm]; exact ih'.2.1
      · rw [hterm]; exact ih'.2.2
    · have hh : Resident.status ((env, static), (i + 1, (CappedSelect.output u).1.2,
          Resident.terminal s, tape.length), z', tape) ≠ 0 := hterm
      rw [run_halted _ _ _ hh]
      refine ⟨?_, hnext_valid, hsb_mono (Nat.zero_le _) hnext_sb⟩
      have h1 : Countdown.charge Resident.status (Resident.activeStep (Context.fix f ctx))
          (Context.tickWork f fee ctx) xs.length ((env, static), (i + 1,
            (CappedSelect.output u).1.2, Resident.terminal s, tape.length), z', tape) = 1 := by
        cases xs.length with
        | zero => rfl
        | succ m => rw [Countdown.charge, if_neg hh]
      rw [h1]
      have h2 : (if Answer.activeBlock s then Bf else 0) ≤ b * Bf := by omega
      omega

/-- Reachable-state version of `Trial.attempt_cost`: `hA`, `hF`, `hM` only need to hold on
live states `z` satisfying the explicit raw-word magnitude bound `StateMagBound`. -/
theorem attempt_cost_reachable {Ctx : Type} [MachineKit.Control.Layout Ctx]
    [Formalgo.Code Ctx ℕ] [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
    {f : Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
    (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
    (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x)))
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k) (ctx : Ctx) (n : ℕ)
    (enough : 2 ^ CallSetup.bits c hk ≤ n) (response : Response c.saddle)
    (approximate : CallApprox c k (storedResponse c n response))
    (words : SampleWords (ofCall c k hk (storedResponse c n response) approximate) n)
    (slot : LocalBlock.Slots c.saddle) (g : LocalBlock.Oracle) :
    let l := CallSetup.mountApprox c hk n enough response approximate words slot g
      (fun z => F (ctx, z))
    let h := headOf ctx l slot
    l.Ready → Reads f h g → AnswersBounded l g → ∀ (A R : ℕ) (M : ℝ),
    (∀ z, Valid l.precision n l.layout (CacheRep l.precision n) z →
      z.1.2.2 < l.layout.stop →
      StateMagBound n l.table.1 h.fuel ⌈(n : ℝ) * priceBound l.trial.U⌉₊ 0 z →
      ∀ i : Fin c.saddle.q, ∀ fuel,
        answer.plan.cost (ctx, selectedAt h.fixed z i.val fuel) ≤ A) →
    (∀ z, Valid l.precision n l.layout (CacheRep l.precision n) z →
      z.1.2.2 < l.layout.stop →
      StateMagBound n l.table.1 h.fuel ⌈(n : ℝ) * priceBound l.trial.U⌉₊ 0 z →
      evaluate.plan.cost (ctx, z) ≤ R) →
    (∀ z, Valid l.precision n l.layout (CacheRep l.precision n) z →
      z.1.2.2 < l.layout.stop → ∀ a : Fin c.saddle.N,
        |value n (Storage.read (F (ctx, z)) a.val)| ≤ M) →
    ∀ gs : Fin (callPlan c k).K → Draw (callPlan c k).D,
      (attemptRegion answer evaluate).plan.cost
          (h, rowBits (callPlan c k).bits (callPlan c k).K gs) ≤
        5000 * attemptBill l h.fixed A R M + 5000 := by
  dsimp only
  intro hr hreads hb A R M hA hF hM gs
  set l := CallSetup.mountApprox c hk n enough response approximate words slot g
    (fun z => F (ctx, z))
  set h := headOf ctx l slot
  have ha : Config l.precision l.n l.layout := Setup.config_with l.sample l.words
  have hx : InitialData l.precision l.n l.layout
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)) :=
    Setup.initial_valid_with l.sample l.words
  obtain ⟨hret, hzero⟩ := hx.reset ha.positive
  have hv : Valid l.precision l.n l.layout (CacheRep l.precision l.n)
      (Reset.reset h.initial) :=
    ⟨hret, by
      change c.saddle.Dom (observe c.saddle l.n (Reset.reset
        (Setup.initialWith l.trial l.n (offsetWords l.words.primal)))).1
      rw [hzero]; exact c.saddle.lo_neg⟩
  have hsb0 : StateMagBound l.n l.table.1 h.fuel ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊ h.fuel
      (Reset.reset h.initial) := by
    constructor
    · intro p hp
      change p ∈ List.replicate h.initial.1 (0, 0) at hp
      have : p = (0, 0) := List.eq_of_mem_replicate hp
      subst this; simp [magnitude]
    · intro a ha'
      change a ∈ (List.range h.initial.2.1.length).map (Reset.column h.initial) at ha'
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha'
      simp [Reset.column, magnitude]
  set x : Trial.Head Ctx × List ℕ := (h, rowBits (callPlan c k).bits (callPlan c k).K gs)
  set tape := (List.ofFn gs).map (fun x : Draw (callPlan c k).D => (x.1.val, x.2.val))
  have htl : tape.length = (List.ofFn gs).length := List.length_map ..
  have hK : (List.ofFn gs).length = (callPlan c k).K := List.length_ofFn
  have hdraw : AttemptWords.drawList (h.draws, h.bits, h.alphabet, x.2) = tape :=
    drawWords_rowBits (callPlan c k).bits (callPlan c k).K gs
  have hcharge := resident_charge_bounded ctx (F := F) l rfl hr hreads hb answer.plan.cost A hA
    tape (List.ofFn gs) 0 h.fuel (Reset.reset h.initial) le_rfl (by omega)
    (by rw [List.drop_zero]) hv hsb0
  set st : Resident.State := (h.fixed, (0, h.fuel, 0, tape.length), Reset.reset h.initial, tape)
  have hloop : AttemptWords.loopState f x =
      Countdown.run Resident.status (Resident.activeStep (Context.fix f ctx))
        (List.ofFn gs).length st := by
    change (ContextLoop.output f (ctx, Resident.init
      (h.fixed, h.fuel, Reset.reset h.initial,
        AttemptWords.drawList (h.draws, h.bits, h.alphabet, x.2)))).2 = _
    rw [hdraw, ← htl]; rfl
  have hfinal : Valid l.precision l.n l.layout (CacheRep l.precision l.n)
      (AttemptWords.loopState f x).2.2.1 := by rw [hloop]; exact hcharge.2.1
  have hfinal_sb : StateMagBound l.n l.table.1 h.fuel ⌈(l.n : ℝ) * priceBound l.trial.U⌉₊ 0
      (AttemptWords.loopState f x).2.2.1 := by rw [hloop]; exact hcharge.2.2
  set zf := (AttemptWords.loopState f x).2.2.1
  set Rf := R + CombinedWords.sparseFee c.saddle (c.saddle.N * (2 * overlap + 1))
    (ResidualWords.LiveCost.levelBits l.precision)
    (PrimalWords.LiveCost.rawBits l.precision l.n M)
    (ResidualWords.LiveCost.rawBits l.precision l.n) + (c.saddle.N + c.saddle.p)
  have hscan : ¬x.1.2.1.1.2.2.2 ≤ zf.1.2.2 →
      evaluate.plan.cost (x.1.1, zf) +
        CombinedWords.work ((x.1.2.2.2.2.2.1, x.1.2.1.2.2.2, x.1.2.1.2.2.1.2.1, zf,
          F (x.1.1, zf)), x.1.2.1.2.2.1) +
        (AttemptWords.residualList F x.1 zf).length ≤ Rf := by
    intro hs
    have hstop : zf.1.2.2 < l.layout.stop := lt_of_not_ge hs
    have hlive : Words.Runtime.Live c.saddle l.n l.layout zf := ⟨hfinal.2, hstop⟩
    have he := hF zf hfinal hstop hfinal_sb
    have hp := PriceTable.ofGrid_rep l.trial l.n
    have hw := CombinedWords.work_canonical ha hp hfinal.1 hlive (F (ctx, zf))
      (hM zf hfinal hstop)
    have hm := CombinedWords.sparseFee_mono c.saddle (CallSetup.Funding.canonical_nnz_bound c l.n)
      (le_refl (ResidualWords.LiveCost.levelBits l.precision))
      (le_refl (PrimalWords.LiveCost.rawBits l.precision l.n M))
      (le_refl (ResidualWords.LiveCost.rawBits l.precision l.n))
    have hlen : (AttemptWords.residualList F x.1 zf).length = c.saddle.N + c.saddle.p := by
      change ((PrimalTable.canonical c.saddle l.n).residuals l.n l.table.2.1 zf (F (ctx, zf)) ++
        l.table.residuals l.n zf).length = _
      rw [List.length_append]
      have h1 := (PrimalTable.canonical_rep c.saddle l.n).length
      have h2 : l.table.2.2.length = c.saddle.p := hp.cols
      simp [PrimalTable.residuals, PriceTable.residuals, h1, h2]
    change evaluate.plan.cost (ctx, zf) + CombinedWords.work ((PrimalTable.canonical c.saddle l.n,
      l.n, truncateReal l.n c.saddle.mu, zf, F (ctx, zf)), PriceTable.ofGrid l.trial l.n) +
      (AttemptWords.residualList F x.1 zf).length ≤ Rf
    omega
  have hreg := AttemptWords.region_cost (F := F) answer evaluate x Rf hscan
  refine hreg.trans ?_
  have hmeter := ContextLoop.meter_le answer (x.1.1, st)
  have hinit : Resident.init (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
      AttemptWords.drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2,
        x.1.2.1.1.2.2.1.2.1, x.2)) = st := by
    change Resident.init (h.fixed, h.fuel, Reset.reset h.initial,
      AttemptWords.drawList (h.draws, h.bits, h.alphabet, x.2)) = _
    rw [hdraw]; rfl
  have hL : (ContextLoop.loopRegion answer).plan.cost (x.1.1,
      Resident.init (x.1.2.1, x.1.2.2.2.1, Reset.reset x.1.2.2.1,
        AttemptWords.drawList (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2,
          x.1.2.1.1.2.2.1.2.1, x.2))) ≤
      21 * ((callPlan c k).K * (Resident.Loop.selectorFee h.fixed +
          priceFee l.precision l.table l.layout + 24) +
        h.fuel * (A + TransactionWords.fee l.trial l.n k l.layout + 6 * k + 9 * l.trial.Lc + 60)
          + 1) := by
    rw [hinit]
    refine hmeter.trans (Nat.mul_le_mul_left _ ?_)
    have hrem : Resident.remaining st = (List.ofFn gs).length := htl
    have h1 := hcharge.1
    rw [hK] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold Countdown.metered; rw [hrem, hK]; rfl
  have hdw : AttemptWords.drawWork (x.1.2.2.2.2.2.2.1,
      x.1.2.2.2.2.2.2.2, x.1.2.1.1.2.2.1.2.1, x.2) ≤
      25 * ((callPlan c k).K * (2 * (callPlan c k).bits + 1)) + 12 := by
    change (callPlan c k).K * 2 * (1 + (2 * (callPlan c k).bits + 4) + 5) +
      (callPlan c k).K * 2 + 3 * (callPlan c k).K + 12 ≤ _
    nlinarith only [Nat.zero_le ((callPlan c k).K * (callPlan c k).bits)]
  unfold attemptBill
  exact attempt_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk.1 hdw hL

/-! ## 3. Sparse length bounds for `HeadCopy.restWork` and `Setup.volume` -/

private theorem sum_col_support_le_nnz {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) :
    ∑ j : Fin c.saddle.p, (BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport c.saddle j).card ≤
      c.saddle.N * (2 * overlap + 1) := by
  have hr : c.saddle.RowSupport (2 * overlap + 1) :=
    system_rowSupport_with c.reply.property.overlap
  have hle : ∀ j : Fin c.saddle.p,
      (BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport c.saddle j).card ≤
        (Finset.univ.filter fun u : Fin c.saddle.N => c.saddle.M u j ≠ 0).card := by
    intro j
    have hsub : BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport c.saddle j ⊆
        (Finset.univ.filter fun u : Fin c.saddle.N => c.saddle.M u j ≠ 0).image c.saddle.blk := by
      intro i hi
      simp only [BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      have hex : ∃ u : Fin c.saddle.N, c.saddle.blk u = i ∧ c.saddle.M u j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hi
        unfold SaddleSystem.mBlock
        exact Finset.sum_eq_zero fun u hu => by
          rw [hnone u (Finset.mem_filter.mp hu).2, abs_zero]
      obtain ⟨u, hu1, hu2⟩ := hex
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩, hu1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  calc ∑ j : Fin c.saddle.p,
        (BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport c.saddle j).card
      ≤ ∑ j : Fin c.saddle.p,
          (Finset.univ.filter fun u : Fin c.saddle.N => c.saddle.M u j ≠ 0).card :=
        Finset.sum_le_sum fun j _ => hle j
    _ = ∑ u : Fin c.saddle.N,
          (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.M u j ≠ 0).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _u : Fin c.saddle.N, (2 * overlap + 1) := Finset.sum_le_sum fun u _ => hr u
    _ = c.saddle.N * (2 * overlap + 1) := by simp

private theorem segments_ends_length {α : Type} (ls : List (List α)) :
    (Segments.encode ls).1.length = ls.length := by
  have h : ∀ (b : ℕ) (l : List (List α)), (Segments.endsFrom b l).length = l.length := by
    intro b l; induction l generalizing b with
    | nil => rfl
    | cons _ _ ih => simp [Segments.endsFrom, ih]
  exact h 0 ls

/-- Linear-in-sparse-size bound on `(headCopy (copyFullCtxRegion copyStore)).plan.cost head`. -/
theorem headCopy_cost_le {Store : Type} [MachineKit.Control.Layout Store]
    [Formalgo.Code Store ℕ] [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) {hk : BlockWidth I k}
    (ctx : Setup.FullCtx Store) (l : CallSetup.ApproxLocal c hk) (slot : LocalBlock.Slots c.saddle) :
    (headCopy (copyFullCtxRegion copyStore)).plan.cost (headOf ctx l slot) ≤
      copyStore.plan.cost ctx.1.1 +
      200 * (ctx.1.2.2.1.length + ctx.1.2.2.2.1.length + ctx.1.2.2.2.2.length + 1) +
      3 * (7 * c.saddle.p + 4 * c.saddle.q + 3 * c.saddle.N +
        10 * (c.saddle.N * (2 * overlap + 1))) + 210 := by
  have hwc := HeadCopy.withContext_cost (copyFullCtxRegion copyStore) (headOf ctx l slot)
  have hctx := copyFullCtxRegion_cost copyStore ctx
  have hrest := HeadCopy.rest_le (headOf ctx l slot).2
  change (HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost (headOf ctx l slot) ≤ _
  rw [hwc]
  set nnz := c.saddle.N * (2 * overlap + 1)
  have hr : c.saddle.RowSupport (2 * overlap + 1) :=
    system_rowSupport_with c.reply.property.overlap
  -- SamplerTables lengths
  have htab_eq : l.layout.tables =
      (BlockFlow.Ipm.Nonlinear.Words.Sampler.ColumnMasses.canonicalGrid c.saddle l.n).columns.tables :=
    BlockFlow.Ipm.Nonlinear.Words.Sampler.ColumnMasses.tables_eq _
      (BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnKey_ordered c.saddle)
  set cols := (BlockFlow.Ipm.Nonlinear.Words.Sampler.ColumnMasses.canonicalGrid c.saddle l.n).columns
  have htab1 : l.layout.tables.1.length = c.saddle.p := by
    rw [htab_eq]; exact cols.length
  have htab21 : l.layout.tables.2.1.length ≤ nnz := by
    rw [htab_eq]
    change (Engine.FixedGrid.Storage.PackForest.build cols.input).2.1.length ≤ nnz
    unfold BlockFlow.Gen.NaturalSampler.Columns.input
    rw [Engine.FixedGrid.Storage.PackForest.build_raw]
    change (Segments.encode cols.keys).2.length ≤ nnz
    simp only [Segments.encode, BlockFlow.Gen.NaturalSampler.Columns.keys, List.length_flatten,
      List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn]
    exact sum_col_support_le_nnz c
  have htab22 : l.layout.tables.2.2.length ≤ 4 * nnz + 2 * c.saddle.p := by
    rw [htab_eq]
    change (Engine.FixedGrid.Storage.PackForest.build cols.input).2.2.length ≤ _
    unfold BlockFlow.Gen.NaturalSampler.Columns.input
    rw [Engine.FixedGrid.Storage.PackForest.build_raw]
    change (Segments.encode cols.heaps).2.length ≤ _
    simp only [Segments.encode, BlockFlow.Gen.NaturalSampler.Columns.heaps, List.length_flatten,
      List.map_ofFn, Function.comp_def, Engine.NaturalMassTree.load_length, List.sum_ofFn]
    have hpad : ∀ m : ℕ, 2 * BlockFlow.Gen.NaturalSampler.paddedCount m ≤ 4 * m + 2 := by
      intro m
      unfold BlockFlow.Gen.NaturalSampler.paddedCount BlockFlow.Gen.NaturalSampler.height
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hcl : 2 ^ Nat.clog 2 m ≤ 2 * m := by
          rcases Nat.eq_or_lt_of_le hm with rfl | hm2
          · simp
          · have hpos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm2
            have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
              (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
            have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            omega
        omega
    calc ∑ j : Fin c.saddle.p, 2 * BlockFlow.Gen.NaturalSampler.paddedCount (cols.len j)
        ≤ ∑ j : Fin c.saddle.p, (4 * cols.len j + 2) := Finset.sum_le_sum fun j _ => hpad _
      _ = 4 * (∑ j : Fin c.saddle.p, cols.len j) + 2 * c.saddle.p := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ ≤ 4 * nnz + 2 * c.saddle.p :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 4 (sum_col_support_le_nnz c)) _
  -- GlobalBlockTable lengths
  set rows := LocalBlock.rowsWith c.saddle l.n slot (offsetWords l.words.primal)
  have hrows_len : rows.length = c.saddle.q := List.length_ofFn
  have hg11 : (GlobalBlockTable.pack rows).1.1.length = c.saddle.q := by
    change (Segments.encode (rows.map Prod.fst)).1.length = c.saddle.q
    rw [segments_ends_length, List.length_map, hrows_len]
  have hg12 : (GlobalBlockTable.pack rows).1.2.length = c.saddle.N := by
    simp only [GlobalBlockTable.pack, Segments.encode, rows, LocalBlock.rowsWith,
      List.map_ofFn, Function.comp_def, List.length_flatten, List.sum_ofFn,
      Members.tableWith, List.length_map, Setup.length_members]
    unfold SaddleSystem.blockDim
    exact (Finset.card_eq_sum_card_fiberwise (f := c.saddle.blk) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)
  have hg211 : (GlobalBlockTable.pack rows).2.1.1.length = c.saddle.q := by
    change (Segments.encode ((rows.map fun d => IncidentWords.tableOf d.2).map Prod.fst)).1.length = c.saddle.q
    rw [segments_ends_length, List.length_map, List.length_map, hrows_len]
  have hinc_cols_sum : ∑ i : Fin c.saddle.q, (Incident.columns c.saddle l.n i (slot i)).length ≤ nnz := by
    calc ∑ i : Fin c.saddle.q, (Incident.columns c.saddle l.n i (slot i)).length
        = ∑ i : Fin c.saddle.q, (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.mBlock i j ≠ 0).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Incident.columns, Incident.support, List.length_map]
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1; ext j; simp
      _ = ∑ j : Fin c.saddle.p,
            (BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport c.saddle j).card := by
          simp only [BlockFlow.Ipm.Nonlinear.Words.Sampler.originalColumnSupport, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ nnz := sum_col_support_le_nnz c
  have hinc_rows_sum : ∑ i : Fin c.saddle.q,
      ((Incident.columns c.saddle l.n i (slot i)).map fun col => col.2.2.length).sum ≤ nnz := by
    have h1 : ∀ i : Fin c.saddle.q,
        ((Incident.columns c.saddle l.n i (slot i)).map fun col => col.2.2.length).sum ≤
        ∑ u with c.saddle.blk u = i,
          (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.M u j ≠ 0).card := by
      intro i
      have hnd_sup : (Incident.support c.saddle i).Nodup := (List.nodup_finRange _).filter _
      simp only [Incident.columns, Incident.column, List.map_map, Function.comp_def, List.length_map]
      rw [← List.sum_toFinset _ hnd_sup]
      have hlen : ∀ j : Fin c.saddle.p, (Incident.rowSupport c.saddle i j).length =
          (Finset.univ.filter fun u : Fin c.saddle.N => c.saddle.blk u = i ∧ c.saddle.M u j ≠ 0).card := by
        intro j
        unfold Incident.rowSupport
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext u; simp
      simp only [hlen]
      calc ∑ j ∈ (Incident.support c.saddle i).toFinset,
              (Finset.univ.filter fun u : Fin c.saddle.N => c.saddle.blk u = i ∧ c.saddle.M u j ≠ 0).card
          ≤ ∑ j : Fin c.saddle.p,
              (Finset.univ.filter fun u : Fin c.saddle.N => c.saddle.blk u = i ∧ c.saddle.M u j ≠ 0).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ u with c.saddle.blk u = i,
              (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.M u j ≠ 0).card := by
            simp only [Finset.card_filter]
            rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hbi : c.saddle.blk u = i <;> simp [hbi]
    calc ∑ i : Fin c.saddle.q,
            ((Incident.columns c.saddle l.n i (slot i)).map fun col => col.2.2.length).sum
        ≤ ∑ i : Fin c.saddle.q, ∑ u with c.saddle.blk u = i,
            (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.M u j ≠ 0).card :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ u : Fin c.saddle.N,
            (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.M u j ≠ 0).card :=
          Finset.sum_fiberwise Finset.univ c.saddle.blk _
      _ ≤ ∑ _u : Fin c.saddle.N, (2 * overlap + 1) := Finset.sum_le_sum fun u _ => hr u
      _ = nnz := by simp [nnz]
  have hg212 : (GlobalBlockTable.pack rows).2.1.2.length ≤ nnz := by
    simp only [GlobalBlockTable.pack, Segments.encode, rows, LocalBlock.rowsWith,
      List.map_ofFn, Function.comp_def, List.length_flatten, List.sum_ofFn,
      IncidentWords.tableOf, List.length_map]
    exact hinc_cols_sum
  have hg221 : (GlobalBlockTable.pack rows).2.2.1.length ≤ nnz := by
    simp only [GlobalBlockTable.pack, rows, LocalBlock.rowsWith,
      List.map_ofFn, Function.comp_def, List.length_flatten, List.sum_ofFn,
      IncidentWords.tableOf]
    have hl : ∀ cols : List Incident.Column,
        (Segments.encode (cols.map fun c => c.2.2)).1.length = cols.length := fun cols => by
      rw [segments_ends_length, List.length_map]
    simpa only [hl] using hinc_cols_sum
  have hg2221 : (GlobalBlockTable.pack rows).2.2.2.1.length = c.saddle.q := by
    change (Segments.encode ((rows.map fun d => IncidentWords.tableOf d.2).map fun t => t.2.2)).1.length = c.saddle.q
    rw [segments_ends_length, List.length_map, List.length_map, hrows_len]
  have hg2222 : (GlobalBlockTable.pack rows).2.2.2.2.length ≤ nnz := by
    simp only [GlobalBlockTable.pack, Segments.encode, rows, LocalBlock.rowsWith,
      List.map_ofFn, Function.comp_def, List.length_flatten, List.sum_ofFn,
      IncidentWords.tableOf, List.map_map]
    exact hinc_rows_sum
  -- PriceTable, Reset.Input, PrimalTable lengths
  have hpt : l.table.2.2.length = c.saddle.p := (PriceTable.ofGrid_rep l.trial l.n).cols
  have hinit1 : (Setup.initialWith l.trial l.n (offsetWords l.words.primal)).2.1.length = c.saddle.p := by
    simp [Setup.initialWith, Seed.image]
  have hinit2 : (Setup.initialWith l.trial l.n (offsetWords l.words.primal)).2.2.2.2.length =
      c.saddle.p + c.saddle.q + c.saddle.p := by
    simp [Setup.initialWith, Seed.image]
  have hpr1 : (PrimalTable.canonical c.saddle l.n).1.length = c.saddle.N :=
    (PrimalTable.canonical_rep c.saddle l.n).length
  have hpr2 : (PrimalTable.canonical c.saddle l.n).2.length ≤ nnz :=
    CallSetup.Funding.canonical_nnz_bound c l.n
  have hrw : HeadCopy.restWork (headOf ctx l slot).2 ≤
      3 * (7 * c.saddle.p + 4 * c.saddle.q + 3 * c.saddle.N + 10 * nnz) + 200 := by
    unfold HeadCopy.restWork
    change 3 * (l.layout.tables.1.length + l.layout.tables.2.1.length + l.layout.tables.2.2.length +
      (GlobalBlockTable.pack rows).1.1.length + (GlobalBlockTable.pack rows).1.2.length +
      (GlobalBlockTable.pack rows).2.1.1.length + (GlobalBlockTable.pack rows).2.1.2.length +
      (GlobalBlockTable.pack rows).2.2.1.length + (GlobalBlockTable.pack rows).2.2.2.1.length +
      (GlobalBlockTable.pack rows).2.2.2.2.length + l.table.2.2.length +
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)).2.1.length +
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)).2.2.2.2.length +
      (PrimalTable.canonical c.saddle l.n).1.length +
      (PrimalTable.canonical c.saddle l.n).2.length) + 200 ≤ _
    omega
  change (copyFullCtxRegion copyStore).plan.cost ctx + HeadCopy.rest.plan.cost (headOf ctx l slot).2 + 2 ≤ _
  omega

/-- Sparse bound on `Setup.volume c` in terms of `I.n, I.m, I.J, I.K, overlap`. -/
theorem setup_volume_le {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) :
    Setup.volume c ≤
      I.n + I.m + I.J + I.K + (I.n + 5 * I.m) * overlap + c.saddle.N * (2 * overlap + 1) := by
  unfold Setup.volume
  have hcut : (c.cuts.map fun C => ∑ v ∈ C, (1 + Setup.splitDegree I v)).sum ≤
      (I.n + 5 * I.m) * overlap := by
    have hov : ∀ v : Fin (I.n + I.m),
        (c.cuts.filter fun C => v ∈ C).length ≤ overlap := fun v => by
      have h := c.reply.property.overlap v
      have heq : (c.cuts.filter fun C => decide (v ∈ C)).length =
          (Finset.univ.filter fun x : Fin c.cuts.length => v ∈ c.cuts.get x).card := by
        have hfl : (c.cuts.filter fun C => decide (v ∈ C)).length =
            ((List.finRange c.cuts.length).filter fun x => decide (v ∈ c.cuts.get x)).length := by
          have hmap : c.cuts = (List.finRange c.cuts.length).map c.cuts.get := by
            apply List.ext_getElem <;> simp
          conv_lhs => rw [hmap]
          rw [List.filter_map, List.length_map]
          rfl
        rw [hfl, ← List.toFinset_card_of_nodup ((List.nodup_finRange c.cuts.length).filter _)]
        congr 1; ext x; simp [List.get_eq_getElem]
      simpa only [heq] using h
    have hswap : (c.cuts.map fun C => ∑ v ∈ C, (1 + Setup.splitDegree I v)).sum =
        ∑ v : Fin (I.n + I.m),
          (c.cuts.filter fun C => v ∈ C).length * (1 + Setup.splitDegree I v) := by
      induction c.cuts with
      | nil => simp
      | cons C Cs ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
        have hC : ∑ v ∈ C, (1 + Setup.splitDegree I v) =
            ∑ v : Fin (I.n + I.m), if v ∈ C then 1 + Setup.splitDegree I v else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hC, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ C <;> simp [hv, Nat.succ_mul]; ring
    rw [hswap]
    have hdeg_sum : ∑ v : Fin (I.n + I.m), (1 + Setup.splitDegree I v) ≤ I.n + 5 * I.m := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      have hsplit : ∑ v : Fin (I.n + I.m), Setup.splitDegree I v =
          (∑ v : Fin I.n, (Finset.univ.filter fun e : Fin I.m => I.G.tail e = v ∨ I.G.head e = v).card) +
          2 * I.m := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => ?_
          unfold Setup.splitDegree
          simp [Fin.castAdd, v.isLt]
        · have h2 : ∀ e : Fin I.m, Setup.splitDegree I (Fin.natAdd I.n e) = 2 := by
            intro e; unfold Setup.splitDegree
            have hge : ¬ I.n + e.val < I.n := by omega
            simp [Fin.natAdd, hge]
          simp [h2, mul_comm]
      have hdeg_orig : ∑ v : Fin I.n,
          (Finset.univ.filter fun e : Fin I.m => I.G.tail e = v ∨ I.G.head e = v).card ≤ 2 * I.m := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ e : Fin I.m, ∑ v : Fin I.n, (if I.G.tail e = v ∨ I.G.head e = v then 1 else 0)
            ≤ ∑ _e : Fin I.m, 2 := Finset.sum_le_sum fun e _ => by
              calc ∑ v : Fin I.n, (if I.G.tail e = v ∨ I.G.head e = v then 1 else 0)
                  ≤ ∑ v : Fin I.n, ((if I.G.tail e = v then 1 else 0) +
                      (if I.G.head e = v then 1 else 0)) := Finset.sum_le_sum fun v _ => by
                        by_cases h1 : I.G.tail e = v <;> by_cases h2 : I.G.head e = v <;> simp [h1, h2]
                _ = 2 := by simp [Finset.sum_add_distrib]
          _ = 2 * I.m := by simp [mul_comm]
      rw [hsplit]
      omega
    calc ∑ v : Fin (I.n + I.m),
            (c.cuts.filter fun C => v ∈ C).length * (1 + Setup.splitDegree I v)
        ≤ ∑ v : Fin (I.n + I.m), overlap * (1 + Setup.splitDegree I v) :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hov v)
      _ = overlap * ∑ v : Fin (I.n + I.m), (1 + Setup.splitDegree I v) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ overlap * (I.n + 5 * I.m) := Nat.mul_le_mul_left _ hdeg_sum
      _ = (I.n + 5 * I.m) * overlap := Nat.mul_comm _ _
  have hnnz : (Finset.univ.filter fun a : Fin c.saddle.N × Fin c.saddle.p =>
      c.saddle.M a.1 a.2 ≠ 0).card ≤ c.saddle.N * (2 * overlap + 1) := by
    have hr : c.saddle.RowSupport (2 * overlap + 1) :=
      system_rowSupport_with c.reply.property.overlap
    calc (Finset.univ.filter fun a : Fin c.saddle.N × Fin c.saddle.p => c.saddle.M a.1 a.2 ≠ 0).card
        = ∑ u : Fin c.saddle.N,
            (Finset.univ.filter fun j : Fin c.saddle.p => c.saddle.M u j ≠ 0).card := by
          simp only [Finset.card_filter]
          exact Fintype.sum_prod_type _
      _ ≤ ∑ _u : Fin c.saddle.N, (2 * overlap + 1) := Finset.sum_le_sum fun u _ => hr u
      _ = c.saddle.N * (2 * overlap + 1) := by simp
  omega

end BlockFlow.Word.Program.RefineRegion.TrialCost
