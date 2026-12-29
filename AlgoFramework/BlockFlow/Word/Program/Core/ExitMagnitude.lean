import BlockFlow.Word.Program.RefineRegion
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.TapeCount

/-!
# WP6 Core helper: accepting exit-reply magnitude bounds & failure-probability bridge

1. `failureProbability_le_of_tapeFraction`: bridges `tapeFraction` (used in `StageLoop.Contract`)
   to `WordSpec.failureProbability` (used in `WordSpec.Witness`).
2. `loop_accepting_price_zero`: whenever `StageRegion.Loop.output E (compiledRefine E setupBuild)`
   returns `dec.1 = 2` on an initial `BoundaryEnv` whose `collapse` starts with `0`,
   the returned price array has `(0, 0)` at index `0` (because `Boundary.exitCallOf` always
   anchors at `root = 0` and every loop transition preserves `BoundaryEnv`).
3. `exit_accepting_bounds`: on ANY accepting `Exit.exitRun E (store, x)` satisfying `StaticRep`,
   `ScalesOK`, `Implements`, parameter bounds from `mkExitParams`, and `priceW x` anchored at
   some vertex `r₀ < I.n` of a connected graph `I.G`, every entry of `flowOut x`, `priceOut x`,
   and `μ x` is bounded by `outCap Rpub := (2 * Rpub + 2) ^ 700` (polynomial in `Rpub`!).
4. `stage1_accepting_bounds` & `stage2_accepting_bounds`: ready-to-use specializations for
   Stage 1 and Stage 2 bank readouts.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CoreExitMag

open Engine Engine.Library Engine.FixedGrid
open MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open BlockFlow.Word.Program
open scoped ENNReal

/-- Fixed polynomial readout cap for Stage 1 and Stage 2 accepting outputs. -/
def outCap (Rpub : ℕ) : ℕ := (2 * Rpub + 2) ^ 700

/-! ## 1. Failure-probability bridge (`tapeFraction` → `WordSpec.failureProbability`) -/

private def boolToFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x.val = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> decide

theorem failureProbability_le_of_tapeFraction {α : Type} [PublicInput α]
    {r : α → ℕ} (goodTape : List (Fin 2) → Prop) (x : α) (a : ℕ)
    (h : ENNReal.ofReal (tapeFraction (r x)
      (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
        ENNReal.ofReal (1 / (PublicInput.R x : ℝ) ^ a)) :
    failureProbability (fun t : Trial α r => ¬ goodTape (List.ofFn t.bits)) x ≤
      1 / (PublicInput.R x : ℚ) ^ a := by
  classical
  have hreal : (tapeFraction (r x)
      (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
      1 / (PublicInput.R x : ℝ) ^ a :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hrat : tapeFraction (r x)
      (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) ≤
      1 / (PublicInput.R x : ℚ) ^ a := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact hreal
  -- Equiv on `Fin (r x) → Fin 2` via `boolToFin2 ∘ finTwoEquiv : Fin 2 ≃ Fin 2`
  let e : Fin 2 ≃ Fin 2 := finTwoEquiv.trans boolToFin2
  have hcard :
      (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => ¬ goodTape (List.ofFn b))).card =
      (Finset.univ.filter (fun b : Fin (r x) → Fin 2 =>
        ¬ goodTape (((List.ofFn b).map finTwoEquiv).map fun c => if c then 1 else 0))).card := by
    refine Finset.card_bij (fun b _ => e.symm ∘ b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hmap : (((List.ofFn (e.symm ∘ b)).map finTwoEquiv).map fun c => if c then 1 else 0) =
          List.ofFn b := by
        rw [List.map_map, List.map_ofFn]
        congr 1; funext i
        change e (e.symm (b i)) = b i
        exact e.apply_symm_apply _
      rwa [hmap]
    · intro b1 _ b2 _ hEq
      funext i
      exact e.symm.injective (congrFun hEq i)
    · intro b hb
      refine ⟨e ∘ b, ?_, by funext i; exact e.symm_apply_apply (b i)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hmap : List.ofFn (e ∘ b) =
          ((List.ofFn b).map finTwoEquiv).map fun c => if c then 1 else 0 := by
        rw [List.map_map, List.map_ofFn]
        rfl
      rwa [hmap]
  have hfp_eq : failureProbability (fun t : Trial α r => ¬ goodTape (List.ofFn t.bits)) x =
      tapeFraction (r x) (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) := by
    unfold failureProbability tapeFraction
    congr 1
    exact_mod_cast (by convert hcard)
  rwa [hfp_eq]

/-! ## 2. Stage 1 accepting price array is anchored at vertex `0` -/

private theorem compiledRefine_preserves_env {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (s : LoopState SolverCfg Store) :
    (compiledRefine E setupBuild s).2.2.2.2.1 = s.2.2.2.1 := by
  unfold compiledRefine
  dsimp only
  split_ifs with h1 h2
  · cases Engine.FlagRetry.observeFlag _ <;> rfl
  · rfl
  · rfl

private theorem priceW_at_root (x : Exit.Call) :
    Coordinates.read (Exit.priceW x) (Exit.root x) = (0, 0) := by
  unfold Exit.priceW BlockFlow.Impl.Finite.Outer.ExitWords.priceOutput
  by_cases hlt : Exit.root x < (Exit.yBal x).length
  · rw [Coordinates.read, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some]
    unfold BlockFlow.Impl.Finite.Outer.ExitWords.priceEntry
    dsimp only
    have hsub : sub (Coordinates.read (Exit.yBal x) (Exit.root x))
        (Coordinates.read (Exit.yBal x) (Exit.root x)) = (0, 0) := by
      unfold sub FixedGrid.normalize; simp; omega
    rw [hsub]
    unfold scale floorParts
    simp
  · rw [Coordinates.read, List.getElem?_eq_none (by simp; omega)]
    rfl

private theorem loopStep_inv {Cfg Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : Impl.Loop.RefineCall Cfg Store)
    (hcall : ∀ s, (call s).2.2.2.2.1 = s.2.2.2.1)
    (env0 : Impl.Boundary.BoundaryEnv)
    (r : Impl.Loop.LoopReply Cfg Store)
    (henv : r.2.2.2.2.2.1 = env0) :
    let r' := Impl.Loop.step E call r
    r'.2.2.2.2.2.1 = env0 ∧
    (r'.1 = 2 → ∃ c store, r'.2.1 = (Exit.exitRun E (store, Impl.Boundary.exitCallOf c env0)).2) := by
  dsimp only
  unfold Impl.Loop.step Impl.Loop.action
  split_ifs with hleft
  · unfold Impl.Loop.boundaryReply Impl.Boundary.output Impl.Loop.boundaryCallInput
    dsimp only
    split_ifs with hph hfl hdbl
    · exact ⟨henv, fun h => by norm_num at h⟩
    · refine ⟨henv, fun _ => ⟨r.2.2.1, r.2.2.2.2.2.2.2, by dsimp only; rw [henv]⟩⟩
    · exact ⟨henv, fun h => by norm_num at h⟩
    · exact ⟨henv, fun h => by norm_num at h⟩
  · unfold Impl.Loop.activeReply Impl.Loop.afterRefine
    dsimp only
    split_ifs with ht hret
    · refine ⟨?_, fun h => by norm_num at h⟩
      change (call _).2.2.2.2.1 = env0
      rw [hcall]
      exact henv
    · refine ⟨?_, fun h => by norm_num at h⟩
      change (call _).2.2.2.2.1 = env0
      rw [hcall]
      exact henv
    · exact ⟨henv, fun h => by norm_num at h⟩

theorem loop_accepting_price_zero {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (inp : LoopInput SolverCfg Store)
    (hcol0 : Coordinates.read inp.2.2.2.2.1.2.1.2.2.2.2.2.2.2.2.1 0 = 0)
    (hlen : 0 < inp.2.2.2.2.1.2.1.2.2.2.2.2.2.2.2.1.length)
    (hdec : (Loop.output E (compiledRefine E setupBuild) inp).1 = 2) :
    Coordinates.read (Loop.output E (compiledRefine E setupBuild) inp).2.1.2.2.1 0 = (0, 0) := by
  set env0 := inp.2.2.2.2.1
  let Inv (z : Impl.Loop.LoopFrame SolverCfg Store) : Prop :=
    z.2.2.2.2.2.2.1 = env0 ∧
    (z.2.1 = 2 → ∃ c store, z.2.2.1 = (Exit.exitRun E (store, Impl.Boundary.exitCallOf c env0)).2)
  have hnext : ∀ z, Inv z →
      Inv (GuardedCountdown.next (Impl.Loop.step E (compiledRefine E setupBuild)) z) := by
    intro z hz
    unfold GuardedCountdown.next
    split_ifs
    · exact loopStep_inv E (compiledRefine E setupBuild)
        (compiledRefine_preserves_env E setupBuild) env0 z.2 hz.1
    · exact hz
  have hrun : ∀ k z, Inv z →
      Inv (Countdown.run (GuardedCountdown.flag Impl.Loop.flag)
        (GuardedCountdown.next (Impl.Loop.step E (compiledRefine E setupBuild))) k z) := by
    intro k
    induction k with
    | zero => intro z hz; exact hz
    | succ k ih =>
      intro z hz
      simp only [Countdown.run]
      split_ifs
      · exact ih _ (hnext z hz)
      · exact hz
  have hstart : Inv (Impl.Loop.start inp) := ⟨rfl, fun h => by simp [Impl.Loop.start] at h⟩
  have hfin := hrun (GuardedCountdown.remaining (Impl.Loop.start inp)) (Impl.Loop.start inp) hstart
  set zEnd := GuardedCountdown.output (Impl.Loop.step E (compiledRefine E setupBuild))
    Impl.Loop.flag (Impl.Loop.start inp)
  have hfin' : Inv zEnd := hfin
  change (Impl.Loop.terminal zEnd).1 = 2 at hdec
  unfold Impl.Loop.terminal at hdec
  split_ifs at hdec with hterm
  · obtain ⟨c, store, hy⟩ := hfin'.2 hterm.2
    have hval : (Loop.output E (compiledRefine E setupBuild) inp).2.1 = zEnd.2.2.1 := by
      change (Impl.Loop.terminal zEnd).2.1 = _
      unfold Impl.Loop.terminal
      rw [if_pos hterm]
    rw [hval, hy]
    change Coordinates.read (Exit.priceOut (Impl.Boundary.exitCallOf c env0)) 0 = (0, 0)
    unfold Exit.priceOut
    have hcol_eq : Exit.collapse (Impl.Boundary.exitCallOf c env0) =
        env0.2.1.2.2.2.2.2.2.2.2.1 := rfl
    rw [hcol_eq, Coordinates.read, List.getElem?_map]
    have hget : (env0.2.1.2.2.2.2.2.2.2.2.1)[0]? = some 0 := by
      have h0 := List.getElem?_eq_getElem hlen
      rw [h0]
      congr 1
      have hr : Coordinates.read env0.2.1.2.2.2.2.2.2.2.2.1 0 =
          env0.2.1.2.2.2.2.2.2.2.2.1[0] := by
        rw [Coordinates.read, h0]; rfl
      rw [← hr]; exact hcol0
    rw [hget]
    simp only [Option.map_some, Option.getD_some]
    exact priceW_at_root (Impl.Boundary.exitCallOf c env0)
  · omega

/-! ## 3. Graph-path telescope bound on finite connected graphs -/

private theorem path_diff_bound {n : ℕ} {R : Fin n → Fin n → Prop}
    {f : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ u v, R u v → |f u - f v| ≤ M)
    {a b : Fin n} (hreach : Relation.ReflTransGen R a b) :
    |f a - f b| ≤ (n : ℝ) * M := by
  classical
  -- Induct on existence of a list `l : List (Fin n)` with `a :: l` a `Chain' R` ending at `b`
  have hex : ∃ l : List (Fin n), List.IsChain R (a :: l) ∧ (a :: l).getLast (List.cons_ne_nil _ _) = b := by
    induction hreach with
    | refl => exact ⟨[], List.isChain_singleton _, rfl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨l, hch, hlast⟩ := ih
      refine ⟨l ++ [d], ?_, by simp⟩
      have hcons : a :: (l ++ [d]) = (a :: l) ++ [d] := rfl
      rw [hcons, List.isChain_append]
      refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l)] at hx
      have hxe : x = c := by rw [← hlast]; exact (Option.some.inj hx).symm
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [hxe, ← hy]; exact hcd
  -- Take a shortest such list `l`
  let P (k : ℕ) : Prop :=
    ∃ l : List (Fin n), l.length = k ∧ List.IsChain R (a :: l) ∧
      (a :: l).getLast (List.cons_ne_nil _ _) = b
  have hP : ∃ k, P k := by obtain ⟨l, h1, h2⟩ := hex; exact ⟨l.length, l, rfl, h1, h2⟩
  set k := Nat.find hP
  obtain ⟨l, hlen, hch, hlast⟩ := Nat.find_spec hP
  -- First prove `|f a - f b| ≤ l.length * M` for any chain `a :: l`
  have hchain_bound : ∀ (u : Fin n) (xs : List (Fin n)),
      List.IsChain R (u :: xs) →
      |f u - f ((u :: xs).getLast (List.cons_ne_nil _ _))| ≤ (xs.length : ℝ) * M := by
    intro u xs
    induction xs generalizing u with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hc
      rw [List.isChain_cons_cons] at hc
      have h1 := hstep u v hc.1
      have h2 := ih v hc.2
      have hlast_eq : (u :: v :: vs).getLast (List.cons_ne_nil _ _) =
          (v :: vs).getLast (List.cons_ne_nil _ _) := rfl
      rw [hlast_eq]
      have htri : |f u - f ((v :: vs).getLast (List.cons_ne_nil _ _))| ≤
          |f u - f v| + |f v - f ((v :: vs).getLast (List.cons_ne_nil _ _))| := by
        have : f u - f ((v :: vs).getLast (List.cons_ne_nil _ _)) =
            (f u - f v) + (f v - f ((v :: vs).getLast (List.cons_ne_nil _ _))) := by ring
        rw [this]; exact abs_add_le _ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  -- Show `(a :: l).Nodup` by minimality of `k`
  have hnodup : (a :: l).Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    simp only [Function.Injective, not_forall] at hdup
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hdup
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm (fun h => hne h.symm) hne'.symm (by omega)
    -- Shortcut `(a :: l)` by dropping indices `(i, j]`
    set s := a :: l
    have hsi : i < s.length := hi
    have hsj : j < s.length := hj
    let s' := s.take (i + 1) ++ s.drop (j + 1)
    have hs'_ne : s' ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [s'] at this
    have hs'_head : s'.head hs'_ne = a := by
      have htk_ne : s.take (i + 1) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this
      rw [List.head_append_of_ne_nil htk_ne, List.head_take]
      rfl
    have hs'_last : s'.getLast hs'_ne = b := by
      by_cases hdrop : s.drop (j + 1) = []
      · have hjend : j = s.length - 1 := by
          have := congrArg List.length hdrop; simp at this; omega
        have hs'_eq : s' = s.take (i + 1) := by simp [s', hdrop]
        rw [← hlast]
        have hl1 : s'.getLast hs'_ne = s[i] := by
          simp only [hs'_eq]
          rw [List.getLast_eq_getElem]
          simp [List.length_take, min_eq_left (by omega : i + 1 ≤ s.length)]
        have hl2 : s.getLast (List.cons_ne_nil _ _) = s[j] := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hl1, hl2, heq]
      · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop]
        exact hlast
    have hs'_chain : List.IsChain R s' := by
      rw [List.isChain_append]
      refine ⟨hch.take (i + 1), hch.drop (j + 1), fun x hx y hy => ?_⟩
      have htk_ne : s.take (i + 1) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this
      rw [List.getLast?_eq_some_getLast htk_ne] at hx
      have hx_eq : x = s[i] := by
        have h1 : (s.take (i + 1)).getLast htk_ne = s[i] := by
          rw [List.getLast_eq_getElem]
          simp [List.length_take, min_eq_left (by omega : i + 1 ≤ s.length)]
        rw [← h1]; exact (Option.some.inj hx).symm
      have hj1 : j + 1 < s.length := by
        by_contra hge
        have : s.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [this] at hy; simp at hy
      have hy_eq : y = s[j + 1] := by
        rw [List.head?_drop, List.getElem?_eq_getElem hj1] at hy
        exact (Option.some.inj hy).symm
      rw [hx_eq, heq, hy_eq]
      exact List.isChain_iff_getElem.mp hch j hj1
    have hs'_len : s'.length < s.length := by
      simp only [s', List.length_append, List.length_take, List.length_drop,
        min_eq_left (by omega : i + 1 ≤ s.length)]
      omega
    cases hcons' : s' with
    | nil => exact absurd hcons' hs'_ne
    | cons a' l' =>
      have ha' : a' = a := by simpa [hcons'] using hs'_head
      subst ha'
      have hPl' : P l'.length := ⟨l', rfl, hcons' ▸ hs'_chain, by simpa [hcons'] using hs'_last⟩
      have hge := Nat.find_min' hP hPl'
      have : l'.length < l.length := by
        have h1 := congrArg List.length hcons'
        simp [s] at hs'_len h1; omega
      omega
  have hlen_le : l.length ≤ n := by
    have h1 : (a :: l).length ≤ Fintype.card (Fin n) := hnodup.length_le_card
    simp at h1; omega
  calc
    |f a - f b| = |f a - f ((a :: l).getLast (List.cons_ne_nil _ _))| := by rw [hlast]
    _ ≤ (l.length : ℝ) * M := hchain_bound a l hch
    _ ≤ (n : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_le) hM

/-! ## 4. Accepting `Exit.exitRun` magnitude bound (without needing `Exit.Shaped`) -/

private theorem fixedMag_le_two_mul {S μ Z : ℕ} {w : BlockFlow.Applications.Circuit.Precision.FloatWords.Words}
    (hS : 0 < S) (hZ : 1 ≤ Z) (hw : w.2 < 2 * S) :
    Exit.fixedMag S μ Z w ≤ 2 * μ * Z := by
  unfold Exit.fixedMag
  dsimp only
  split_ifs
  · have h1 : μ * w.2 * min (2 ^ (integer w.1).toNat) Z ≤ μ * (2 * S) * Z :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hw.le) (Nat.min_le_right _ _)
    have h2 : μ * (2 * S) * Z = S * (2 * μ * Z) := by ring
    exact (Nat.div_le_iff_le_mul_add_pred hS).mpr (by rw [← h2]; omega)
  · have h1 : μ * w.2 ≤ S * (2 * μ) := by
      have : μ * (2 * S) = S * (2 * μ) := by ring
      rw [← this]; exact Nat.mul_le_mul_left _ hw.le
    have h2 : μ * w.2 / (S * min (2 ^ (-(integer w.1)).toNat) Z) ≤ μ * w.2 / S := by
      by_cases hm0 : min (2 ^ (-(integer w.1)).toNat) Z = 0
      · simp [hm0]
      · rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_le_self _ _
    have h3 : μ * w.2 / S ≤ 2 * μ :=
      (Nat.div_le_iff_le_mul_add_pred hS).mpr (by omega)
    have h4 : 2 * μ ≤ 2 * μ * Z := Nat.le_mul_of_pos_right _ hZ
    omega

private theorem canonical_priceW (x : Exit.Call) (v : ℕ) :
    canonical (Coordinates.read (Exit.priceW x) v) := by
  unfold Exit.priceW BlockFlow.Impl.Finite.Outer.ExitWords.priceOutput
  by_cases hlt : v < (Exit.yBal x).length
  · rw [Coordinates.read, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some]
    exact floorParts_canonical _ _
  · rw [Coordinates.read, List.getElem?_eq_none (by simp; omega)]
    show canonical (0, 0)
    simp [canonical]

private theorem fixedSigned_mag_le {S μ Z : ℕ}
    {w : BlockFlow.Applications.Circuit.Precision.FloatWords.SignedWords}
    (hS : 0 < S) (hZ : 1 ≤ Z) (hw : w.2.2 < 2 * S) :
    |raw (Exit.fixedSigned S μ Z w)| ≤ (2 * μ * Z : ℝ) := by
  unfold Exit.fixedSigned
  have hle : (Exit.fixedMag S μ Z w.2 : ℝ) ≤ (2 * μ * Z : ℝ) := by
    exact_mod_cast fixedMag_le_two_mul hS hZ hw
  split_ifs
  · simpa [raw, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hle
  · simpa [raw, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hle

private theorem testW_gap_bound {G D Er Ur epsr deltar costr mEd bCnt αμ : ℝ}
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hEr : 0 < Er) (hUr : 0 < Ur)
    (hε0 : 0 ≤ epsr) (hε : epsr ≤ Ur) (hδ : deltar ≤ Ur)
    (hcost0 : 0 ≤ costr) (hm0 : 0 ≤ mEd) (hb0 : 0 ≤ bCnt) (hαμ : 0 ≤ αμ)
    (htest : (Ur + epsr) * (2 * Er * G + mEd * D) -
      epsr * (2 * Er * αμ * costr - bCnt * D) ≤ 2 * deltar * Er * D) :
    G ≤ D + αμ * costr := by
  have hmD : 0 ≤ mEd * D := mul_nonneg hm0 hD
  have hKD : 0 ≤ bCnt * D := mul_nonneg hb0 hD
  have hprod0 : 0 ≤ 2 * Er * αμ * costr := by positivity
  have hterm1 : 2 * Er * Ur * G ≤ (Ur + epsr) * (2 * Er * G + mEd * D) := by
    have h1 : (Ur + epsr) * (2 * Er * G + mEd * D) - 2 * Er * Ur * G =
        2 * Er * epsr * G + (Ur + epsr) * (mEd * D) := by ring
    have h2 : 0 ≤ 2 * Er * epsr * G := by positivity
    have h3 : 0 ≤ (Ur + epsr) * (mEd * D) := mul_nonneg (by linarith) hmD
    linarith
  have hterm2 : epsr * (2 * Er * αμ * costr - bCnt * D) ≤ 2 * Er * Ur * (αμ * costr) := by
    have h1 : epsr * (2 * Er * αμ * costr - bCnt * D) ≤ epsr * (2 * Er * αμ * costr) := by
      nlinarith only [hε0, hKD]
    have h2 : epsr * (2 * Er * αμ * costr) ≤ Ur * (2 * Er * αμ * costr) :=
      mul_le_mul_of_nonneg_right hε hprod0
    linarith
  have hterm3 : 2 * deltar * Er * D ≤ 2 * Er * Ur * D := by
    have h2ED : 0 ≤ 2 * Er * D := by positivity
    nlinarith only [hδ, h2ED]
  have hcomb : 2 * Er * Ur * G ≤ 2 * Er * Ur * (D + αμ * costr) := by linarith
  exact le_of_mul_le_mul_left hcomb (by positivity)

set_option maxHeartbeats 800000 in
/-- On ANY accepting `Exit.exitRun E (store, x)` with `StaticRep`, `ScalesOK`, `Implements`,
`mkExitParams`-sized parameters, and `priceW x` anchored at some vertex `r₀ : Fin I.n` of a
connected graph `I.G`, every entry of `flowOut`, `priceOut`, and `μ` is `≤ outCap Rpub`. -/
theorem exit_accepting_bounds {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    {I : BlockInstance} {d : Problem I} {E : Evaluator Store} {F : Eval.Family}
    {V : Exit.BlockView I F} {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ} {store : Store}
    {x : Exit.Call} {Rpub ell : ℕ}
    (hconn : I.G.Connected) (hm : 1 ≤ I.m) (honto : Function.Surjective I.group)
    (hRpub : d.R = Rpub) (hR2 : 2 ≤ Rpub)
    (hell : ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hdims : I.n + I.m + I.K + 2 * Exit.U x ≤ Rpub)
    (hlow : ∀ e : Fin I.m, |I.lower e| ≤ (Exit.U x : ℝ))
    (hup : ∀ e : Fin I.m, |I.upper e| ≤ (Exit.U x : ℝ))
    (hcoeff_le : ∀ e : Fin I.m, I.coeff e ≤ (Exit.U x : ℝ))
    (heps_le : Exit.εNum x ≤ Exit.U x)
    (hdelta_le : Exit.δNum x ≤ Exit.U x)
    (hα_le : Exit.α x ≤ Exit.U x)
    (hμ_le : Exit.μ x ≤ Exit.U x * (2 ^ ell) ^ 120)
    (hZ_le : Exit.Z x ≤ 4 * Exit.μ x * (2 ^ ell) ^ 100)
    (hstat : Exit.StaticRep I V x)
    (hsc : Exit.ScalesOK d.R d.ε d.δ κ W₀ x)
    (hE : Implements E F store κ W₀ T H)
    (hflag : Exit.flag (Exit.exitRun E (store, x)).2 = 1)
    (r₀ : Fin I.n)
    (hr0 : Coordinates.read (Exit.priceW x) r₀.val = (0, 0)) :
    let y := (Exit.exitRun E (store, x)).2
    y.2.1.length = I.m ∧
    y.2.2.1.length = (Exit.collapse x).length ∧
    y.2.2.2 = Exit.μ x ∧
    Exit.μ x ≤ outCap Rpub ∧
    (∀ p ∈ y.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) ∧
    (∀ p ∈ y.2.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) := by
  -- Build a `Ready` witness on a reshaped copy of `x` ONLY to reuse `Exit`'s load/eval/grad lemmas
  -- Wait: `Exit.loadW`, `Exit.shiftedW`, `Exit.localPoint`, `Exit.request`, `Exit.answers`,
  -- `Exit.gradBank`, `Exit.costSum`, `Exit.marginOK`, `Exit.balanceOK` depend ONLY on
  -- `(x.1, x.2.1, x.2.2.2)` — NOT on `x.2.2.1` or list lengths of `flowW/slackW/yBal`!
  -- Actually, build `hReady` directly by noticing that `Shaped` is only needed for `Ready`,
  -- so let's first unpack `hflag` directly!
  have hfeas : Exit.feasibleOK x = true := by
    by_contra hf
    have h0 : Exit.feasibleOK x = false := Bool.eq_false_iff.mpr hf
    simp [Exit.flag, Exit.exitRun, h0] at hflag
  have hmargin : Exit.marginOK x = true := (Bool.and_eq_true _ _).mp hfeas |>.1
  have hbal : Exit.balanceOK x = true := (Bool.and_eq_true _ _).mp hfeas |>.2
  have hverd : Exit.verdict E store x = 1 := by
    simpa [Exit.flag, Exit.exitRun, hfeas] using hflag
  unfold Exit.verdict at hverd
  set as := Exit.answers E store x
  set grad := Exit.gradBank x as
  have hcost_le : Exit.costSum x as ≤ Exit.costCap x := by
    by_contra hc; simp [hc] at hverd
  have htest : Exit.testW x (Exit.gapSum x grad) (Exit.costSum x as) = 1 := by
    simpa [hcost_le] using hverd
  -- Basic scale bounds in terms of `B = 2 ^ ell = dyadicScale d.R`
  set B : ℕ := 2 ^ ell
  have hB_real : dyadicScale d.R = (B : ℝ) := by
    unfold dyadicScale
    rw [hRpub, ← hell]
    simp [B]
  have hB_ge_R : Rpub ≤ B := by
    dsimp only [B]; rw [hell]
    unfold BlockFlow.Gen.scaleBits
    rw [Nat.ceil_natCast]
    exact Nat.le_pow_clog (by decide) Rpub
  have hB_le_2R : B ≤ 2 * Rpub := by
    dsimp only [B]; rw [hell]
    unfold BlockFlow.Gen.scaleBits
    rw [Nat.ceil_natCast]
    have hlt := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < Rpub)
    have hpos : 1 ≤ Nat.clog 2 Rpub := Nat.clog_pos (by decide) (by omega)
    calc
      2 ^ Nat.clog 2 Rpub = 2 * 2 ^ (Nat.clog 2 Rpub - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * Rpub := Nat.mul_le_mul_left 2 hlt.le
  have hB2 : 2 ≤ B := by omega
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB_le_cap_base : B ≤ 2 * Rpub + 2 := by omega
  have hU_pos : 0 < Exit.U x := hsc.U_pos
  have hU_le_B : Exit.U x ≤ B := by omega
  have hn_le_B : I.n ≤ B := by omega
  have hm_le_B : I.m ≤ B := by omega
  have hα_pos : 0 < Exit.α x := hsc.α_pos
  have hα_le_B : Exit.α x ≤ B := hα_le.trans hU_le_B
  have hμ_pos : 0 < Exit.μ x := by
    have h1 : (1 : ℝ) ≤ (B : ℝ) ^ 120 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
    have h2 := hsc.grid
    rw [hB_real] at h2
    exact_mod_cast lt_of_lt_of_le (by linarith : (0 : ℝ) < 1) (h1.trans h2)
  have hμ_le_B : Exit.μ x ≤ B ^ 121 := by
    calc Exit.μ x ≤ Exit.U x * B ^ 120 := hμ_le
      _ ≤ B * B ^ 120 := Nat.mul_le_mul_right _ hU_le_B
      _ = B ^ 121 := by ring
  have hZ_ge1 : 1 ≤ Exit.Z x := by
    have h1 := hsc.shift
    rw [hB_real] at h1
    have h2 : (1 : ℝ) ≤ 4 * (Exit.μ x : ℝ) * (B : ℝ) ^ 100 := by
      have hμ1 : (1 : ℝ) ≤ (Exit.μ x : ℝ) := by exact_mod_cast hμ_pos
      have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
      nlinarith only [hμ1, hB1]
    exact_mod_cast h2.trans h1
  have hZ_le_B : Exit.Z x ≤ B ^ 223 := by
    calc Exit.Z x ≤ 4 * Exit.μ x * B ^ 100 := hZ_le
      _ ≤ B ^ 2 * B ^ 121 * B ^ 100 := by
        have h4 : 4 ≤ B ^ 2 := by
          calc 4 = 2 * 2 := by decide
            _ ≤ B * B := Nat.mul_le_mul hB2 hB2
            _ = B ^ 2 := (sq B).symm
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 hμ_le_B)
      _ = B ^ 223 := by ring
  have hB_pow_cap : ∀ k, k ≤ 700 → B ^ k ≤ outCap Rpub := fun k hk => by
    unfold outCap
    calc B ^ k ≤ (2 * Rpub + 2) ^ k := Nat.pow_le_pow_left hB_le_cap_base k
      _ ≤ (2 * Rpub + 2) ^ 700 := Nat.pow_le_pow_right (by omega) hk
  have hμ_cap : Exit.μ x ≤ outCap Rpub := hμ_le_B.trans (hB_pow_cap 121 (by omega))
  -- Lengths of `flowOut` and `priceOut`
  have hflowLen : (Exit.flowOut x).length = I.m := by
    simp [Exit.flowOut, ForestWords.Add.output, hstat.lower_length]
  have hpriceLen : (Exit.priceOut x).length = (Exit.collapse x).length := by
    simp [Exit.priceOut]
  -- Extract margin inequality on every edge `e : Fin I.m`
  have hmarg_e : ∀ e : Fin I.m,
      (Exit.θ x : ℤ) ≤ integer (Coordinates.read (Exit.shiftedW x) e.val) ∧
      integer (Coordinates.read (Exit.shiftedW x) e.val) + Exit.θ x ≤
        Coordinates.read (Exit.capNum x) e.val := by
    intro e
    unfold Exit.marginOK at hmargin
    rw [List.all_eq_true] at hmargin
    have hmem : e.val ∈ List.range (Exit.edges x) := by
      rw [List.mem_range, (Exit.graph_sizes hstat).2]; exact e.isLt
    simpa [decide_eq_true_eq] using hmargin e.val hmem
  have hθ_pos : 0 < Exit.θ x := by
    have h1 := hsc.margin_low
    rw [hB_real] at h1
    by_contra h0
    have hze : Exit.θ x = 0 := by omega
    have h1' : (Exit.μ x : ℝ) ≤ 0 := by simpa [hze] using h1
    have hμr : (0 : ℝ) < Exit.μ x := by exact_mod_cast hμ_pos
    linarith
  -- Part A: Bound `flowOut x` entries
  have hflow_bound : ∀ p ∈ Exit.flowOut x, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    let e : Fin I.m := ⟨i, hflowLen ▸ hi⟩
    have hadd : (Exit.flowOut x)[i] =
        add (Coordinates.read (Exit.lowerNum x) i) (Coordinates.read (Exit.shiftedW x) i) := by
      unfold Exit.flowOut ForestWords.Add.output
      simp only [List.getElem_map, List.getElem_range]
      rfl
    rw [hadd]
    have hcan := Exit.canonical_add (Coordinates.read (Exit.lowerNum x) i)
      (Coordinates.read (Exit.shiftedW x) i)
    have hmag_real : (magnitude (add (Coordinates.read (Exit.lowerNum x) i)
        (Coordinates.read (Exit.shiftedW x) i)) : ℝ) ≤ (3 * Exit.μ x * Exit.U x : ℝ) := by
      rw [Exit.magnitude_of_canonical hcan, raw_add]
      have hμr : (0 : ℝ) < Exit.μ x := by exact_mod_cast hμ_pos
      have hlow_raw : |raw (Coordinates.read (Exit.lowerNum x) i)| ≤ (Exit.μ x : ℝ) * Exit.U x := by
        have h1 : value (Exit.μ x) (Coordinates.read (Exit.lowerNum x) i) = I.lower e :=
          hstat.lower e
        have h2 : raw (Coordinates.read (Exit.lowerNum x) i) = (Exit.μ x : ℝ) * I.lower e := by
          unfold value at h1; rw [← h1]; field_simp
        rw [h2, abs_mul, abs_of_pos hμr]
        exact mul_le_mul_of_nonneg_left (hlow e) hμr.le
      have hsh_raw : |raw (Coordinates.read (Exit.shiftedW x) i)| ≤ 2 * (Exit.μ x : ℝ) * Exit.U x := by
        have hm' := hmarg_e e
        have hposI : (0 : ℤ) ≤ integer (Coordinates.read (Exit.shiftedW x) i) := by
          change (0 : ℤ) ≤ integer (Coordinates.read (Exit.shiftedW x) e.val); omega
        have hleI : integer (Coordinates.read (Exit.shiftedW x) i) ≤
            ((Coordinates.read (Exit.capNum x) i : ℕ) : ℤ) := by
          change integer (Coordinates.read (Exit.shiftedW x) e.val) ≤
            ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℤ); omega
        have hsh_nonneg : (0 : ℝ) ≤ raw (Coordinates.read (Exit.shiftedW x) i) := by
          rw [← Exit.raw_integer]; exact_mod_cast hposI
        have hsh_le_cap : raw (Coordinates.read (Exit.shiftedW x) i) ≤
            ((Coordinates.read (Exit.capNum x) i : ℕ) : ℝ) := by
          rw [← Exit.raw_integer]; exact_mod_cast hleI
        have hcap_eq : ((Coordinates.read (Exit.capNum x) i : ℕ) : ℝ) =
            (Exit.μ x : ℝ) * (I.upper e - I.lower e) := by
          have hc := hstat.cap e
          rw [Exit.read_cast] at hc
          change ((Coordinates.read (Exit.capNum x) i : ℕ) : ℝ) / Exit.μ x = _ at hc
          rw [← hc]; field_simp
        have hcap_le : ((Coordinates.read (Exit.capNum x) i : ℕ) : ℝ) ≤ 2 * (Exit.μ x : ℝ) * Exit.U x := by
          rw [hcap_eq]
          have h1 : I.upper e - I.lower e ≤ 2 * (Exit.U x : ℝ) := by
            have := (abs_le.mp (hup e)).2; have := (abs_le.mp (hlow e)).1; linarith
          nlinarith only [h1, hμr]
        rw [abs_of_nonneg hsh_nonneg]
        exact hsh_le_cap.trans hcap_le
      have := abs_add_le (raw (Coordinates.read (Exit.lowerNum x) i))
        (raw (Coordinates.read (Exit.shiftedW x) i))
      linarith
    have hmag_nat : magnitude (add (Coordinates.read (Exit.lowerNum x) i)
        (Coordinates.read (Exit.shiftedW x) i)) ≤ outCap Rpub := by
      have h1 : magnitude (add (Coordinates.read (Exit.lowerNum x) i)
          (Coordinates.read (Exit.shiftedW x) i)) ≤ 3 * Exit.μ x * Exit.U x := by
        exact_mod_cast hmag_real
      refine h1.trans ?_
      have h3B : 3 * Exit.μ x * Exit.U x ≤ B ^ 124 := by
        have h3 : 3 ≤ B ^ 2 := by
          calc 3 ≤ 2 * 2 := by decide
            _ ≤ B * B := Nat.mul_le_mul hB2 hB2
            _ = B ^ 2 := (sq B).symm
        calc 3 * Exit.μ x * Exit.U x ≤ B ^ 2 * B ^ 121 * B :=
              Nat.mul_le_mul (Nat.mul_le_mul h3 hμ_le_B) hU_le_B
          _ = B ^ 124 := by ring
      exact h3B.trans (hB_pow_cap 124 (by omega))
    unfold magnitude at hmag_nat
    exact ⟨by omega, by omega⟩
  -- Part B: Bound `priceOut x` entries via `testW = 1` + `gradBank` + `path_diff_bound`
  -- Step B1: Build a `Ready` witness on `xR` with same `(Static, Params)` and dummy `Shaped` point
  -- Actually, `Exit.loadW`, `Exit.localPoint`, `Exit.request`, `Exit.answers`, `Exit.gradBank`,
  -- `Exit.marginOK`, `Exit.balanceOK` ONLY read `x.1`, `x.2.1`, and `Exit.shiftedW x`!
  -- Check: can we pass `x` directly? `Exit.Shaped` is NOT used by `eval_call` — let's build
  -- `xR`? No, changing `flowW/slackW` would change `shiftedW`! Instead prove `grad_entry_bound`
  -- directly from `hE.eval` in 25 lines using the exact same `Represents` argument as `Exit.eval_call`!
  -- First, prove `load_read` and `gradBank_read` without `Shaped` by defining `xDummy`? No, even
  -- simpler: prove `hgrad_bound : ∀ j : Fin I.J, |raw (Coordinates.read grad j.val)| ≤ 2 * μ * Z`!
  have hS_pos : 0 < Exit.S x := by
    rw [hsc.scale]; unfold BlockFlow.Applications.Circuit.Precision.scale; positivity
  have hload_read : ∀ j : Fin I.J,
      canonical (Coordinates.read (Exit.loadW x) j.val) ∧
      raw (Coordinates.read (Exit.loadW x) j.val) =
        (Exit.α x : ℝ) * Exit.μ x * I.load (Exit.outOf I x).flow j := by
    -- Reuse `Exit.load_read`? `Exit.load_read` takes `Ready` ONLY for `static`, `scales`!
    -- Wait: `loadW x` doesn't touch `yBal`, `root`, `flowW`, `slackW` directly — ONLY `shiftedW x`!
    -- Let's prove `load_read` directly in 15 lines via induction on `k ≤ I.m`:
    have hfold : ∀ k ≤ I.m,
        let acc := (List.range k).foldl (fun acc e =>
          let g := Coordinates.read (Exit.group x) e
          acc.set g (add (Coordinates.read acc g)
            (scale (Coordinates.read (Exit.coeffNum x) e)
              (Coordinates.read (Exit.shiftedW x) e)))) (Exit.zeros x)
        acc.length = I.J ∧ ∀ j : Fin I.J,
          canonical (Coordinates.read acc j.val) ∧
          raw (Coordinates.read acc j.val) =
            ∑ e : Fin I.m, if e.val < k ∧ I.group e = j then
              ((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) *
                raw (Coordinates.read (Exit.shiftedW x) e.val) else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        dsimp only
        rw [List.range_zero, List.foldl_nil]
        refine ⟨by rw [hstat.zeros, List.length_replicate], fun j => ?_⟩
        rw [hstat.zeros]
        have hr : Coordinates.read (List.replicate I.J (0, 0)) j.val = (0, 0) := by
          rw [Coordinates.read, List.getElem?_replicate, if_pos j.isLt]; rfl
        simp [hr, canonical, raw]
      | succ k ih =>
        intro hk
        obtain ⟨hlen_a, hval_a⟩ := ih (by omega)
        dsimp only
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set acc := (List.range k).foldl (fun acc e =>
          let g := Coordinates.read (Exit.group x) e
          acc.set g (add (Coordinates.read acc g)
            (scale (Coordinates.read (Exit.coeffNum x) e)
              (Coordinates.read (Exit.shiftedW x) e)))) (Exit.zeros x)
        let ek : Fin I.m := ⟨k, hk⟩
        have hgk : Coordinates.read (Exit.group x) k = (I.group ek).val := hstat.group ek
        refine ⟨by simp [hlen_a], fun j => ?_⟩
        by_cases hj : I.group ek = j
        · have hset : Coordinates.read (acc.set (Coordinates.read (Exit.group x) k)
              (add (Coordinates.read acc (Coordinates.read (Exit.group x) k))
                (scale (Coordinates.read (Exit.coeffNum x) k)
                  (Coordinates.read (Exit.shiftedW x) k)))) j.val =
              add (Coordinates.read acc j.val)
                (scale (Coordinates.read (Exit.coeffNum x) k)
                  (Coordinates.read (Exit.shiftedW x) k)) := by
            rw [hgk, hj, Coordinates.read, List.getElem?_set_self (by rw [hlen_a]; exact j.isLt)]
            rfl
          rw [hset]
          refine ⟨Exit.canonical_add _ _, ?_⟩
          rw [raw_add, (hval_a j).2, raw_scale]
          have hsum_single : ((Coordinates.read (Exit.coeffNum x) k : ℕ) : ℝ) *
              raw (Coordinates.read (Exit.shiftedW x) k) =
              ∑ e : Fin I.m, if e = ek then
                ((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) *
                  raw (Coordinates.read (Exit.shiftedW x) e.val) else 0 := by simp [ek]
          rw [hsum_single, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hek : e = ek
          · subst hek
            simp [ek, hj]
          · have hne : e.val ≠ k := fun h => hek (Fin.ext h)
            have hiff : (e.val < k + 1 ∧ I.group e = j) ↔ (e.val < k ∧ I.group e = j) := by
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
            rw [if_neg hek, add_zero, if_congr hiff rfl rfl]
        · have hne_g : Coordinates.read (Exit.group x) k ≠ j.val := by
            rw [hgk]; exact fun h => hj (Fin.ext h)
          have hset : Coordinates.read (acc.set (Coordinates.read (Exit.group x) k)
              (add (Coordinates.read acc (Coordinates.read (Exit.group x) k))
                (scale (Coordinates.read (Exit.coeffNum x) k)
                  (Coordinates.read (Exit.shiftedW x) k)))) j.val =
              Coordinates.read acc j.val := by
            rw [Coordinates.read, List.getElem?_set_ne hne_g]; rfl
          rw [hset]
          refine ⟨(hval_a j).1, ?_⟩
          rw [(hval_a j).2]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hek : e = ek
          · subst hek; simp [ek, hj]
          · have hne : e.val ≠ k := fun h => hek (Fin.ext h)
            have hiff : (e.val < k + 1 ∧ I.group e = j) ↔ (e.val < k ∧ I.group e = j) := by
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
            exact if_congr hiff.symm rfl rfl
    intro j
    have hm_eq := (Exit.graph_sizes hstat).2
    have hfin := (hfold I.m le_rfl).2 j
    unfold Exit.loadW
    rw [hm_eq]
    refine ⟨hfin.1, ?_⟩
    rw [hfin.2]
    unfold BlockInstance.load
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [e.isLt, true_and]
    split_ifs
    · have hfl : (Exit.outOf I x).flow e - I.lower e =
          raw (Coordinates.read (Exit.shiftedW x) e.val) / Exit.μ x := by
        change value (Exit.μ x) (Coordinates.read (Exit.flowOut x) e.val) - I.lower e = _
        unfold Exit.flowOut ForestWords.Add.output
        have hlt : e.val < (Exit.lowerNum x).length := by rw [hstat.lower_length]; exact e.isLt
        have hread : Coordinates.read ((List.range (Exit.lowerNum x).length).map
            (ForestWords.Add.entry (Exit.lowerNum x, Exit.shiftedW x))) e.val =
            add (Coordinates.read (Exit.lowerNum x) e.val) (Coordinates.read (Exit.shiftedW x) e.val) := by
          rw [Coordinates.read, List.getElem?_map, List.getElem?_range hlt]; rfl
        rw [hread, value_add, hstat.lower e]
        unfold value; ring
      have hc : ((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) / Exit.α x = I.coeff e := by
        have h1 := hstat.coeff e; rwa [Exit.read_cast] at h1
      have hαr : (Exit.α x : ℝ) ≠ 0 := by exact_mod_cast hα_pos.ne'
      have hμr : (Exit.μ x : ℝ) ≠ 0 := by exact_mod_cast hμ_pos.ne'
      rw [hfl, ← hc]
      field_simp
    · simp
  -- Step B2: Every group load is strictly positive and `≤ B ^ 3`
  have hload_pos_and_le : ∀ j : Fin I.J,
      0 < I.load (Exit.outOf I x).flow j ∧ I.load (Exit.outOf I x).flow j ≤ (B : ℝ) ^ 3 := by
    intro j
    have hfl_pos : ∀ e : Fin I.m, 0 < (Exit.outOf I x).flow e - I.lower e ∧
        (Exit.outOf I x).flow e - I.lower e ≤ I.upper e - I.lower e := by
      intro e
      have hm' := hmarg_e e
      have hfl : (Exit.outOf I x).flow e - I.lower e =
          (integer (Coordinates.read (Exit.shiftedW x) e.val) : ℝ) / Exit.μ x := by
        change value (Exit.μ x) (Coordinates.read (Exit.flowOut x) e.val) - I.lower e = _
        unfold Exit.flowOut ForestWords.Add.output
        have hlt : e.val < (Exit.lowerNum x).length := by rw [hstat.lower_length]; exact e.isLt
        have hread : Coordinates.read ((List.range (Exit.lowerNum x).length).map
            (ForestWords.Add.entry (Exit.lowerNum x, Exit.shiftedW x))) e.val =
            add (Coordinates.read (Exit.lowerNum x) e.val) (Coordinates.read (Exit.shiftedW x) e.val) := by
          rw [Coordinates.read, List.getElem?_map, List.getElem?_range hlt]; rfl
        rw [hread, value_add, hstat.lower e]
        unfold value; rw [← Exit.raw_integer]; ring
      have hcap' : ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℝ) / Exit.μ x =
          I.upper e - I.lower e := by
        have h1 := hstat.cap e; rwa [Exit.read_cast] at h1
      rw [hfl, ← hcap']
      have hμr : (0 : ℝ) < Exit.μ x := by exact_mod_cast hμ_pos
      have hposI : (0 : ℤ) < integer (Coordinates.read (Exit.shiftedW x) e.val) := by omega
      have hleI : integer (Coordinates.read (Exit.shiftedW x) e.val) ≤
          ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℤ) := by omega
      have hleR : (integer (Coordinates.read (Exit.shiftedW x) e.val) : ℝ) ≤
          ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℝ) := by exact_mod_cast hleI
      constructor
      · exact div_pos (by exact_mod_cast hposI) hμr
      · exact div_le_div_of_nonneg_right hleR hμr.le
    obtain ⟨e0, he0⟩ := honto j
    constructor
    · unfold BlockInstance.load
      rw [Finset.sum_filter]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e =>
          if I.group e = j then I.coeff e * ((Exit.outOf I x).flow e - I.lower e) else 0)
          (fun e _ => by
            split_ifs
            · exact mul_nonneg (I.coeff_pos e).le (hfl_pos e).1.le
            · exact le_rfl) (Finset.mem_univ e0))
      rw [if_pos he0]
      exact mul_pos (I.coeff_pos e0) (hfl_pos e0).1
    · unfold BlockInstance.load
      rw [Finset.sum_filter]
      calc
        ∑ e : Fin I.m, (if I.group e = j then I.coeff e * ((Exit.outOf I x).flow e - I.lower e) else 0)
            ≤ ∑ _e : Fin I.m, (Exit.U x : ℝ) * (2 * (Exit.U x : ℝ)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs
          · have hcap_le : I.upper e - I.lower e ≤ 2 * (Exit.U x : ℝ) := by
              have := (abs_le.mp (hup e)).2; have := (abs_le.mp (hlow e)).1; linarith
            exact mul_le_mul (hcoeff_le e) ((hfl_pos e).2.trans hcap_le)
              (hfl_pos e).1.le (by positivity)
          · positivity
        _ = (I.m : ℝ) * ((Exit.U x : ℝ) * (2 * (Exit.U x : ℝ))) := by simp
        _ ≤ (B : ℝ) * ((B : ℝ) / 2 * (2 * ((B : ℝ) / 2))) := by
          have hmB : (I.m : ℝ) ≤ B := by exact_mod_cast hm_le_B
          have hUB : 2 * (Exit.U x : ℝ) ≤ B := by exact_mod_cast (show 2 * Exit.U x ≤ B by omega)
          have hUB2 : (Exit.U x : ℝ) ≤ (B : ℝ) / 2 := by linarith
          gcongr
        _ ≤ (B : ℝ) ^ 3 := by
          have hsq : (B : ℝ) * ((B : ℝ) / 2 * (2 * ((B : ℝ) / 2))) = (B : ℝ) ^ 3 / 2 := by ring
          rw [hsq]; linarith [pow_nonneg hB_pos.le 3]
  -- Step B3: `AnswerFits` for every block `B_blk : Fin F.K` (NO `Shaped` needed!)
  have hfit_B : ∀ B_blk : Fin F.K,
      AnswerFits (Exit.bits x) (H (Exit.width x) (Exit.bits x)) (F.width B_blk)
        ((E.run (store, Exit.request x B_blk.val)).2) := by
    intro B_blk
    let pt : Fin (F.width B_blk) → ℝ := fun k => I.load (Exit.outOf I x).flow (V.member B_blk k)
    have hpt_pos : pt ∈ posOrthant := fun k => (hload_pos_and_le (V.member B_blk k)).1
    have hrep : Represents (Exit.width x) (Exit.localPoint x B_blk.val) pt := by
      refine ⟨fun k => (Coordinates.read (Exit.loadW x) (V.member B_blk k).val, Exit.α x * Exit.μ x),
        ?_, ?_, ?_⟩
      · unfold Exit.localPoint
        rw [hstat.blocks B_blk, List.map_ofFn]; rfl
      · intro k
        unfold Engine.SignedRatio.model pt
        rw [(hload_read (V.member B_blk k)).2]
        have hαr : (Exit.α x : ℝ) ≠ 0 := by exact_mod_cast hα_pos.ne'
        have hμr : (Exit.μ x : ℝ) ≠ 0 := by exact_mod_cast hμ_pos.ne'
        push_cast; field_simp
      · intro k
        have hlr := hload_read (V.member B_blk k)
        have hup' := (hload_pos_and_le (V.member B_blk k)).2
        have hw := hsc.width_high
        rw [hB_real] at hw
        have hB3 : (1 : ℝ) ≤ (B : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
        constructor
        · have : (magnitude (Coordinates.read (Exit.loadW x) (V.member B_blk k).val) : ℝ) ≤
              (2 : ℝ) ^ Exit.width x := by
            rw [Exit.magnitude_of_canonical hlr.1, hlr.2,
              abs_of_nonneg (mul_nonneg (by positivity) (hload_pos_and_le _).1.le)]
            exact (mul_le_mul_of_nonneg_left hup' (by positivity)).trans hw
          exact_mod_cast this
        · have : ((Exit.α x * Exit.μ x : ℕ) : ℝ) ≤ (2 : ℝ) ^ Exit.width x := by
            push_cast
            exact (le_mul_of_one_le_right (by positivity) hB3).trans hw
          exact_mod_cast this
    have hev := (hE.eval B_blk (Exit.bits x) (Exit.width x) pt (Exit.localPoint x B_blk.val)
      hsc.bits_pos hsc.width_low hpt_pos hrep).2.1
    have hreq : (store, (B_blk.val, Exit.bits x,
        BlockFlow.Applications.Circuit.Precision.scale (Exit.bits x),
        Exit.width x, Exit.localPoint x B_blk.val)) = (store, Exit.request x B_blk.val) := by
      unfold Exit.request; rw [hsc.scale]
    rwa [hreq] at hev
  -- Step B4: Every entry of `grad = gradBank x as` has `|raw (grad[j])| ≤ 2 * μ * Z`
  have hgrad_bound : ∀ j : Fin I.J, |raw (Coordinates.read grad j.val)| ≤ (2 * Exit.μ x * Exit.Z x : ℝ) := by
    -- Prove by induction on outer fold `N ≤ F.K` that every cell of `bank` is either `(0,0)` or
    -- `fixedSigned (S x) (μ x) (Z x) w` with `w.2.2 < 2 * S x`!
    have hinner : ∀ (bank : List Parts) (B_blk : Fin F.K),
        (∀ j, |raw (Coordinates.read bank j)| ≤ (2 * Exit.μ x * Exit.Z x : ℝ)) →
        let gs := Exit.blockGroups x B_blk.val
        let a := as.getD B_blk.val default
        ∀ k ≤ gs.length,
        ∀ j, |raw (Coordinates.read ((List.range k).foldl (fun b i =>
          b.set (Coordinates.read gs i)
            (Exit.fixedSigned (Exit.S x) (Exit.μ x) (Exit.Z x) (a.2.getD i default))) bank) j)| ≤
          (2 * Exit.μ x * Exit.Z x : ℝ) := by
      intro bank B_blk hbank gs a k
      induction k with
      | zero => intro _ j; exact hbank j
      | succ k ih =>
        intro hk j
        have hprev := ih (by omega)
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set b := (List.range k).foldl (fun b i =>
          b.set (Coordinates.read gs i)
            (Exit.fixedSigned (Exit.S x) (Exit.μ x) (Exit.Z x) (a.2.getD i default))) bank
        by_cases hhit : Coordinates.read gs k = j
        · by_cases hjlt : j < b.length
          · rw [hhit, Coordinates.read, List.getElem?_set_self hjlt]
            simp only [Option.getD_some]
            have ha_eq : a = (E.run (store, Exit.request x B_blk.val)).2 := by
              have hlt : B_blk.val < Exit.blockCount x := by rw [hstat.count]; exact B_blk.isLt
              simp [a, as, Exit.answers, List.getD_eq_getElem?_getD, hlt]
            have hfit := hfit_B B_blk
            have hk_lt : k < F.width B_blk := by
              have hgl : gs.length = F.width B_blk := by simp [gs, hstat.blocks B_blk]
              omega
            have hflt : a.2.getD k default = a.2[k]'(by rw [ha_eq, hfit.2.1]; exact hk_lt) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ha_eq, hfit.2.1]; exact hk_lt)]; rfl
            have hw2 : (a.2.getD k default).2.2 < 2 * Exit.S x := by
              rw [hflt]
              have hmem : a.2[k]'(by rw [ha_eq, hfit.2.1]; exact hk_lt) ∈
                  ((E.run (store, Exit.request x B_blk.val)).2).2 := by
                have hlt' : k < ((E.run (store, Exit.request x B_blk.val)).2).2.length := by
                  rw [hfit.2.1]; exact hk_lt
                simpa only [ha_eq] using List.getElem_mem hlt'
              have hleaf := (hfit.2.2 _ hmem).2
              have h1 : (a.2[k]'(by rw [ha_eq, hfit.2.1]; exact hk_lt)).2.2 <
                  2 * BlockFlow.Applications.Circuit.Precision.scale (Exit.bits x) := by
                rcases hleaf.1 with hz | hpos
                · rw [hz]; unfold BlockFlow.Applications.Circuit.Precision.scale; positivity
                · exact hpos.2
              rwa [hsc.scale]
            exact fixedSigned_mag_le hS_pos hZ_ge1 hw2
          · rw [hhit, Coordinates.read, List.getElem?_eq_none (by simp; omega)]
            simp [raw]; positivity
        · rw [Coordinates.read, List.getElem?_set_ne hhit]
          exact hprev j
    have houter : ∀ N ≤ F.K,
        ∀ j, |raw (Coordinates.read ((List.range N).foldl (fun bank B =>
          let gs := Exit.blockGroups x B
          let a := as.getD B default
          (List.range gs.length).foldl (fun bank k =>
            bank.set (Coordinates.read gs k)
              (Exit.fixedSigned (Exit.S x) (Exit.μ x) (Exit.Z x) (a.2.getD k default))) bank)
          (Exit.zeros x)) j)| ≤ (2 * Exit.μ x * Exit.Z x : ℝ) := by
      intro N
      induction N with
      | zero =>
        intro _ j
        rw [List.range_zero, List.foldl_nil, hstat.zeros]
        have hr : Coordinates.read (List.replicate I.J (0, 0)) j = (0, 0) := by
          rw [Coordinates.read]
          by_cases hj : j < I.J
          · simp [List.getElem?_replicate, hj]
          · rw [List.getElem?_eq_none (by simp; omega)]; rfl
        simp [hr, raw]; positivity
      | succ N ih =>
        intro hN j
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hinner _ ⟨N, hN⟩ (ih (by omega)) _ le_rfl j
    intro j
    have hfin := houter F.K le_rfl j.val
    unfold grad Exit.gradBank
    rw [hstat.count]
    exact hfin
  -- Step B5: Every `gapW` is `≥ 0` and `|raw (reducedW x grad e)| * θ ≤ raw (gapW x grad e)`
  have hgap_nonneg_and_red : ∀ e : Fin I.m,
      0 ≤ raw (Exit.gapW x grad e.val) ∧
      |raw (Exit.reducedW x grad e.val)| * (Exit.θ x : ℝ) ≤ raw (Exit.gapW x grad e.val) := by
    intro e
    have hm' := hmarg_e e
    set r := raw (Exit.reducedW x grad e.val)
    set f := raw (Coordinates.read (Exit.shiftedW x) e.val)
    set c : ℝ := ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℝ)
    have hf_ge : (Exit.θ x : ℝ) ≤ f := by
      rw [show f = (integer (Coordinates.read (Exit.shiftedW x) e.val) : ℝ) from (Exit.raw_integer _).symm]
      exact_mod_cast hm'.1
    have hs_ge : (Exit.θ x : ℝ) ≤ c - f := by
      rw [show f = (integer (Coordinates.read (Exit.shiftedW x) e.val) : ℝ) from (Exit.raw_integer _).symm]
      have h1 : (Exit.θ x : ℤ) ≤ ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℤ) -
          integer (Coordinates.read (Exit.shiftedW x) e.val) := by omega
      have h2 : (Exit.θ x : ℝ) ≤ ((Coordinates.read (Exit.capNum x) e.val : ℕ) : ℝ) -
          (integer (Coordinates.read (Exit.shiftedW x) e.val) : ℝ) := by exact_mod_cast h1
      exact h2
    have hgap_eq : raw (Exit.gapW x grad e.val) = max (r * f) (-r * (c - f)) := by
      unfold Exit.gapW
      rw [Exit.raw_smax, raw_rawMul, raw_rawMul, raw_sub]
      have hneg : raw ((Exit.reducedW x grad e.val).2, (Exit.reducedW x grad e.val).1) = -r := by
        unfold r raw; ring
      have hc0 : raw ((Coordinates.read (Exit.capNum x) e.val, 0) : Parts) = c := by simp [raw, c]
      rw [hneg, hc0]
    rw [hgap_eq]
    have hθr : (0 : ℝ) ≤ Exit.θ x := Nat.cast_nonneg _
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
      have h1 : r * (Exit.θ x : ℝ) ≤ r * f := mul_le_mul_of_nonneg_left hf_ge hr
      exact ⟨le_trans (mul_nonneg hr hθr) (h1.trans (le_max_left _ _)), h1.trans (le_max_left _ _)⟩
    · have hr' : 0 ≤ -r := by linarith
      rw [abs_of_neg (lt_of_not_ge hr)]
      have h1 : (-r) * (Exit.θ x : ℝ) ≤ (-r) * (c - f) := mul_le_mul_of_nonneg_left hs_ge hr'
      exact ⟨le_trans (mul_nonneg hr' hθr) (h1.trans (le_max_right _ _)), h1.trans (le_max_right _ _)⟩
  -- Step B6: From `testW = 1`, bound `raw (gapSum x grad) ≤ 2 * α * μ^2 * B^21`
  have hgapSum_eq : raw (Exit.gapSum x grad) = ∑ e : Fin I.m, raw (Exit.gapW x grad e.val) := by
    unfold Exit.gapSum
    rw [Exit.raw_foldl_add, (Exit.graph_sizes hstat).2,
      ← Fin.sum_univ_eq_sum_range (fun e => raw (Exit.gapW x grad e)) I.m]
  have hgapSum_nonneg : 0 ≤ raw (Exit.gapSum x grad) := by
    rw [hgapSum_eq]; exact Finset.sum_nonneg fun e _ => (hgap_nonneg_and_red e).1
  have hgapSum_le : raw (Exit.gapSum x grad) ≤ 2 * (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (B : ℝ) ^ 21 := by
    unfold Exit.testW at htest
    rw [ite_eq_left_iff] at htest
    simp only [zero_ne_one, imp_false, not_not] at htest
    have htestR : ((Exit.U x : ℝ) + Exit.εNum x) *
        (2 * (Exit.Einv x : ℝ) * raw (Exit.gapSum x grad) +
          (Exit.edges x : ℝ) * ((Exit.α x : ℝ) * Exit.μ x * Exit.μ x)) -
        (Exit.εNum x : ℝ) *
        (2 * (Exit.Einv x : ℝ) * Exit.α x * Exit.μ x * Exit.costSum x as -
          (Exit.blockCount x : ℝ) * ((Exit.α x : ℝ) * Exit.μ x * Exit.μ x)) ≤
        2 * (Exit.δNum x : ℝ) * Exit.Einv x * ((Exit.α x : ℝ) * Exit.μ x * Exit.μ x) := by
      have hcast := Int.cast_le (R := ℝ).mpr htest
      push_cast at hcast
      rwa [Exit.raw_integer] at hcast
    have hEpos : (0 : ℝ) < Exit.Einv x := by rw [hsc.inv_error]; positivity
    have hUr : (0 : ℝ) < Exit.U x := by exact_mod_cast hU_pos
    have hε_leR : (Exit.εNum x : ℝ) ≤ Exit.U x := by exact_mod_cast heps_le
    have hδ_leR : (Exit.δNum x : ℝ) ≤ Exit.U x := by exact_mod_cast hdelta_le
    have hcostR : (Exit.costSum x as : ℝ) ≤ (Exit.μ x : ℝ) * (B : ℝ) ^ 21 := by
      have h1 : (Exit.costSum x as : ℝ) ≤ Exit.costCap x := by exact_mod_cast hcost_le
      have h2 := hsc.cap_high
      rw [hB_real] at h2
      exact h1.trans h2
    have hG_le : raw (Exit.gapSum x grad) ≤
        (Exit.α x : ℝ) * Exit.μ x * Exit.μ x +
        ((Exit.α x : ℝ) * Exit.μ x) * (Exit.costSum x as : ℝ) :=
      testW_gap_bound hgapSum_nonneg (by positivity) hEpos hUr (Nat.cast_nonneg _) hε_leR hδ_leR
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
        (by simpa only [mul_assoc] using htestR)
    have h1B : (1 : ℝ) ≤ (B : ℝ) ^ 21 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
    have hαμ0 : 0 ≤ (Exit.α x : ℝ) * Exit.μ x := by positivity
    calc
      raw (Exit.gapSum x grad) ≤ (Exit.α x : ℝ) * Exit.μ x * Exit.μ x +
          ((Exit.α x : ℝ) * Exit.μ x) * ((Exit.μ x : ℝ) * (B : ℝ) ^ 21) :=
        hG_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcostR hαμ0))
      _ = (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (1 + (B : ℝ) ^ 21) := by ring
      _ ≤ (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (2 * (B : ℝ) ^ 21) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (B : ℝ) ^ 21 := by ring
  -- Step B7: Edgewise price difference bound `|priceW[head e] - priceW[tail e]| ≤ B ^ 347`
  have hedge_diff : ∀ u v : Fin I.n, I.G.Adj u v →
      |raw (Coordinates.read (Exit.priceW x) u.val) -
       raw (Coordinates.read (Exit.priceW x) v.val)| ≤ (B : ℝ) ^ 347 := by
    -- First bound each directed edge `(tail e, head e)`
    have hdir : ∀ e : Fin I.m,
        |raw (Coordinates.read (Exit.priceW x) (I.G.head e).val) -
         raw (Coordinates.read (Exit.priceW x) (I.G.tail e).val)| ≤ (B : ℝ) ^ 347 := by
      intro e
      have hge := hgap_nonneg_and_red e
      have hgap_e_le : raw (Exit.gapW x grad e.val) ≤ raw (Exit.gapSum x grad) := by
        rw [hgapSum_eq]
        exact Finset.single_le_sum (fun e' _ => (hgap_nonneg_and_red e').1) (Finset.mem_univ e)
      have hred_θ : |raw (Exit.reducedW x grad e.val)| * (Exit.θ x : ℝ) ≤
          2 * (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (B : ℝ) ^ 21 :=
        hge.2.trans (hgap_e_le.trans hgapSum_le)
      have hred_le : |raw (Exit.reducedW x grad e.val)| ≤
          2 * (Exit.α x : ℝ) * Exit.μ x * (B : ℝ) ^ 41 := by
        have hml := hsc.margin_low
        rw [hB_real] at hml
        have h1 : |raw (Exit.reducedW x grad e.val)| * (Exit.μ x : ℝ) ≤
            |raw (Exit.reducedW x grad e.val)| * ((Exit.θ x : ℝ) * (B : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_left hml (abs_nonneg _)
        have h2 : |raw (Exit.reducedW x grad e.val)| * ((Exit.θ x : ℝ) * (B : ℝ) ^ 20) ≤
            (2 * (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (B : ℝ) ^ 21) * (B : ℝ) ^ 20 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hred_θ (by positivity)
        have h3 : (Exit.μ x : ℝ) * |raw (Exit.reducedW x grad e.val)| ≤
            (Exit.μ x : ℝ) * (2 * (Exit.α x : ℝ) * Exit.μ x * (B : ℝ) ^ 41) := by
          have : (2 * (Exit.α x : ℝ) * (Exit.μ x : ℝ) ^ 2 * (B : ℝ) ^ 21) * (B : ℝ) ^ 20 =
              (Exit.μ x : ℝ) * (2 * (Exit.α x : ℝ) * Exit.μ x * (B : ℝ) ^ 41) := by ring
          linarith
        exact le_of_mul_le_mul_left h3 (by exact_mod_cast hμ_pos)
      -- Unpack `reducedW`
      have hred_eq : raw (Exit.reducedW x grad e.val) =
          ((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) *
            raw (Coordinates.read grad (I.group e).val) -
          (Exit.α x : ℝ) * (raw (Coordinates.read (Exit.priceW x) (I.G.head e).val) -
            raw (Coordinates.read (Exit.priceW x) (I.G.tail e).val)) := by
        unfold Exit.reducedW
        dsimp only
        rw [Exit.graph_ends hstat e, raw_sub, raw_scale, raw_scale, raw_sub, hstat.group e]
      have hcoeff_nat : ((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) ≤
          (Exit.α x : ℝ) * Exit.U x := by
        have hc := hstat.coeff e
        rw [Exit.read_cast] at hc
        have hαr : (0 : ℝ) < Exit.α x := by exact_mod_cast hα_pos
        rw [div_eq_iff hαr.ne'] at hc
        rw [hc]
        exact mul_le_mul_of_nonneg_right (hcoeff_le e) hαr.le |>.trans_eq (mul_comm _ _)
      have hgrad_term : |((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) *
          raw (Coordinates.read grad (I.group e).val)| ≤
          (Exit.α x : ℝ) * (2 * (Exit.U x : ℝ) * Exit.μ x * Exit.Z x) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hg := hgrad_bound (I.group e)
        have := mul_le_mul hcoeff_nat hg (abs_nonneg _) (by positivity)
        linarith
      have hα_diff : (Exit.α x : ℝ) *
          |raw (Coordinates.read (Exit.priceW x) (I.G.head e).val) -
           raw (Coordinates.read (Exit.priceW x) (I.G.tail e).val)| ≤
          (Exit.α x : ℝ) * (2 * (Exit.μ x : ℝ) * (B : ℝ) ^ 41 +
            2 * (Exit.U x : ℝ) * Exit.μ x * Exit.Z x) := by
        have hαr : (0 : ℝ) ≤ Exit.α x := Nat.cast_nonneg _
        rw [← abs_of_nonneg hαr, ← abs_mul]
        have hident : (Exit.α x : ℝ) * (raw (Coordinates.read (Exit.priceW x) (I.G.head e).val) -
            raw (Coordinates.read (Exit.priceW x) (I.G.tail e).val)) =
            ((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) *
              raw (Coordinates.read grad (I.group e).val) -
            raw (Exit.reducedW x grad e.val) := by linarith
        rw [hident]
        have htri := abs_sub (((Coordinates.read (Exit.coeffNum x) e.val : ℕ) : ℝ) *
            raw (Coordinates.read grad (I.group e).val)) (raw (Exit.reducedW x grad e.val))
        rw [abs_of_nonneg hαr]
        linarith
      have hdiff_le := le_of_mul_le_mul_left hα_diff (by exact_mod_cast hα_pos)
      -- Bound `2 * μ * B^41 + 2 * U * μ * Z ≤ B^347`
      have hμR : (Exit.μ x : ℝ) ≤ (B : ℝ) ^ 121 := by exact_mod_cast hμ_le_B
      have hUR : (Exit.U x : ℝ) ≤ (B : ℝ) := by exact_mod_cast hU_le_B
      have hZR : (Exit.Z x : ℝ) ≤ (B : ℝ) ^ 223 := by exact_mod_cast hZ_le_B
      have hB2R : (2 : ℝ) ≤ B := by exact_mod_cast hB2
      have h1 : 2 * (Exit.μ x : ℝ) * (B : ℝ) ^ 41 ≤ (B : ℝ) ^ 346 := by
        have hpow : (B : ℝ) ^ 163 ≤ (B : ℝ) ^ 346 :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc
          2 * (Exit.μ x : ℝ) * (B : ℝ) ^ 41 ≤ (B : ℝ) * (B : ℝ) ^ 121 * (B : ℝ) ^ 41 := by
            gcongr
          _ = (B : ℝ) ^ 163 := by ring
          _ ≤ (B : ℝ) ^ 346 := hpow
      have h2 : 2 * (Exit.U x : ℝ) * Exit.μ x * Exit.Z x ≤ (B : ℝ) ^ 346 := by
        calc
          2 * (Exit.U x : ℝ) * Exit.μ x * Exit.Z x
              ≤ (B : ℝ) * (B : ℝ) * (B : ℝ) ^ 121 * (B : ℝ) ^ 223 := by gcongr
          _ = (B : ℝ) ^ 346 := by ring
      have h3 : (B : ℝ) ^ 346 + (B : ℝ) ^ 346 ≤ (B : ℝ) ^ 347 := by
        have hmul : (B : ℝ) ^ 347 = (B : ℝ) * (B : ℝ) ^ 346 := by ring
        have hp346 : 0 ≤ (B : ℝ) ^ 346 := pow_nonneg hB_pos.le 346
        rw [hmul]; nlinarith only [hB2R, hp346]
      linarith
    intro u v ⟨e, he⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_sub_comm]; exact hdir e
    · exact hdir e
  -- Step B8: Telescope from `r₀` to every `v ∈ Exit.collapse x`
  have hprice_bound : ∀ p ∈ Exit.priceOut x, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub := by
    intro p hp
    unfold Exit.priceOut at hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hvn : v < I.n := hstat.collapse v hv
    have hpath := path_diff_bound (M := (B : ℝ) ^ 347) (by positivity) hedge_diff
      (hconn r₀ ⟨v, hvn⟩)
    have hr0_raw : raw (Coordinates.read (Exit.priceW x) r₀.val) = 0 := by
      rw [hr0]; simp [raw]
    rw [hr0_raw, zero_sub, abs_neg] at hpath
    have hcan := canonical_priceW x v
    have hmag_real : (magnitude (Coordinates.read (Exit.priceW x) v) : ℝ) ≤ (B : ℝ) ^ 348 := by
      rw [Exit.magnitude_of_canonical hcan]
      calc
        |raw (Coordinates.read (Exit.priceW x) v)| ≤ (I.n : ℝ) * (B : ℝ) ^ 347 := hpath
        _ ≤ (B : ℝ) * (B : ℝ) ^ 347 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn_le_B) (by positivity)
        _ = (B : ℝ) ^ 348 := by ring
    have hmag_nat : magnitude (Coordinates.read (Exit.priceW x) v) ≤ outCap Rpub :=
      (show magnitude (Coordinates.read (Exit.priceW x) v) ≤ B ^ 348 by exact_mod_cast hmag_real).trans
        (hB_pow_cap 348 (by omega))
    unfold magnitude at hmag_nat
    exact ⟨by omega, by omega⟩
  exact ⟨hflowLen, hpriceLen, rfl, hμ_cap, hflow_bound, hprice_bound⟩

/-! ## 5. Stage 1 & Stage 2 specializations -/

private theorem coreInstance_bounds {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) :
    let I := ci.inst.joinWith ci.net.startFlow num
    (∀ e : Fin I.m, |I.lower e| ≤ (ci.net.U : ℝ)) ∧
    (∀ e : Fin I.m, |I.upper e| ≤ (ci.net.U : ℝ)) ∧
    (∀ e : Fin I.m, I.coeff e ≤ (ci.net.U : ℝ)) := by
  have hUpos : (0 : ℝ) < ci.net.U := ci.valid.U_pos
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · change |NetData.val ci.net (ci.net.lower e)| ≤ _
    unfold NetData.val
    rw [abs_div, abs_of_pos hUpos, div_le_iff₀ hUpos]
    have h1 : (|(ci.net.lower e : ℝ)|) = ((ci.net.lower e).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [h1]
    have h2 := ci.valid.lower_small e
    unfold NetData.Small at h2
    have h3 : ((ci.net.lower e).natAbs : ℝ) ≤ (ci.net.U : ℝ) ^ 2 := by exact_mod_cast h2
    linarith [sq (ci.net.U : ℝ)]
  · change |NetData.val ci.net (ci.net.upper e)| ≤ _
    unfold NetData.val
    rw [abs_div, abs_of_pos hUpos, div_le_iff₀ hUpos]
    have h1 : (|(ci.net.upper e : ℝ)|) = ((ci.net.upper e).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [h1]
    have h2 := ci.valid.upper_small e
    unfold NetData.Small at h2
    have h3 : ((ci.net.upper e).natAbs : ℝ) ≤ (ci.net.U : ℝ) ^ 2 := by exact_mod_cast h2
    linarith [sq (ci.net.U : ℝ)]
  · change (ci.coeff e : ℝ) / ci.net.U ≤ (ci.net.U : ℝ)
    rw [div_le_iff₀ hUpos]
    have h2 : (ci.coeff e : ℝ) ≤ (ci.net.U : ℝ) ^ 2 := by exact_mod_cast ci.coeff_le e
    linarith [sq (ci.net.U : ℝ)]

/-- Every accepting Stage 2 `Exit.exitRun` reply (from `wideCheckPrep`) has all entries
bounded by `outCap Rpub = (2 * Rpub + 2) ^ 700` and exact lengths `(m, n)`. -/
theorem stage2_accepting_bounds {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (flowOut priceW : List Parts)
    (hflag : Exit.flag (Exit.exitRun E
      (wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2 = 1) :
    let y := (Exit.exitRun E (wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2
    y.2.1.length = ci.net.m ∧
    y.2.2.1.length = ci.net.n ∧
    y.2.2.2 ≤ outCap Rpub ∧
    (∀ p ∈ y.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) ∧
    (∀ p ∈ y.2.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) := by
  obtain ⟨hk, hkn, num, _, hcol, _⟩ := collapse_spec ci.inst.G hm
  have hready_all := wideCheckPrep_ready E ci hm Rpub hR2 hRdims hRcurv hE
    a_hier A_setup C_w w hw flowOut priceW num hcol
  obtain ⟨hstore, hparams, hready, hcoll⟩ := hready_all
  set call := wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW)
  have hflag' : Exit.flag (Exit.exitRun E (ci.store, call.2)).2 = 1 := by
    have heq : (ci.store, call.2) = call := Prod.ext hstore.symm rfl
    rwa [heq]
  have hcb := coreInstance_bounds ci num
  have hIn : (ci.inst.joinWith ci.net.startFlow num).n ≤ ci.net.n := ci.inst.G.joinedWith_size num hm
  have hU_eq : Exit.U call.2 = ci.net.U := by
    change call.2.2.1.2.2.2.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hα_eq : Exit.α call.2 = ci.net.U := by
    change call.2.2.1.2.1 = _; rw [hparams]; rfl
  have hμ_eq : Exit.μ call.2 = ci.net.U * w.B ^ 120 := by
    change call.2.2.1.1 = _; rw [hparams]; rfl
  have hZ_eq : Exit.Z call.2 = 4 * (ci.net.U * w.B ^ 120) * w.B ^ 100 := by
    change call.2.2.1.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hε_eq : Exit.εNum call.2 = ci.net.eps := by
    change call.2.2.1.2.2.2.2.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hδ_eq : Exit.δNum call.2 = ci.net.delta := by
    change call.2.2.1.2.2.2.2.2.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hres := exit_accepting_bounds
    (I := ci.inst.joinWith ci.net.startFlow num)
    (d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
    (E := E) (F := ci.family) (V := joinedBlockView ci num)
    (κ := ci.κ) (W₀ := ci.W₀) (T := ci.queryWork) (H := ci.queryExp)
    (store := ci.store) (x := call.2) (Rpub := Rpub) (ell := w.ell)
    (ci.inst.G.joinedWith_connected num hm) hm ci.onto rfl hR2 hw.ell_eq
    (by rw [hU_eq]; change _ + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub; omega)
    (by rw [hU_eq]; exact hcb.1)
    (by rw [hU_eq]; exact hcb.2.1)
    (by rw [hU_eq]; exact hcb.2.2)
    (by rw [hε_eq, hU_eq]; exact ci.valid.eps_le)
    (by rw [hδ_eq, hU_eq]; exact ci.valid.delta_le)
    (by rw [hα_eq, hU_eq])
    (by rw [hμ_eq, hU_eq, hw.B_eq])
    (by rw [hZ_eq, hμ_eq, hw.B_eq])
    hready.static hready.scales hE hflag'
    ⟨Exit.root call.2, hready.shaped.root⟩
    (priceW_at_root call.2)
  have heq : (ci.store, call.2) = call := Prod.ext hstore.symm rfl
  rw [heq] at hres
  refine ⟨hres.1, ?_, by rw [hres.2.2.1]; exact hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩
  rw [hres.2.1, hcoll, List.length_ofFn]

/-- Every accepting Stage 1 `Exit.exitRun` reply (from `stage1_region` + `loop_accepting_price_zero`)
has all entries bounded by `outCap Rpub = (2 * Rpub + 2) ^ 700` and exact lengths `(m, k)`. -/
theorem stage1_accepting_bounds {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (x1 : Exit.Call)
    (hflag : Exit.flag (Exit.exitRun E (ci.store, x1)).2 = 1)
    (hstatic1 : ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1)
    (hparams1 : x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1)
    (hcol1 : Exit.collapse x1 = List.range x1.1.1.1)
    (hprice0 : Coordinates.read (Exit.exitRun E (ci.store, x1)).2.2.2.1 0 = (0, 0)) :
    let y1 := (Exit.exitRun E (ci.store, x1)).2
    y1.2.1.length = ci.net.m ∧
    y1.2.2.1.length ≤ ci.net.n ∧
    y1.2.2.2 ≤ outCap Rpub ∧
    (∀ p ∈ y1.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) ∧
    (∀ p ∈ y1.2.2.1, p.1 ≤ outCap Rpub ∧ p.2 ≤ outCap Rpub) := by
  obtain ⟨hk, hkn, num, _, hcol, _⟩ := collapse_spec ci.inst.G hm
  have hready_all := wideCheckPrep_ready E ci hm Rpub hR2 hRdims hRcurv hE
    a_hier A_setup C_w w hw [] [] num hcol
  obtain ⟨_, hparams2, hready2, _⟩ := hready_all
  set call2 := wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])
  have hparams : x1.2.1 = mkExitParams (ci.toParsed Rpub) w := hparams1.trans hparams2
  set I := ci.inst.joinWith ci.net.startFlow num
  have hIn_pos : 0 < I.n := Fin.pos (I.G.tail ⟨0, hm⟩)
  have hIn_le : I.n ≤ ci.net.n := ci.inst.G.joinedWith_size num hm
  have hgn1 : x1.1.1.1 = I.n := by
    have h1 := hstatic1.1
    have h2 := (Exit.graph_sizes hready2.static).1
    change x1.1.1 = call2.2.1.1 at h1
    rw [h1]; exact h2
  have hstat1 : Exit.StaticRep I (joinedBlockView ci num) x1 :=
    { graph := by change ∃ g, _ ∧ x1.1.1 = _; rw [hstatic1.1]; exact hready2.static.graph
      group_length := by change x1.1.2.1.length = _; rw [hstatic1.2.1]; exact hready2.static.group_length
      group := fun e => by change Coordinates.read x1.1.2.1 e.val = _; rw [hstatic1.2.1]; exact hready2.static.group e
      coeff_length := by change x1.1.2.2.1.length = _; rw [hstatic1.2.2.1]; exact hready2.static.coeff_length
      coeff := fun e => by
        change (Coordinates.read x1.1.2.2.1 e.val : ℝ) / x1.2.1.2.1 = _
        rw [hstatic1.2.2.1, hparams1]; exact hready2.static.coeff e
      cap_length := by change x1.1.2.2.2.1.length = _; rw [hstatic1.2.2.2.1]; exact hready2.static.cap_length
      cap := fun e => by
        change (Coordinates.read x1.1.2.2.2.1 e.val : ℝ) / x1.2.1.1 = _
        rw [hstatic1.2.2.2.1, hparams1]; exact hready2.static.cap e
      lower_length := by change x1.1.2.2.2.2.1.length = _; rw [hstatic1.2.2.2.2.1]; exact hready2.static.lower_length
      lower := fun e => by
        change value x1.2.1.1 (Coordinates.read x1.1.2.2.2.2.1 e.val) = _
        rw [hstatic1.2.2.2.2.1, hparams1]; exact hready2.static.lower e
      demand_length := by change x1.1.2.2.2.2.2.1.length = _; rw [hstatic1.2.2.2.2.2.1]; exact hready2.static.demand_length
      demand := fun v => by
        change value x1.2.1.1 (Coordinates.read x1.1.2.2.2.2.2.1 v.val) = _
        rw [hstatic1.2.2.2.2.2.1, hparams1]; exact hready2.static.demand v
      count := by change x1.1.2.2.2.2.2.2.1.length = _; rw [hstatic1.2.2.2.2.2.2.1]; exact hready2.static.count
      blocks := fun B => by
        unfold Exit.blockGroups Exit.directory Exit.members
        rw [hstatic1.2.2.2.2.2.2.1, hstatic1.2.2.2.2.2.2.2.1]
        exact hready2.static.blocks B
      collapse := fun v hv => by
        rw [hcol1, List.mem_range, hgn1] at hv; exact hv
      zeros := by change x1.1.2.2.2.2.2.2.2.2.2 = _; rw [hstatic1.2.2.2.2.2.2.2.2]; exact hready2.static.zeros }
  have hsc1 : Exit.ScalesOK (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).R
      (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).ε
      (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).δ ci.κ ci.W₀ x1 := by
    have h2 := hready2.scales
    exact
      { α_pos := by change 0 < x1.2.1.2.1; rw [hparams1]; exact h2.α_pos
        grid := by change _ ≤ (x1.2.1.1 : ℝ); rw [hparams1]; exact h2.grid
        bits_pos := by change 1 ≤ x1.2.1.2.2.1; rw [hparams1]; exact h2.bits_pos
        scale := by unfold Exit.S Exit.bits; rw [hparams1]; exact h2.scale
        precision := by change _ ≤ 2 ^ x1.2.1.2.2.1; rw [hparams1]; exact h2.precision
        width_low := by change _ ≤ x1.2.1.2.2.2.2.1; rw [hparams1]; exact h2.width_low
        width_high := by
          change (x1.2.1.2.1 : ℝ) * x1.2.1.1 * _ ≤ 2 ^ x1.2.1.2.2.2.2.1
          rw [hparams1]; exact h2.width_high
        shift := by change 4 * (x1.2.1.1 : ℝ) * _ ≤ (x1.2.1.2.2.2.2.2.1 : ℝ); rw [hparams1]; exact h2.shift
        inv_error := by change x1.2.1.2.2.2.2.2.2.2.1 = _; rw [hparams1]; exact h2.inv_error
        U_pos := by change 0 < x1.2.1.2.2.2.2.2.2.2.2.1; rw [hparams1]; exact h2.U_pos
        eps := by
          change _ = (x1.2.1.2.2.2.2.2.2.2.2.2.1 : ℝ) / x1.2.1.2.2.2.2.2.2.2.2.1
          rw [hparams1]; exact h2.eps
        delta := by
          change _ = (x1.2.1.2.2.2.2.2.2.2.2.2.2.1 : ℝ) / x1.2.1.2.2.2.2.2.2.2.2.1
          rw [hparams1]; exact h2.delta
        margin_low := by
          change (x1.2.1.1 : ℝ) ≤ x1.2.1.2.2.2.2.2.2.2.2.2.2.2.1 * _
          rw [hparams1]; exact h2.margin_low
        margin_high := by
          change (x1.2.1.2.2.2.2.2.2.2.2.2.2.2.1 : ℝ) * _ ≤ x1.2.1.1
          rw [hparams1]; exact h2.margin_high
        cap_low := by
          change 2 * (x1.2.1.1 : ℝ) * _ ≤ x1.2.1.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hparams1]; exact h2.cap_low
        cap_high := by
          change (x1.2.1.2.2.2.2.2.2.2.2.2.2.2.2 : ℝ) ≤ x1.2.1.1 * _
          rw [hparams1]; exact h2.cap_high }
  have hr0 : Coordinates.read (Exit.priceW x1) 0 = (0, 0) := by
    change Coordinates.read (Exit.priceOut x1) 0 = (0, 0) at hprice0
    unfold Exit.priceOut at hprice0
    rw [hcol1, hgn1, Coordinates.read, List.getElem?_map, List.getElem?_range hIn_pos] at hprice0
    simpa using hprice0
  have hcb := coreInstance_bounds ci num
  have hU_eq : Exit.U x1 = ci.net.U := by
    change x1.2.1.2.2.2.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hα_eq : Exit.α x1 = ci.net.U := by
    change x1.2.1.2.1 = _; rw [hparams]; rfl
  have hμ_eq : Exit.μ x1 = ci.net.U * w.B ^ 120 := by
    change x1.2.1.1 = _; rw [hparams]; rfl
  have hZ_eq : Exit.Z x1 = 4 * (ci.net.U * w.B ^ 120) * w.B ^ 100 := by
    change x1.2.1.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hε_eq : Exit.εNum x1 = ci.net.eps := by
    change x1.2.1.2.2.2.2.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hδ_eq : Exit.δNum x1 = ci.net.delta := by
    change x1.2.1.2.2.2.2.2.2.2.2.2.2.1 = _; rw [hparams]; rfl
  have hres := exit_accepting_bounds
    (I := I) (d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
    (E := E) (F := ci.family) (V := joinedBlockView ci num)
    (κ := ci.κ) (W₀ := ci.W₀) (T := ci.queryWork) (H := ci.queryExp)
    (store := ci.store) (x := x1) (Rpub := Rpub) (ell := w.ell)
    (ci.inst.G.joinedWith_connected num hm) hm ci.onto rfl hR2 hw.ell_eq
    (by rw [hU_eq]; change I.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub; omega)
    (by rw [hU_eq]; exact hcb.1)
    (by rw [hU_eq]; exact hcb.2.1)
    (by rw [hU_eq]; exact hcb.2.2)
    (by rw [hε_eq, hU_eq]; exact ci.valid.eps_le)
    (by rw [hδ_eq, hU_eq]; exact ci.valid.delta_le)
    (by rw [hα_eq, hU_eq])
    (by rw [hμ_eq, hU_eq, hw.B_eq])
    (by rw [hZ_eq, hμ_eq, hw.B_eq])
    hstat1 hsc1 hE hflag ⟨0, hIn_pos⟩ hr0
  refine ⟨hres.1, ?_, by rw [hres.2.2.1]; exact hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩
  rw [hres.2.1, hcol1, List.length_range, hgn1]
  exact hIn_le

end BlockFlow.Word.Program.CoreExitMag
