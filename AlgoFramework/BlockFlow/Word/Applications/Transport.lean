import BlockFlow.Word.Program.Core
import BlockFlow.Word.Applications.Direct.StreamCodec

/-!
# WP7a: Generic Charged Reduction & Transport Utilities (`Transport.lean`)

Provides reusable transport lemmas for word-RAM block-convex flow applications:
1. `failureProbability_prefix`: taking a prefix of a uniform bit string preserves
   `failureProbability` identically, and polynomial scale domination `R x ^ a ≤ R (f x) ^ aB`
   transfers the `R⁻ᵃ` risk bound.
2. `CoreReduction` and `transportCoreProvider`: given a compiled `VerifiedRegion` translating
   encoded inputs `Code.encode (PublicInput.encode x)` of `α` into encoded inputs of `β` in
   near-linear time `O(size x * polylog R)` with `R (map x) = R x` and `size (map x) ≤ C * size x`,
   transports any `CoreProvider β Store` to a `CoreProvider α Store` (with `core x = P.core (map x)`).
3. `transport_tCore` and `transport_tCorePost`: immediate corollaries deriving
   `SolvesNearLinear α acceptsA a` from a `CoreReduction α β`, a `CoreProvider β Store`, and
   soundness of `AcceptsDual` (optionally composed with a compiled output post-processor).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Failure-probability transport for prefix bit-strings -/

/-- Restricting a bit string of length `rA` to its first `rB ≤ rA` bits preserves the
uniform-measure failure probability identically. -/
theorem failureProbability_prefix {α β : Type} [PublicInput α] [PublicInput β]
    {rA : α → ℕ} {rB : β → ℕ} (f : α → β)
    (hr : ∀ x : α, rB (f x) ≤ rA x)
    (badB : Trial β rB → Prop) (x : α) :
    let badA : Trial α rA → Prop :=
      fun t => badB ⟨f t.input, fun i => t.bits ⟨i.val, lt_of_lt_of_le i.isLt (hr t.input)⟩⟩
    failureProbability badA x = failureProbability badB (f x) := by
  classical
  intro badA
  unfold failureProbability
  set m := rB (f x)
  set n := rA x
  have hmn : m ≤ n := hr x
  let d := n - m
  have hn : n = m + d := by omega
  let e : (Fin n → Fin 2) ≃ (Fin m → Fin 2) × (Fin d → Fin 2) :=
    { toFun := fun b =>
        (fun i => b ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩,
         fun j => b ⟨m + j.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < m then p.1 ⟨i.val, h⟩
        else p.2 ⟨i.val - m, by omega⟩
      left_inv := fun b => by
        funext i
        dsimp only
        split_ifs with h
        · rfl
        · congr 1
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨p1, p2⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (m + i.val < m) := by omega
          simp [hnot] }
  let S_A := Finset.univ.filter (fun b : Fin n → Fin 2 => badA ⟨x, b⟩)
  let S_B := Finset.univ.filter (fun b : Fin m → Fin 2 => badB ⟨f x, b⟩)
  have hcard : S_A.card = S_B.card * 2 ^ d := by
    have hbij : S_A.card = (S_B ×ˢ (Finset.univ : Finset (Fin d → Fin 2))).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_product, S_B, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hb
      · intro b1 _ b2 _ h
        exact e.injective h
      · intro p hp
        simp only [Finset.mem_product, S_B, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfst : (fun i : Fin m => e.symm p ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) = p.1 := by
          funext i
          change (e (e.symm p)).1 i = p.1 i
          rw [e.apply_symm_apply]
        change badB ⟨f x, fun i => e.symm p ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩⟩
        rw [hfst]
        exact hp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  change (S_A.card : ℚ) / (2 : ℚ) ^ n = (S_B.card : ℚ) / (2 : ℚ) ^ m
  rw [hcard, hn, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℚ) ^ d ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hpow]

/-- If `failureProbability badB (f x) ≤ 1 / R(f x)^aB` and `R x ^ a ≤ R (f x) ^ aB` with
`0 < R x`, then prefix-pulled-back `badA` has failure probability `≤ 1 / R x ^ a`. -/
theorem failureProbability_transport {α β : Type} [PublicInput α] [PublicInput β]
    {rA : α → ℕ} {rB : β → ℕ} (f : α → β)
    (hr : ∀ x : α, rB (f x) ≤ rA x)
    (badB : Trial β rB → Prop) (a aB : ℕ)
    (hRpos : ∀ x : α, 0 < PublicInput.R x)
    (hRpow : ∀ x : α, (PublicInput.R x) ^ a ≤ (PublicInput.R (f x)) ^ aB)
    (hrare : ∀ y : β, failureProbability badB y ≤ 1 / (PublicInput.R y : ℚ) ^ aB) :
    let badA : Trial α rA → Prop :=
      fun t => badB ⟨f t.input, fun i => t.bits ⟨i.val, lt_of_lt_of_le i.isLt (hr t.input)⟩⟩
    ∀ x : α, failureProbability badA x ≤ 1 / (PublicInput.R x : ℚ) ^ a := by
  intro badA x
  rw [failureProbability_prefix f hr badB x]
  refine (hrare (f x)).trans ?_
  have hpos : (0 : ℚ) < (PublicInput.R x : ℚ) ^ a := by
    have : (0 : ℚ) < PublicInput.R x := by exact_mod_cast hRpos x
    positivity
  have hle : (PublicInput.R x : ℚ) ^ a ≤ (PublicInput.R (f x) : ℚ) ^ aB := by
    exact_mod_cast hRpow x
  exact one_div_le_one_div_of_le hpos hle

/-! ## 2. Charged `CoreProvider` reduction & transport -/

/-- A charged near-linear input reduction from `α` to `β` compatible with `CoreProvider`. -/
structure CoreReduction (α β : Type) [PublicInput α] [PublicInput β] where
  map : α → β
  /-- Compiled stream reduction mapping `Code.encode (PublicInput.encode x)` to
  `Code.encode (PublicInput.encode (map x))`. -/
  pre : List ℕ → List ℕ
  preRegion : VerifiedRegion pre
  C_pre : ℕ
  d_pre : ℕ
  C_size : ℕ
  /-- `pre` outputs the exact encoded stream of `map x`. -/
  pre_eq : ∀ x : α,
    pre (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) =
      Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (map x))
  /-- Near-linear cost of `preRegion`. -/
  pre_cost : ∀ x : α,
    preRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) ≤
      C_pre * (PublicInput.size x + 1) * (logScale x) ^ d_pre
  /-- Scale and size domination. -/
  R_eq : ∀ x : α, PublicInput.R (map x) = PublicInput.R x
  size_le : ∀ x : α, PublicInput.size (map x) ≤ C_size * PublicInput.size x
  size_le_R : ∀ x : α, PublicInput.size x ≤ (PublicInput.R x + 2) ^ C_size
  encode_len : ∀ x : α,
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      C_pre * (PublicInput.size x + 1) * (logScale x) ^ d_pre
  encode_metric : ∀ x : α,
    inputMetric (PublicInput.encode x) ≤
      C_pre * (PublicInput.R x + PublicInput.size x + 2) ^ d_pre

/-- Transport any `CoreProvider β Store` backward along a `CoreReduction α β`, producing a
`CoreProvider α Store` whose `core x = P.core (red.map x)`. -/
noncomputable def transportCoreProvider {α β Store : Type}
    [PublicInput α] [PublicInput β]
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (red : CoreReduction α β) (P : CoreProvider β Store) :
    CoreProvider α Store :=
  let C_sz : ℕ := max 1 red.C_size
  let C_f : ℕ := red.C_pre + (C_sz + 1) * P.C_front + C_sz + 2
  let d_f : ℕ := max red.d_pre P.d_front
  have hlogEq : ∀ x : α, logScale (red.map x) = logScale x := fun x => by
    unfold logScale; rw [red.R_eq x]
  have hsz1 : ∀ x : α, PublicInput.size (red.map x) + 1 ≤ (C_sz + 1) * (PublicInput.size x + 1) :=
    fun x => by
      have h := red.size_le x
      have hc : red.C_size ≤ C_sz := le_max_right _ _
      have h1 : red.C_size * PublicInput.size x ≤ C_sz * PublicInput.size x :=
        Nat.mul_le_mul_right _ hc
      nlinarith
  { evaluator := P.evaluator
    copyStore := P.copyStore
    measureStore := P.measureStore
    front := fun inp => P.front (red.pre inp.1, inp.2)
    frontRegion := ((red.preRegion.first ℕ).thenDo P.frontRegion).congr (fun _ => rfl)
    core := fun x => P.core (red.map x)
    C_front := C_f
    d_front := d_f
    C_eval := P.C_eval
    d_eval := P.d_eval
    C_κ := P.C_κ
    C_W₀ := P.C_W₀
    C_H := P.C_H
    d_H := P.d_H
    C_size := max red.C_size (P.C_size * C_sz + red.C_size)
    minTape := fun x => P.minTape (red.map x)
    minTape_le := fun x => by
      have h1 := P.minTape_le (red.map x)
      have h2 := red.size_le x
      have h3 : P.C_size * PublicInput.size (red.map x) ≤
          (P.C_size * C_sz) * PublicInput.size x := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
      exact (h1.trans h3).trans (Nat.mul_le_mul_right _ (le_trans (by omega) (le_max_right _ _)))
    front_eq := fun x tapeLen ht => by
      dsimp only
      rw [red.pre_eq x, P.front_eq (red.map x) tapeLen ht, red.R_eq x]
    front_cost := fun x tapeLen => by
      have hpre := red.pre_cost x
      have hfr := P.front_cost (red.map x) tapeLen
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      have hlogd1 : (logScale x) ^ red.d_pre ≤ (logScale x) ^ d_f :=
        Nat.pow_le_pow_right hlog1 (le_max_left _ _)
      have hlogd2 : (logScale (red.map x)) ^ P.d_front ≤ (logScale x) ^ d_f := by
        rw [hlogEq x]; exact Nat.pow_le_pow_right hlog1 (le_max_right _ _)
      have hcost : (((red.preRegion.first ℕ).thenDo P.frontRegion).congr (fun _ => rfl)).plan.cost
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) =
          red.preRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) +
          P.frontRegion.plan.cost
            (red.pre (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)), tapeLen) := rfl
      rw [hcost, red.pre_eq x]
      have h1 : red.preRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) ≤
          red.C_pre * (PublicInput.size x + 1) * (logScale x) ^ d_f :=
        hpre.trans (Nat.mul_le_mul_left _ hlogd1)
      have h2 : P.frontRegion.plan.cost
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (red.map x)), tapeLen) ≤
          ((C_sz + 1) * P.C_front) * (PublicInput.size x + 1) * (logScale x) ^ d_f := by
        calc P.frontRegion.plan.cost _
            ≤ P.C_front * (PublicInput.size (red.map x) + 1) * (logScale (red.map x)) ^ P.d_front :=
              hfr
          _ ≤ P.C_front * ((C_sz + 1) * (PublicInput.size x + 1)) * (logScale x) ^ d_f :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsz1 x)) hlogd2
          _ = ((C_sz + 1) * P.C_front) * (PublicInput.size x + 1) * (logScale x) ^ d_f := by ring
      calc _ ≤ red.C_pre * (PublicInput.size x + 1) * (logScale x) ^ d_f +
              ((C_sz + 1) * P.C_front) * (PublicInput.size x + 1) * (logScale x) ^ d_f :=
            Nat.add_le_add h1 h2
        _ = (red.C_pre + (C_sz + 1) * P.C_front) * (PublicInput.size x + 1) *
              (logScale x) ^ d_f := by ring
        _ ≤ C_f * (PublicInput.size x + 1) * (logScale x) ^ d_f :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_f]; omega))
    implements := fun x => P.implements (red.map x)
    copyStore_cost := fun x => by
      have h := P.copyStore_cost (red.map x)
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      have hlogd : (logScale (red.map x)) ^ P.d_front ≤ (logScale x) ^ d_f := by
        rw [hlogEq x]; exact Nat.pow_le_pow_right hlog1 (le_max_right _ _)
      calc P.copyStore.plan.cost (P.core (red.map x)).store
          ≤ P.C_front * (PublicInput.size (red.map x) + 1) * (logScale (red.map x)) ^ P.d_front := h
        _ ≤ P.C_front * ((C_sz + 1) * (PublicInput.size x + 1)) * (logScale x) ^ d_f :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsz1 x)) hlogd
        _ = ((C_sz + 1) * P.C_front) * (PublicInput.size x + 1) * (logScale x) ^ d_f := by ring
        _ ≤ C_f * (PublicInput.size x + 1) * (logScale x) ^ d_f :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_f]; omega))
    measureStore_cost := fun x => by
      have h := P.measureStore_cost (red.map x)
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      have hlogd : (logScale (red.map x)) ^ P.d_front ≤ (logScale x) ^ d_f := by
        rw [hlogEq x]; exact Nat.pow_le_pow_right hlog1 (le_max_right _ _)
      calc P.measureStore.plan.cost (P.core (red.map x)).store
          ≤ P.C_front * (PublicInput.size (red.map x) + 1) * (logScale (red.map x)) ^ P.d_front := h
        _ ≤ P.C_front * ((C_sz + 1) * (PublicInput.size x + 1)) * (logScale x) ^ d_f :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsz1 x)) hlogd
        _ = ((C_sz + 1) * P.C_front) * (PublicInput.size x + 1) * (logScale x) ^ d_f := by ring
        _ ≤ C_f * (PublicInput.size x + 1) * (logScale x) ^ d_f :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_f]; omega))
    store_metric := fun x => by
      have h := P.store_metric (red.map x)
      rw [red.R_eq x] at h
      have hCsz : C_sz + 1 ≤ (PublicInput.R x + 2) ^ (C_sz + 1) := by
        have hlt : C_sz + 1 < 2 ^ (C_sz + 1) := Nat.lt_two_pow_self
        have h2 : 2 ≤ PublicInput.R x + 2 := by omega
        exact (Nat.le_of_lt hlt).trans (Nat.pow_le_pow_left h2 _)
      have hExp : P.C_front + (C_sz + 1) ≤ C_f := by
        dsimp only [C_f, C_sz]
        have : 1 ≤ max 1 red.C_size := le_max_left _ _
        nlinarith
      calc inputMetric (P.core (red.map x)).store
          ≤ (PublicInput.R x + 2) ^ P.C_front * (PublicInput.size (red.map x) + 1) := h
        _ ≤ (PublicInput.R x + 2) ^ P.C_front * ((C_sz + 1) * (PublicInput.size x + 1)) :=
          Nat.mul_le_mul_left _ (hsz1 x)
        _ ≤ (PublicInput.R x + 2) ^ P.C_front *
            ((PublicInput.R x + 2) ^ (C_sz + 1) * (PublicInput.size x + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCsz)
        _ = (PublicInput.R x + 2) ^ (P.C_front + (C_sz + 1)) * (PublicInput.size x + 1) := by
          rw [← Nat.mul_assoc, ← pow_add]
        _ ≤ (PublicInput.R x + 2) ^ C_f * (PublicInput.size x + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hExp)
    queryWork_le := fun x W b => by
      rw [← hlogEq x]; exact P.queryWork_le (red.map x) W b
    kappa_le := fun x => by
      rw [← red.R_eq x]; exact P.kappa_le (red.map x)
    W₀_le := fun x => by
      rw [← hlogEq x]; exact P.W₀_le (red.map x)
    H_le := fun x W b => by
      rw [← red.R_eq x, ← hlogEq x]; exact P.H_le (red.map x) W b
    R_two := fun x => by rw [← red.R_eq x]; exact P.R_two (red.map x)
    R_dims := fun x => by rw [← red.R_eq x]; exact P.R_dims (red.map x)
    R_curv := fun x => by rw [← red.R_eq x]; exact P.R_curv (red.map x)
    size_dom := fun x => by
      have h1 := P.size_dom (red.map x)
      have h2 := red.size_le x
      have h3 : P.C_size * PublicInput.size (red.map x) ≤
          (P.C_size * C_sz) * PublicInput.size x := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
      exact (h1.trans h3).trans (Nat.mul_le_mul_right _ (le_trans (by omega) (le_max_right _ _)))
    size_le_R := fun x =>
      (red.size_le_R x).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    encode_len := fun x => by
      have h := red.encode_len x
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      exact h.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by dsimp only [C_f]; omega))
        (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
    encode_metric := fun x => by
      have h := red.encode_metric x
      exact h.trans (Nat.mul_le_mul (by dsimp only [C_f]; omega)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))) }

/-- Derive `SolvesNearLinear α acceptsA a` from a `CoreReduction α β` and `CoreProvider β Store`. -/
theorem transport_tCore {α β Store : Type}
    [PublicInput α] [PublicInput β]
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (red : CoreReduction α β) (P : CoreProvider β Store)
    {acceptsA : α → Formalgo.Algorithms.BlockConvexFlow.Word.Output → Prop}
    (hacc : ∀ x y,
      AcceptsDual (P.core (red.map x)).inst (P.core (red.map x)).net.ε
        (P.core (red.map x)).net.δ y → acceptsA x y)
    (a : ℕ) :
    SolvesNearLinear α acceptsA a :=
  tCore (transportCoreProvider red P) hacc a

/-- Derive `SolvesNearLinear α acceptsA a` from a `CoreReduction α β`, a `CoreProvider β Store`,
and a compiled small-word output post-processor `postRegion` (D82 `tCorePost`). -/
theorem transport_tCorePost {α β Store : Type}
    [PublicInput α] [PublicInput β]
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (red : CoreReduction α β) (P : CoreProvider β Store)
    {post : List ℕ × Formalgo.Algorithms.BlockConvexFlow.Word.Output →
      Formalgo.Algorithms.BlockConvexFlow.Word.Output}
    (postRegion : VerifiedRegion post)
    (C_post d_post : ℕ)
    (hpost_flag : ∀ raw y, (post (raw, y)).1 = y.1)
    (hpost_cost : ∀ (x : α) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output),
      postRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (hpost_metric : ∀ (x : α) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output),
      inputMetric (post (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)) ≤
        C_post * (inputMetric (PublicInput.encode x) + inputMetric y + 2) ^ d_post)
    {acceptsA : α → Formalgo.Algorithms.BlockConvexFlow.Word.Output → Prop}
    (hacc : ∀ x y,
      AcceptsDual (P.core (red.map x)).inst (P.core (red.map x)).net.ε
        (P.core (red.map x)).net.δ y →
      acceptsA x (post (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)))
    (a : ℕ) :
    SolvesNearLinear α acceptsA a :=
  tCorePost (transportCoreProvider red P) postRegion C_post d_post
    hpost_flag hpost_cost hpost_metric hacc a

end BlockFlow.Word.Applications
