import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Formalgo.Core.Code.Real
import Formalgo.Core.RealRAM
import Formalgo.Core.IntegerRAM
import Formalgo.Core.TDWordRAM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Portability probes for the Formalgo design review

LLM-generated; not checked by a human.

Standalone checks only. No compiler under development is imported.
-/

open Formalgo

namespace PortabilityAudit

/-! ## A tiny shared program with different target operations -/

/-- The algorithm needs comparison and selection only. -/
def chooseSmaller (α : Type) [LT α] [DecidableLT α] : IOSpec (α × α) α :=
  ⟨fun x y => y = if x.1 < x.2 then x.1 else x.2⟩

-- The target emits a comparison, a zero test, and one of two copies.
-- Overwrite the scratch output with the result and leave the input prefix intact.
def selectProgram {Op : Type} {A V : Type} [NatCast A] [Zero A] [One A] (lt : Op) (zero : V) :
    Program (Fin 6) (RAM.Instruction A V (RAM.Arithmetic A Op)) Bool where
  init := 0
  instruction i := match i.val with
    | 0 => .extension (.apply lt 2 0 1)
    | 1 => .const 3 zero
    | 2 => .extension (.equal 2 3)
    | 3 => .copy 2 1
    | 4 => .copy 2 0
    | _ => .halt
  next i test := match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => if test then 3 else 4
    | _ => 5

theorem selectRun {Op A V : Type} [NatCast A] [Zero A] [One A] [DecidableEq A] [DecidableEq V]
    [LT V] [DecidableLT V] [Zero V] [One V] [NeZero (1 : V)]
    (lt : Op) (eval : Op → V → V → V)
    (he : ∀ x y, eval lt x y = if x < y then 1 else 0)
    (addr : V → Option A) (t : Tape A V)
    (h02 : (0 : A) ≠ 2) (h03 : (0 : A) ≠ 3)
    (h12 : (1 : A) ≠ 2) (h13 : (1 : A) ≠ 3) (h23 : (2 : A) ≠ 3) :
    let p := selectProgram (A := A) lt (0 : V)
    let ram : RAM (Address := A) (Word := V) _ := ⟨addr, RAM.arithmetic eval⟩
    ∃ f, p.run ram.semantics 5 ⟨p.init, t⟩ = .halted f ∧ f.tape.read 0 = t.read 0 ∧
      f.tape.read 1 = t.read 1 ∧
      f.tape.read 2 = if t.read 0 < t.read 1 then t.read 0 else t.read 1 := by
  dsimp only
  by_cases h : t.read 0 < t.read 1 <;>
    simp [selectProgram, Program.run, Program.step, RAM.semantics, RAM.arithmetic,
      Tape.write, he, h, h02, h03, h12, h13, h23]

theorem singleCellTarget {Op V : Type} [DecidableEq V] [LT V] [DecidableLT V]
    [Zero V] [One V] [NeZero (1 : V)] [Inhabited V]
    (lt : Op) (eval : Op → V → V → V)
    (he : ∀ x y, eval lt x y = if x < y then 1 else 0)
    (addr : V → Option ℕ) :
    let ram : RAM (Address := ℕ) (Word := V) _ := ⟨addr, RAM.arithmetic eval⟩
    ram.semantics.SolvableWithin (chooseSmaller V) (fun _ => 5) := by
  let p := selectProgram (A := ℕ) lt (0 : V)
  let ram : RAM (Address := ℕ) (Word := V) _ := ⟨addr, RAM.arithmetic eval⟩
  let alg : Algorithm _ _ _ ℕ V (V × V) V := ⟨p, .standard⟩
  have result (x : V × V) :
      ∃ f, (Runnable.run alg ram.semantics).status x 5 = .halted f ∧
        (Runnable.run alg ram.semantics).output f = if x.1 < x.2 then x.1 else x.2 := by
    obtain ⟨f, hf, _, _, hout⟩ := selectRun lt eval he addr (alg.tapeCoding.encode x)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨f, hf, ?_⟩
    change f.tape.read 2 = _
    rw [hout]
    rfl
  refine ⟨Fin 6, inferInstance, p, ?_, ?_⟩
  · intro x
    obtain ⟨f, hf, ho⟩ := result x
    exact ⟨_, ⟨5, f, hf, ho⟩, rfl⟩
  · intro x
    obtain ⟨f, hf, _⟩ := result x
    exact ⟨f, hf⟩

theorem integerSelect :
    (integerRAM [.less]).semantics.SolvableWithin (chooseSmaller ℤ) (fun _ => 5) := by
  refine singleCellTarget (V := ℤ) (Op := {op : IntegerRAM.Operation // op ∈ [.less]})
    ⟨.less, by simp⟩ _ ?_ _
  intro x y
  rfl

theorem realSelect :
    (realRAM [.less]).semantics.SolvableWithin (chooseSmaller ℝ) (fun _ => 5) := by
  refine singleCellTarget (V := ℝ) (Op := {op : RealRAM.Operation // op ∈ [.less]})
    ⟨.less, by simp⟩ _ ?_ _
  intro x y
  rfl

theorem integerQuotient : (3 : ℤ).tdiv 2 = 1 := by decide
theorem realQuotient : (3 : ℝ) / 2 ≠ 1 := by norm_num

-- Same fragment on a raw word tape. This statement makes no TD encoding assumption.
theorem wordSelect (t : Tape (BitVec 8) (BitVec 8)) :
    let op : {op : WordRAM.Operation // op ∈ [.less]} := ⟨.less, by simp⟩
    let p := selectProgram (A := BitVec 8) op (0 : BitVec 8)
    ∃ f, p.run (wordRAM 8 [.less]).semantics 5 ⟨p.init, t⟩ = .halted f ∧
      f.tape.read 0 = t.read 0 ∧ f.tape.read 1 = t.read 1 ∧
      f.tape.read 2 = if t.read 0 < t.read 1 then t.read 0 else t.read 1 := by
  letI : NeZero (1 : BitVec 8) := ⟨by decide⟩
  refine selectRun (Op := {op : WordRAM.Operation // op ∈ [.less]})
    ⟨.less, by simp⟩ _ ?_ _ t (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x y
  rfl

/-! ## Changing the capacity representation without changing the internal flow solver -/

variable {E V : Type} {u : E → ℝ} {d cap opt eps : ℝ}

/-- Internal integer capacity, specified mathematically. A backend must charge for
finding the bounded quotient. -/
noncomputable def units (d cap x : ℝ) := ⌊min cap x / d⌋₊

theorem unitBounds {x : ℝ} (hd : 0 < d) (hc : 0 ≤ cap) (hx : 0 ≤ x) :
    d * (units d cap x : ℝ) ≤ min cap x ∧
    min cap x < d * (units d cap x : ℝ) + d := by
  have hl := Nat.floor_le (div_nonneg (le_min hc hx) hd.le)
  have hu := Nat.lt_floor_add_one (min cap x / d)
  unfold units
  rw [le_div_iff₀ hd] at hl
  rw [div_lt_iff₀ hd] at hu
  constructor <;> linarith

theorem unitLimit {x : ℝ} {K : ℕ} (hd : 0 < d) (hk : cap ≤ K * d) :
    units d cap x ≤ K := by
  have h : min cap x / d ≤ (K : ℝ) := (div_le_iff₀ hd).mpr ((min_le_left _ _).trans hk)
  simpa [units] using Nat.floor_le_floor h

-- Incidence rows encode outgoing minus incoming flow. This statement applies to
-- all vertices, including the source and sink. Equality of balances is exact.
theorem liftFeasible [Fintype E] (row : V → E → ℝ) (b : V → ℝ)
    (hd : 0 < d) (hc : 0 ≤ cap) (hu : ∀ e, 0 ≤ u e)
    (g : E → ℕ) (hg : ∀ e, g e ≤ units d cap (u e))
    (hb : ∀ v, ∑ e, row v e * (g e : ℝ) = b v) :
    let f := fun e => d * (g e : ℝ)
    (∀ e, 0 ≤ f e ∧ f e ≤ u e) ∧
      ∀ v, ∑ e, row v e * f e = d * b v := by
  constructor
  · intro e
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg e)) hd.le
    exact ⟨mul_nonneg hd.le (Nat.cast_nonneg _),
      h.trans ((unitBounds hd hc (hu e)).1.trans (min_le_right _ _))⟩
  · intro v
    rw [← hb v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only
    ring

-- Any cut bounding the original optimum from above still does after clipping
-- at an upper bound on that optimum.
theorem clipCut (s : Finset E) (hu : ∀ e, 0 ≤ u e)
    (hc : opt ≤ cap) (hp : 0 ≤ cap) (hs : opt ≤ ∑ e ∈ s, u e) :
    opt ≤ ∑ e ∈ s, min cap (u e) := by
  by_cases h : ∀ e ∈ s, u e ≤ cap
  · exact hs.trans (Finset.sum_le_sum (fun e he => le_min (h e he) le_rfl))
  push Not at h
  obtain ⟨e, he, hlt⟩ := h
  have h1 := Finset.single_le_sum (f := fun i => min cap (u i))
    (fun i _ => le_min hp (hu i)) he
  rw [min_eq_left hlt.le] at h1
  exact hc.trans h1

-- The integer solver need only supply a bound for one cut. The cut can be a
-- proof witness. It need not be printed on the output tape.
theorem transferValue (s : Finset E) (hu : ∀ e, 0 ≤ u e) (z gap : ℕ)
    (hd : 0 < d) (hp : 0 ≤ cap) (hc : opt ≤ cap) (hs : opt ≤ ∑ e ∈ s, u e)
    (hz : ∑ e ∈ s, units d cap (u e) ≤ z + gap)
    (herr : s.card * d + d * gap ≤ eps * opt) :
    (1 - eps) * opt ≤ d * z := by
  have h := (clipCut s hu hc hp hs).trans
    (Finset.sum_le_sum (fun e _ => (unitBounds hd hp (hu e)).2.le))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have hcast : (∑ e ∈ s, (units d cap (u e) : ℝ)) ≤ (z : ℝ) + gap := by
    exact_mod_cast hz
  have hmul := mul_le_mul_of_nonneg_left hcast hd.le
  linarith

/-! ## Real RAM has no floor instruction -/

-- Compute the quotient together with its represented magnitude. One recursive
-- call, one comparison and a constant number of additions per level.
noncomputable def countUnits : ℕ → ℝ → ℝ → ℕ × ℝ
  | 0, _, _ => (0, 0)
  | p + 1, d, x =>
    let r := countUnits p (d + d) x
    if x < r.2 + d then (r.1 + r.1, r.2)
    else (r.1 + r.1 + 1, r.2 + d)

theorem countUnitsCorrect (p : ℕ) {x : ℝ} (hd : 0 < d)
    (hx : 0 ≤ x) (hbound : x < 2 ^ p * d) :
    let r := countUnits p d x
    (r.1 : ℝ) * d = r.2 ∧ r.2 ≤ x ∧ x < r.2 + d := by
  induction p generalizing d with
  | zero =>
    simp only [countUnits, Nat.cast_zero, zero_mul, zero_add]
    simpa using And.intro hx (show x < d by simpa using hbound)
  | succ p ih =>
    have hnext : x < 2 ^ p * (d + d) := by
      rw [pow_succ] at hbound
      linarith
    obtain ⟨he, hlo, hhi⟩ := ih (show 0 < d + d by linarith) hnext
    rw [countUnits]
    dsimp only
    split <;> simp only [Nat.cast_add, Nat.cast_one] <;>
      constructor <;> first | linarith | constructor <;> linarith

theorem countUnitsImplementsFloor (p : ℕ) {x : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (hc : 0 ≤ cap) (hbound : cap < 2 ^ p * d) :
    (countUnits p d (min cap x)).1 = units d cap x := by
  obtain ⟨he, hlo, hhi⟩ :=
    countUnitsCorrect p hd (le_min hc hx) ((min_le_left _ _).trans_lt hbound)
  rw [← he] at hlo hhi
  unfold units
  symm
  apply Nat.floor_eq_iff (div_nonneg (le_min hc hx) hd.le) |>.mpr
  rw [le_div_iff₀ hd, div_lt_iff₀ hd]
  exact ⟨hlo, by linarith⟩

-- The scale depends on a bottleneck lower bound and the arc count.
-- p can be found by doubling until the strict inequality holds.
theorem scaleChoice {m B : ℝ} (hm : 0 < m) (hb : 0 < B) (he : 0 < eps)
    (hlo : B ≤ opt) {p : ℕ} (hp : m * m < 2 ^ p * eps) :
    let d := eps * B / m
    0 < d ∧ m * d ≤ eps * opt ∧ m * B < 2 ^ p * d := by
  dsimp only
  refine ⟨div_pos (mul_pos he hb) hm, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hm.ne']
    exact mul_le_mul_of_nonneg_left hlo he.le
  · rw [← mul_div_assoc, lt_div_iff₀ hm]
    linarith [mul_lt_mul_of_pos_right hp hb]

-- A residual guarantee alone allows an infeasible output even on a single path.
-- Compare the two flows at the middle vertex of s → v → t.
theorem smallResidualIsNotConservation {η : ℝ} (hp : 0 < η) (hs : η < 1) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ |x - y| ≤ η ∧ x ≠ y := by
  refine ⟨1, 1 - η, by norm_num, le_rfl, by linarith, by linarith, ?_, by linarith⟩
  rw [sub_sub_cancel, abs_of_pos hp]

/-! ## The same client accepts different certified providers -/

-- All cuts here are sets of outgoing arcs. The client is independent of how a
-- provider finds its flow. Only the proof needs to know the cut.
theorem viaProvider [Fintype E] (row : V → E → ℝ) (demand : V → ℝ)
    (isCut : Finset E → Prop) (hu : ∀ e, 0 ≤ u e)
    (hweak : ∀ s, isCut s → opt ≤ ∑ e ∈ s, u e)
    {B : ℝ} (hb : 0 < B) (hlo : B ≤ opt)
    (hhi : opt ≤ Fintype.card E * B) (he : 0 < eps)
    {p : ℕ} (hp : (Fintype.card E : ℝ) * Fintype.card E < 2 ^ p * (eps / 2))
    (solve : ∀ q : E → ℕ, (∀ e, q e < 2 ^ p) →
      ∃ (g : E → ℕ) (z gap : ℕ) (s : Finset E),
        (∀ e, g e ≤ q e) ∧
        (∀ v, ∑ e, row v e * (g e : ℝ) = z * demand v) ∧
        isCut s ∧ ∑ e ∈ s, q e ≤ z + gap ∧ gap ≤ Fintype.card E) :
    ∃ (f : E → ℝ) (value : ℝ),
      (∀ e, 0 ≤ f e ∧ f e ≤ u e) ∧
      (∀ v, ∑ e, row v e * f e = value * demand v) ∧ (1 - eps) * opt ≤ value := by
  let m : ℝ := Fintype.card E
  have hm : 0 < m := by
    change opt ≤ m * B at hhi
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hb.le
    linarith
  let d := eps / 2 * B / m
  let cap := m * B
  have hc : 0 < cap := mul_pos hm hb
  obtain ⟨hd, herr, hcap⟩ := scaleChoice hm hb (show 0 < eps / 2 by linarith) hlo hp
  let q := fun e => units d cap (u e)
  have hq (e : E) : q e < 2 ^ p := by
    apply (Nat.floor_lt (div_nonneg (le_min hc.le (hu e)) hd.le)).mpr
    push_cast
    exact (div_lt_iff₀ hd).mpr ((min_le_left _ _).trans_lt hcap)
  obtain ⟨g, z, gap, s, hg, hbal, hs, hz, hgap⟩ := solve q hq
  obtain ⟨hbox, hcon⟩ := liftFeasible row (fun v => z * demand v) hd hc.le hu g hg hbal
  refine ⟨fun e => d * (g e : ℝ), d * z, hbox, ?_, ?_⟩
  · intro v
    rw [hcon v, mul_assoc]
  · refine transferValue s hu z gap hd hc.le hhi (hweak s hs) hz ?_
    have h₁ : (s.card : ℝ) ≤ m := Nat.cast_le.mpr (Finset.card_le_univ s)
    have h₂ : (gap : ℝ) ≤ m := Nat.cast_le.mpr hgap
    have hx := mul_le_mul_of_nonneg_right h₁ hd.le
    have hy := mul_le_mul_of_nonneg_right h₂ hd.le
    dsimp only [d] at *
    linarith

end PortabilityAudit
