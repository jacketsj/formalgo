import Formalgo.Lib.IR.CodeCompat
import Formalgo.Lib.IR.Pass1Frame
import Formalgo.Lib.IR.Sugar

/-!
# Independent checks for the Layer 1 design review

LLM-generated; not checked by a human.

Run from the algo-framework checkout with lake env lean AlgoFramework/Layer1Audit.lean.
This file is outside the library. It checks exported IR semantics and isolated design obligations.
-/

open Formalgo Formalgo.Lib.IR

namespace Layer1Audit

/-! ## Encoding compatibility with the flow branch -/

def arcs {n : ℕ} (G : Digraph (Fin n)) : Set (Fin n × Fin n) := {a | G.Adj a.1 a.2}

abbrev FlowIn := Σ n, Σ G : Digraph (Fin n), (arcs G → ℕ) × ℕ × ℕ
abbrev FlowOut := Σ n, Σ G : Digraph (Fin n), arcs G → ℕ

-- Use the ordered-pair convention in min-cost-flow's Core/Code.lean, locally only.
section
variable {α β V : Type*}

noncomputable local instance arcLabels [Finite α] [LinearOrder α] {s : Set (α × α)}
    [Inhabited β] [Code (List β) V] : Code (s → β) V :=
  letI : LinearOrder (α × α) := LinearOrder.lift' toLex toLex.injective
  Code.labels

local instance arcCompat [Finite α] [LinearOrder α] {s : Set (α × α)} [Inhabited β]
    [Code (List β) ℕ] [∀ w, Code (List β) (BitVec w)] [WordCodeCompat (List β)] :
    WordCodeCompat (s → β) :=
  letI : LinearOrder (α × α) := LinearOrder.lift' toLex toLex.injective
  WordCodeCompat.labels

theorem flowInCompat : WordCodeCompat FlowIn := inferInstance
theorem flowOutCompat : WordCodeCompat FlowOut := inferInstance

private theorem signedInj : Function.Injective (fun z : ℤ => (z.toNat, (-z).toNat)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  omega

noncomputable local instance signed [Code ℕ V] : Code ℤ V := Code.ofInj _ signedInj

local instance signedCompat : WordCodeCompat ℤ :=
  WordCodeCompat.ofInj _ signedInj

abbrev CostIn :=
  Σ n, Σ G : Digraph (Fin n), (arcs G → ℕ) × (arcs G → ℤ) × (Fin n → ℤ)

theorem costInCompat : WordCodeCompat CostIn := inferInstance

end

/-! ## Allocation, frame capacity and arena exit -/

variable {ps : List Proc} {W k : ℕ} {s : Stmt} {a b : State}

theorem blockBounds (h : Exec ps W s a b k) :
    a.heap.length ≤ b.heap.length ∧ b.heap.length ≤ a.heap.length + k := by
  induction h <;> (try simp only [List.length_append, List.length_singleton, List.length_set,
    List.length_take] at *) <;> constructor <;> omega

theorem fullFrameBlocksAlloc (h : W ≤ a.heap.length) (d : Var) (l v : Expr) :
    ¬ Exec ps W (.alloc d l v) a b k := by
  intro he
  cases he
  omega

theorem paidAlloc {p f len : ℕ} (h : a.heap.length + (p + f) ≤ W)
    (hc : len + 1 ≤ p) (d : Var) (l v : Expr) {x : ℕ}
    (hl : evalExpr W a.env l = some len) (hv : evalExpr W a.env v = some x) :
    ∃ t, Exec ps W (.alloc d l v) a t (len + 1) ∧
      t.env d = a.heap.length ∧ t.heap[a.heap.length]? = some (Array.replicate len x) ∧
      ∀ i < a.heap.length, t.heap[i]? = a.heap[i]? := by
  refine ⟨_, .alloc a hl hv (by omega), Env.set_self .., ?_, ?_⟩
  · simp
  · intro i hi
    exact List.getElem?_append_left hi

theorem capacityAfter {p q f : ℕ} (h : Exec ps W s a b k)
    (hc : a.heap.length + (p + f) ≤ W) (hpay : q + k ≤ p) :
    b.heap.length + (q + f) ≤ W := by
  have := blockBounds h
  omega

theorem exitFacts (h : Exec ps W s a b k) :
    (b.heap.take a.heap.length).length = a.heap.length ∧
    (∀ i < a.heap.length, (b.heap.take a.heap.length)[i]? = b.heap[i]?) ∧
    (∀ i ≥ a.heap.length, (b.heap.take a.heap.length)[i]? = none) := by
  refine ⟨by rw [List.length_take, min_eq_left (blockBounds h).1],
    fun _ hi => List.getElem?_take_of_lt hi, ?_⟩
  intro i hi
  rw [List.getElem?_take, if_neg (Nat.not_lt.mpr hi)]

-- A number left in local 0 becomes the ID of a different block allocated into local 1.
theorem staleID :
    ∃ t, Exec [] 3
      (.withArena (.alloc 0 1 1) ;; .alloc 1 1 2 ;; .load 2 (V 0) 0)
      ⟨Env.empty, [], [], []⟩ t 6 ∧ t.env 0 = t.env 1 ∧ t.env 2 = 2 := by
  let mid : State := ⟨Env.empty.set 0 0, [], [], []⟩
  let next : State := ⟨mid.env.set 1 0, [Array.replicate 1 2], [], []⟩
  refine ⟨{ next with env := next.env.set 2 2 }, ?_, rfl, rfl⟩
  refine Exec.seq (st₁ := mid) (k₁ := 3) (k₂ := 3) ?_ ?_
  · refine Exec.withArena (st₁ := { mid with heap := [Array.replicate 1 1] }) ?_
    exact .alloc (len := 1) (init := 1) _ rfl rfl (by decide)
  · refine Exec.seq (st₁ := next) (k₁ := 2) (k₂ := 1) ?_ ?_
    · exact .alloc (len := 1) (init := 2) _ rfl rfl (by decide)
    · exact .load (b := 0) (idx := 0) (a := Array.replicate 1 2) _ rfl rfl rfl
        (by decide) (by decide)

/-! ## I/O bounds derived from the given semantics -/

theorem inputCost (h : Exec ps W s a b k) :
    a.inStream.length ≤ b.inStream.length + k := by
  induction h with
  | readIn st hin _ => simp [hin]
  | _ => (try dsimp only at *)
         omega

theorem outputBound (h : Exec ps W s a b k) (ha : ∀ v ∈ a.outStream, v < W) :
    ∀ v ∈ b.outStream, v < W := by
  induction h with
  | seq _ _ ih₁ ih₂ | whileTrue _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)
  | ifTrue _ _ _ ih | ifFalse _ _ ih | call _ _ _ _ _ _ ih | withArena _ ih => exact ih ha
  | writeOut st hv =>
    intro v hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact ha v hm
    · rw [List.mem_singleton.mp hm]
      exact evalExpr_lt hv
  | _ => exact ha

/-! ## Quantifiers, composition, and amortized budgets -/

theorem pointwiseIsVacuous (work : ℕ → ℕ) :
    ∀ n, ∃ c : ℕ, work n ≤ c * (0 + 1) :=
  fun n => ⟨work n, by simp⟩

theorem uniformIsStronger : ¬ ∃ c : ℕ, ∀ n : ℕ, n ≤ c * (0 + 1) := by
  rintro ⟨c, h⟩
  have := h (c + 1)
  simp at this
  omega

-- A single run spends 4. Independent worst cases would require 6.
theorem correlatedCosts :
    (∀ x : Bool, (if x then 3 else 1) + (if x then 1 else 3) = 4) ∧
    ¬ ∃ u v : ℕ, u + v ≤ 4 ∧ (∀ x : Bool, (if x then 3 else 1) ≤ u) ∧
      (∀ x : Bool, (if x then 1 else 3) ≤ v) := by
  refine ⟨fun x => by cases x <;> rfl, ?_⟩
  rintro ⟨u, v, h, hu, hv⟩
  have : 3 ≤ u := hu true
  have : 3 ≤ v := hv false
  omega

-- Use costs from the same path. The intermediate potential cancels.
theorem composeCharges {k₁ k₂ c₁ c₂ b₁ b₂ t₁ t₂ p₀ p₁ p₂ : ℕ}
    (h₁ : t₁ + p₁ ≤ p₀ + (k₁ * c₁ + b₁))
    (h₂ : t₂ + p₂ ≤ p₁ + (k₂ * c₂ + b₂)) :
    t₁ + t₂ + p₂ ≤ p₀ + (max k₁ k₂ * (c₁ + c₂) + (b₁ + b₂)) := by
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right c₁ (Nat.le_max_left k₁ k₂)
  have := Nat.mul_le_mul_right c₂ (Nat.le_max_right k₁ k₂)
  omega

theorem payLoopTest {c K B t p q : ℕ} (h : t + q ≤ p + (K * c + B)) :
    1 + t + q ≤ p + (K + B + 1) * (1 + c) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
  omega

-- The "+1" in the suggested domination relation breaks unrestricted product closure.
theorem productNeedsPositiveTargets :
    (∀ n : ℕ, 1 ≤ 1 * (0 + 1) ∧ n ≤ 1 * (n + 1)) ∧
    ¬ ∃ c : ℕ, ∀ n : ℕ, 1 * n ≤ c * (0 * n + 1) := by
  refine ⟨fun n => by simp, ?_⟩
  simpa using uniformIsStronger

/-! ## Arithmetic on encoded magnitudes and TD sizing -/

-- Scaled product, with a strict bound on the full intermediate product.
theorem fixedMul {u v d : ℕ} (hu : u < W) (hv : v < W) (hd : 0 < d)
    (hdW : d < W) (hprod : u * v < W) :
    evalExpr W Env.empty (.bin .div (.bin .mul (.lit u) (.lit v)) (.lit d)) =
      some (u * v / d) ∧
    d * (u * v / d) ≤ u * v ∧ u * v < d * (u * v / d) + d := by
  refine ⟨?_, Nat.mul_div_le .., ?_⟩
  · simp [evalExpr, evalBinOp, hu, hv, hdW, hprod]
  · have := Nat.mod_lt (u * v) hd
    have := Nat.div_add_mod (u * v) d
    omega

theorem intermediateOverflow :
    evalExpr 10 Env.empty (.bin .div (.bin .mul (.lit 6) (.lit 6)) (.lit 6)) = none ∧
    6 * 6 / 6 < 10 := by decide

-- An additive error certificate for choosing an approximate minimum.
theorem chooseMin {x y x' y' e : ℕ} (hx : x ≤ x' + e) (hy : y' ≤ y + e)
    (h : x' ≤ y') : x ≤ y + 2 * e := by omega

-- Choose the width multiplier once, independent of the input metric m.
theorem oneScale (C d : ℕ) :
    ∃ scale : ℕ, ∀ m w : ℕ, scale * (Nat.log 2 m + 1) ≤ w →
      C * (m + 2) ^ d < 2 ^ w := by
  let L := Nat.log 2 C + 1
  refine ⟨L + 2 * d, fun m w hw => ?_⟩
  let b := Nat.log 2 m + 1
  have hm : m < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) m
  have hbase : m + 2 ≤ 2 ^ (2 * b) := by
    have hb : 1 ≤ b := Nat.succ_pos _
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ 2 * b by omega)
    rw [Nat.pow_succ] at hp
    omega
  have hexp : L + 2 * b * d ≤ w := by
    change (L + 2 * d) * b ≤ w at hw
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_comm d b, ← Nat.mul_assoc] at hw
    have hC := Nat.mul_le_mul_left L (show 1 ≤ b from Nat.succ_pos _)
    omega
  calc
    _ < 2 ^ L * (m + 2) ^ d :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) C)
        (Nat.pow_pos (by omega))
    _ ≤ 2 ^ L * (2 ^ (2 * b)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ ≤ 2 ^ w := by rw [← Nat.pow_mul, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hexp

/-! ## Cost arithmetic for the staged compiler -/

-- F is the frame size, A the maximum arity, R the number of return sites.
-- These are candidate dynamic charges, independent of the unfinished simulation proof.
theorem pass2Charges (F A R n : ℕ) :
    let S := 50 + 11 * F + 18 * A + 2 * R
    40 ≤ S ∧ 42 + 11 * n ≤ S * (n + 1) ∧
    24 + 11 * F + 17 * A ≤ S ∧ 27 + 16 * A + 2 * R ≤ S ∧
    14 + 18 * A ≤ S ∧ 16 + 16 ≤ S := by
  dsimp only
  rw [Nat.mul_succ]
  have := Nat.mul_le_mul_right n
    (show 11 ≤ 50 + 11 * F + 18 * A + 2 * R by omega)
  omega

-- Once the three pass bounds hold, the constant is independent of the input.
theorem compilerCharge (A S t kb kn steps : ℕ) (ht : 1 ≤ t)
    (h₁ : kb ≤ A * t + 1) (h₂ : kn ≤ S * kb + 100) (h₃ : steps ≤ 6 * kn + 300) :
    steps ≤ (6 * (S * (A + 1)) + 900) * t := by
  have hb : kb ≤ (A + 1) * t := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h := Nat.mul_le_mul_left S hb
  rw [← Nat.mul_assoc] at h
  rw [Nat.add_mul, Nat.mul_assoc 6]
  omega

-- Revisit the stale-ID example through Pass 1's actual simulation theorem.
def reuseProgram : Prog where
  mainLocals := 3
  main := .withArena (.alloc 0 1 1) ;; .alloc 1 1 2 ;; .load 2 (V 0) 0

theorem reusePass1 :
    let p := compileBlock reuseProgram
    ∃ st k', BlockRun p 3 ⟨0, [(Array.replicate p.initFrame 0, none)], [], [], [], [], []⟩ st k' ∧
      k' ≤ compileBlockStepFactor reuseProgram * 6 + 1 := by
  have hwf : reuseProgram.wf :=
    ⟨by decide, ⟨trivial, trivial, trivial⟩, fun _ h => by cases h⟩
  obtain ⟨t, hr, _⟩ := staleID
  obtain ⟨st, k', hrun, hk, _⟩ := compileBlock_sound hwf hr
  exact ⟨st, k', hrun, hk⟩

/-! ## Increasing the cap preserves the run, including its cost -/

variable {W' : ℕ}

private theorem binLarger {op x y z} (hw : W ≤ W')
    (h : evalBinOp W op x y = some z) : evalBinOp W' op x y = some z := by
  cases op <;> simp only [evalBinOp] at h ⊢ <;>
    split_ifs at h ⊢ <;> first | exact h | contradiction | omega

private theorem exprLarger {env e v} (hw : W ≤ W')
    (h : evalExpr W env e = some v) : evalExpr W' env e = some v := by
  induction e generalizing v with
  | lit | var =>
    simp only [evalExpr] at h ⊢
    split_ifs at h ⊢ <;> first | exact h | contradiction | omega
  | bin op l r ihl ihr =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, y, hy, hz⟩ := h
    exact ⟨x, ihl hx, y, ihr hy, binLarger hw hz⟩

private theorem argsLarger {env es vs} (hw : W ≤ W')
    (h : evalExprs W env es = some vs) : evalExprs W' env es = some vs := by
  induction es generalizing vs with
  | nil => exact h
  | cons e es ih =>
    simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨x, hx, xs, hxs, he⟩ := h
    exact ⟨x, exprLarger hw hx, xs, ih hxs, he⟩

theorem largerCap (hw : W ≤ W') (h : Exec ps W s a b k) : Exec ps W' s a b k := by
  induction h with
  | skip => exact .skip _
  | seq _ _ i j => exact .seq i j
  | setVar _ he => exact .setVar _ (exprLarger hw he)
  | alloc _ hl hv hh =>
    exact .alloc _ (exprLarger hw hl) (exprLarger hw hv) (lt_of_lt_of_le hh hw)
  | load _ hb hi ha idx hv =>
    exact .load _ (exprLarger hw hb) (exprLarger hw hi) ha idx (lt_of_lt_of_le hv hw)
  | store _ hb hi hv ha idx =>
    exact .store _ (exprLarger hw hb) (exprLarger hw hi) (exprLarger hw hv) ha idx
  | lenOf _ hb ha hs => exact .lenOf _ (exprLarger hw hb) ha (lt_of_lt_of_le hs hw)
  | ifTrue he hn _ i => exact .ifTrue (exprLarger hw he) hn i
  | ifFalse he _ i => exact .ifFalse (exprLarger hw he) i
  | whileTrue he hn _ _ i j => exact .whileTrue (exprLarger hw he) hn i j
  | whileFalse he => exact .whileFalse (exprLarger hw he)
  | call hp he hl hr _ hv i =>
    exact .call hp (argsLarger hw he) hl hr i (fun r h => lt_of_lt_of_le (hv r h) hw)
  | withArena _ i => exact .withArena i
  | readIn _ hi hx => exact .readIn _ hi (lt_of_lt_of_le hx hw)
  | writeOut _ he => exact .writeOut _ (exprLarger hw he)

/-! ## A numerical test from the max-flow leader oracle -/

-- Slots 0 and 1 hold the left and right distances, 2 holds scale, 3 holds magnitude.
-- The chosen arm adds the gradient term to one side of the sign test.
def arm (x : Var) : Expr := V x * V 2 + V 0 * V 1 * V 3

theorem armBound {env : Env} {x : Var} {D : ℕ}
    (hx : env x ≤ D) (hl : env 0 ≤ D) (hr : env 1 ≤ D)
    (hs : 0 < env 2) (hg : env 3 < env 2) (hD : 0 < D)
    (hb : D * env 2 + D * D * env 2 < W) :
    evalExpr W env (arm x) = some (env x * env 2 + env 0 * env 1 * env 3) := by
  have hd := Nat.mul_le_mul_left D (show 1 ≤ env 2 from hs)
  have hscale := Nat.mul_le_mul_right (env 2) (show 1 ≤ D from hD)
  have hp := Nat.mul_le_mul hl hr
  have hp' := Nat.mul_le_mul_left (D * D) (show 1 ≤ env 2 from hs)
  have ht := Nat.mul_le_mul hp (Nat.le_of_lt hg)
  have hx' := Nat.mul_le_mul_right (env 2) hx
  have hxw : env x < W := by omega
  have hlw : env 0 < W := by omega
  have hrw : env 1 < W := by omega
  have hsw : env 2 < W := by omega
  have hgw : env 3 < W := by omega
  have ha : env x * env 2 < W := by omega
  have hq : env 0 * env 1 < W := by omega
  have ht' : env 0 * env 1 * env 3 < W := by omega
  have hsum : env x * env 2 + env 0 * env 1 * env 3 < W := by omega
  change evalExpr W env (.bin .add (.bin .mul (.var x) (.var 2))
    (.bin .mul (.bin .mul (.var 0) (.var 1)) (.var 3))) = _
  simp [evalExpr, evalBinOp, hxw, hlw, hrw, hsw, hgw, ha, hq, ht', hsum]

-- When the gradient magnitude is large the comparison reduces to its sign.
-- This avoids evaluating the potentially overflowing product in the original formula.
theorem largeGradient {l r scale g : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hs : 0 < scale) (hg : scale ≤ g) :
    ¬ l * scale + l * r * g ≤ r * scale ∧ l * scale ≤ r * scale + l * r * g := by
  have h₁ := Nat.mul_le_mul (show r ≤ l * r by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ l from hl)) hg
  have h₂ := Nat.mul_le_mul (show l ≤ l * r by
    simpa using Nat.mul_le_mul_left l (show 1 ≤ r from hr)) hg
  have := Nat.mul_pos hl hs
  omega

end Layer1Audit
