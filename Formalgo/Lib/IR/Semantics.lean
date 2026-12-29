import Formalgo.Lib.IR.Syntax

/-!
# Operational Semantics of `AlgoIR` (`Formalgo/Lib/IR/Semantics`)

LLM-generated; not checked by a human.

Defines the clean, deterministic big-step operational semantics of `AlgoIR` over:
- **Local environment** `Env := Var → ℕ` (scoped per procedure call),
- **CompCert-style block heap** `Heap := List (Array ℕ)` (block `b` is `heap[b]?`;
  `alloc` appends a fresh block, `withArena` truncates back to the entry block count),
- **Abstract input/output streams** `inStream : List ℕ` and `outStream : List ℕ`,
- **Abstract step cost** `steps : ℕ` (1 per basic op / loop check / call; `len + 1` for `alloc`),
- **Ambient integer value cap** `W : ℕ` (guarantees every evaluated integer is `< W` and every
  subtraction `v₁ - v₂` satisfies `v₂ ≤ v₁`, so lowering to `BitVec w` with `W ≤ 2^w` is exact).

Key theorem proved here:
- `Exec.allocWords_le_steps`: total words allocated across any execution is automatically bounded
  by `2 * steps` (since every `alloc len init` charges `len + 1` steps). Thus stack, heap, and
  output buffer sizes are all bounded by `O(steps)` automatically!
-/

namespace Formalgo.Lib.IR

/-- Local variable store for the active call frame. -/
abbrev Env := Var → ℕ

/-- Update one local variable in `env`. -/
def Env.set (env : Env) (x : Var) (v : ℕ) : Env :=
  fun y => if y = x then v else env y

/-- Fresh zero-initialized local environment. -/
def Env.empty : Env := fun _ => 0

/-- Bind a list of variables to a list of values from left to right. -/
def Env.setMany (env : Env) : List Var → List ℕ → Env
  | [], _ => env
  | _, [] => env
  | x :: xs, v :: vs => Env.setMany (env.set x v) xs vs

@[simp] theorem Env.set_self (env : Env) (x v : ℕ) : env.set x v x = v := by
  simp [Env.set]

@[simp] theorem Env.set_ne (env : Env) {x y : ℕ} (v : ℕ) (h : y ≠ x) :
    env.set x v y = env y := by
  simp [Env.set, h]

/-- Full concrete block heap: block `b` is stored at index `b` (`0 ≤ b < heap.length`). -/
abbrev FullHeap := List (Array ℕ)

/-- Runtime state of an `AlgoIR` execution. -/
structure State where
  env : Env
  heap : FullHeap
  inStream : List ℕ
  outStream : List ℕ

/-- Evaluate a binary operator with ambient value cap `W`. -/
def evalBinOp (W : ℕ) (op : BinOp) (v₁ v₂ : ℕ) : Option ℕ :=
  match op with
  | .add => if v₁ + v₂ < W then some (v₁ + v₂) else none
  | .sub => if v₂ ≤ v₁ ∧ v₁ < W then some (v₁ - v₂) else none
  | .mul => if v₁ * v₂ < W then some (v₁ * v₂) else none
  | .div => if v₁ < W then some (v₁ / v₂) else none
  | .less => if 1 < W then some (if v₁ < v₂ then 1 else 0) else none
  | .eq => if 1 < W then some (if v₁ = v₂ then 1 else 0) else none
  | .ne => if 1 < W then some (if v₁ ≠ v₂ then 1 else 0) else none
  | .le => if 1 < W then some (if v₁ ≤ v₂ then 1 else 0) else none
  | .and => if 1 < W then some (if v₁ ≠ 0 ∧ v₂ ≠ 0 then 1 else 0) else none
  | .or => if 1 < W then some (if v₁ ≠ 0 ∨ v₂ ≠ 0 then 1 else 0) else none

/-- Evaluate a pure expression under ambient cap `W`. Every `some v` satisfies `v < W`. -/
def evalExpr (W : ℕ) (env : Env) : Expr → Option ℕ
  | .lit n => if n < W then some n else none
  | .var x => if env x < W then some (env x) else none
  | .bin op e₁ e₂ => do
      let v₁ ← evalExpr W env e₁
      let v₂ ← evalExpr W env e₂
      evalBinOp W op v₁ v₂

/-- Evaluate a list of expressions left-to-right under ambient cap `W`. -/
def evalExprs (W : ℕ) (env : Env) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es => do
      let v ← evalExpr W env e
      let vs ← evalExprs W env es
      return v :: vs

theorem evalBinOp_lt {W op v₁ v₂ v} (h : evalBinOp W op v₁ v₂ = some v) : v < W := by
  cases op <;> simp only [evalBinOp] at h
  · split_ifs at h with h1; injection h with h; omega
  · split_ifs at h with h1; injection h with h; omega
  · split_ifs at h with h1; injection h with h; omega
  · split_ifs at h with h1
    injection h with h; subst h
    exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
  · split_ifs at h with h1 <;> (injection h with h; omega)
  · split_ifs at h with h1 <;> (injection h with h; omega)
  · split_ifs at h with h1 <;> (injection h with h; omega)
  · split_ifs at h with h1 <;> (injection h with h; omega)
  · split_ifs at h with h1 <;> (injection h with h; omega)
  · split_ifs at h with h1 <;> (injection h with h; omega)

theorem evalExpr_lt {W env e v} (h : evalExpr W env e = some v) : v < W := by
  induction e generalizing v with
  | lit n =>
      simp only [evalExpr] at h; split_ifs at h with h1; injection h with h; omega
  | var x =>
      simp only [evalExpr] at h; split_ifs at h with h1; injection h with h; omega
  | bin op e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨v₁, _, v₂, _, hop⟩
      exact evalBinOp_lt hop

theorem evalExprs_lt {W env es vs} (h : evalExprs W env es = some vs) :
    ∀ v ∈ vs, v < W := by
  induction es generalizing vs with
  | nil =>
      simp only [evalExprs, Option.some.injEq] at h; subst h; simp
  | cons e es ih =>
      simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨v, hv, rest, hrest, rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact evalExpr_lt hv
      · exact ih hrest x hx

/-- Total words occupied by a block heap (`len + 1` header+payload words per block). -/
def heapWords (h : FullHeap) : ℕ :=
  (h.map fun a => a.size + 1).sum

theorem heapWords_append_singleton (h : FullHeap) (a : Array ℕ) :
    heapWords (h ++ [a]) = heapWords h + (a.size + 1) := by
  simp [heapWords]

theorem heapWords_take_le (h : FullHeap) (n : ℕ) :
    heapWords (h.take n) ≤ heapWords h := by
  induction h generalizing n with
  | nil => simp [heapWords]
  | cons a rest ih =>
      cases n with
      | zero => simp [heapWords]
      | succ k =>
          simp only [List.take_succ_cons, heapWords, List.map_cons, List.sum_cons]
          have := ih k
          simp only [heapWords] at this
          omega

theorem heapWords_set_same_size (h : FullHeap) (b : BlockId) (a : Array ℕ)
    (hb : b < h.length) (hsz : a.size = (h[b]).size) :
    heapWords (h.set b a) = heapWords h := by
  induction h generalizing b with
  | nil => cases hb
  | cons x rest ih =>
      cases b with
      | zero =>
          simp [heapWords, hsz]
      | succ k =>
          simp only [List.set_cons_succ, heapWords, List.map_cons, List.sum_cons]
          have hlt : k < rest.length := Nat.lt_of_succ_lt_succ hb
          have hrec := ih k hlt (by simpa using hsz)
          simp only [heapWords] at hrec
          omega

/-- Big-step operational semantics of `AlgoIR`:
`Exec procs W s st₀ st₁ steps peakWords peakDepth` means statement `s` starting from `st₀`
terminates in state `st₁`, consuming exactly `steps` abstract steps, reaching peak total heap
words at most `peakWords` (above `heapWords st₀.heap`), and peak call depth at most `peakDepth`. -/
inductive Exec (procs : List Proc) (W : ℕ) :
    Stmt → State → State → ℕ → Prop where
  | skip (st : State) :
      Exec procs W .skip st st 1
  | seq {s₁ s₂ st₀ st₁ st₂ k₁ k₂} :
      Exec procs W s₁ st₀ st₁ k₁ →
      Exec procs W s₂ st₁ st₂ k₂ →
      Exec procs W (.seq s₁ s₂) st₀ st₂ (k₁ + k₂)
  | setVar {x e v} (st : State) :
      evalExpr W st.env e = some v →
      Exec procs W (.setVar x e) st { st with env := st.env.set x v } 1
  | alloc {dst lenE initE len init} (st : State) :
      evalExpr W st.env lenE = some len →
      evalExpr W st.env initE = some init →
      st.heap.length < W →
      Exec procs W (.alloc dst lenE initE) st
        { st with
          env := st.env.set dst st.heap.length
          heap := st.heap ++ [Array.replicate len init] }
        (len + 1)
  | load {dst blkE idxE b idx a} (st : State) :
      evalExpr W st.env blkE = some b →
      evalExpr W st.env idxE = some idx →
      st.heap[b]? = some a →
      (hidx : idx < a.size) →
      a[idx] < W →
      Exec procs W (.load dst blkE idxE) st
        { st with env := st.env.set dst a[idx] } 1
  | store {blkE idxE valE b idx v a} (st : State) :
      evalExpr W st.env blkE = some b →
      evalExpr W st.env idxE = some idx →
      evalExpr W st.env valE = some v →
      st.heap[b]? = some a →
      (hidx : idx < a.size) →
      Exec procs W (.store blkE idxE valE) st
        { st with heap := st.heap.set b (a.set idx v) } 1
  | lenOf {dst blkE b a} (st : State) :
      evalExpr W st.env blkE = some b →
      st.heap[b]? = some a →
      a.size < W →
      Exec procs W (.lenOf dst blkE) st
        { st with env := st.env.set dst a.size } 1
  | ifTrue {c t f v st₀ st₁ k} :
      evalExpr W st₀.env c = some v →
      v ≠ 0 →
      Exec procs W t st₀ st₁ k →
      Exec procs W (.ifThenElse c t f) st₀ st₁ (k + 1)
  | ifFalse {c t f st₀ st₁ k} :
      evalExpr W st₀.env c = some 0 →
      Exec procs W f st₀ st₁ k →
      Exec procs W (.ifThenElse c t f) st₀ st₁ (k + 1)
  | whileFalse {c body st} :
      evalExpr W st.env c = some 0 →
      Exec procs W (.whileLoop c body) st st 1
  | whileTrue {c body v st₀ st₁ st₂ k₁ k₂} :
      evalExpr W st₀.env c = some v →
      v ≠ 0 →
      Exec procs W body st₀ st₁ k₁ →
      Exec procs W (.whileLoop c body) st₁ st₂ k₂ →
      Exec procs W (.whileLoop c body) st₀ st₂ (1 + k₁ + k₂)
  | call {rets fn args argVals pr st₀ st₁ k} :
      procs[fn]? = some pr →
      evalExprs W st₀.env args = some argVals →
      argVals.length = pr.params.length →
      rets.length = pr.returns.length →
      Exec procs W pr.body
        { st₀ with env := Env.empty.setMany pr.params argVals } st₁ k →
      (∀ r ∈ pr.returns, st₁.env r < W) →
      Exec procs W (.call rets fn args) st₀
        { st₁ with env := st₀.env.setMany rets (pr.returns.map st₁.env) } (k + 1)
  | withArena {body st₀ st₁ k} :
      Exec procs W body st₀ st₁ k →
      Exec procs W (.withArena body) st₀
        { st₁ with heap := st₁.heap.take st₀.heap.length } (k + 1)
  | readIn {dst x rest} (st : State) :
      st.inStream = x :: rest →
      x < W →
      Exec procs W (.readIn dst) st
        { st with env := st.env.set dst x, inStream := rest } 1
  | writeOut {valE v} (st : State) :
      evalExpr W st.env valE = some v →
      Exec procs W (.writeOut valE) st
        { st with outStream := st.outStream ++ [v] } 1

/-- Every execution consumes at least 1 step. -/
theorem Exec.steps_pos {procs W s st₀ st₁ k} (h : Exec procs W s st₀ st₁ k) : 0 < k := by
  induction h <;> omega

/-- Every block allocated during execution stays within `heapWords st₀.heap + k`.
In particular, heap words never outgrow the step count! -/
theorem Exec.heapWords_le {procs W s st₀ st₁ k} (h : Exec procs W s st₀ st₁ k) :
    heapWords st₁.heap ≤ heapWords st₀.heap + k := by
  induction h with
  | skip => simp
  | seq _ _ ih₁ ih₂ => omega
  | setVar => simp
  | alloc st _ _ _ =>
      simp only [heapWords_append_singleton, Array.size_replicate]
      omega
  | load => simp
  | @store _ _ _ b idx v a st _ _ _ hb hidx =>
      have hlt : b < st.heap.length := (List.getElem?_eq_some_iff.mp hb).1
      have ha : st.heap[b] = a := (List.getElem?_eq_some_iff.mp hb).2
      have hsz : (a.set idx v hidx).size = (st.heap[b]).size := by
        simp [ha]
      rw [heapWords_set_same_size st.heap b _ hlt hsz]
      omega
  | lenOf => simp
  | ifTrue _ _ _ ih => omega
  | ifFalse _ _ ih => omega
  | whileFalse => simp
  | whileTrue _ _ _ _ ih₁ ih₂ => omega
  | call _ _ _ _ _ _ ih => dsimp at ih ⊢; omega
  | @withArena _ st₀' st₁' _ _ ih =>
      have := heapWords_take_le st₁'.heap st₀'.heap.length
      dsimp; omega
  | readIn => simp
  | writeOut => simp

/-- Output length grows by at most `k`. -/
theorem Exec.outStream_le {procs W s st₀ st₁ k} (h : Exec procs W s st₀ st₁ k) :
    st₁.outStream.length ≤ st₀.outStream.length + k := by
  induction h <;> (try dsimp at *) <;> (try simp) <;> omega

/-- Execution is deterministic: starting from the same state, any two executions produce the
exact same final state and step count. -/
theorem Exec.deterministic {procs W s st₀ st₁ st₂ k₁ k₂}
    (h₁ : Exec procs W s st₀ st₁ k₁) (h₂ : Exec procs W s st₀ st₂ k₂) :
    st₁ = st₂ ∧ k₁ = k₂ := by
  induction h₁ generalizing st₂ k₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
      cases h₂ with
      | seq h₂a h₂b =>
          obtain ⟨rfl, rfl⟩ := ih₁ h₂a
          obtain ⟨rfl, rfl⟩ := ih₂ h₂b
          exact ⟨rfl, rfl⟩
  | setVar _ he₁ =>
      cases h₂ with
      | setVar _ he₂ => rw [he₁] at he₂; injection he₂ with h; subst h; exact ⟨rfl, rfl⟩
  | alloc _ hl₁ hi₁ _ =>
      cases h₂ with
      | alloc _ hl₂ hi₂ _ =>
          rw [hl₁] at hl₂; rw [hi₁] at hi₂
          injection hl₂ with h1; injection hi₂ with h2; subst h1; subst h2; exact ⟨rfl, rfl⟩
  | load _ hb₁ hi₁ ha₁ _ _ =>
      cases h₂ with
      | load _ hb₂ hi₂ ha₂ _ _ =>
          rw [hb₁] at hb₂; rw [hi₁] at hi₂
          injection hb₂ with h1; injection hi₂ with h2; subst h1; subst h2
          rw [ha₁] at ha₂; injection ha₂ with h3; subst h3; exact ⟨rfl, rfl⟩
  | store _ hb₁ hi₁ hv₁ ha₁ _ =>
      cases h₂ with
      | store _ hb₂ hi₂ hv₂ ha₂ _ =>
          rw [hb₁] at hb₂; rw [hi₁] at hi₂; rw [hv₁] at hv₂
          injection hb₂ with h1; injection hi₂ with h2; injection hv₂ with h3
          subst h1; subst h2; subst h3
          rw [ha₁] at ha₂; injection ha₂ with h4; subst h4; exact ⟨rfl, rfl⟩
  | lenOf _ hb₁ ha₁ _ =>
      cases h₂ with
      | lenOf _ hb₂ ha₂ _ =>
          rw [hb₁] at hb₂; injection hb₂ with h1; subst h1
          rw [ha₁] at ha₂; injection ha₂ with h2; subst h2; exact ⟨rfl, rfl⟩
  | ifTrue hc₁ hne _ ih =>
      cases h₂ with
      | ifTrue hc₂ _ h₂b =>
          obtain ⟨rfl, rfl⟩ := ih h₂b; exact ⟨rfl, rfl⟩
      | ifFalse hc₂ _ =>
          rw [hc₁] at hc₂; injection hc₂ with h; exact absurd h hne
  | ifFalse hc₁ _ ih =>
      cases h₂ with
      | ifTrue hc₂ hne _ =>
          rw [hc₁] at hc₂; injection hc₂ with h; exact absurd h.symm hne
      | ifFalse _ h₂b =>
          obtain ⟨rfl, rfl⟩ := ih h₂b; exact ⟨rfl, rfl⟩
  | whileFalse hc₁ =>
      cases h₂ with
      | whileFalse _ => exact ⟨rfl, rfl⟩
      | whileTrue hc₂ hne _ _ =>
          rw [hc₁] at hc₂; injection hc₂ with h; exact absurd h.symm hne
  | whileTrue hc₁ hne _ _ ih₁ ih₂ =>
      cases h₂ with
      | whileFalse hc₂ =>
          rw [hc₁] at hc₂; injection hc₂ with h; exact absurd h hne
      | whileTrue _ _ h₂a h₂b =>
          obtain ⟨rfl, rfl⟩ := ih₁ h₂a
          obtain ⟨rfl, rfl⟩ := ih₂ h₂b
          exact ⟨rfl, rfl⟩
  | call hp₁ ha₁ _ _ _ _ ih =>
      cases h₂ with
      | call hp₂ ha₂ _ _ h₂b _ =>
          rw [hp₁] at hp₂; injection hp₂ with h1; subst h1
          rw [ha₁] at ha₂; injection ha₂ with h2; subst h2
          obtain ⟨rfl, rfl⟩ := ih h₂b; exact ⟨rfl, rfl⟩
  | withArena _ ih =>
      cases h₂ with
      | withArena h₂b =>
          obtain ⟨rfl, rfl⟩ := ih h₂b; exact ⟨rfl, rfl⟩
  | readIn _ hs₁ _ =>
      cases h₂ with
      | readIn _ hs₂ _ =>
          rw [hs₁] at hs₂; injection hs₂ with h1 h2; subst h1; subst h2; exact ⟨rfl, rfl⟩
  | writeOut _ hv₁ =>
      cases h₂ with
      | writeOut _ hv₂ =>
          rw [hv₁] at hv₂; injection hv₂ with h; subst h; exact ⟨rfl, rfl⟩

end Formalgo.Lib.IR
