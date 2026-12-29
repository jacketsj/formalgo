# Formalgo Verified Algorithm Framework — Design Notes (Layers 2–4)

> **Status:** Layer 1 (`Formalgo/Lib/IR/`) is implemented and machine-verified on branch `algo-framework`.
> This document specifies the architecture, Lean 4 interfaces, proof engineering patterns, and prior-art
> rationale for **Layers 2–4** (`Sep/`, `Refine/`, `Asymptotics/`, `Codec/`, `Std/`).

---

## 1. Architectural Goal & Guiding Principle

Formalizing large graph and optimization algorithms (e.g. almost-linear or near-linear time max flow,
min-cost flow, expander decomposition, dynamic trees, FTRL/IPM solvers) directly against
`Formalgo.tdWordRAM` fails at scale for four distinct reasons:

1. **Machine-level noise:** `BitVec w` arithmetic, finite-PC `ControlFlow`, flat single-tape memory
   aliasing, and `TDAlgorithm.scale` word-size plumbing leak into every lemma.
2. **Global state coupling:** Updating one array or local variable forces re-proving preservation of
   every unrelated data structure in memory (no framing).
3. **Proof/implementation entanglement:** Mathematical invariants (e.g. dual potentials, congestion
   bounds, cut-matching progress) get mixed with pointer arithmetic and loop-index bookkeeping.
4. **Manual constant propagation:** Concrete step constants (`17 * k + 43`) explode across nested
   subroutines instead of composing asymptotically (`O(·)` / amortized potentials).

**Core Design Invariant:** Each layer completely seals off the abstraction below it. An algorithm
author working in Layers 3–4 should **never** see `BitVec`, `RAM.Instruction`, `ControlFlow`, flat
tape offsets, register indices, or concrete compiler overhead constants.

```
┌─────────────────────────────────────────────────────────────────────────┐
│  Layer 4: Codec/ & Std/                                                 │
│  Verified TapeCodecs (CSR Digraph, Lists) + Reusable Data Structures    │
│  (Vec, Queue, IntrusiveDLL, BinHeap, UnionFind, FixedPoint)             │
├─────────────────────────────────────────────────────────────────────────┤
│  Layer 3: Refine/ & Asymptotics/                                        │
│  CostM (NREST-style monad), Refines (Sepref-style), Landau BigO algebra │
├─────────────────────────────────────────────────────────────────────────┤
│  Layer 2: Sep/                                                          │
│  Separation Logic with Time Credits (HProp, ∗, $, Frame Rule, mvcgen)   │
├─────────────────────────────────────────────────────────────────────────┤
│  Layer 1: IR/   [IMPLEMENTED & VERIFIED]                                │
│  AlgoIR (Syntax/Semantics/Sugar) → BlockMach → NatRAM → tdWordRAM       │
└─────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Layer 1 Summary (Implemented Boundary Contract)

Layer 1 (`Formalgo/Lib/IR/`) provides a verified 3-pass compiler from a structured imperative IR
(`AlgoIR`) to `Formalgo.tdWordRAM`:

- **`Syntax.lean` / `Sugar.lean`:** Structured statements (`skip`, `seq`, `setVar`, `alloc`, `load`,
  `store`, `lenOf`, `ifThenElse`, `whileLoop`, `call` with arbitrary recursion and multiple return
  values, `withArena` for O(1) scoped bulk deallocation, `readIn`, `writeOut`) and readable notations.
- **`Semantics.lean`:** Deterministic big-step semantics `Exec procs W s st₀ st₁ k` over scoped
  `Env := Var → ℕ`, CompCert-style block heap `FullHeap := List (Array ℕ)`, abstract `inStream` /
  `outStream : List ℕ`, and ambient integer cap `W`. Proves `Exec.heapWords_le` and
  `Exec.outStream_le` (all runtime memory and output sizes are automatically `O(k)`).
- **`CodeCompat.lean`:** Typeclass `WordCodeCompat α` proving exact equivalence between
  `Code α ℕ` and `Code α (BitVec w)` (3-word packets `[1, BitVec.ofNat w n, 0]`) for `ℕ`, `Prod`,
  `Sigma`, `List`, `α → β`, `Set α`, `SimpleGraph α`, `Digraph α`.
- **`Pass1Frame.lean`:** `AlgoIR.Prog → BlockProg` (uniform call frames + static return dispatch
  table `retTable` supporting unbounded recursion on finite-PC machines).
- **`Pass2Arena.lean`:** `BlockProg → NatProg` (6-lane flat memory without `.mul`/`.div`, O(1)
  `enterArena`/`exitArena` via `heapWords (heap.take m)`, input stream reading, output flushing).
- **`NatRAM.lean`:** `NatProg → tdWordRAM ops` (downward memory map with O(1) prologue/epilogue
  backing up cells `0..19` using the guaranteed `TDAlgorithm` header `(1, w, 0)`).
- **`Compile.lean`:** Single-theorem boundary exports:
  - `AlgoIR.solvableWithin_of_exec` (targeting `tdWordRAM [.less, .add, .sub, .mul, .div]`)
  - `AlgoIR.solvableWithin_of_exec_noMulDiv` (targeting `tdWordRAM [.less, .add, .sub]`)

**Important consequence for Layers 2–4:** Layer 2 ONLY targets `AlgoIR.Exec` (`IR/Semantics.lean`).
Layers 2, 3, and 4 NEVER import `BlockMach`, `NatRAM`, `TDWordRAM`, or `BitVec` (only `IR/Compile.lean`
is invoked once at the very end to turn a verified `Triple` into `tdWordRAM.SolvableWithin`).

---

## 3. Layer 2: Separation Logic with Time Credits (`Formalgo/Lib/Sep/`)

### Prior Art & Inspiration
- **CFML 2.0** (Charguéraud, *Separation Logic for Sequential Programs*, ICFP/JFP) — big-step
  separation logic with time credits (`$ n`), characteristic formulae, and internalized amortized
  potentials inside representation predicates.
- **Iris-Time / Time Credits** (Mével–Jourdan–Pottier, ESOP 2019; Atkey 2011) — treating time
  credits `$ c` as a first-class substructural resource in `HProp` so the Frame Rule preserves both
  heap disjointness AND time budgets simultaneously.
- **Isabelle/Imperative HOL with Time** (Haslbeck–Nipkow, ITP 2018) — big-step separation logic
  tailored to verified complexity of imperative algorithms.
- **Lean 4 `Std.Do` / `mvcgen`** — Lean 4's native weakest-precondition / stateful predicate
  framework (`SPred`, `PostCond`, `mvcgen` tactic).
- **Diaframe** (Mulder–Krebbers–Geuvers, PLDI 2022) — goal-directed entailment and automatic frame
  matching for separation logic.

### 3.1 Core Semantic Model (`Sep/HProp.lean`)

Because `AlgoIR`'s concrete heap is a CompCert-style `FullHeap := List (Array ℕ)`, a **partial
heap** is simply a finite partial map from `BlockId` (`ℕ`) to `Array ℕ`:

```lean
/-- Partial block heap: ownership of a disjoint subset of allocated blocks. -/
abbrev PartialHeap := Finmap (fun _ : BlockId => Array ℕ)
-- (Or `BlockId → Option (Array ℕ)` with finiteness/support, avoiding heavy `Finmap` overhead:
--  a simple `structure PHeap where dom : BlockId → Option (Array ℕ)` works cleanly with
--  `Disjoint h₁ h₂ := ∀ b, h₁ b = none ∨ h₂ b = none` and `union h₁ h₂ b := h₁ b <|> h₂ b`!)
```

> **Implementation Tip:** A plain function `PHeap := BlockId → Option (Array ℕ)` with
> `PHeap.Disjoint h₁ h₂ := ∀ b, h₁ b = none ∨ h₂ b = none` and `PHeap.union h₁ h₂ b := h₁ b <|> h₂ b`
> is dramatically faster in Lean 4's kernel and simplifier than `Finmap` or `Std.HashMap`, and gives
> instant `funext` + `cases` proofs for associativity/commutativity of `∗`!

We package the substructural state into a single resource monoid:

```lean
/-- Substructural resource owned by a separation-logic assertion:
- `heap`: disjoint block ownership
- `credits`: owned time credits (additive in `ℕ`)
- `inS` / `outS`: optional exclusive ownership of the I/O streams (`Option (List ℕ)` so
  subroutines that do NOT touch I/O simply frame out I/O ownership!) -/
structure SepRes where
  heap : PHeap
  credits : ℕ
  inOwn : Option (List ℕ)
  outOwn : Option (List ℕ)

/-- Separation-logic assertion over `SepRes`. -/
def HProp : Type := SepRes → Prop
```

**Core Connectives & Points-To Assertions:**

```lean
def HProp.emp : HProp := fun r =>
  r.heap = PHeap.empty ∧ r.credits = 0 ∧ r.inOwn = none ∧ r.outOwn = none

def HProp.pure (P : Prop) : HProp := fun r => P ∧ HProp.emp r       -- notation: ⌜P⌝
def HProp.star (P Q : HProp) : HProp := fun r =>                    -- notation: P ∗ Q
  ∃ r₁ r₂, SepRes.Split r r₁ r₂ ∧ P r₁ ∧ Q r₂
def HProp.wand (P Q : HProp) : HProp := fun r =>                    -- notation: P -∗ Q
  ∀ r₁ r₂, SepRes.Split r₂ r r₁ → P r₁ → Q r₂
def HProp.exists (P : α → HProp) : HProp := fun r => ∃ x, P x r     -- notation: ∃* x, P x
def HProp.credits (c : ℕ) : HProp := fun r =>                       -- notation: $ c
  r.heap = PHeap.empty ∧ r.credits = c ∧ r.inOwn = none ∧ r.outOwn = none
def HProp.blockPts (b : BlockId) (a : Array ℕ) : HProp := fun r =>  -- notation: b ↦ₐ a
  r.heap = PHeap.singleton b a ∧ r.credits = 0 ∧ r.inOwn = none ∧ r.outOwn = none
def HProp.inStream (xs : List ℕ) : HProp := fun r =>                -- notation: InS xs
  r.heap = PHeap.empty ∧ r.credits = 0 ∧ r.inOwn = some xs ∧ r.outOwn = none
def HProp.outStream (ys : List ℕ) : HProp := fun r =>               -- notation: OutS ys
  r.heap = PHeap.empty ∧ r.credits = 0 ∧ r.inOwn = none ∧ r.outOwn = some ys
def HProp.entails (P Q : HProp) : Prop := ∀ r, P r → Q r            -- notation: P ⊢ Q
```

**Key Algebraic Laws (all 3–5 line proofs):**
- `(HProp, ∗, emp)` is a commutative monoid up to logical equivalence (`⊢` / `⊣⊢`).
- **Credit Splitting/Merging:** `$ (a + b) ⊣⊢ $ a ∗ $ b`, `$ 0 ⊣⊢ emp`.
- **Affine Time Credits (optional weakening):** Define `HProp.entailsAff` or include `True` (`⊤`)
  in postconditions (or `$ c ⊢ ⊤`) so leftover credits can be discarded cleanly; keeping `$ c` linear
  in `HProp` and allowing leftover credits in `Triple`'s postcondition (`Q ∗ $ leftover`) is the
  cleanest CFML 2.0 convention!

### 3.2 `Triple` & Frame Rule (`Sep/Triple.lean`)

Notice a crucial subtlety of `AlgoIR`: `Exec procs W s st₀ st₁ k` has an ambient value cap `W` and
scoped local variables `env : Env`. To make `Triple` both completely sound and ergonomic:

```lean
/-- Embed a concrete `FullHeap` as a `PHeap` (`b ↦ heap[b]?`). -/
def FullHeap.toPHeap (h : FullHeap) : PHeap := fun b => h[b]?

/-- Separation-logic specification for an `AlgoIR` statement `s` under procedure table `procs`
and ambient word cap `W`, starting in local environment `env`.

Informally: if the initial state satisfies `P ∗ F` (with `r.credits` time credits), then `s`
terminates in some `k ≤ r.credits` steps in a state `(env₁, st₁)` satisfying `Q env₁ ∗ F ∗ $ (r.credits - k)`
(with `F` framed unchanged, and all freshly allocated blocks beyond the initial heap accounted for). -/
def Triple (procs : List Proc) (W : ℕ) (env : Env) (P : HProp) (s : Stmt)
    (Q : Env → HProp) : Prop :=
  ∀ (st₀ : State) (F : HProp) (rP rF : SepRes),
    st₀.env = env →
    SepRes.MatchesState (SepRes.combine rP rF) st₀ →
    P rP → F rF →
    ∃ (st₁ : State) (k : ℕ) (rQ : SepRes),
      Exec procs W s st₀ st₁ k ∧
      k ≤ rP.credits ∧
      SepRes.Disjoint rQ rF ∧
      SepRes.MatchesState (SepRes.combine rQ rF) st₁ ∧
      Q st₁.env rQ ∧
      rQ.credits + k ≤ rP.credits  -- leftover credits preserved!
```

> **Why bake the frame `F` directly into `Triple` (Baker-Finch / Birkedal–Yang / CFML 2.0 style)?**
> 1. The **Frame Rule** (`Triple P s Q → Triple (P ∗ R) s (fun env => Q env ∗ R)`) becomes a
>    3-line proof by associativity of `SepRes.combine`!
> 2. **Allocation (`alloc`)** automatically picks a fresh `BlockId = st₀.heap.length` that is
>    guaranteed disjoint from `rF.heap` because `rF.heap ⊆ st₀.heap.toPHeap`!
> 3. **Subroutine calls (`call`)** only depend on the blocks in their own `P`, never on `F`!

**Handling `withArena` Cleanly (Arena-Scoped Frame Rule):**
In `AlgoIR`, `withArena body` truncates `heap := heap.take st₀.heap.length` on exit. That means:
- Any block owned in `F` (which existed *before* `withArena`) has `b < st₀.heap.length` and is
  **100% preserved** by `heap.take st₀.heap.length`!
- Any temporary block allocated *inside* `body` has `b ≥ st₀.heap.length` and is **automatically
  reclaimed** on exit!
- Therefore `withArena` gets a super clean **Garbage-Collecting Frame Rule**:
  ```lean
  theorem triple_withArena {P : HProp} {Q : Env → HProp} {body : Stmt}
      (hBody : Triple procs W env P body (fun env₁ => Q env₁ ∗ HProp.anyHeap)) :
      Triple procs W env (P ∗ $ 1) (.withArena body) Q
  ```
  Wait: `HProp.anyHeap` only absorbs blocks allocated *during* `body` (i.e., `b ≥ st₀.heap.length`),
  which we guarantee cleanly if `P` owns the pre-existing blocks and `Q` asserts ownership only of
  blocks in `P` (or by recording a `domLt` predicate: every block in `Q` is `< st₀.heap.length`).
  Practically, this means a subroutine using `withArena` can allocate arbitrary scratch arrays
  (BFS queues, visited tables, temporary buckets) and **completely drop them** at the end of the
  `withArena` block without manually freeing anything!

### 3.3 Procedure Specifications & Recursion (`Sep/ProcSpec.lean`)

To support mutually recursive and arbitrarily nested procedures without unfolding bodies:

```lean
/-- Specification of procedure `fn` (independent of caller's frame and caller's locals!). -/
def ProcSpec (procs : List Proc) (W : ℕ) (fn : ProcId)
    (Pre : List ℕ → HProp) (Post : List ℕ → List ℕ → HProp) : Prop :=
  ∃ pr, procs[fn]? = some pr ∧
    ∀ args, args.length = pr.params.length →
      Triple procs W (Env.empty.setMany pr.params args) (Pre args) pr.body
        (fun env₁ => Post args (pr.returns.map env₁))
```

- **Call Rule:** `ProcSpec procs W fn Pre Post` immediately gives `Triple` for
  `.call rets fn argExprs` costing `1 + argEvalCost`, updating ONLY `rets` in the caller's `env`!
- **Recursive Procedures:** Prove `∀ n, P n → ProcSpec ...` by strong induction on a well-founded
  measure `n` (e.g., subtree size, recursion depth, remaining edge count) — completely standard in
  big-step separation logic (no step-indexing or later modality `▷` needed because `AlgoIR` is
  deterministic and total/terminating!).

### 3.4 Soundness Bridge to Layer 1 (`Sep/Bridge.lean`)

One single theorem connects Layer 2 to `IR/Compile.lean` and `Formalgo.tdWordRAM`:

```lean
theorem solvableWithin_of_triple
    {Input Output : Type*} [Code Input ℕ] [Code Output ℕ]
    [∀ w, Code Input (BitVec w)] [∀ w, Code Output (BitVec w)]
    [WordCodeCompat Input] [WordCodeCompat Output]
    (prog : Prog) (hwf : prog.wf)
    (spec : IOSpec Input Output)
    (W_of : Input → ℕ) (T_of : Input → ℕ)
    (hPoly : ∃ C d, ∀ x, W_of x + T_of x ≤ C * (inputCodeBound x + 2) ^ d)
    (hTriple : ∀ x,
      Triple prog.procs (W_of x) Env.empty
        (InS (Code.encode (Value := ℕ) x) ∗ OutS [] ∗ $ (T_of x))
        prog.main
        (fun _ => ∃* y, ⌜spec x y⌝ ∗ InS [] ∗ OutS (Code.encode (Value := ℕ) y) ∗ ⊤)) :
    ∃ C, (tdWordRAM [.less, .add, .sub, .mul, .div]).SolvableWithin spec
      (fun x => C * (T_of x + (Code.encode (Value := ℕ) x).length + 1))
```

(Plus the matching `_noMulDiv` variant targeting `tdWordRAM [.less, .add, .sub]` when
`prog.usesMulDiv = false`!)

### 3.5 Proof Automation (`Sep/Tactics.lean`)

Without automation, separation logic proofs drown in AC rewriting of `∗`. Layer 2 should provide
three focused, predictable tactics (no black-box slowness):

1. **Characteristic Formulae / `wp` (`Sep/WP.lean`)**:
   Define weakest-precondition `wp procs W env s Q : HProp` (the weakest `P` such that
   `Triple procs W env P s Q`) and prove syntax-directed `wp` lemmas for every `Stmt` constructor.
   This makes proofs flow **forward or backward linearly** through `s₁ ;; s₂ ;; s₃` just like
   CFML 2.0's `xstep`/`xapp` and Lean 4's `mvcgen`!
   - Crucial: `whileLoop` gets a clean invariant rule:
     ```lean
     theorem wp_while {Inv : Env → HProp} {c : Expr} {body : Stmt}
         (hStep : ∀ env, Inv env ⊢
           ∃* v, ⌜evalExpr W env c = some v⌝ ∗
             if v = 0 then Q env
             else wp procs W env body Inv) ...
     ```
     (where termination is guaranteed automatically by the finite credits `$ c` inside `Inv`, since
     every loop iteration consumes at least `$ 1`! **Time credits subsume termination measures for
     free** — a huge win from CFML 2.0 / Iris-Time!)
2. **`hframe` (AC Frame Canceler):**
   Flatten `P₁ ∗ P₂ ∗ ... ∗ Pₙ ⊢ Q₁ ∗ Q₂ ∗ ... ∗ Qₘ` into lists of atoms, match identical atoms
   (including `b ↦ₐ a` with matching `b`), collect all `$ cᵢ` on both sides into a single numeric
   inequality `∑ c_R ≤ ∑ c_L` discharged by `omega`/`linarith`, and leave only the genuine
   mathematical residual!
3. **`hstep` / `hcall`:**
   Applies the next `wp` rule for the head `Stmt`, evaluates pure `Expr`s via `simp [evalExpr, Env.set]`,
   and invokes `hframe` to discharge the memory/credit side-conditions automatically.

---

## 4. Layer 3: Stepwise Refinement & Asymptotic Algebra (`Refine/` & `Asymptotics/`)

### Prior Art & Inspiration
- **Isabelle `NREST` & `Sepref` with Time** (Lammich 2019; Haslbeck–Lammich, ITP 2019 / J. Autom.
  Reason. 2022) — the gold standard for separating high-level algorithm proofs (on Mathlib/HOL sets,
  graphs, real-valued potentials) from low-level imperative implementations, while tracking exact
  asymptotic complexity through refinement.
- **Isabelle `Landau_Symbols`** (Eberl, AFP) — algebraic `O(·)` / `Θ(·)` simplification rules.
- **Fiat / Bedrock2** (Delaware et al. / Erbsen et al.) — nondeterministic specification monad +
  refinement into imperative code.

### 4.1 The Cost-Aware Nondeterministic Specification Monad (`Refine/CostM.lean`)

Complex algorithms (like FTRL with approximate argmin, Dinic's blocking flow, or expander
decomposition) have **nondeterministic** abstract steps ("pick *any* vertex in the worklist",
"compute *any* `(1 + ε)`-approximate min-ratio cycle", "find *any* sparse cut or expander embedding").
Modeling these as deterministic pure functions forces premature overspecification!

Instead, define `CostM α` (adapted from Isabelle's `NREST`):

```lean
/-- A cost-aware nondeterministic computation returning `α`.
`m.spec a c` means "it is permissible for `m` to return `a` using at most `c` abstract steps"
(or dual WP form: `CostM α := (α → ℕ → Prop) → Prop`, i.e., a monotone predicate transformer!). -/
structure CostM (α : Type*) where
  wp : (α → ℕ → Prop) → Prop
  mono : ∀ {P Q}, (∀ a c, P a c → Q a c) → wp P → wp Q
```

> **Why the Predicate-Transformer (`wp`) Representation of `CostM`?**
> 1. `pure a`: `fun P => P a 0`
> 2. `consume t`: `fun P => P () t`
> 3. `bind m f`: `fun P => m.wp (fun a c₁ => (f a).wp (fun b c₂ => P b (c₁ + c₂)))`
> 4. **Angelic/Demonic Nondeterminism (`choose S cost`):**
>    `choose (S : α → Prop) (t : α → ℕ) : CostM α := ⟨fun P => (∃ a, S a) ∧ ∀ a, S a → P a (t a)⟩`
>    Look how clean that is: the abstract algorithm only assumes *some* valid `a` satisfying `S a`
>    exists, and proves correctness for *whichever* `a` the implementation returns!
> 5. **Refinement (`m₁ ≤ m₂`):** Simply pointwise implication `∀ P, m₂.wp P → m₁.wp P`!
>    - `m₁` refines `m₂` iff `m₁` is *more deterministic* and *at least as fast* (or within a
>      constant factor)!
>    - `bind`, `if`, `whileM`, and `choose` are all **monotone** in `≤`!
> 6. **Zero dependence on `AlgoIR` or `Sep`!** Mathematicians/agents prove:
>    - `algo_correct : (abstractMaxFlow G).wp (fun f c => IsMaxFlow G f ∧ c ≤ T G)`
>    entirely in pure Mathlib!

### 4.2 Data-Structure & Imperative Refinement (`Refine/Refines.lean`)

Connect `CostM α` to Layer 2 `Triple` via **representation relations** (potentially carrying
internalized amortized potential!):

```lean
/-- Representation predicate relating abstract value `a : α` to concrete handle/value `v : ℕ`
(or tuple of handles) on the `AlgoIR` heap, possibly bundling amortized potential `$ Φ a`. -/
abbrev Rep (α : Type*) := α → ℕ → HProp

/-- Imperative statement `s` refines abstract computation `m : CostM α` with constant
time-scaling factor `K` (and additive overhead `B`), under input/output representations. -/
def Refines (procs : List Proc) (W : ℕ) (K B : ℕ)
    (env : Env) (Pre : HProp) (m : CostM α) (s : Stmt) (Post : α → Env → HProp) : Prop :=
  ∀ T, m.wp (fun a c => c ≤ T) →
    Triple procs W env (Pre ∗ $ (K * T + B)) s
      (fun env₁ => ∃* a, ⌜m.allows a⌝ ∗ Post a env₁)
```

*(More cleanly: bundle the postcondition directly so `Refines` transfers ANY abstract postcondition
`P : α → Prop` proved about `m` straight into `Triple`!)*:

```lean
def Refines (procs : List Proc) (W : ℕ) (K B : ℕ)
    (env : Env) (Pre : HProp) (m : CostM α) (s : Stmt) (Post : α → Env → HProp) : Prop :=
  ∀ (Φ : α → Prop) (T : ℕ),
    m.wp (fun a c => Φ a ∧ c ≤ T) →
    Triple procs W env (Pre ∗ $ (K * T + B)) s
      (fun env₁ => ∃* a, ⌜Φ a⌝ ∗ Post a env₁)
```

**Why Existential Scaling (`∃ K B, Refines ... K B ...`) Changes Everything:**
- Define `RefinesO procs W env Pre m s Post := ∃ K B, Refines procs W K B env Pre m s Post` (where
  `K, B` depend ONLY on the program/module, NEVER on the input!).
- Now `RefinesO` is **closed under sequential composition, branching, loops, and procedure calls**
  with ZERO manual arithmetic on concrete constants!
- Specifically, if `s₁` refines `m₁` with `(K₁, B₁)` and `s₂` refines `m₂` with `(K₂, B₂)`, then
  `s₁ ;; s₂` refines `m₁ >>= m₂` with `(max K₁ K₂, B₁ + B₂)` — handled automatically by a 1-line
  composition lemma!
- For loops: if the loop body refines one abstract iteration with `(K, 0)` (charging at least `1`
  abstract step per iteration so `B` is absorbed into `K * 1`!), then `whileLoop` refines `whileM`
  with `(K + c_cond, c_cond)`!

### 4.3 Asymptotic Complexity Algebra (`Formalgo/Lib/Asymptotics/`)

Built over Mathlib's `Asymptotics.IsBigO` (for `ℕ → ℕ` / `Input → ℕ` functions) with clean
algorithm-oriented definitions:

```lean
/-- `f` is bounded by `O(g)` up to multiplicative constant (for all inputs, not just eventually,
which directly matches `TDMachine.SolvableWithin`!). -/
def DominatedBy {ι : Type*} (f g : ι → ℕ) : Prop :=
  ∃ C, ∀ x, f x ≤ C * (g x + 1)

/-- Standard complexity classes over an input size metric `size : Input → ℕ`. -/
def AlmostLinear (f m : Input → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, (f x : ℝ) ≤ C * ((m x + 2 : ℕ) : ℝ) ^ (1 + ε)

def NearLinear (f m : Input → ℕ) : Prop :=
  ∃ (C k : ℕ), ∀ x, f x ≤ C * (m x + 2) * (Nat.log 2 (m x + 2) + 1) ^ k
```

**Algebraic Closure Lemmas (`Asymptotics/Landau.lean`):**
- Reflexivity, transitivity, sum (`O(f) + O(g) = O(f + g)`), product (`O(f) · O(g) = O(f · g)`),
  constant absorption (`c * O(f) = O(f)`), `max` (`max(f, g) ≤ f + g`), `NearLinear → AlmostLinear`,
  `AlmostLinear` closure under `· (log m)^k` and finite sums.
- **Bridge to Formalgo:**
  `solvableWithin_of_refinesO`: combines `RefinesO` + `solvableWithin_of_triple` + `DominatedBy`
  so an algorithm theorem concludes directly with:
  ```lean
  ∃ T, NearLinear T edgeCount ∧ (tdWordRAM ops).SolvableWithin MaxFlowSpec T
  ```
  (or `AlmostLinear T edgeCount`) with **zero** explicit step constants anywhere in the proof!

---

## 5. Layer 4: Verified Tape Codecs & Standard Data Structures (`Codec/` & `Std/`)

### 5.1 Verified Tape Codecs (`Formalgo/Lib/Codec/`)

Because `Formalgo/Core/Code/` fixes canonical tape encodings (e.g., `Digraph` encoded via
`Code.encode` in `Core/Code/Graph.lean`), every algorithm must decode its input from `inStream` into
an efficient heap representation and encode its output to `outStream`. Doing this ad-hoc per
algorithm wastes hundreds of lines.

Layer 4 standardizes this with two composable interfaces:

```lean
/-- A verified `AlgoIR` decoder reading `Code.encode (Value := ℕ) a` from `inStream`
into heap representation `R a handle` in `T_dec a` steps. -/
structure ReadCodec (α : Type*) [Code α ℕ] (R : Rep α) where
  proc : Proc
  time : α → ℕ
  spec : ∀ procs W, proc ∈ procs → ... →
    ProcSpec procs W fn
      (fun _ => ∃* a rest, InS (Code.encode (Value := ℕ) a ++ rest) ∗ $ (time a))
      (fun _ rets => ∃* h, R a h ∗ InS rest)

/-- A verified `AlgoIR` encoder writing `R b handle` to `outStream` as `Code.encode (Value := ℕ) b`. -/
structure WriteCodec (β : Type*) [Code β ℕ] (R : Rep β) where ...
```

**Priority Codecs to Build:**
1. **`Codec/Prim.lean`:** `ℕ`, `Prod α β` (sequential composition), `List α` (decodes length `n` +
   `n` elements into a `Vec` or `Array` block in `O(n)`).
2. **`Codec/Graph.lean`:** Decodes Formalgo's `Digraph`/`SimpleGraph` (and weighted graphs
   `Digraph × (Edge → ℕ)`) into a **Compressed Sparse Row (CSR)** representation in `O(|V| + |E|)`
   time using 2-pass counting sort (`head[v]`, `to[e]`, `next[e]`, `rev[e]`, `cap[e]`)!
   - Completely shields graph algorithms from `Code.encode` of `Set` / `Fin` / `Digraph`.

### 5.2 Standard Verified Imperative Data Structures (`Formalgo/Lib/Std/`)

Every module in `Formalgo/Lib/Std/` follows a uniform template:
- **Pure abstract type** (Mathlib `List`, `Multiset`, `Finmap`, `Digraph`, `ℚ`/`ℤ`).
- **Opaque representation predicate `Rep h x : HProp`** bundling internal `BlockId`s AND any
  internalized amortized time credits `$ Φ(x)`!
- **Library procedures (`AlgoIR.Proc`)** using only `[.less, .add, .sub]` (no `.mul`/`.div` unless
  explicitly noted).
- **Layer 2 `Triple` / `ProcSpec` lemmas** (each operation has an `O(1)` or `O(log n)` amortized
  credit cost, hiding internal potential changes!).
- **Layer 3 `RefinesO` rules** plugging directly into `CostM` proofs.

| Module | Abstract Model | Concrete `AlgoIR` Layout | Amortized / Worst-Case Cost | Primary Use Cases |
|---|---|---|---|---|
| `Std/Vec.lean` | `List ℕ` | 1 header block `[dataBlk, len, cap]` + backing array (2× growth) | `push`: `O(1)` amort. (potential `2*len - cap`), `get`/`set`/`pop`/`len`: `O(1)` | Dynamic lists, stacks, adjacency lists |
| `Std/Queue.lean` | `List ℕ` (FIFO) | Ring buffer `[dataBlk, head, tail, cap]` | `enqueue`/`dequeue`: `O(1)` worst-case (or amort. growing) | BFS, Dinic level graph, worklists |
| `Std/IntrusiveDLL.lean` | `Fin n` doubly-linked list / buckets | Preallocated `prev[n]`, `next[n]`, `inList[n]` arrays | `insert`/`remove`/`move`: `O(1)` worst-case | Push-relabel active buckets, Dial's queue, expander pruning |
| `Std/UnionFind.lean` | `Setoid (Fin n)` / partition | `parent[n]`, `rank[n]` arrays | `find`/`union`: `O(log n)` (or `O(α(n))`) amort. | Kruskal, contraction, dynamic connectivity |
| `Std/BinHeap.lean` | `Fin n → Option ℕ` priority map | `heap[n]`, `key[n]`, `pos[n]` arrays | `push`/`popMin`/`decreaseKey`: `O(log n)` worst-case | Dijkstra, min-cost flow potentials, Prim |
| `Std/CSRGraph.lean` | Weighted/residual `Digraph` | `head[n]`, `to[2m]`, `next[2m]`, `cap[2m]`, `flow[2m]` (`rev(e) = e ⊕ 1` or paired `2e, 2e+1`) | Edge iteration: `O(deg(v))`, reverse edge lookup & augment: `O(1)` | Max flow, min-cost flow, BFS/DFS, cut-matching |
| `Std/FixedPoint.lean` | Scaled `ℤ` / `ℚ` (`x / 2^B` or `x / D`) | Sign-magnitude or offset-binary `ℕ` in `[0, W)` | `add`/`sub`/`cmp`: `O(1)`, `mul`/`div`: `O(1)` (with `mul`/`div` ops) | FTRL, IPM, multiplicative weights, electrical flows |

> **Why `IntrusiveDLL` and `FixedPoint` Matter for Almost-Linear Max Flow:**
> - Almost every modern graph algorithm (expander pruning, link-cut / dynamic trees, bucketed
>   shortest paths, Push-Relabel) relies on `O(1)` deletion from lists — `IntrusiveDLL` gives this
>   cleanly over fixed `ℕ` index arrays with ZERO pointer aliasing!
> - Modern FTRL / IPM max-flow proofs reason in `ℝ` or `ℚ`, while `AlgoIR` operates on bounded `ℕ`.
>   `Std/FixedPoint` provides a reusable refinement relation `RepFixed B (q : ℚ) (n : ℕ)` proving
>   exact rounding error bounds `|decode(n) - q| ≤ 2^{-B}` once and for all, rather than redoing
>   fixed-point bit arithmetic inside every optimization proof!

---

## 6. What an Algorithm Proof Looks Like With Layers 1–4

To illustrate the target ergonomics, here is how a complete verified algorithm (e.g. unweighted
shortest paths / BFS, or an FTRL outer loop) reads when Layers 1–4 are in place:

```lean
-- 1. Pure Math + Abstract Cost (Layer 3, zero imperative details!)
def bfsAbstract (G : Digraph (Fin n)) (s : Fin n) : CostM (Fin n → ℕ) := do
  -- nondeterministic worklist BFS, charging 1 credit per visited vertex & edge
  ...

theorem bfsAbstract_spec (G : Digraph (Fin n)) (s : Fin n) :
    (bfsAbstract G s).wp (fun dist c =>
      (∀ v, dist v = G.dist s v) ∧ c ≤ n + G.edgeCount + 1) := by
  -- Pure graph theory proof in Mathlib! Zero heap, zero registers, zero BitVec!
  ...

-- 2. Imperative Implementation (Layer 1 Sugar + Layer 4 Std)
def bfsProg : AlgoIR.Prog := ... -- calls Codec.readCSR, Std.Queue, writes dist[]

-- 3. Refinement Proof (Layer 2 Sep + Layer 3 RefinesO — zero BitVec/RAM!)
theorem bfsProg_refines (G : Digraph (Fin n)) (s : Fin n) :
    RefinesO bfsProg.procs (W_of G) Env.empty
      (InS (Code.encode (G, s)) ∗ OutS [])
      (bfsAbstract G s)
      bfsProg.main
      (fun dist _ => InS [] ∗ OutS (Code.encode dist)) := by
  hstep  -- decodes (G, s) into CSRGraph handle via Codec.readCSR
  hstep  -- allocates dist[] and Queue via Std.Queue.new
  ...    -- loop invariant transfers bfsAbstract's invariant + frames CSRGraph automatically!
  hstep  -- writes dist[] via Codec.writeArray

-- 4. One-Line Machine-Level Theorem (Layer 1 Compile + Layer 3 Asymptotics)
theorem bfs_linear_time :
    ∃ C, (tdWordRAM [.less, .add, .sub]).SolvableWithin BFSSpec
      (fun inp => C * (inp.1.vertexCount + inp.1.edgeCount + 1)) :=
  solvableWithin_of_refinesO_noMulDiv bfsProg bfsProg_wf bfsProg_noMulDiv
    bfsAbstract_spec bfsProg_refines ...
```

Notice what **never appears** in the algorithm file:
- Zero `BitVec`, zero `WordRAM.liftInstruction`, zero `TDAlgorithm.scale`, zero `Tape.read/write`.
- Zero manual frame-preservation proofs for unchanged arrays (`CSRGraph` is framed automatically).
- Zero concrete compiler step constants (`C` is existential and absorbed by `RefinesO` + `Compile`).
- Zero re-proving of `Code.encode`/`Code.decode` bit packing.

---

## 7. Recommended Implementation Roadmap for Layers 2–4

Each milestone is independently testable and immediately useful on its own:

1. **Milestone 2A (`Sep/HProp.lean`, `Sep/Triple.lean`, `Sep/WP.lean`):**
   Core `PHeap`, `SepRes`, `HProp`, `∗`, `$`, `↦ₐ`, `InS`/`OutS`, `Triple`, Frame Rule, `withArena`
   rule, `wp` calculus for all `AlgoIR.Stmt` constructors. *(~600–800 lines)*
2. **Milestone 2B (`Sep/ProcSpec.lean`, `Sep/Bridge.lean`, `Sep/Tactics.lean`):**
   Procedure specs + recursion induction principle, `solvableWithin_of_triple` bridge to
   `IR/Compile.lean`, and `hframe`/`hstep` tactics. Verify with an end-to-end recursive algorithm
   (e.g., mergesort or DFS) on `tdWordRAM`. *(~500–700 lines)*
3. **Milestone 3 (`Refine/CostM.lean`, `Refine/Refines.lean`, `Asymptotics/Landau.lean`):**
   `CostM` predicate-transformer monad, `Refines`/`RefinesO` composition rules, `DominatedBy` /
   `NearLinear` / `AlmostLinear` algebra, and `solvableWithin_of_refinesO`. *(~500–700 lines)*
4. **Milestone 4A (`Codec/Prim.lean`, `Codec/Graph.lean`, `Std/Vec.lean`, `Std/Queue.lean`, `Std/CSRGraph.lean`):**
   Linear-time verified CSR graph decoder + `Vec` + `Queue` + `CSRGraph`, validated by a complete
   ~100-line proof of linear-time BFS/DFS on `tdWordRAM [.less, .add, .sub]`. *(~1200–1500 lines)*
5. **Milestone 4B (`Std/IntrusiveDLL.lean`, `Std/BinHeap.lean`, `Std/UnionFind.lean`, `Std/FixedPoint.lean`):**
   Remaining data structures needed for Dijkstra, Dinic, Push-Relabel, Expander Decomposition, and
   FTRL/IPM max flow. *(~1500–2000 lines)*
