import Formalgo.Core.TDWordRAM
import MachineKit.Certificate
import BlockFlow.Applications.Circuit.Flow
import BlockFlow.Applications.Energy
import BlockFlow.Applications.Scaling.Search.Optimum
import BlockFlow.Block.Certificate
import BlockFlow.Ipm.Certificate

set_option linter.all false

/-! # Block-convex flow on the word RAM: public statements

The statements follow `Formalgo.Algorithms.MaxFlow.Statement`. For each
risk exponent, one program and its budgets are fixed before the input.
Each trial reads an input, including its cost data, and a prescribed number
of bits. It returns a correct answer, or flag `0` on a bit string in an
exceptional set.

**Numbers.** An input has one positive denominator `U`. Every real datum is
`j / U` for an integer `j` with `|j| ≤ U²`. The accuracy is `ε = eps / U`
with `1 ≤ eps ≤ U`. The starting cost is at most `U` (a premise, never
tested by the program). Outputs are signed numerators over one common
denominator chosen by the program.

**Scale.** `R = 2 · max N D`, where `N` bounds the graph, the number of
blocks, `U` and the size of one cost description, and `D` is the degree
of the costs. Words have `O(log R)` bits. Failure probability is at most
`R⁻ᵃ`.

**Time.** `(n + m·k²(k² + T) + K(1 + T)) · D · (√(U/eps) + 1)` times a
power of `log R`. Here `k` is the largest number of groups in a block and
`T` the arithmetic work of one cost query.

The public results are the `Prop`-valued `TCirc`, `TLin`, `TQuad`, `TPow`
and `THigh`. Each input carries its own cost data.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.Word

open BlockFlow BlockFlow.Applications BlockFlow.Ipm

/-! ## Trials, outputs and budgets -/

/-- What a family of public inputs supplies: an injective encoding into
tables of naturals, one inhabitant, the scale `R` and the size factor. -/
class PublicInput (α : Type) where
  encode : α → List (List (List ℕ))
  injective : Function.Injective encode
  witness : α
  R : α → ℕ
  size : α → ℕ

/-- An input together with a fixed number of bits. -/
structure Trial (α : Type) (r : α → ℕ) where
  input : α
  bits : Fin (r input) → Fin 2

def Trial.data {α} [PublicInput α] {r : α → ℕ} (t : Trial α r) :=
  (PublicInput.encode t.input, (List.ofFn t.bits).map Fin.val)

theorem Trial.data_injective {α} [PublicInput α] {r : α → ℕ} :
    Function.Injective (Trial.data (α := α) (r := r)) := by
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  obtain ⟨he, hb⟩ := Prod.mk.inj h
  cases PublicInput.injective he
  have eq : b = c := List.ofFn_injective (List.map_injective_iff.mpr Fin.val_injective hb)
  cases eq
  rfl

noncomputable instance {α} [PublicInput α] {r : α → ℕ} {V : Type*} [Code ℕ V] :
    Code (Trial α r) V :=
  letI : Nonempty (Trial α r) := ⟨⟨PublicInput.witness, fun _ => 0⟩⟩
  Code.ofInj Trial.data Trial.data_injective

/-- Flag, common denominator, edge flows and vertex prices in input order.
A signed numerator is a pair `(positive, negative)`. -/
abbrev Output := ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The number represented by a signed numerator over `S`. -/
noncomputable def readNumber (S : ℕ) (a : ℕ × ℕ) : ℝ := ((a.1 : ℝ) - a.2) / S

noncomputable def Output.flow {m : ℕ} (y : Output) : Fin m → ℝ :=
  fun e => readNumber y.2.1 (y.2.2.1.getD e.val (0, 0))

noncomputable def Output.price {n : ℕ} (y : Output) : Fin n → ℝ :=
  fun v => readNumber y.2.1 (y.2.2.2.getD v.val (0, 0))

/-- Flag `1` always requires a correct answer. Flag `0` is allowed only on
an exceptional bit string. All other flags are invalid. -/
def outcome {α} (r : α → ℕ) (accepts : α → Output → Prop) (bad : Trial α r → Prop) :
    IOSpec (Trial α r) Output where
  valid t y := (y.1 = 1 ∧ accepts t.input y) ∨ (y.1 = 0 ∧ bad t)

/-- Fraction of all length-`r x` bit strings designated exceptional. -/
noncomputable def failureProbability {α} {r : α → ℕ} (bad : Trial α r → Prop) (x : α) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => bad ⟨x, b⟩)).card : ℚ) / 2 ^ r x

/-- Constants of a budget, chosen before the input. -/
structure Budget where
  factor : ℕ
  degree : ℕ

/-- The logarithm of the public scale. -/
def logScale {α} [PublicInput α] (x : α) : ℕ := Nat.clog 2 (PublicInput.R x) + 1

def Budget.eval {α} [PublicInput α] (t : Budget) (x : α) : ℕ :=
  t.factor * PublicInput.size x * logScale x ^ t.degree

abbrev operations : List WordRAM.Operation := [.less, .add, .sub, .mul, .div]

abbrev Instruction (w : ℕ) :=
  RAM.Instruction (BitVec w) (BitVec w)
    (RAM.Arithmetic (BitVec w) {op // op ∈ operations})

/-- One portable AlgoIR program solves every input of the family in
near-linear time, rejecting with probability at most `R⁻ᵃ`. -/
def SolvesNearLinear (α : Type) [PublicInput α] (accepts : α → Output → Prop) (a : ℕ) : Prop :=
  ∃ (time bits : Budget) (bad : Trial α bits.eval → Prop)
    (run : List ℕ × List ℕ → Output) (pSol : Formalgo.Lib.IR.Prog)
    (solBudget : List ℕ × List ℕ → ℕ),
    Nonempty (MachineKit.Portable.Certificate pSol ⟨fun z y => y = run z⟩ solBudget) ∧
    (∀ x : α, bits.eval x ≤ time.eval x) ∧
    (∀ x : α, failureProbability bad x ≤ 1 / (PublicInput.R x : ℚ) ^ a) ∧
    (∀ t : Trial α bits.eval,
      let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)
      (y.1 = 1 ∧ accepts t.input y) ∨ (y.1 = 0 ∧ bad t)) ∧
    (∀ t : Trial α bits.eval,
      solBudget (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val) ≤ time.eval t.input)

/-! ## Common network data -/

/-- A transshipment network with numerators over `U`, a strict starting
flow and the accuracy `eps / U`. -/
structure NetData where
  n : ℕ
  m : ℕ
  U : ℕ
  eps : ℕ
  delta : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  lower : Fin m → ℤ
  upper : Fin m → ℤ
  start : Fin m → ℤ
  demand : Fin n → ℤ

namespace NetData
variable (d : NetData)

def graph : Digraph d.n d.m := ⟨d.tail, d.head⟩

/-- The real number with numerator `j`. -/
noncomputable def val (j : ℤ) : ℝ := (j : ℝ) / d.U

noncomputable def ε : ℝ := (d.eps : ℝ) / d.U

/-- Additive accuracy `delta / U`. Since `1 / δ ≤ U ≤ R`, dependence on `1 / δ` is
purely logarithmic through `logScale`. -/
noncomputable def δ : ℝ := (d.delta : ℝ) / d.U

noncomputable def startFlow : Fin d.m → ℝ := fun e => d.val (d.start e)

/-- `|j| ≤ U²`. -/
def Small (j : ℤ) : Prop := j.natAbs ≤ d.U ^ 2

/-- Bounds, flows and demands are signed. -/
structure Valid : Prop where
  eps_pos : 1 ≤ d.eps
  eps_le : d.eps ≤ d.U
  delta_pos : 1 ≤ d.delta
  delta_le : d.delta ≤ d.U
  lower_small : ∀ e, d.Small (d.lower e)
  upper_small : ∀ e, d.Small (d.upper e)
  start_small : ∀ e, d.Small (d.start e)
  demand_small : ∀ v, d.Small (d.demand v)
  interior : ∀ e, d.lower e < d.start e ∧ d.start e < d.upper e
  balance : ∀ v, d.graph.inflow d.start v = d.demand v

variable {d} in
theorem Valid.U_pos (h : d.Valid) : (0 : ℝ) < d.U := by
  exact_mod_cast le_trans h.eps_pos h.eps_le

/-- Bounds and exact demands, for signed data. -/
def Feasible (f : Fin d.m → ℝ) : Prop :=
  (∀ e, d.val (d.lower e) ≤ f e ∧ f e ≤ d.val (d.upper e)) ∧
    ∀ v, d.graph.inflow f v = d.val (d.demand v)

/-- `Partition.problem` without the sign condition on lower bounds. -/
noncomputable def problem (h : d.Valid) {J K : ℕ} (P : Partition d.m J K)
    (C : Fin K → (Fin J → ℝ) → ℝ)
    (locality : ∀ B x y, (∀ j, P.block j = B → x j = y j) → C B x = C B y)
    (nonneg : ∀ B x, x ∈ Nonneg J → 0 ≤ C B x)
    (convex : ∀ B, ConvexOn ℝ (Nonneg J) (C B))
    (cont : ∀ B, ContinuousOn (C B) (Nonneg J)) : BlockInstance where
  n := d.n
  m := d.m
  J := J
  K := K
  G := d.graph
  lower := fun e => d.val (d.lower e)
  upper := fun e => d.val (d.upper e)
  demand := fun v => d.val (d.demand v)
  group := P.group
  coeff := P.coeff
  block := P.block
  cost := C
  lower_lt_upper := fun e => div_lt_div_of_pos_right
    (by exact_mod_cast (h.interior e).1.trans (h.interior e).2) h.U_pos
  coeff_pos := P.pos
  group_nonempty := P.onto
  cost_local := locality
  cost_nonneg := nonneg
  cost_convex := convex
  cost_continuous := cont

def signed (j : ℤ) : List ℕ := [j.toNat, (-j).toNat]

theorem signed_injective : Function.Injective signed := by
  intro a b h
  simp only [signed, List.cons.injEq, and_true] at h
  omega

def edgeRow (e : Fin d.m) : List ℕ :=
  [(d.tail e).val, (d.head e).val] ++ signed (d.lower e) ++ signed (d.upper e) ++
    signed (d.start e)

/-- Header, one row per edge, one row per vertex. -/
def sections : List (List (List ℕ)) :=
  [[[d.n, d.m, d.U, d.eps, d.delta]], List.ofFn d.edgeRow, List.ofFn fun v => signed (d.demand v)]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, U, eps, delta, t, h, l, u, s, b⟩
    ⟨n', m', U', eps', delta', t', h', l', u', s', b'⟩ e
  simp only [sections, List.cons.injEq, and_true] at e
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, he, hb⟩ := e
  have he := List.ofFn_injective he
  have hb := List.ofFn_injective hb
  have row (i : Fin m) := congrFun he i
  simp only [edgeRow, signed, List.cons_append, List.nil_append, List.cons.injEq,
    and_true] at row
  have ht : t = t' := funext fun i => Fin.ext (row i).1
  have hh : h = h' := funext fun i => Fin.ext (row i).2.1
  have hl : l = l' := funext fun i => by have := row i; omega
  have hu : u = u' := funext fun i => by have := row i; omega
  have hs : s = s' := funext fun i => by have := row i; omega
  have hd : b = b' := funext fun i => signed_injective (congrFun hb i)
  subst ht hh hl hu hs hd
  rfl

/-- The smallest valid network: nothing at all, `U = eps = delta = 1`. -/
def empty : NetData :=
  ⟨0, 0, 1, 1, 1, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem empty_valid : empty.Valid :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
    fun e => Fin.elim0 e, fun v => Fin.elim0 v, fun e => Fin.elim0 e, fun v => Fin.elim0 v⟩

end NetData

/-! ## Groups and blocks -/

section Blocks
variable {J K : ℕ} (block : Fin J → Fin K)

def members (B : Fin K) : Finset (Fin J) := Finset.univ.filter fun j => block j = B

/-- The groups of block `B` in increasing order. -/
def member (B : Fin K) : Fin (members block B).card → Fin J :=
  (members block B).orderEmbOfFin rfl

/-- Largest number of groups in a block, at least one. -/
def blockArity : ℕ := max 1 (Finset.univ.sup fun B => (members block B).card)

end Blocks

/-- The common size factor of the running time. `k²(k² + T)` matches Theorem 1.1;
the extracted formula of §8 is ambiguous. -/
def solverSize (n m K k T D U eps : ℕ) : ℕ :=
  (n + m * k ^ 2 * (k ^ 2 + T) + K * (1 + T) + 1) * D * (Nat.sqrt (U / eps) + 1)

/-- The answer is a feasible flow with prices whose dual value certifies it
within `(1 + ε) · dual + δ`. -/
def AcceptsDual (I : BlockInstance) (ε δ : ℝ) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.2.1.length = I.m ∧ y.2.2.2.length = I.n ∧
    I.Feasible y.flow ∧
    I.objective y.flow ≤ (1 + ε) * Certificate.dual I y.price + δ

/-- The answer is a feasible flow competing with every feasible flow.
Prices are not constrained. -/
def AcceptsCompare (d : NetData) (cost : (Fin d.m → ℝ) → ℝ) (ε δ : ℝ) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.2.1.length = d.m ∧ d.Feasible y.flow ∧
    ∀ g, d.Feasible g → cost y.flow ≤ (1 + ε) * cost g + δ

/-! ## Encoding rational circuits -/

/-- Every constant of the circuit is `j / U` with `j ≤ U²`. -/
def GridConstants (U : ℕ) {J : ℕ} : {n : ℕ} → Circuit.DAG J n → Prop
  | _, .empty => True
  | _, .snoc d g => GridConstants U d ∧
      match g with
      | .constant a _ => ∃ j ≤ U ^ 2, a = (j : ℝ) / U
      | _ => True

/-- Operation tag and two operands. A constant stores its numerator. -/
noncomputable def gateRow (U : ℕ) {J n : ℕ} : Circuit.Gate J n → List ℕ
  | .input j => [0, j.val, 0]
  | .constant a _ => [1, ⌊a * U⌋₊, 0]
  | .add i j => [2, i.val, j.val]
  | .mul i j => [3, i.val, j.val]
  | .div i j => [4, i.val, j.val]

noncomputable def gateRows (U : ℕ) {J : ℕ} : {n : ℕ} → Circuit.DAG J n → List (List ℕ)
  | _, .empty => []
  | _, .snoc d g => gateRows U d ++ [gateRow U g]

theorem gateRows_length (U : ℕ) {J : ℕ} {n} (d : Circuit.DAG J n) :
    (gateRows U d).length = n := by
  induction d with
  | empty => rfl
  | snoc d g ih => simp [gateRows, ih]

theorem gateRow_injective {U J n : ℕ} (hU : 0 < U) (g h : Circuit.Gate J n)
    (hg : ∀ a p, g = .constant a p → ∃ j ≤ U ^ 2, a = (j : ℝ) / U)
    (hh : ∀ a p, h = .constant a p → ∃ j ≤ U ^ 2, a = (j : ℝ) / U)
    (e : gateRow U g = gateRow U h) : g = h := by
  have hU' : (U : ℝ) ≠ 0 := by positivity
  cases g with
  | constant a p =>
    cases h with
    | constant b q =>
      obtain ⟨i, _, rfl⟩ := hg a p rfl
      obtain ⟨j, _, rfl⟩ := hh b q rfl
      simp only [gateRow, List.cons.injEq, and_true, true_and] at e
      rw [div_mul_cancel₀ _ hU', div_mul_cancel₀ _ hU', Nat.floor_natCast,
        Nat.floor_natCast] at e
      subst e
      rfl
    | _ => simp [gateRow] at e
  | _ =>
    cases h <;> simp_all [gateRow, Fin.val_inj]

theorem gateRows_injective {U J : ℕ} (hU : 0 < U) {n} (d d' : Circuit.DAG J n)
    (hd : GridConstants U d) (hd' : GridConstants U d')
    (e : gateRows U d = gateRows U d') : d = d' := by
  induction d with
  | empty => cases d'; rfl
  | snoc d g ih =>
    cases d' with
    | snoc d' g' =>
      obtain ⟨e1, e2⟩ := List.append_inj' e (by rfl)
      cases ih d' hd.1 hd'.1 e1
      simp only [List.cons.injEq, and_true] at e2
      have : g = g' := by
        refine gateRow_injective hU g g' ?_ ?_ e2
        · rintro a p rfl; exact hd.2
        · rintro a p rfl; exact hd'.2
      rw [this]

/-- The output vertex, then the gates in topological order. -/
noncomputable def circuitRows (U : ℕ) {J : ℕ} (c : Circuit J) : List (List ℕ) :=
  [c.out.val] :: gateRows U c.dag

theorem circuitRows_injective {U J : ℕ} (hU : 0 < U) (c c' : Circuit J)
    (hc : GridConstants U c.dag) (hc' : GridConstants U c'.dag)
    (e : circuitRows U c = circuitRows U c') : c = c' := by
  obtain ⟨n, d, o⟩ := c
  obtain ⟨n', d', o'⟩ := c'
  simp only [circuitRows, List.cons.injEq, and_true] at e
  obtain ⟨ho, hr⟩ := e
  have hn : n = n' := by
    simpa only [gateRows_length] using congrArg List.length hr
  subst hn
  cases gateRows_injective hU d d' hc hc' hr
  cases Fin.ext ho
  rfl

/-! ## T-circ: rational circuits -/

/-- A network, groups, blocks and one rational circuit per block. Each
circuit reads only its block's loads, is safe at zero and is convex. -/
structure CircData extends NetData where
  J : ℕ
  K : ℕ
  group : Fin m → Fin J
  coeff : Fin m → ℕ
  block : Fin J → Fin K
  cost : ∀ B : Fin K, Circuit.BlockCost block B

namespace CircData
variable (d : CircData)

def size : ℕ := Finset.univ.sup fun B => (d.cost B).circuit.size
/-- Largest formal degree of an output. -/
def degree : ℕ := max 1 (Finset.univ.sup fun B => (d.cost B).circuit.formalDegree)
def N : ℕ := 2 + d.n + d.m + d.K + d.U + d.size
def R : ℕ := 2 * max d.N d.degree

noncomputable def load (f : Fin d.m → ℝ) (j : Fin d.J) : ℝ :=
  ∑ e with d.group e = j, (d.coeff e : ℝ) / d.U * (f e - d.val (d.lower e))

/-- The block values at a flow. -/
noncomputable def values (f : Fin d.m → ℝ) (B : Fin d.K) : ℝ :=
  (d.cost B).circuit.cost (d.load f)

/-- Conditions on the data, without the starting cost. Every stored gate,
used or not, has degree at most the largest output degree. -/
structure Shape : Prop where
  net : d.toNetData.Valid
  onto : Function.Surjective d.group
  coeff_pos : ∀ e, 1 ≤ d.coeff e
  coeff_le : ∀ e, d.coeff e ≤ d.U ^ 2
  constants : ∀ B, GridConstants d.U (d.cost B).circuit.dag
  gates : ∀ B (i : Fin (d.cost B).circuit.size),
    (d.cost B).circuit.dag.degrees[i.val] ≤ d.degree

/-- The premises of the finite variant of Theorem 8.1. -/
structure Valid : Prop extends d.Shape where
  start_cost : ∑ B, d.values d.startFlow B ≤ d.U

noncomputable def partition (h : d.Shape) : Partition d.m d.J d.K where
  group := d.group
  onto := h.onto
  coeff := fun e => (d.coeff e : ℝ) / d.U
  pos := fun e => div_pos (by exact_mod_cast h.coeff_pos e) h.net.U_pos
  block := d.block

noncomputable def problem (h : d.Shape) : BlockInstance :=
  d.toNetData.problem h.net (d.partition h) (fun B => (d.cost B).circuit.cost)
    (fun B _ _ hxy => (d.cost B).local_cost hxy) (fun B _ hx => (d.cost B).nonneg hx)
    (fun B => (d.cost B).convex) (fun B => (d.cost B).continuous)

/-- Network, block header, groups, block labels, then one table per circuit. -/
noncomputable def sections : List (List (List ℕ)) :=
  d.toNetData.sections ++
    [[[d.J, d.K]],
     List.ofFn fun e => [(d.group e).val, d.coeff e],
     List.ofFn fun j => [(d.block j).val]] ++
    List.ofFn fun B => circuitRows d.U (d.cost B).circuit

theorem sections_injective {d d' : CircData} (h : d.Shape) (h' : d'.Shape)
    (e : d.sections = d'.sections) : d = d' := by
  have hU : 0 < d.U := le_trans h.net.eps_pos h.net.eps_le
  have hc := h.constants
  have hc' := h'.constants
  obtain ⟨a, J, K, g, c, bl, co⟩ := d
  obtain ⟨a', J', K', g', c', bl', co'⟩ := d'
  simp only [sections, List.append_assoc] at e
  obtain ⟨hn, he⟩ := List.append_inj e (by rfl)
  cases NetData.sections_injective hn
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at he
  obtain ⟨⟨rfl, rfl⟩, hg, hb, hr⟩ := he
  have hg := List.ofFn_injective hg
  have hb := List.ofFn_injective hb
  have hr := List.ofFn_injective hr
  have h1 : g = g' := funext fun i => Fin.ext (by
    have := congrFun hg i; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have h2 : c = c' := funext fun i => by
    have := congrFun hg i; simp only [List.cons.injEq, and_true] at this; exact this.2
  have h3 : bl = bl' := funext fun i => Fin.ext (by
    have := congrFun hb i; simp only [List.cons.injEq, and_true] at this; exact this)
  subst h1 h2 h3
  have h4 : co = co' := funext fun B => by
    have hq := circuitRows_injective hU _ _ (hc B) (hc' B) (congrFun hr B)
    change (co B).circuit = (co' B).circuit at hq
    revert hq
    cases co B
    cases co' B
    intro hq
    cases hq
    rfl
  subst h4
  rfl

def emptyData : CircData :=
  ⟨NetData.empty, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun B => Fin.elim0 B⟩

theorem emptyData_valid : emptyData.Valid where
  net := NetData.empty_valid
  onto := fun j => Fin.elim0 j
  coeff_pos := fun e => Fin.elim0 e
  coeff_le := fun e => Fin.elim0 e
  constants := fun B => Fin.elim0 B
  gates := fun B => Fin.elim0 B
  start_cost := by change (∑ B : Fin 0, _) ≤ ((1 : ℕ) : ℝ); simp

end CircData

abbrev CircInput := {d : CircData // d.Valid}

namespace CircInput

noncomputable instance : PublicInput CircInput where
  encode x := x.1.sections
  injective x y h := Subtype.ext
    (CircData.sections_injective x.2.toShape y.2.toShape h)
  witness := ⟨CircData.emptyData, CircData.emptyData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    let k := blockArity d.block
    solverSize d.n d.m d.K k (d.size + k + 1) d.degree d.U d.eps

def accepts (x : CircInput) : Output → Prop :=
  AcceptsDual (x.1.problem x.2.toShape) x.1.ε x.1.δ

end CircInput

/-- **T-circ.** The finite variant of Theorem 8.1. Words have
`O(log max(N, d))` bits. -/
def TCirc (a : ℕ) : Prop := SolvesNearLinear CircInput CircInput.accepts a

/-! ## T-lin and T-quad: separable edge costs -/

structure EdgeData extends NetData where
  weight : Fin m → ℕ

namespace EdgeData
variable (d : EdgeData)

def N : ℕ := 2 + d.n + d.m + d.U
def R : ℕ := 2 * d.N

/-- The part of the cost above the lower bounds. -/
noncomputable def shifted (p : ℕ) (f : Fin d.m → ℝ) : ℝ :=
  ∑ e, ((d.weight e : ℝ) / d.U * (f e - d.val (d.lower e))) ^ p

structure Valid (p : ℕ) : Prop where
  net : d.toNetData.Valid
  weight_le : ∀ e, d.weight e ≤ d.U ^ 2
  start_cost : d.shifted p d.startFlow ≤ d.U

def sections : List (List (List ℕ)) :=
  d.toNetData.sections ++ [List.ofFn fun e => [d.weight e]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨a, w⟩ ⟨a', w'⟩ e
  obtain ⟨hn, he⟩ := List.append_inj e (by rfl)
  cases NetData.sections_injective hn
  simp only [List.cons.injEq, and_true] at he
  have he := List.ofFn_injective he
  have : w = w' := funext fun i => by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this
  subst this
  rfl

def emptyData : EdgeData := ⟨NetData.empty, Fin.elim0⟩

theorem emptyData_valid (p : ℕ) : emptyData.Valid p :=
  ⟨NetData.empty_valid, fun e => Fin.elim0 e, by
    change (∑ e : Fin 0, _) ≤ ((1 : ℕ) : ℝ); simp⟩

end EdgeData

/-- Separable inputs with exponent `p` (`1` linear, `2` quadratic). -/
def EdgeInput (p : ℕ) := {d : EdgeData // d.Valid p}

noncomputable instance (p : ℕ) : PublicInput (EdgeInput p) where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (EdgeData.sections_injective h)
  witness := ⟨EdgeData.emptyData, EdgeData.emptyData_valid p⟩
  R x := x.1.R
  size x := solverSize x.1.n x.1.m x.1.m 1 1 p x.1.U x.1.eps

/-- The relative error applies to the linear cost above the lower bounds. With
signed bounds it cannot apply to the raw cost, whose optimum may be negative. -/
def EdgeInput.acceptsLinear (x : EdgeInput 1) : Output → Prop :=
  AcceptsCompare x.1.toNetData (x.1.shifted 1) x.1.ε x.1.δ

/-- The quadratic objective is taken above the lower bounds. -/
def EdgeInput.acceptsQuadratic (x : EdgeInput 2) : Output → Prop :=
  AcceptsCompare x.1.toNetData (x.1.shifted 2) x.1.ε x.1.δ

/-- **T-lin.** -/
def TLin (a : ℕ) : Prop := SolvesNearLinear (EdgeInput 1) EdgeInput.acceptsLinear a

/-- **T-quad.** -/
def TQuad (a : ℕ) : Prop := SolvesNearLinear (EdgeInput 2) EdgeInput.acceptsQuadratic a

/-! ## T-pow: powers of overlapping weighted load totals -/

structure PowData extends NetData where
  J : ℕ
  K : ℕ
  r : ℕ
  p : ℕ
  group : Fin m → Fin J
  coeff : Fin m → ℕ
  block : Fin J → Fin K
  /-- `r` rows per block, each over that block's groups only. -/
  weight : ∀ B : Fin K, Fin r → Fin (members block B).card → ℕ

namespace PowData
variable (d : PowData)

def N : ℕ := 2 + d.n + d.m + d.K + d.U + d.r
def R : ℕ := 2 * max d.N d.p

/-- The block-local matrix on all groups. -/
noncomputable def row (B : Fin d.K) (i : Fin d.r) (j : Fin d.J) : ℝ :=
  ∑ t, if member d.block B t = j then (d.weight B i t : ℝ) / d.U else 0

noncomputable def load (f : Fin d.m → ℝ) (j : Fin d.J) : ℝ :=
  ∑ e with d.group e = j, (d.coeff e : ℝ) / d.U * (f e - d.val (d.lower e))

noncomputable def energy (f : Fin d.m → ℝ) : ℝ :=
  ∑ B, ∑ i, (∑ j, d.row B i j * d.load f j) ^ d.p

structure Valid : Prop where
  net : d.toNetData.Valid
  onto : Function.Surjective d.group
  coeff_pos : ∀ e, 1 ≤ d.coeff e
  coeff_le : ∀ e, d.coeff e ≤ d.U ^ 2
  exponent : 1 ≤ d.p
  weight_le : ∀ B i t, d.weight B i t ≤ d.U ^ 2
  start_cost : d.energy d.startFlow ≤ d.U

def sections : List (List (List ℕ)) :=
  d.toNetData.sections ++
    [[[d.J, d.K, d.r, d.p]],
     List.ofFn fun e => [(d.group e).val, d.coeff e],
     List.ofFn fun j => [(d.block j).val]] ++
    List.ofFn fun B => List.ofFn fun i => List.ofFn (d.weight B i)

theorem sections_injective : Function.Injective sections := by
  rintro ⟨a, J, K, r, p, g, c, bl, w⟩ ⟨a', J', K', r', p', g', c', bl', w'⟩ e
  simp only [sections, List.append_assoc] at e
  obtain ⟨hn, he⟩ := List.append_inj e (by rfl)
  cases NetData.sections_injective hn
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at he
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hg, hb, hw⟩ := he
  have hg := List.ofFn_injective hg
  have hb := List.ofFn_injective hb
  have h1 : g = g' := funext fun i => Fin.ext (by
    have := congrFun hg i; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have h2 : c = c' := funext fun i => by
    have := congrFun hg i; simp only [List.cons.injEq, and_true] at this; exact this.2
  have h3 : bl = bl' := funext fun i => Fin.ext (by
    have := congrFun hb i; simp only [List.cons.injEq, and_true] at this; exact this)
  subst h1 h2 h3
  have hw := List.ofFn_injective hw
  have h4 : w = w' := funext fun B => funext fun i =>
    List.ofFn_injective (congrFun (List.ofFn_injective (congrFun hw B)) i)
  subst h4
  rfl

def emptyData : PowData :=
  ⟨NetData.empty, 0, 0, 0, 1, Fin.elim0, Fin.elim0, Fin.elim0, fun B => Fin.elim0 B⟩

theorem emptyData_valid : emptyData.Valid :=
  ⟨NetData.empty_valid, fun j => Fin.elim0 j, fun e => Fin.elim0 e,
    fun e => Fin.elim0 e, le_rfl, fun B => Fin.elim0 B, by
      change (∑ B : Fin 0, _) ≤ ((1 : ℕ) : ℝ); simp⟩

end PowData

abbrev PowInput := {d : PowData // d.Valid}

namespace PowInput

noncomputable instance : PublicInput PowInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (PowData.sections_injective h)
  witness := ⟨PowData.emptyData, PowData.emptyData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    let k := blockArity d.block
    solverSize d.n d.m d.K k (d.r * k + d.r * (Nat.clog 2 d.p + 1) + 1) d.p d.U d.eps

def accepts (x : PowInput) : Output → Prop :=
  AcceptsCompare x.1.toNetData x.1.energy x.1.ε x.1.δ

end PowInput

/-- **T-pow.** -/
def TPow (a : ℕ) : Prop := SolvesNearLinear PowInput PowInput.accepts a

/-! ## T-high: high powers without additive error (Lemma 7.1) -/

/-- The block costs are `F_B ^ p` with `F_B` the circuits of `CircData`.
`lo / U` and `hi / U` bracket the `p`-th root of the optimum. -/
structure HighData extends CircData where
  p : ℕ
  lo : ℕ
  hi : ℕ

namespace HighData
variable (d : HighData)

/-- Degree of the powered costs. -/
def powerDegree : ℕ := d.p * d.degree
def R : ℕ := 2 * max d.N d.powerDegree

structure Valid : Prop where
  shape : d.toCircData.Shape
  exponent : 1 ≤ d.p
  /-- Each block value at the start, not their sum or power, is at most `U`. -/
  start_value : ∀ B, d.values d.startFlow B ≤ d.U
  lo_pos : 1 ≤ d.lo
  hi_le : d.hi ≤ d.U ^ 2
  bracket : (sInf (Scaling.Search.costSet
        d.toNetData.Feasible d.values d.p)) ^ (1 / (d.p : ℝ)) ∈
      Set.Icc ((d.lo : ℝ) / d.U) ((d.hi : ℝ) / d.U)

noncomputable def sections : List (List (List ℕ)) :=
  d.toCircData.sections ++ [[[d.p, d.lo, d.hi]]]

theorem sections_injective {d d' : HighData} (h : d.toCircData.Shape)
    (h' : d'.toCircData.Shape) (e : d.sections = d'.sections) : d = d' := by
  obtain ⟨a, p, l, u⟩ := d
  obtain ⟨a', p', l', u'⟩ := d'
  obtain ⟨hn, he⟩ := List.append_inj' e (by rfl)
  cases CircData.sections_injective h h' hn
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

/-- No edges and one block with no groups, of constant cost one. -/
noncomputable def unitData : HighData where
  toNetData := NetData.empty
  J := 0
  K := 1
  group := Fin.elim0
  coeff := Fin.elim0
  block := Fin.elim0
  cost := fun _ =>
    { circuit := ⟨1, .snoc .empty (.constant 1 zero_le_one), 0⟩
      safe := by simp [Circuit.SafeAtZero, Circuit.DAG.Defined, Circuit.Gate.Defined]
      support := ⟨trivial, trivial⟩
      convex := by
        have h : Circuit.cost (J := 0) ⟨1, .snoc .empty (.constant 1 zero_le_one), 0⟩ =
            fun _ => 1 := rfl
        rw [h]
        exact convexOn_const 1 (Ipm.Center.convex_nonneg 0) }
  p := 1
  lo := 1
  hi := 1

theorem unitData_valid : unitData.Valid := by
  have hv : ∀ f B, unitData.values f B = 1 := fun _ _ => rfl
  have shape : unitData.toCircData.Shape :=
    { net := NetData.empty_valid
      onto := fun j => Fin.elim0 j
      coeff_pos := fun e => Fin.elim0 e
      coeff_le := fun e => Fin.elim0 e
      constants := fun _ => ⟨trivial, 1, le_rfl, by simp [unitData, NetData.empty]⟩
      gates := fun _ i => by
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        exact le_max_left 1 _ }
  refine
    { shape := shape
      exponent := le_rfl
      start_value := fun B => by rw [hv]; simp [unitData, NetData.empty]
      lo_pos := le_rfl
      hi_le := le_rfl
      bracket := ?_ }
  have hc : Scaling.Search.costSet unitData.toNetData.Feasible unitData.values
      unitData.p = {1} := by
    ext c
    have he : ∀ f, Scaling.energy unitData.p (unitData.values f) = 1 := fun f => by
      change ∑ _B : Fin 1, (1 : ℝ) ^ 1 = 1
      simp
    constructor
    · rintro ⟨z, _, hz⟩
      rw [he] at hz
      exact hz.symm
    · intro hc
      refine ⟨fun e => Fin.elim0 e, ⟨fun e => Fin.elim0 e, fun v => Fin.elim0 v⟩, ?_⟩
      rw [he]
      exact (Set.mem_singleton_iff.mp hc).symm
  rw [hc, csInf_singleton]
  simp [unitData, NetData.empty]

end HighData

abbrev HighInput := {d : HighData // d.Valid}

namespace HighInput

noncomputable instance : PublicInput HighInput where
  encode x := x.1.sections
  injective x y h := Subtype.ext (HighData.sections_injective x.2.shape y.2.shape h)
  witness := ⟨HighData.unitData, HighData.unitData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    let k := blockArity d.block
    solverSize d.n d.m d.K k (d.size + k + Nat.clog 2 d.p + 1) d.powerDegree d.U d.eps

def accepts (x : HighInput) : Output → Prop :=
  AcceptsCompare x.1.toNetData
    (fun f => ∑ B, x.1.values f B ^ x.1.p) x.1.ε 0

end HighInput

/-- **T-high.** Purely relative error. -/
def THigh (a : ℕ) : Prop := SolvesNearLinear HighInput HighInput.accepts a

/-! ## T-mincost: approximate minimum-cost flow with signed edge costs (D80) -/

/-- A transshipment network with arbitrary signed edge costs `cost e / U`. -/
structure MinCostData extends NetData where
  cost : Fin m → ℤ

namespace MinCostData
variable (d : MinCostData)

def N : ℕ := 2 + d.n + d.m + d.U
def R : ℕ := 2 * d.N

/-- The nonnegative linear cost shifted by each edge's box minimum
`min(c_e ℓ_e, c_e u_e)`. For every pair of feasible flows `f, g`,
`shiftedCost f - shiftedCost g = ∑ e, (cost e / U) * (f e - g e)`, and when
`cost e ≥ 0` and `lower e = 0`, `shiftedCost f = ∑ e, (cost e / U) * f e`. -/
noncomputable def shiftedCost (f : Fin d.m → ℝ) : ℝ :=
  ∑ e,
    if 0 ≤ d.cost e then
      (d.cost e : ℝ) / d.U * (f e - d.val (d.lower e))
    else
      ((-d.cost e : ℤ) : ℝ) / d.U * (d.val (d.upper e) - f e)

structure Valid : Prop where
  net : d.toNetData.Valid
  cost_small : ∀ e, d.Small (d.cost e)
  start_cost : d.shiftedCost d.startFlow ≤ d.U

def sections : List (List (List ℕ)) :=
  d.toNetData.sections ++ [List.ofFn fun e => NetData.signed (d.cost e)]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨a, c⟩ ⟨a', c'⟩ e
  obtain ⟨hn, he⟩ := List.append_inj e (by rfl)
  cases NetData.sections_injective hn
  simp only [List.cons.injEq, and_true] at he
  have he := List.ofFn_injective he
  have : c = c' := funext fun i => NetData.signed_injective (congrFun he i)
  subst this
  rfl

def emptyData : MinCostData := ⟨NetData.empty, Fin.elim0⟩

theorem emptyData_valid : emptyData.Valid :=
  ⟨NetData.empty_valid, fun e => Fin.elim0 e, by
    change (∑ e : Fin 0, _) ≤ ((1 : ℕ) : ℝ); simp⟩

end MinCostData

abbrev MinCostInput := {d : MinCostData // d.Valid}

noncomputable instance : PublicInput MinCostInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (MinCostData.sections_injective h)
  witness := ⟨MinCostData.emptyData, MinCostData.emptyData_valid⟩
  R x := x.1.R
  size x := solverSize x.1.n x.1.m x.1.m 1 1 1 x.1.U x.1.eps

def MinCostInput.accepts (x : MinCostInput) : Output → Prop :=
  AcceptsCompare x.1.toNetData x.1.shiftedCost x.1.ε x.1.δ

/-- **T-mincost.** `(1 + ε)OPT + δ` minimum-cost flow with signed edge costs in
`Õ(m / √ε)` word-RAM time (logarithmic in `1 / δ`). -/
def TMinCost (a : ℕ) : Prop := SolvesNearLinear MinCostInput MinCostInput.accepts a

/-! ## T-sq-over-lin: square-over-linear flow / directed spectral cut perspective (D80) -/

/-- A network whose `K` blocks each have a numerator group, a denominator group,
and a positive constant offset `offset B / U`, with convex perspective cost
`z_{num}^2 / (z_{den} + offset / U)`. -/
structure SqOverLinData extends NetData where
  J : ℕ
  K : ℕ
  group : Fin m → Fin J
  coeff : Fin m → ℕ
  block : Fin J → Fin K
  numGroup : Fin K → Fin J
  denGroup : Fin K → Fin J
  offset : Fin K → ℕ

namespace SqOverLinData
variable (d : SqOverLinData)

def N : ℕ := 2 + d.n + d.m + d.K + d.U
def R : ℕ := 2 * max d.N 3

noncomputable def load (f : Fin d.m → ℝ) (j : Fin d.J) : ℝ :=
  ∑ e with d.group e = j, (d.coeff e : ℝ) / d.U * (f e - d.val (d.lower e))

noncomputable def energy (f : Fin d.m → ℝ) : ℝ :=
  ∑ B, (d.load f (d.numGroup B)) ^ 2 / (d.load f (d.denGroup B) + (d.offset B : ℝ) / d.U)

structure Valid : Prop where
  net : d.toNetData.Valid
  onto : Function.Surjective d.group
  coeff_pos : ∀ e, 1 ≤ d.coeff e
  coeff_le : ∀ e, d.coeff e ≤ d.U ^ 2
  num_block : ∀ B, d.block (d.numGroup B) = B
  den_block : ∀ B, d.block (d.denGroup B) = B
  offset_pos : ∀ B, 1 ≤ d.offset B
  offset_le : ∀ B, d.offset B ≤ d.U ^ 2
  start_cost : d.energy d.startFlow ≤ d.U

def sections : List (List (List ℕ)) :=
  d.toNetData.sections ++
    [[[d.J, d.K]],
     List.ofFn fun e => [(d.group e).val, d.coeff e],
     List.ofFn fun j => [(d.block j).val],
     List.ofFn fun B => [(d.numGroup B).val, (d.denGroup B).val, d.offset B]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨a, J, K, g, c, bl, ng, dg, off⟩ ⟨a', J', K', g', c', bl', ng', dg', off'⟩ e
  obtain ⟨hn, he⟩ := List.append_inj e (by rfl)
  cases NetData.sections_injective hn
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨⟨rfl, rfl⟩, hg, hb, hB⟩ := he
  have hg := List.ofFn_injective hg
  have hb := List.ofFn_injective hb
  have hB := List.ofFn_injective hB
  have h1 : g = g' := funext fun i => Fin.ext (by
    have := congrFun hg i; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have h2 : c = c' := funext fun i => by
    have := congrFun hg i; simp only [List.cons.injEq, and_true] at this; exact this.2
  have h3 : bl = bl' := funext fun i => Fin.ext (by
    have := congrFun hb i; simp only [List.cons.injEq, and_true] at this; exact this)
  have h4 : ng = ng' := funext fun B => Fin.ext (by
    have := congrFun hB B; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have h5 : dg = dg' := funext fun B => Fin.ext (by
    have := congrFun hB B; simp only [List.cons.injEq, and_true] at this; exact this.2.1)
  have h6 : off = off' := funext fun B => by
    have := congrFun hB B; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  subst h1 h2 h3 h4 h5 h6
  rfl

def emptyData : SqOverLinData :=
  ⟨NetData.empty, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem emptyData_valid : emptyData.Valid :=
  ⟨NetData.empty_valid, fun j => Fin.elim0 j, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
    fun B => Fin.elim0 B, fun B => Fin.elim0 B, fun B => Fin.elim0 B, fun B => Fin.elim0 B,
    by change (∑ B : Fin 0, _) ≤ ((1 : ℕ) : ℝ); simp⟩

end SqOverLinData

abbrev SqOverLinInput := {d : SqOverLinData // d.Valid}

noncomputable instance : PublicInput SqOverLinInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (SqOverLinData.sections_injective h)
  witness := ⟨SqOverLinData.emptyData, SqOverLinData.emptyData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    let k := blockArity d.block
    solverSize d.n d.m d.K k (k + 8) 3 d.U d.eps

def SqOverLinInput.accepts (x : SqOverLinInput) : Output → Prop :=
  AcceptsCompare x.1.toNetData x.1.energy x.1.ε x.1.δ

/-- **T-sq-over-lin.** `(1 + ε)OPT + δ` square-over-linear flow in
`Õ(m / √ε)` word-RAM time (for constant block arity `k = 2`). -/
def TSquareOverLinear (a : ℕ) : Prop :=
  SolvesNearLinear SqOverLinInput SqOverLinInput.accepts a

/-! ## T-k-commodity: `(1 + ε)`-approximate minimum-congestion `k`-commodity flow (D80) -/

/-- Decoded flow for commodity `i` on edge `e` from a flat `k * m`-length output list. -/
noncomputable def Output.commFlow {k m : ℕ} (y : Output) (i : Fin k) (e : Fin m) : ℝ :=
  readNumber y.2.1 (y.2.2.1.getD (i.val * m + e.val) (0, 0))

/-- `k` commodities sharing a directed capacitated graph `G` with capacities `cap e / U`,
demands `demand i v / U`, and strict positive starting flows `start i e / U`. -/
structure KCommodityData where
  n : ℕ
  m : ℕ
  k : ℕ
  U : ℕ
  eps : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  cap : Fin m → ℕ
  demand : Fin k → Fin n → ℤ
  start : Fin k → Fin m → ℤ

namespace KCommodityData
variable (d : KCommodityData)

def graph : Digraph d.n d.m := ⟨d.tail, d.head⟩
noncomputable def val (j : ℤ) : ℝ := (j : ℝ) / d.U
noncomputable def ε : ℝ := (d.eps : ℝ) / d.U
def N : ℕ := 2 + d.k + d.k * d.n + d.k * d.m + d.U
/-- Approximation exponent `p = Θ((1 / ε) log m)` for `ℓ_p` congestion smoothing. -/
def pExp : ℕ := 4 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1)
def R : ℕ := 2 * max d.N d.pExp

/-- Nonnegative `k`-commodity flow meeting every commodity's demands. -/
def Feasible (f : Fin d.k → Fin d.m → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧ ∀ i v, d.graph.inflow (f i) v = d.val (d.demand i v)

/-- Maximum edge congestion `max_e (∑_i f i e) / (cap e / U)` (zero when `m = 0`). -/
noncomputable def congestion (f : Fin d.k → Fin d.m → ℝ) : ℝ :=
  if h : 0 < d.m then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun e =>
      (∑ i, f i e) / ((d.cap e : ℝ) / d.U)
  else 0

structure Valid : Prop where
  k_pos : 1 ≤ d.k
  eps_pos : 1 ≤ d.eps
  eps_le : d.eps ≤ d.U
  cap_pos : ∀ e, 1 ≤ d.cap e
  cap_le : ∀ e, d.cap e ≤ d.U ^ 2
  demand_small : ∀ i v, (d.demand i v).natAbs ≤ d.U ^ 2
  start_pos : ∀ i e, 1 ≤ d.start i e
  start_small : ∀ i e, (d.start i e).natAbs ≤ d.U ^ 2
  balance : ∀ i v, d.graph.inflow (d.start i) v = d.demand i v

def sections : List (List (List ℕ)) :=
  [[[d.n, d.m, d.k, d.U, d.eps]],
   List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cap e]] ++
  List.ofFn (fun i => List.ofFn fun v => NetData.signed (d.demand i v)) ++
  List.ofFn (fun i => List.ofFn fun e => NetData.signed (d.start i e))

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, k, U, eps, t, h, c, dem, st⟩ ⟨n', m', k', U', eps', t', h', c', dem', st'⟩ e
  simp only [sections, List.append_assoc] at e
  obtain ⟨h1, h2⟩ := List.cons.inj e
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨he, hrest⟩ := List.cons.inj h2
  have he := List.ofFn_injective he
  have ht : t = t' := funext fun i => Fin.ext (by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hh : h = h' := funext fun i => Fin.ext (by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this.2.1)
  have hc : c = c' := funext fun i => by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  change ((List.ofFn fun i => List.ofFn fun v => NetData.signed (dem i v)) ++
      List.ofFn fun i => List.ofFn fun e => NetData.signed (st i e)) =
    ((List.ofFn fun i => List.ofFn fun v => NetData.signed (dem' i v)) ++
      List.ofFn fun i => List.ofFn fun e => NetData.signed (st' i e)) at hrest
  obtain ⟨hdem, hst⟩ := List.append_inj hrest (by simp)
  have hdem' := List.ofFn_injective hdem
  have hst' := List.ofFn_injective hst
  have hd : dem = dem' := funext fun i => funext fun v =>
    NetData.signed_injective (congrFun (List.ofFn_injective (congrFun hdem' i)) v)
  have hs : st = st' := funext fun i => funext fun e =>
    NetData.signed_injective (congrFun (List.ofFn_injective (congrFun hst' i)) e)
  subst ht hh hc hd hs
  rfl

def emptyData : KCommodityData :=
  ⟨0, 0, 1, 1, 1, Fin.elim0, Fin.elim0, Fin.elim0, fun _ v => Fin.elim0 v, fun _ e => Fin.elim0 e⟩

theorem emptyData_valid : emptyData.Valid :=
  ⟨le_rfl, le_rfl, le_rfl, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
    fun _ v => Fin.elim0 v, fun _ e => Fin.elim0 e, fun _ e => Fin.elim0 e,
    fun _ v => Fin.elim0 v⟩

end KCommodityData

abbrev KCommodityInput := {d : KCommodityData // d.Valid}

noncomputable instance : PublicInput KCommodityInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (KCommodityData.sections_injective h)
  witness := ⟨KCommodityData.emptyData, KCommodityData.emptyData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    solverSize (d.k + d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1

def KCommodityInput.accepts (x : KCommodityInput) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.2.1.length = x.1.k * x.1.m ∧
    x.1.Feasible (y.commFlow (k := x.1.k) (m := x.1.m)) ∧
    ∀ g, x.1.Feasible g →
      x.1.congestion (y.commFlow (k := x.1.k) (m := x.1.m)) ≤ (1 + x.1.ε) * x.1.congestion g

/-- **T-k-commodity.** `(1 + ε)`-approximate minimum-congestion `k`-commodity flow in
`Õ(k · (n + m) / ε)` word-RAM time. -/
def TKCommodity (a : ℕ) : Prop := SolvesNearLinear KCommodityInput KCommodityInput.accepts a

/-! ## T-k-multiflow: `(1 - ε)`-approximate maximum `k`-multiflow (D80) -/

/-- `k` terminal pairs `(src i, sink i)` on a shared directed capacitated graph `G`
with capacities `cap e / U`. -/
structure KMultiflowData where
  n : ℕ
  m : ℕ
  k : ℕ
  U : ℕ
  eps : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  cap : Fin m → ℕ
  src : Fin k → Fin n
  sink : Fin k → Fin n

namespace KMultiflowData
variable (d : KMultiflowData)

def graph : Digraph d.n d.m := ⟨d.tail, d.head⟩
noncomputable def ε : ℝ := (d.eps : ℝ) / d.U
def N : ℕ := 2 + d.k * d.n + d.k * d.m + d.U
def pExp : ℕ := 8 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1)
def R : ℕ := 2 * max d.N d.pExp

/-- A feasible `k`-multiflow routing nonnegative flows between `(src i, sink i)` under
shared edge capacities `∑_i f i e ≤ cap e / U`. -/
def Feasible (f : Fin d.k → Fin d.m → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧
  (∀ e, (∑ i, f i e) ≤ (d.cap e : ℝ) / d.U) ∧
  (∀ i v, v ≠ d.src i → v ≠ d.sink i → d.graph.inflow (f i) v = 0) ∧
  (∀ i, d.graph.inflow (f i) (d.src i) = -d.graph.inflow (f i) (d.sink i))

/-- Total routed flow value `∑_i inflow (f i) (sink i)`. -/
noncomputable def totalValue (f : Fin d.k → Fin d.m → ℝ) : ℝ :=
  ∑ i, d.graph.inflow (f i) (d.sink i)

structure Valid : Prop where
  k_pos : 1 ≤ d.k
  eps_pos : 1 ≤ d.eps
  eps_le : d.eps ≤ d.U
  cap_pos : ∀ e, 1 ≤ d.cap e
  cap_le : ∀ e, d.cap e ≤ d.U ^ 2
  distinct : ∀ i, d.src i ≠ d.sink i

def sections : List (List (List ℕ)) :=
  [[[d.n, d.m, d.k, d.U, d.eps]],
   List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cap e],
   List.ofFn fun i => [(d.src i).val, (d.sink i).val]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, k, U, eps, t, h, c, s, t'⟩ ⟨n', m', k', U', eps', t2, h2, c2, s2, t2'⟩ e
  simp only [sections, List.cons.injEq, and_true] at e
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, he, hp⟩ := e
  have he := List.ofFn_injective he
  have hp := List.ofFn_injective hp
  have ht : t = t2 := funext fun i => Fin.ext (by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hh : h = h2 := funext fun i => Fin.ext (by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this.2.1)
  have hc : c = c2 := funext fun i => by
    have := congrFun he i; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  have hs : s = s2 := funext fun i => Fin.ext (by
    have := congrFun hp i; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have htk : t' = t2' := funext fun i => Fin.ext (by
    have := congrFun hp i; simp only [List.cons.injEq, and_true] at this; exact this.2)
  subst ht hh hc hs htk
  rfl

def emptyData : KMultiflowData :=
  ⟨2, 0, 1, 1, 1, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => ⟨0, by decide⟩,
    fun _ => ⟨1, by decide⟩⟩

theorem emptyData_valid : emptyData.Valid :=
  ⟨le_rfl, le_rfl, le_rfl, fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun _ h => by
    have h0 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega⟩

end KMultiflowData

abbrev KMultiflowInput := {d : KMultiflowData // d.Valid}

noncomputable instance : PublicInput KMultiflowInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (KMultiflowData.sections_injective h)
  witness := ⟨KMultiflowData.emptyData, KMultiflowData.emptyData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    solverSize (d.k * d.n + 2) (d.k * d.m + 2 * d.k) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1

def KMultiflowInput.accepts (x : KMultiflowInput) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.2.1.length = x.1.k * x.1.m ∧
    x.1.Feasible (y.commFlow (k := x.1.k) (m := x.1.m)) ∧
    ∀ g, x.1.Feasible g →
      (1 - x.1.ε) * x.1.totalValue g ≤ x.1.totalValue (y.commFlow (k := x.1.k) (m := x.1.m))

/-- **T-k-multiflow.** `(1 - ε)`-approximate maximum `k`-multiflow in
`Õ(k · (n + m) / ε)` word-RAM time. -/
def TKMultiflow (a : ℕ) : Prop := SolvesNearLinear KMultiflowInput KMultiflowInput.accepts a

end Formalgo.Algorithms.BlockConvexFlow.Word
