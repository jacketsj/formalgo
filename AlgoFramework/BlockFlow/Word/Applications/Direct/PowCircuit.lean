import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Applications.Power.Curvature

/-!
# Binary-exponentiation circuits for `T-pow`

Builds the explicit DAG and `RatRow` list for one block `B` of a `PowInput` instance
(with `r ≥ 1` rows, `p ≥ 1` exponent, and width `k = (members block B).card`):
- Gates `0 .. k - 1`: `.input t` for `t < k`
- Gate `k`: `.constant 0` (`((0, 0), 1)`)
- Gate `k + 1`: `.constant 1` (`((1, 0), 1)`)
- For each row `i < r`:
  - `3 * k` gates forming `S_i = ∑_{t < k} (w_{B,i,t} / U) * z_t`
  - `powGateCount p` gates computing `S_i ^ p` by LSB-first binary exponentiation
  - `1` gate adding `S_i ^ p` to the running block total.

Proves:
1. Exact gate count `powBlockSize k r p = k + 2 + r * (3 * k + powGateCount p + 1)`;
2. Exact evaluation `(powBlockCircuit ...).cost z = ∑ i, (∑ t, (w i t / U) * z t) ^ p`;
3. `SafeAtZero` (zero division gates);
4. Formal degree bound `≤ 2 * p + 1` at EVERY gate in the DAG;
5. Exact `Rational.RowsRep (2 * Nat.clog 2 U + 1)` matching `powBlockRows`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Engine Engine.FixedGrid Engine.SignedRatio
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision

/-! ## 1. Pure-`ℕ` gate counts and `RatRow` emitters -/

/-- Exact number of multiplication gates emitted by LSB-first binary exponentiation of `e`. -/
def powGateCount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let e := n + 1
    let oddGate := if e % 2 = 1 then 1 else 0
    let half := e / 2
    let sqGate := if half > 0 then 1 else 0
    oddGate + sqGate + powGateCount half

theorem powGateCount_le (p : ℕ) (hp : 1 ≤ p) : powGateCount p ≤ 2 * (Nat.log 2 p + 1) := by
  induction p using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [powGateCount]
      by_cases hhalf : (m + 1) / 2 = 0
      · have hpg : powGateCount ((m + 1) / 2) = 0 := by simp [hhalf, powGateCount]
        rw [hpg]
        split_ifs <;> omega
      · have hpos : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        have hrec := ih ((m + 1) / 2) hlt hpos
        have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
          have he2 : 2 ≤ m + 1 := by omega
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) he2]
        split_ifs <;> omega

/-- Number of gates in one `PowInput` block of width `k`, `r` rows, exponent `p`. -/
def powBlockSize (k r p : ℕ) : ℕ :=
  k + 2 + r * (3 * k + powGateCount p + 1)

theorem powBlockSize_pos (k r p : ℕ) : 2 ≤ powBlockSize k r p := by
  unfold powBlockSize; omega

theorem powBlockSize_le (kB k r p : ℕ) (hkB : kB ≤ k) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    powBlockSize kB r p ≤ 6 * (r * k + r * (Nat.clog 2 p + 1) + 1) := by
  unfold powBlockSize
  have hpg : powGateCount p ≤ 2 * (Nat.clog 2 p + 1) :=
    (powGateCount_le p hp).trans (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.log_le_clog 2 p) 1))
  have h1 : kB ≤ r * k := hkB.trans (Nat.le_mul_of_pos_left k hr)
  have h2 : r * (3 * kB + powGateCount p + 1) ≤ r * (3 * k + 2 * (Nat.clog 2 p + 1) + 1) :=
    Nat.mul_le_mul_left r (by omega)
  have h3 : r * (3 * k + 2 * (Nat.clog 2 p + 1) + 1) =
      3 * (r * k) + 2 * (r * (Nat.clog 2 p + 1)) + r := by ring
  have h4 : r ≤ r * (Nat.clog 2 p + 1) := Nat.le_mul_of_pos_right r (by omega)
  omega

/-- Pure-`ℕ` `RatRow` emitter for one linear combination `∑_{t < m} (w t / U) * z_t`.
Given `(sz, acc, m)`, returns `(newSz, newAcc, emittedRows)`. -/
def linCombRows (U : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × List Rational.RatRow
  | sz, acc, 0 => (sz, acc, [])
  | sz, acc, m + 1 =>
    let r := linCombRows U w sz acc m
    let cIdx := r.1
    let mIdx := r.1 + 1
    let aIdx := r.1 + 2
    (r.1 + 3, aIdx,
      r.2.2 ++ [(1, 0, 0, ((w m, 0), U)), (3, cIdx, m, ((0, 0), 0)), (2, r.2.1, mIdx, ((0, 0), 0))])

/-- Pure-`ℕ` `RatRow` emitter for LSB-first binary exponentiation of `e`.
Given `(sz, acc, cur, e)`, returns `(newSz, newAcc, emittedRows)`. -/
def powExpRows : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × List Rational.RatRow
  | sz, acc, _, 0 => (sz, acc, [])
  | sz, acc, cur, n + 1 =>
    let e := n + 1
    let isOdd := e % 2 = 1
    let half := e / 2
    let r1 : List Rational.RatRow := if isOdd then [(3, acc, cur, ((0, 0), 0))] else []
    let acc1 := if isOdd then sz else acc
    let sz1 := if isOdd then sz + 1 else sz
    let r2 : List Rational.RatRow := if half > 0 then [(3, cur, cur, ((0, 0), 0))] else []
    let cur1 := if half > 0 then sz1 else cur
    let sz2 := if half > 0 then sz1 + 1 else sz1
    let res := powExpRows sz2 acc1 cur1 half
    (res.1, res.2.1, r1 ++ r2 ++ res.2.2)

/-- Pure-`ℕ` `RatRow` emitter for `r` rows of one block of width `k`.
Given `(sz, totalAcc, r)`, returns `(newSz, newTotalAcc, emittedRows)`. -/
def powRowsList (k p U : ℕ) (w : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × List Rational.RatRow
  | sz, totalAcc, 0 => (sz, totalAcc, [])
  | sz, totalAcc, i + 1 =>
    let r0 := powRowsList k p U w sz totalAcc i
    let r1 := linCombRows U (w i) r0.1 k k
    let r2 := powExpRows r1.1 (k + 1) r1.2.1 p
    let addRow : Rational.RatRow := (2, r0.2.1, r2.2.1, ((0, 0), 0))
    (r2.1 + 1, r2.1, r0.2.2 ++ r1.2.2 ++ r2.2.2 ++ [addRow])

/-- Complete `RatRow` list for one `PowInput` block of width `k`, `r` rows, exponent `p`. -/
def powBlockRows (k r p U : ℕ) (w : ℕ → ℕ → ℕ) : List Rational.RatRow :=
  (List.range k).map (fun i => (0, i, 0, ((0, 0), 0))) ++
    [(1, 0, 0, ((0, 0), 1)), (1, 0, 0, ((1, 0), 1))] ++
    (powRowsList k p U w (k + 2) k r).2.2

theorem linCombRows_spec (U : ℕ) (w : ℕ → ℕ) (sz acc m : ℕ) :
    (linCombRows U w sz acc m).1 = sz + 3 * m ∧
    (linCombRows U w sz acc m).2.2.length = 3 * m := by
  induction m with
  | zero => simp [linCombRows]
  | succ m ih =>
    simp only [linCombRows, List.length_append, List.length_cons, List.length_nil]
    omega

theorem powExpRows_spec (sz acc cur e : ℕ) :
    (powExpRows sz acc cur e).1 = sz + powGateCount e ∧
    (powExpRows sz acc cur e).2.2.length = powGateCount e := by
  induction e using Nat.strongRecOn generalizing sz acc cur with
  | ind n ih =>
    cases n with
    | zero => simp [powExpRows, powGateCount]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      rw [powExpRows, powGateCount]
      dsimp only
      by_cases hodd : (m + 1) % 2 = 1 <;> by_cases hhalf : (m + 1) / 2 > 0 <;>
        simp only [hodd, hhalf, if_true, if_false, List.length_append, List.length_cons,
          List.length_nil]
      · have hrec := ih ((m + 1) / 2) hlt (sz + 1 + 1) sz (sz + 1)
        omega
      · have hrec := ih ((m + 1) / 2) hlt (sz + 1) sz cur
        omega
      · have hrec := ih ((m + 1) / 2) hlt (sz + 1) acc sz
        omega
      · have hrec := ih ((m + 1) / 2) hlt sz acc cur
        omega

theorem powRowsList_spec (k p U : ℕ) (w : ℕ → ℕ → ℕ) (sz totalAcc r : ℕ) :
    (powRowsList k p U w sz totalAcc r).1 = sz + r * (3 * k + powGateCount p + 1) ∧
    (powRowsList k p U w sz totalAcc r).2.2.length = r * (3 * k + powGateCount p + 1) := by
  induction r with
  | zero => simp [powRowsList]
  | succ i ih =>
    simp only [powRowsList, List.length_append, List.length_cons, List.length_nil]
    have h1 := linCombRows_spec U (w i) (powRowsList k p U w sz totalAcc i).1 k k
    have h2 := powExpRows_spec (linCombRows U (w i) (powRowsList k p U w sz totalAcc i).1 k k).1
      (k + 1) (linCombRows U (w i) (powRowsList k p U w sz totalAcc i).1 k k).2.1 p
    have hmul : (i + 1) * (3 * k + powGateCount p + 1) =
        i * (3 * k + powGateCount p + 1) + (3 * k + powGateCount p + 1) := Nat.succ_mul _ _
    omega

theorem powBlockRows_length (k r p U : ℕ) (w : ℕ → ℕ → ℕ) :
    (powBlockRows k r p U w).length = powBlockSize k r p := by
  unfold powBlockRows powBlockSize
  have h := (powRowsList_spec k p U w (k + 2) k r).2
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, h]

/-! ## 2. Monotone `BuiltDAG` and extension invariants -/

/-- A constructed `DAG k size` together with its `RatRow` representation and `SafeAtZero` proof. -/
structure BuiltDAG (k U : ℕ) where
  size : ℕ
  dag : Circuit.DAG k size
  rows : List Rational.RatRow
  rep : Rational.RowsRep (2 * Nat.clog 2 U + 1) dag rows
  safe : dag.Defined (fun _ => 0)

/-- `Extends b1 b2` records that `b2` extends `b1` without altering any earlier gate's value or
formal degree. -/
structure Extends {k U : ℕ} (b1 b2 : BuiltDAG k U) : Prop where
  le : b1.size ≤ b2.size
  val_eq : ∀ (z : Fin k → ℝ) (i : Fin b1.size),
    (b2.dag.values z)[i.val]'(lt_of_lt_of_le i.isLt le) = (b1.dag.values z)[i.val]
  deg_eq : ∀ (i : Fin b1.size),
    b2.dag.degrees[i.val]'(lt_of_lt_of_le i.isLt le) = b1.dag.degrees[i.val]

namespace BuiltDAG

variable {k U : ℕ}

theorem Extends.refl (b : BuiltDAG k U) : Extends b b :=
  ⟨le_rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Extends.trans {b1 b2 b3 : BuiltDAG k U} (h12 : Extends b1 b2) (h23 : Extends b2 b3) :
    Extends b1 b3 :=
  ⟨h12.le.trans h23.le,
   fun z i => (h23.val_eq z ⟨i.val, lt_of_lt_of_le i.isLt h12.le⟩).trans (h12.val_eq z i),
   fun i => (h23.deg_eq ⟨i.val, lt_of_lt_of_le i.isLt h12.le⟩).trans (h12.deg_eq i)⟩

def pushInput (b : BuiltDAG k U) (j : Fin k) : BuiltDAG k U where
  size := b.size + 1
  dag := b.dag.snoc (.input j)
  rows := b.rows ++ [(0, j.val, 0, ((0, 0), 0))]
  rep := Rational.RowsRep.snoc b.rep ⟨ratio_fits_zero _, rfl, rfl, rfl⟩
  safe := ⟨b.safe, trivial⟩

noncomputable def pushConst (b : BuiltDAG k U) (num den : ℕ)
    (hfit : SignedRatio.Fits ((num, 0), den) (2 * Nat.clog 2 U + 1)) : BuiltDAG k U where
  size := b.size + 1
  dag := b.dag.snoc (.constant ((num : ℝ) / den)
    (div_nonneg (Nat.cast_nonneg num) (Nat.cast_nonneg den)))
  rows := b.rows ++ [(1, 0, 0, ((num, 0), den))]
  rep := Rational.RowsRep.snoc b.rep ⟨hfit, rfl, rfl, rfl, ratio_model_grid num den⟩
  safe := ⟨b.safe, trivial⟩

def pushAdd (b : BuiltDAG k U) (l r : Fin b.size) : BuiltDAG k U where
  size := b.size + 1
  dag := b.dag.snoc (.add l r)
  rows := b.rows ++ [(2, l.val, r.val, ((0, 0), 0))]
  rep := Rational.RowsRep.snoc b.rep ⟨ratio_fits_zero _, rfl, rfl, rfl⟩
  safe := ⟨b.safe, trivial⟩

def pushMul (b : BuiltDAG k U) (l r : Fin b.size) : BuiltDAG k U where
  size := b.size + 1
  dag := b.dag.snoc (.mul l r)
  rows := b.rows ++ [(3, l.val, r.val, ((0, 0), 0))]
  rep := Rational.RowsRep.snoc b.rep ⟨ratio_fits_zero _, rfl, rfl, rfl⟩
  safe := ⟨b.safe, trivial⟩

theorem extends_pushInput (b : BuiltDAG k U) (j : Fin k) : Extends b (b.pushInput j) :=
  ⟨Nat.le_succ _, fun z i => Circuit.DAG.values_prior b.dag _ z i,
    fun i => Circuit.DAG.degrees_prior b.dag _ i⟩

theorem extends_pushConst (b : BuiltDAG k U) (num den : ℕ) (hfit) :
    Extends b (b.pushConst num den hfit) :=
  ⟨Nat.le_succ _, fun z i => Circuit.DAG.values_prior b.dag _ z i,
    fun i => Circuit.DAG.degrees_prior b.dag _ i⟩

theorem extends_pushAdd (b : BuiltDAG k U) (l r : Fin b.size) : Extends b (b.pushAdd l r) :=
  ⟨Nat.le_succ _, fun z i => Circuit.DAG.values_prior b.dag _ z i,
    fun i => Circuit.DAG.degrees_prior b.dag _ i⟩

theorem extends_pushMul (b : BuiltDAG k U) (l r : Fin b.size) : Extends b (b.pushMul l r) :=
  ⟨Nat.le_succ _, fun z i => Circuit.DAG.values_prior b.dag _ z i,
    fun i => Circuit.DAG.degrees_prior b.dag _ i⟩

theorem pushConst_val (b : BuiltDAG k U) (num den : ℕ) (hfit) (z : Fin k → ℝ) :
    ((b.pushConst num den hfit).dag.values z)[b.size]'(Nat.lt_succ_self _) =
      (num : ℝ) / den :=
  Circuit.DAG.values_last b.dag _ z

theorem pushConst_deg (b : BuiltDAG k U) (num den : ℕ) (hfit) :
    (b.pushConst num den hfit).dag.degrees[b.size]'(Nat.lt_succ_self _) = 1 :=
  Circuit.DAG.degrees_last b.dag _

theorem pushAdd_val (b : BuiltDAG k U) (l r : Fin b.size) (z : Fin k → ℝ) :
    ((b.pushAdd l r).dag.values z)[b.size]'(Nat.lt_succ_self _) =
      (b.dag.values z)[l.val] + (b.dag.values z)[r.val] :=
  Circuit.DAG.values_last b.dag _ z

theorem pushAdd_deg (b : BuiltDAG k U) (l r : Fin b.size) :
    (b.pushAdd l r).dag.degrees[b.size]'(Nat.lt_succ_self _) =
      max b.dag.degrees[l.val] b.dag.degrees[r.val] :=
  Circuit.DAG.degrees_last b.dag _

theorem pushMul_val (b : BuiltDAG k U) (l r : Fin b.size) (z : Fin k → ℝ) :
    ((b.pushMul l r).dag.values z)[b.size]'(Nat.lt_succ_self _) =
      (b.dag.values z)[l.val] * (b.dag.values z)[r.val] :=
  Circuit.DAG.values_last b.dag _ z

theorem pushMul_deg (b : BuiltDAG k U) (l r : Fin b.size) :
    (b.pushMul l r).dag.degrees[b.size]'(Nat.lt_succ_self _) =
      b.dag.degrees[l.val] + b.dag.degrees[r.val] :=
  Circuit.DAG.degrees_last b.dag _

end BuiltDAG

/-! ## 3. Base DAG (`k` inputs + `0` + `1`) -/

private def buildInputs {k U : ℕ} : (t : ℕ) → t ≤ k → BuiltDAG k U
  | 0, _ => ⟨0, .empty, [], .nil, trivial⟩
  | t + 1, ht => (buildInputs t (by omega)).pushInput ⟨t, ht⟩

private theorem buildInputs_size {k U : ℕ} (t : ℕ) (ht : t ≤ k) :
    (buildInputs (k := k) (U := U) t ht).size = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [buildInputs, BuiltDAG.pushInput, ih]

private theorem buildInputs_rows {k U : ℕ} (t : ℕ) (ht : t ≤ k) :
    (buildInputs (k := k) (U := U) t ht).rows =
      (List.range t).map (fun i => (0, i, 0, ((0, 0), 0))) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [buildInputs, BuiltDAG.pushInput, List.range_succ, ih]

private theorem buildInputs_values {k U : ℕ} (t : ℕ) (ht : t ≤ k) (z : Fin k → ℝ)
    (i : Fin (buildInputs (k := k) (U := U) t ht).size) :
    ((buildInputs (k := k) (U := U) t ht).dag.values z)[i.val] =
      z ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt (buildInputs_size t ht)) ht⟩ := by
  induction t with
  | zero =>
    have h := lt_of_lt_of_eq i.isLt (buildInputs_size 0 ht)
    omega
  | succ t ih =>
    cases i using Fin.lastCases with
    | last =>
      have hval := Circuit.DAG.values_last (buildInputs (k := k) (U := U) t (by omega)).dag
        (Circuit.Gate.input ⟨t, ht⟩) z
      refine hval.trans ?_
      dsimp only [Circuit.Gate.eval]
      congr 1
      apply Fin.ext
      exact (buildInputs_size t (by omega)).symm
    | cast i' =>
      have he := BuiltDAG.extends_pushInput (buildInputs (k := k) (U := U) t (by omega)) ⟨t, ht⟩
      exact (he.val_eq z i').trans (ih (by omega) i')

private theorem buildInputs_degrees {k U : ℕ} (t : ℕ) (ht : t ≤ k)
    (i : Fin (buildInputs (k := k) (U := U) t ht).size) :
    (buildInputs (k := k) (U := U) t ht).dag.degrees[i.val] = 1 := by
  induction t with
  | zero =>
    have h := lt_of_lt_of_eq i.isLt (buildInputs_size 0 ht)
    omega
  | succ t ih =>
    cases i using Fin.lastCases with
    | last =>
      exact Circuit.DAG.degrees_last (buildInputs (k := k) (U := U) t (by omega)).dag
        (Circuit.Gate.input ⟨t, ht⟩)
    | cast i' =>
      have he := BuiltDAG.extends_pushInput (buildInputs (k := k) (U := U) t (by omega)) ⟨t, ht⟩
      exact (he.deg_eq i').trans (ih (by omega) i')

private theorem powBaseH0 (U : ℕ) :
    SignedRatio.Fits ((0, 0), 1) (2 * Nat.clog 2 U + 1) :=
  ⟨by change 0 + 0 ≤ _; exact Nat.zero_le _, by change 1 ≤ _; exact Nat.one_le_two_pow⟩

private theorem powBaseH1 (U : ℕ) :
    SignedRatio.Fits ((1, 0), 1) (2 * Nat.clog 2 U + 1) :=
  ⟨by change 1 + 0 ≤ _; exact Nat.one_le_two_pow, by change 1 ≤ _; exact Nat.one_le_two_pow⟩

/-- Base DAG of `k + 2` gates: `k` inputs at `0..k-1`, `0` at `k`, `1` at `k+1`. -/
noncomputable def powBaseDAG (k U : ℕ) : BuiltDAG k U :=
  let b0 := buildInputs (k := k) (U := U) k le_rfl
  (b0.pushConst 0 1 (powBaseH0 U)).pushConst 1 1 (powBaseH1 U)

theorem powBaseDAG_size (k U : ℕ) : (powBaseDAG k U).size = k + 2 := by
  simp [powBaseDAG, BuiltDAG.pushConst, buildInputs_size]

theorem powBaseDAG_rows (k U : ℕ) :
    (powBaseDAG k U).rows =
      (List.range k).map (fun i => (0, i, 0, ((0, 0), 0))) ++
        [(1, 0, 0, ((0, 0), 1)), (1, 0, 0, ((1, 0), 1))] := by
  simp [powBaseDAG, BuiltDAG.pushConst, buildInputs_rows, List.append_assoc]

theorem powBaseDAG_input_val (k U : ℕ) (z : Fin k → ℝ) (t : Fin k) :
    ((powBaseDAG k U).dag.values z)[t.val]'(by rw [powBaseDAG_size]; omega) = z t := by
  unfold powBaseDAG
  let b0 := buildInputs (k := k) (U := U) k le_rfl
  have he1 := BuiltDAG.extends_pushConst b0 0 1 (powBaseH0 U)
  have he2 := BuiltDAG.extends_pushConst (b0.pushConst 0 1 (powBaseH0 U)) 1 1 (powBaseH1 U)
  have he := BuiltDAG.Extends.trans he1 he2
  have hlt : t.val < b0.size := by rw [buildInputs_size]; exact t.isLt
  rw [he.val_eq z ⟨t.val, hlt⟩]
  exact buildInputs_values k le_rfl z ⟨t.val, hlt⟩

theorem powBaseDAG_zero_val (k U : ℕ) (z : Fin k → ℝ) :
    ((powBaseDAG k U).dag.values z)[k]'(by rw [powBaseDAG_size]; omega) = 0 := by
  unfold powBaseDAG
  let b0 := buildInputs (k := k) (U := U) k le_rfl
  have hsz : b0.size = k := buildInputs_size k le_rfl
  let b1 := b0.pushConst 0 1 (powBaseH0 U)
  have he2 := BuiltDAG.extends_pushConst b1 1 1 (powBaseH1 U)
  have hlt : k < b1.size := by simp [b1, BuiltDAG.pushConst, hsz]
  rw [he2.val_eq z ⟨k, hlt⟩]
  have hval := BuiltDAG.pushConst_val b0 0 1 (powBaseH0 U) z
  simp only [hsz] at hval
  simpa [b1] using hval

theorem powBaseDAG_one_val (k U : ℕ) (z : Fin k → ℝ) :
    ((powBaseDAG k U).dag.values z)[k + 1]'(by rw [powBaseDAG_size]; omega) = 1 := by
  unfold powBaseDAG
  let b0 := buildInputs (k := k) (U := U) k le_rfl
  let b1 := b0.pushConst 0 1 (powBaseH0 U)
  have hsz : b1.size = k + 1 := by simp [b1, BuiltDAG.pushConst, b0, buildInputs_size]
  have hval := BuiltDAG.pushConst_val b1 1 1 (powBaseH1 U) z
  simp only [hsz] at hval
  simpa [b1] using hval

theorem powBaseDAG_degrees (k U : ℕ) (i : Fin (powBaseDAG k U).size) :
    (powBaseDAG k U).dag.degrees[i.val] = 1 := by
  let b0 := buildInputs (k := k) (U := U) k le_rfl
  let b1 := b0.pushConst 0 1 (powBaseH0 U)
  have he1 := BuiltDAG.extends_pushConst b0 0 1 (powBaseH0 U)
  have he2 := BuiltDAG.extends_pushConst b1 1 1 (powBaseH1 U)
  cases i using Fin.lastCases with
  | last => exact BuiltDAG.pushConst_deg b1 1 1 (powBaseH1 U)
  | cast i1 =>
    refine (he2.deg_eq i1).trans ?_
    cases i1 using Fin.lastCases with
    | last => exact BuiltDAG.pushConst_deg b0 0 1 (powBaseH0 U)
    | cast i2 => exact (he1.deg_eq i2).trans (buildInputs_degrees k le_rfl i2)

/-! ## 4. Linear combination builder (`appendLinComb`) -/

/-- Result of appending gates to `b`, bundling the extension witness and output gate index. -/
structure Appended {k U : ℕ} (b : BuiltDAG k U) where
  dag : BuiltDAG k U
  ext : Extends b dag
  out : Fin dag.size

/-- Append `∑_{t < m} (w t / U) * z t` to `b`, given input gates `0..k-1` and initial `acc`. -/
noncomputable def appendLinComb {k U : ℕ} (w : ℕ → ℕ) (hw : ∀ t < k, w t ≤ U ^ 2)
    (b : BuiltDAG k U) (hkb : k ≤ b.size) (acc : Fin b.size) :
    (m : ℕ) → m ≤ k → Appended b
  | 0, _ => ⟨b, BuiltDAG.Extends.refl b, acc⟩
  | m + 1, hm =>
    let r := appendLinComb w hw b hkb acc m (by omega)
    let b1 := r.dag.pushConst (w m) U (ratio_fits_grid (w m) U (hw m hm))
    have he1 : Extends r.dag b1 := BuiltDAG.extends_pushConst _ _ _ _
    let cIdx : Fin b1.size := ⟨r.dag.size, Nat.lt_succ_self _⟩
    let zIdx : Fin b1.size := ⟨m, by have := r.ext.le; simp [b1, BuiltDAG.pushConst]; omega⟩
    let b2 := b1.pushMul cIdx zIdx
    have he2 : Extends b1 b2 := BuiltDAG.extends_pushMul _ _ _
    let mIdx : Fin b2.size := ⟨b1.size, Nat.lt_succ_self _⟩
    let aIdx : Fin b2.size := ⟨r.out.val, lt_of_lt_of_le r.out.isLt (he1.le.trans he2.le)⟩
    let b3 := b2.pushAdd aIdx mIdx
    have he3 : Extends b2 b3 := BuiltDAG.extends_pushAdd _ _ _
    ⟨b3, BuiltDAG.Extends.trans r.ext (BuiltDAG.Extends.trans he1 (BuiltDAG.Extends.trans he2 he3)),
      ⟨b2.size, Nat.lt_succ_self _⟩⟩

theorem appendLinComb_spec {k U : ℕ} (w : ℕ → ℕ) (hw : ∀ t < k, w t ≤ U ^ 2)
    (b : BuiltDAG k U) (hkb : k ≤ b.size) (acc : Fin b.size)
    (hZ : ∀ (z : Fin k → ℝ) (t : Fin k), (b.dag.values z)[t.val]'(lt_of_lt_of_le t.isLt hkb) = z t)
    (hZdeg : ∀ (t : Fin k), b.dag.degrees[t.val]'(lt_of_lt_of_le t.isLt hkb) = 1)
    (hAccDeg : b.dag.degrees[acc.val] ≤ 2)
    (D : ℕ) (hD2 : 2 ≤ D) (hDeg : ∀ i : Fin b.size, b.dag.degrees[i.val] ≤ D)
    (m : ℕ) (hm : m ≤ k) :
    let res := appendLinComb w hw b hkb acc m hm
    let lr := linCombRows U w b.size acc.val m
    res.dag.size = lr.1 ∧
    res.out.val = lr.2.1 ∧
    res.dag.rows = b.rows ++ lr.2.2 ∧
    (∀ z : Fin k → ℝ,
      (res.dag.dag.values z)[res.out.val] =
        (b.dag.values z)[acc.val] +
          ∑ t : Fin m, (w t.val : ℝ) / U * z ⟨t.val, lt_of_lt_of_le t.isLt hm⟩) ∧
    res.dag.dag.degrees[res.out.val] ≤ 2 ∧
    (∀ i : Fin res.dag.size, res.dag.dag.degrees[i.val] ≤ D) := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, by simp [appendLinComb, linCombRows], fun z => by simp [appendLinComb],
      hAccDeg, hDeg⟩
  | succ m ih =>
    obtain ⟨hsz, hout, hrows, hval, hadeg, halldeg⟩ := ih (by omega)
    dsimp only [appendLinComb, linCombRows]
    set r := appendLinComb w hw b hkb acc m (by omega)
    set b1 := r.dag.pushConst (w m) U (ratio_fits_grid (w m) U (hw m hm))
    set cIdx : Fin b1.size := ⟨r.dag.size, Nat.lt_succ_self _⟩
    set zIdx : Fin b1.size := ⟨m, by have := r.ext.le; simp [b1, BuiltDAG.pushConst]; omega⟩
    set b2 := b1.pushMul cIdx zIdx
    set mIdx : Fin b2.size := ⟨b1.size, Nat.lt_succ_self _⟩
    set aIdx : Fin b2.size := ⟨r.out.val, lt_of_lt_of_le r.out.isLt
      ((BuiltDAG.extends_pushConst _ _ _ _).le.trans (BuiltDAG.extends_pushMul _ _ _).le)⟩
    set b3 := b2.pushAdd aIdx mIdx
    have hb1sz : b1.size = r.dag.size + 1 := rfl
    have hb2sz : b2.size = r.dag.size + 2 := rfl
    have hb3sz : b3.size = r.dag.size + 3 := rfl
    have hsz' : b3.size = (linCombRows U w b.size acc.val m).1 + 3 := by omega
    have hout' : b2.size = (linCombRows U w b.size acc.val m).1 + 2 := by omega
    have hrows' : b3.rows = b.rows ++ ((linCombRows U w b.size acc.val m).2.2 ++
        [(1, 0, 0, ((w m, 0), U)),
         (3, (linCombRows U w b.size acc.val m).1, m, ((0, 0), 0)),
         (2, (linCombRows U w b.size acc.val m).2.1,
           (linCombRows U w b.size acc.val m).1 + 1, ((0, 0), 0))]) := by
      simp only [b3, b2, b1, BuiltDAG.pushAdd, BuiltDAG.pushMul, BuiltDAG.pushConst, cIdx, zIdx,
        mIdx, aIdx, hrows, hsz, hout, List.append_assoc, List.cons_append, List.nil_append]
    have hval' : ∀ z : Fin k → ℝ,
        (b3.dag.values z)[b2.size]'(Nat.lt_succ_self _) =
          (b.dag.values z)[acc.val] +
            ∑ t : Fin (m + 1), (w t.val : ℝ) / U * z ⟨t.val, lt_of_lt_of_le t.isLt hm⟩ := by
      intro z
      rw [BuiltDAG.pushAdd_val]
      have h12 := BuiltDAG.Extends.trans (BuiltDAG.extends_pushConst r.dag (w m) U _)
        (BuiltDAG.extends_pushMul b1 cIdx zIdx)
      have ha : (b2.dag.values z)[aIdx.val] = (r.dag.dag.values z)[r.out.val] :=
        h12.val_eq z r.out
      have hm1 : (b2.dag.values z)[mIdx.val] =
          (b1.dag.values z)[cIdx.val] * (b1.dag.values z)[zIdx.val] :=
        BuiltDAG.pushMul_val b1 cIdx zIdx z
      have hc : (b1.dag.values z)[cIdx.val] = (w m : ℝ) / U :=
        BuiltDAG.pushConst_val r.dag (w m) U _ z
      have hz : (b1.dag.values z)[zIdx.val] = z ⟨m, hm⟩ := by
        have hrb := BuiltDAG.Extends.trans r.ext
          (BuiltDAG.extends_pushConst r.dag (w m) U (ratio_fits_grid (w m) U (hw m hm)))
        rw [hrb.val_eq z ⟨m, lt_of_lt_of_le hm hkb⟩]
        exact hZ z ⟨m, hm⟩
      rw [ha, hm1, hc, hz, hval z, Fin.sum_univ_castSucc]
      simp [add_assoc]
    have hcdeg : b1.dag.degrees[cIdx.val] = 1 :=
      BuiltDAG.pushConst_deg r.dag (w m) U (ratio_fits_grid (w m) U (hw m hm))
    have hzdeg : b1.dag.degrees[zIdx.val] = 1 := by
      have hrb := BuiltDAG.Extends.trans r.ext
        (BuiltDAG.extends_pushConst r.dag (w m) U (ratio_fits_grid (w m) U (hw m hm)))
      rw [hrb.deg_eq ⟨m, lt_of_lt_of_le hm hkb⟩]
      exact hZdeg ⟨m, hm⟩
    have hmdeg : b2.dag.degrees[mIdx.val] = 2 := by
      have h := BuiltDAG.pushMul_deg b1 cIdx zIdx
      change (b1.pushMul cIdx zIdx).dag.degrees[b1.size]'(Nat.lt_succ_self _) = 2
      rw [h, hcdeg, hzdeg]
    have hadeg2 : b2.dag.degrees[aIdx.val] ≤ 2 := by
      have h12 := BuiltDAG.Extends.trans
        (BuiltDAG.extends_pushConst r.dag (w m) U (ratio_fits_grid (w m) U (hw m hm)))
        (BuiltDAG.extends_pushMul b1 cIdx zIdx)
      rw [h12.deg_eq r.out]
      exact hadeg
    have houtdeg : b3.dag.degrees[b2.size]'(Nat.lt_succ_self _) ≤ 2 := by
      rw [BuiltDAG.pushAdd_deg, hmdeg]
      exact max_le hadeg2 le_rfl
    have he1 := BuiltDAG.extends_pushConst r.dag (w m) U (ratio_fits_grid (w m) U (hw m hm))
    have he2 := BuiltDAG.extends_pushMul b1 cIdx zIdx
    have he3 := BuiltDAG.extends_pushAdd b2 aIdx mIdx
    have halldeg' : ∀ i : Fin b3.size, b3.dag.degrees[i.val] ≤ D := by
      intro i
      cases i using Fin.lastCases with
      | last => exact houtdeg.trans hD2
      | cast i2 =>
        refine (he3.deg_eq i2).trans_le ?_
        cases i2 using Fin.lastCases with
        | last => exact hmdeg.trans_le hD2
        | cast i1 =>
          refine (he2.deg_eq i1).trans_le ?_
          cases i1 using Fin.lastCases with
          | last => exact hcdeg.trans_le (by omega)
          | cast i0 => exact (he1.deg_eq i0).trans_le (halldeg i0)
    exact ⟨hsz', hout', hrows', hval', houtdeg, halldeg'⟩

/-! ## 5. Binary exponentiation builder (`appendPowExp`) -/

/-- Fuel-indexed LSB-first binary exponentiation (structurally recursive on `fuel`). -/
private def appendPowExpAux {k U : ℕ} :
    (fuel : ℕ) → (b : BuiltDAG k U) → Fin b.size → Fin b.size → ℕ → Appended b
  | 0, b, acc, _, _ => ⟨b, BuiltDAG.Extends.refl b, acc⟩
  | fuel + 1, b, acc, cur, e =>
    match e with
    | 0 => ⟨b, BuiltDAG.Extends.refl b, acc⟩
    | m + 1 =>
      if (m + 1) % 2 = 1 then
        let b1 := b.pushMul acc cur
        let he1 := BuiltDAG.extends_pushMul b acc cur
        let acc1 : Fin b1.size := ⟨b.size, Nat.lt_succ_self _⟩
        let cur1 : Fin b1.size := ⟨cur.val, lt_of_lt_of_le cur.isLt he1.le⟩
        if (m + 1) / 2 > 0 then
          let b2 := b1.pushMul cur1 cur1
          let he2 := BuiltDAG.extends_pushMul b1 cur1 cur1
          let acc2 : Fin b2.size := ⟨acc1.val, lt_of_lt_of_le acc1.isLt he2.le⟩
          let cur2 : Fin b2.size := ⟨b1.size, Nat.lt_succ_self _⟩
          let r3 := appendPowExpAux fuel b2 acc2 cur2 ((m + 1) / 2)
          ⟨r3.dag, BuiltDAG.Extends.trans he1 (BuiltDAG.Extends.trans he2 r3.ext), r3.out⟩
        else
          let r3 := appendPowExpAux fuel b1 acc1 cur1 ((m + 1) / 2)
          ⟨r3.dag, BuiltDAG.Extends.trans he1 r3.ext, r3.out⟩
      else
        if (m + 1) / 2 > 0 then
          let b2 := b.pushMul cur cur
          let he2 := BuiltDAG.extends_pushMul b cur cur
          let acc2 : Fin b2.size := ⟨acc.val, lt_of_lt_of_le acc.isLt he2.le⟩
          let cur2 : Fin b2.size := ⟨b.size, Nat.lt_succ_self _⟩
          let r3 := appendPowExpAux fuel b2 acc2 cur2 ((m + 1) / 2)
          ⟨r3.dag, BuiltDAG.Extends.trans he2 r3.ext, r3.out⟩
        else
          appendPowExpAux fuel b acc cur ((m + 1) / 2)

/-- Append LSB-first binary exponentiation of `e` starting from `(acc, cur)` in `b`. -/
def appendPowExp {k U : ℕ} (b : BuiltDAG k U) (acc cur : Fin b.size) (e : ℕ) : Appended b :=
  appendPowExpAux e b acc cur e

set_option maxHeartbeats 600000 in -- 3-branch structural induction over BuiltDAG extensions
private theorem appendPowExpAux_spec {k U : ℕ} (fuel : ℕ) :
    ∀ (e : ℕ) (_ : e ≤ fuel) (b : BuiltDAG k U) (acc cur : Fin b.size) (D : ℕ),
      b.dag.degrees[acc.val] + e * b.dag.degrees[cur.val] ≤ D →
      (∀ i : Fin b.size, b.dag.degrees[i.val] ≤ D) →
      let res := appendPowExpAux fuel b acc cur e
      let pr := powExpRows b.size acc.val cur.val e
      res.dag.size = pr.1 ∧
      res.out.val = pr.2.1 ∧
      res.dag.rows = b.rows ++ pr.2.2 ∧
      (∀ z : Fin k → ℝ,
        (res.dag.dag.values z)[res.out.val] =
          (b.dag.values z)[acc.val] * ((b.dag.values z)[cur.val]) ^ e) ∧
      res.dag.dag.degrees[res.out.val] ≤ b.dag.degrees[acc.val] + e * b.dag.degrees[cur.val] ∧
      (∀ i : Fin res.dag.size, res.dag.dag.degrees[i.val] ≤ D) := by
  induction fuel with
  | zero =>
    intro e he b acc cur D _ hDeg
    have he0 : e = 0 := by omega
    subst he0
    refine ⟨by simp [appendPowExpAux, powExpRows], by simp [appendPowExpAux, powExpRows],
      by simp [appendPowExpAux, powExpRows], fun _ => by simp [appendPowExpAux],
      by simp [appendPowExpAux], hDeg⟩
  | succ fuel ih =>
    intro e he b acc cur D hDcur hDeg
    cases e with
    | zero =>
      refine ⟨by simp [appendPowExpAux, powExpRows], by simp [appendPowExpAux, powExpRows],
        by simp [appendPowExpAux, powExpRows], fun _ => by simp [appendPowExpAux],
        by simp [appendPowExpAux], hDeg⟩
    | succ m =>
      have hhalf_le : (m + 1) / 2 ≤ fuel := by omega
      let P : Appended b → Prop := fun res =>
        let pr := powExpRows b.size acc.val cur.val (m + 1)
        res.dag.size = pr.1 ∧
        res.out.val = pr.2.1 ∧
        res.dag.rows = b.rows ++ pr.2.2 ∧
        (∀ z : Fin k → ℝ,
          (res.dag.dag.values z)[res.out.val] =
            (b.dag.values z)[acc.val] * ((b.dag.values z)[cur.val]) ^ (m + 1)) ∧
        res.dag.dag.degrees[res.out.val] ≤
          b.dag.degrees[acc.val] + (m + 1) * b.dag.degrees[cur.val] ∧
        (∀ i : Fin res.dag.size, res.dag.dag.degrees[i.val] ≤ D)
      change P (appendPowExpAux (fuel + 1) b acc cur (m + 1))
      by_cases hodd : (m + 1) % 2 = 1 <;> by_cases hhalf : (m + 1) / 2 > 0
      · -- Both odd and half > 0
        let b1' := b.pushMul acc cur
        let he1 := BuiltDAG.extends_pushMul b acc cur
        let acc1 : Fin b1'.size := ⟨b.size, Nat.lt_succ_self _⟩
        let cur1 : Fin b1'.size := ⟨cur.val, lt_of_lt_of_le cur.isLt he1.le⟩
        let b2' := b1'.pushMul cur1 cur1
        let he2 := BuiltDAG.extends_pushMul b1' cur1 cur1
        let acc2 : Fin b2'.size := ⟨acc1.val, lt_of_lt_of_le acc1.isLt he2.le⟩
        let cur2 : Fin b2'.size := ⟨b1'.size, Nat.lt_succ_self _⟩
        let r3 := appendPowExpAux fuel b2' acc2 cur2 ((m + 1) / 2)
        have hres : appendPowExpAux (fuel + 1) b acc cur (m + 1) =
            ⟨r3.dag, BuiltDAG.Extends.trans he1 (BuiltDAG.Extends.trans he2 r3.ext), r3.out⟩ := by
          dsimp only [appendPowExpAux, r3, b2', b1', acc2, cur2, acc1, cur1, he1, he2]
          simp only [hodd, hhalf, if_true]
        rw [hres]
        dsimp only [P]
        rw [powExpRows]
        simp only [hodd, hhalf, if_true]
        have hda1 : b1'.dag.degrees[acc1.val] = b.dag.degrees[acc.val] + b.dag.degrees[cur.val] :=
          BuiltDAG.pushMul_deg b acc cur
        have hdc1 : b1'.dag.degrees[cur1.val] = b.dag.degrees[cur.val] := he1.deg_eq cur
        have hda2 : b2'.dag.degrees[acc2.val] = b.dag.degrees[acc.val] + b.dag.degrees[cur.val] :=
          (he2.deg_eq acc1).trans hda1
        have hdc2 : b2'.dag.degrees[cur2.val] = 2 * b.dag.degrees[cur.val] := by
          have h := BuiltDAG.pushMul_deg b1' cur1 cur1
          change (b1'.pushMul cur1 cur1).dag.degrees[b1'.size]'(Nat.lt_succ_self _) = _
          rw [h, hdc1]; omega
        have heq_deg : b2'.dag.degrees[acc2.val] + ((m + 1) / 2) * b2'.dag.degrees[cur2.val] =
            b.dag.degrees[acc.val] + (m + 1) * b.dag.degrees[cur.val] := by
          rw [hda2, hdc2]
          have : m + 1 = 1 + 2 * ((m + 1) / 2) := by omega
          calc b.dag.degrees[acc.val] + b.dag.degrees[cur.val] +
                ((m + 1) / 2) * (2 * b.dag.degrees[cur.val])
              = b.dag.degrees[acc.val] + (1 + 2 * ((m + 1) / 2)) * b.dag.degrees[cur.val] := by
                ring
            _ = b.dag.degrees[acc.val] + (m + 1) * b.dag.degrees[cur.val] := by rw [← this]
        have hdeg2 : ∀ i : Fin b2'.size, b2'.dag.degrees[i.val] ≤ D := by
          intro i
          cases i using Fin.lastCases with
          | last =>
            have h := BuiltDAG.pushMul_deg b1' cur1 cur1
            change (b1'.pushMul cur1 cur1).dag.degrees[b1'.size]'(Nat.lt_succ_self _) ≤ D
            rw [h, hdc1]
            have : 2 ≤ m + 1 := by omega
            have : 2 * b.dag.degrees[cur.val] ≤ (m + 1) * b.dag.degrees[cur.val] :=
              Nat.mul_le_mul_right _ this
            omega
          | cast i1 =>
            refine (he2.deg_eq i1).trans_le ?_
            cases i1 using Fin.lastCases with
            | last =>
              have h := BuiltDAG.pushMul_deg b acc cur
              change (b.pushMul acc cur).dag.degrees[b.size]'(Nat.lt_succ_self _) ≤ D
              rw [h]
              have : 1 ≤ m + 1 := by omega
              have : b.dag.degrees[cur.val] ≤ (m + 1) * b.dag.degrees[cur.val] :=
                Nat.le_mul_of_pos_left _ this
              omega
            | cast i0 => exact (he1.deg_eq i0).trans_le (hDeg i0)
        have hrec := ih ((m + 1) / 2) hhalf_le b2' acc2 cur2 D (heq_deg.le.trans hDcur) hdeg2
        refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_, hrec.2.2.2.2.2⟩
        · rw [hrec.2.2.1]
          simp only [b2', b1', BuiltDAG.pushMul, acc2, acc1, cur2, cur1, List.append_assoc,
            List.cons_append, List.nil_append]
        · intro z
          rw [hrec.2.2.2.1 z]
          have hva : (b2'.dag.values z)[acc2.val] =
              (b.dag.values z)[acc.val] * (b.dag.values z)[cur.val] :=
            (he2.val_eq z acc1).trans (BuiltDAG.pushMul_val b acc cur z)
          have hvc : (b2'.dag.values z)[cur2.val] = (b.dag.values z)[cur.val] ^ 2 := by
            have h := BuiltDAG.pushMul_val b1' cur1 cur1 z
            change ((b1'.pushMul cur1 cur1).dag.values z)[b1'.size]'(Nat.lt_succ_self _) = _
            rw [h, he1.val_eq z cur, sq]
          rw [hva, hvc, ← pow_mul, mul_assoc, ← pow_succ']
          congr 2; omega
        · exact hrec.2.2.2.2.1.trans heq_deg.le
      · -- Odd, half = 0 (so m + 1 = 1)
        let b1' := b.pushMul acc cur
        let he1 := BuiltDAG.extends_pushMul b acc cur
        let acc1 : Fin b1'.size := ⟨b.size, Nat.lt_succ_self _⟩
        let cur1 : Fin b1'.size := ⟨cur.val, lt_of_lt_of_le cur.isLt he1.le⟩
        let r3 := appendPowExpAux fuel b1' acc1 cur1 ((m + 1) / 2)
        have hres : appendPowExpAux (fuel + 1) b acc cur (m + 1) =
            ⟨r3.dag, BuiltDAG.Extends.trans he1 r3.ext, r3.out⟩ := by
          dsimp only [appendPowExpAux, r3, b1', acc1, cur1, he1]
          simp only [hodd, hhalf, if_true, if_false]
        rw [hres]
        dsimp only [P]
        rw [powExpRows]
        simp only [hodd, hhalf, if_true, if_false]
        have he1_val : m + 1 = 1 := by omega
        have hhalf0 : (m + 1) / 2 = 0 := by omega
        have hda1 : b1'.dag.degrees[acc1.val] = b.dag.degrees[acc.val] + b.dag.degrees[cur.val] :=
          BuiltDAG.pushMul_deg b acc cur
        have hdeg1 : ∀ i : Fin b1'.size, b1'.dag.degrees[i.val] ≤ D := by
          intro i
          cases i using Fin.lastCases with
          | last =>
            have h := BuiltDAG.pushMul_deg b acc cur
            change (b.pushMul acc cur).dag.degrees[b.size]'(Nat.lt_succ_self _) ≤ D
            rw [h]; rw [he1_val, one_mul] at hDcur; exact hDcur
          | cast i0 => exact (he1.deg_eq i0).trans_le (hDeg i0)
        have hdegEq : b1'.dag.degrees[acc1.val] + ((m + 1) / 2) * b1'.dag.degrees[cur1.val] =
            b.dag.degrees[acc.val] + (m + 1) * b.dag.degrees[cur.val] := by
          rw [hhalf0, zero_mul, add_zero, hda1, he1_val, one_mul]
        have hrec := ih ((m + 1) / 2) hhalf_le b1' acc1 cur1 D (hdegEq.le.trans hDcur) hdeg1
        refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_, hrec.2.2.2.2.2⟩
        · rw [hrec.2.2.1]
          simp only [b1', BuiltDAG.pushMul, acc1, cur1, List.append_assoc,
            List.cons_append, List.nil_append]
        · intro z
          rw [hrec.2.2.2.1 z, hhalf0, pow_zero, mul_one, he1_val, pow_one]
          exact BuiltDAG.pushMul_val b acc cur z
        · exact hrec.2.2.2.2.1.trans hdegEq.le
      · -- Even, half > 0
        let b2' := b.pushMul cur cur
        let he2 := BuiltDAG.extends_pushMul b cur cur
        let acc2 : Fin b2'.size := ⟨acc.val, lt_of_lt_of_le acc.isLt he2.le⟩
        let cur2 : Fin b2'.size := ⟨b.size, Nat.lt_succ_self _⟩
        let r3 := appendPowExpAux fuel b2' acc2 cur2 ((m + 1) / 2)
        have hres : appendPowExpAux (fuel + 1) b acc cur (m + 1) =
            ⟨r3.dag, BuiltDAG.Extends.trans he2 r3.ext, r3.out⟩ := by
          dsimp only [appendPowExpAux, r3, b2', acc2, cur2, he2]
          simp only [hodd, hhalf, if_false, if_true]
        rw [hres]
        dsimp only [P]
        rw [powExpRows]
        simp only [hodd, hhalf, if_false, if_true]
        have hda2 : b2'.dag.degrees[acc2.val] = b.dag.degrees[acc.val] := he2.deg_eq acc
        have hdc2 : b2'.dag.degrees[cur2.val] = 2 * b.dag.degrees[cur.val] := by
          have h := BuiltDAG.pushMul_deg b cur cur
          change (b.pushMul cur cur).dag.degrees[b.size]'(Nat.lt_succ_self _) = _
          rw [h]; omega
        have heq_deg : b2'.dag.degrees[acc2.val] + ((m + 1) / 2) * b2'.dag.degrees[cur2.val] =
            b.dag.degrees[acc.val] + (m + 1) * b.dag.degrees[cur.val] := by
          rw [hda2, hdc2]
          have : m + 1 = 2 * ((m + 1) / 2) := by omega
          calc b.dag.degrees[acc.val] + ((m + 1) / 2) * (2 * b.dag.degrees[cur.val])
              = b.dag.degrees[acc.val] + (2 * ((m + 1) / 2)) * b.dag.degrees[cur.val] := by ring
            _ = b.dag.degrees[acc.val] + (m + 1) * b.dag.degrees[cur.val] := by rw [← this]
        have hdeg2 : ∀ i : Fin b2'.size, b2'.dag.degrees[i.val] ≤ D := by
          intro i
          cases i using Fin.lastCases with
          | last =>
            have h := BuiltDAG.pushMul_deg b cur cur
            change (b.pushMul cur cur).dag.degrees[b.size]'(Nat.lt_succ_self _) ≤ D
            rw [h]
            have : 2 ≤ m + 1 := by omega
            have : 2 * b.dag.degrees[cur.val] ≤ (m + 1) * b.dag.degrees[cur.val] :=
              Nat.mul_le_mul_right _ this
            omega
          | cast i0 => exact (he2.deg_eq i0).trans_le (hDeg i0)
        have hrec := ih ((m + 1) / 2) hhalf_le b2' acc2 cur2 D (heq_deg.le.trans hDcur) hdeg2
        refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_, hrec.2.2.2.2.2⟩
        · rw [hrec.2.2.1]
          simp only [b2', BuiltDAG.pushMul, acc2, cur2, List.append_assoc,
            List.cons_append, List.nil_append]
        · intro z
          rw [hrec.2.2.2.1 z, he2.val_eq z acc]
          have hvc : (b2'.dag.values z)[cur2.val] = (b.dag.values z)[cur.val] ^ 2 := by
            have h := BuiltDAG.pushMul_val b cur cur z
            change ((b.pushMul cur cur).dag.values z)[b.size]'(Nat.lt_succ_self _) = _
            rw [h, sq]
          rw [hvc, ← pow_mul]
          congr 2; omega
        · exact hrec.2.2.2.2.1.trans heq_deg.le
      · -- Even, half = 0 — impossible since m + 1 ≥ 1!
        omega

theorem appendPowExp_spec {k U : ℕ} (e : ℕ)
    (b : BuiltDAG k U) (acc cur : Fin b.size) (D : ℕ)
    (hDcur : b.dag.degrees[acc.val] + e * b.dag.degrees[cur.val] ≤ D)
    (hDeg : ∀ i : Fin b.size, b.dag.degrees[i.val] ≤ D) :
    let res := appendPowExp b acc cur e
    let pr := powExpRows b.size acc.val cur.val e
    res.dag.size = pr.1 ∧
    res.out.val = pr.2.1 ∧
    res.dag.rows = b.rows ++ pr.2.2 ∧
    (∀ z : Fin k → ℝ,
      (res.dag.dag.values z)[res.out.val] =
        (b.dag.values z)[acc.val] * ((b.dag.values z)[cur.val]) ^ e) ∧
    res.dag.dag.degrees[res.out.val] ≤ b.dag.degrees[acc.val] + e * b.dag.degrees[cur.val] ∧
    (∀ i : Fin res.dag.size, res.dag.dag.degrees[i.val] ≤ D) :=
  appendPowExpAux_spec e e le_rfl b acc cur D hDcur hDeg

/-! ## 6. Full block circuit (`powBlockCircuit`) for `r ≥ 1`, `p ≥ 1` -/

/-- Append `r` rows of `∑_{t < k} (w i t / U) * z t` raised to power `p` into `totalAcc`. -/
noncomputable def appendPowRows {k U : ℕ} (p : ℕ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2)
    (b : BuiltDAG k U) (hkb : k + 2 ≤ b.size) (totalAcc : Fin b.size) :
    (r : ℕ) → Appended b
  | 0 => ⟨b, BuiltDAG.Extends.refl b, totalAcc⟩
  | i + 1 =>
    let r0 := appendPowRows p w hw b hkb totalAcc i
    have hkb0 : k + 2 ≤ r0.dag.size := hkb.trans r0.ext.le
    let zeroIdx : Fin r0.dag.size := ⟨k, by omega⟩
    let r1 := appendLinComb (w i) (fun t ht => hw i t ht) r0.dag (by omega) zeroIdx k le_rfl
    have hkb1 : k + 2 ≤ r1.dag.size := hkb0.trans r1.ext.le
    let oneIdx : Fin r1.dag.size := ⟨k + 1, by omega⟩
    let r2 := appendPowExp r1.dag oneIdx r1.out p
    let totIdx : Fin r2.dag.size :=
      ⟨r0.out.val, lt_of_lt_of_le r0.out.isLt (r1.ext.le.trans r2.ext.le)⟩
    let b3 := r2.dag.pushAdd totIdx r2.out
    have he3 := BuiltDAG.extends_pushAdd r2.dag totIdx r2.out
    ⟨b3, BuiltDAG.Extends.trans r0.ext (BuiltDAG.Extends.trans r1.ext
        (BuiltDAG.Extends.trans r2.ext he3)),
      ⟨r2.dag.size, Nat.lt_succ_self _⟩⟩

theorem appendPowRows_spec {k U : ℕ} (p : ℕ) (hp : 1 ≤ p) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) (r : ℕ) :
    let b0 := powBaseDAG k U
    let res := appendPowRows p w hw b0 (by rw [powBaseDAG_size])
      ⟨k, by rw [powBaseDAG_size]; omega⟩ r
    let pr := powRowsList k p U w (k + 2) k r
    res.dag.size = pr.1 ∧
    res.out.val = pr.2.1 ∧
    res.dag.rows = powBlockRows k r p U w ∧
    (∀ z : Fin k → ℝ,
      (res.dag.dag.values z)[res.out.val] =
        ∑ i : Fin r, (∑ t : Fin k, (w i.val t.val : ℝ) / U * z t) ^ p) ∧
    (∀ i : Fin res.dag.size, res.dag.dag.degrees[i.val] ≤ 2 * p + 1) := by
  let b0 := powBaseDAG k U
  have hsz0 : b0.size = k + 2 := powBaseDAG_size k U
  have hD : 2 ≤ 2 * p + 1 := by omega
  have hdeg0 : ∀ i : Fin b0.size, b0.dag.degrees[i.val] ≤ 2 * p + 1 := fun i => by
    rw [powBaseDAG_degrees]; omega
  induction r with
  | zero =>
    refine ⟨hsz0, rfl, ?_, fun z => ?_, hdeg0⟩
    · simp [appendPowRows, powBlockRows, powRowsList, powBaseDAG_rows]
    · simp only [appendPowRows, Finset.univ_eq_empty, Finset.sum_empty]
      exact powBaseDAG_zero_val k U z
  | succ i ih =>
    obtain ⟨hsz, hout, hrows, hval, halldeg⟩ := ih
    dsimp only [appendPowRows, powRowsList]
    set r0 := appendPowRows p w hw b0 (by rw [powBaseDAG_size])
      ⟨k, by rw [powBaseDAG_size]; omega⟩ i
    have hkb0 : k + 2 ≤ r0.dag.size := (by rw [hsz0] : k + 2 ≤ b0.size).trans r0.ext.le
    let zeroIdx : Fin r0.dag.size := ⟨k, by omega⟩
    have hZ : ∀ (z : Fin k → ℝ) (t : Fin k),
        (r0.dag.dag.values z)[t.val]'(by omega) = z t := fun z t => by
      rw [r0.ext.val_eq z ⟨t.val, by rw [hsz0]; omega⟩]
      exact powBaseDAG_input_val k U z t
    have hZdeg : ∀ (t : Fin k), r0.dag.dag.degrees[t.val]'(by omega) = 1 := fun t => by
      rw [r0.ext.deg_eq ⟨t.val, by rw [hsz0]; omega⟩]
      exact powBaseDAG_degrees k U ⟨t.val, by rw [hsz0]; omega⟩
    have h0val : ∀ z : Fin k → ℝ, (r0.dag.dag.values z)[zeroIdx.val] = 0 := fun z => by
      dsimp only [zeroIdx]
      rw [r0.ext.val_eq z ⟨k, by rw [hsz0]; omega⟩]
      exact powBaseDAG_zero_val k U z
    have h0deg : r0.dag.dag.degrees[zeroIdx.val] ≤ 2 := by
      dsimp only [zeroIdx]
      rw [r0.ext.deg_eq ⟨k, by rw [hsz0]; omega⟩, powBaseDAG_degrees]; omega
    have hlin := appendLinComb_spec (w i) (fun t ht => hw i t ht) r0.dag (by omega) zeroIdx
      hZ hZdeg h0deg (2 * p + 1) hD halldeg k le_rfl
    set r1 := appendLinComb (w i) (fun t ht => hw i t ht) r0.dag (by omega) zeroIdx k le_rfl
    have hkb1 : k + 2 ≤ r1.dag.size := hkb0.trans r1.ext.le
    let oneIdx : Fin r1.dag.size := ⟨k + 1, by omega⟩
    have h1val : ∀ z : Fin k → ℝ, (r1.dag.dag.values z)[oneIdx.val] = 1 := fun z => by
      have he := BuiltDAG.Extends.trans r0.ext r1.ext
      exact (he.val_eq z ⟨k + 1, by rw [hsz0]; omega⟩).trans (powBaseDAG_one_val k U z)
    have h1deg : r1.dag.dag.degrees[oneIdx.val] = 1 := by
      have he := BuiltDAG.Extends.trans r0.ext r1.ext
      exact (he.deg_eq ⟨k + 1, by rw [hsz0]; omega⟩).trans
        (powBaseDAG_degrees k U ⟨k + 1, by rw [hsz0]; omega⟩)
    have hpow := appendPowExp_spec p r1.dag oneIdx r1.out (2 * p + 1)
      (by
        have h1 : r1.dag.dag.degrees[oneIdx.val] = 1 := h1deg
        have h2 : p * r1.dag.dag.degrees[r1.out.val] ≤ p * 2 :=
          Nat.mul_le_mul_left p hlin.2.2.2.2.1
        omega) hlin.2.2.2.2.2
    set r2 := appendPowExp r1.dag oneIdx r1.out p
    let totIdx : Fin r2.dag.size :=
      ⟨r0.out.val, lt_of_lt_of_le r0.out.isLt (r1.ext.le.trans r2.ext.le)⟩
    let b3 := r2.dag.pushAdd totIdx r2.out
    have he3 := BuiltDAG.extends_pushAdd r2.dag totIdx r2.out
    have hsz1 : r1.dag.size = (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).1 := by
      simpa [hsz] using hlin.1
    have hout1 : r1.out.val =
        (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).2.1 := by
      simpa [hsz] using hlin.2.1
    have hsz2 : r2.dag.size =
        (powExpRows (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).1 (k + 1)
          (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).2.1 p).1 := by
      simpa [oneIdx, hsz1, hout1] using hpow.1
    have hout2 : r2.out.val =
        (powExpRows (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).1 (k + 1)
          (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).2.1 p).2.1 := by
      simpa [oneIdx, hsz1, hout1] using hpow.2.1
    refine ⟨by change r2.dag.size + 1 = _; omega, hsz2, ?_, ?_, ?_⟩
    · change r2.dag.rows ++ [(2, r0.out.val, r2.out.val, ((0, 0), 0))] = _
      have hr2 : r2.dag.rows = r1.dag.rows ++
          (powExpRows (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).1 (k + 1)
            (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).2.1 p).2.2 := by
        simpa [oneIdx, hsz1, hout1] using hpow.2.2.1
      have hr1 : r1.dag.rows = r0.dag.rows ++
          (linCombRows U (w i) (powRowsList k p U w (k + 2) k i).1 k k).2.2 := by
        simpa [zeroIdx, hsz] using hlin.2.2.1
      rw [hr2, hr1, hrows, hout, hout2]
      simp only [powBlockRows, powRowsList, List.append_assoc]
    · intro z
      change (b3.dag.values z)[r2.dag.size]'(Nat.lt_succ_self _) = _
      rw [BuiltDAG.pushAdd_val]
      have htot : (r2.dag.dag.values z)[totIdx.val] = (r0.dag.dag.values z)[r0.out.val] :=
        (BuiltDAG.Extends.trans r1.ext r2.ext).val_eq z r0.out
      have hpowz : (r2.dag.dag.values z)[r2.out.val] =
          (r1.dag.dag.values z)[oneIdx.val] * ((r1.dag.dag.values z)[r1.out.val]) ^ p :=
        hpow.2.2.2.1 z
      have hlinz : (r1.dag.dag.values z)[r1.out.val] =
          (r0.dag.dag.values z)[zeroIdx.val] + ∑ t : Fin k, (w i t.val : ℝ) / U * z t :=
        hlin.2.2.2.1 z
      rw [htot, hval z, hpowz, h1val z, one_mul, hlinz, h0val z, zero_add,
        Fin.sum_univ_castSucc]
      rfl
    · intro idx
      cases idx using Fin.lastCases with
      | last =>
        change b3.dag.degrees[r2.dag.size]'(Nat.lt_succ_self _) ≤ 2 * p + 1
        rw [BuiltDAG.pushAdd_deg]
        refine max_le ?_ (hpow.2.2.2.2.2 r2.out)
        rw [(BuiltDAG.Extends.trans r1.ext r2.ext).deg_eq r0.out]
        exact halldeg r0.out
      | cast idx0 =>
        exact (he3.deg_eq idx0).trans_le (hpow.2.2.2.2.2 idx0)

/-- The complete rational circuit for one block `B` of a `PowInput` (for `r ≥ 1`, `p ≥ 1`). -/
noncomputable def powBlockCircuit {k : ℕ} (r p U : ℕ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) : Circuit k :=
  let b0 := powBaseDAG k U
  let res := appendPowRows p w hw b0 (by rw [powBaseDAG_size])
    ⟨k, by rw [powBaseDAG_size]; omega⟩ r
  ⟨res.dag.size, res.dag.dag, res.out⟩

theorem powBlockCircuit_size {k : ℕ} (r p U : ℕ) (hp : 1 ≤ p) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) :
    (powBlockCircuit (k := k) r p U w hw).size = powBlockSize k r p := by
  have h := (appendPowRows_spec (k := k) (U := U) p hp w hw r).1
  have h2 := (powRowsList_spec k p U w (k + 2) k r).1
  change _ = powBlockSize k r p
  unfold powBlockCircuit powBlockSize
  dsimp only
  omega

theorem powBlockCircuit_out {k : ℕ} (r p U : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) :
    (powBlockCircuit (k := k) r p U w hw).out.val = powBlockSize k r p - 1 := by
  have h := appendPowRows_spec (k := k) (U := U) p hp w hw r
  have hsz := powBlockCircuit_size (k := k) r p U hp w hw
  have hlast : (powRowsList k p U w (k + 2) k r).2.1 =
      (powRowsList k p U w (k + 2) k r).1 - 1 := by
    cases r with
    | zero => omega
    | succ i =>
      simp only [powRowsList]
      omega
  unfold powBlockCircuit at hsz ⊢
  dsimp only at hsz ⊢
  rw [h.2.1, hlast, ← h.1, hsz]

theorem powBlockCircuit_cost {k : ℕ} (r p U : ℕ) (hp : 1 ≤ p) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) (z : Fin k → ℝ) :
    (powBlockCircuit (k := k) r p U w hw).cost z =
      ∑ i : Fin r, (∑ t : Fin k, (w i.val t.val : ℝ) / U * z t) ^ p :=
  (appendPowRows_spec (k := k) (U := U) p hp w hw r).2.2.2.1 z

theorem powBlockCircuit_safe {k : ℕ} (r p U : ℕ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) :
    (powBlockCircuit (k := k) r p U w hw).SafeAtZero :=
  (appendPowRows p w hw (powBaseDAG k U) (by rw [powBaseDAG_size])
    ⟨k, by rw [powBaseDAG_size]; omega⟩ r).dag.safe

theorem powBlockCircuit_degrees {k : ℕ} (r p U : ℕ) (hp : 1 ≤ p) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2)
    (i : Fin (powBlockCircuit (k := k) r p U w hw).size) :
    (powBlockCircuit (k := k) r p U w hw).dag.degrees[i.val] ≤ 2 * p + 1 :=
  (appendPowRows_spec (k := k) (U := U) p hp w hw r).2.2.2.2 i

theorem powBlockCircuit_rowsRep {k : ℕ} (r p U : ℕ) (hp : 1 ≤ p) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i t, t < k → w i t ≤ U ^ 2) :
    Rational.RowsRep (2 * Nat.clog 2 U + 1)
      (powBlockCircuit (k := k) r p U w hw).dag
      (powBlockRows k r p U w) := by
  have hrows := (appendPowRows_spec (k := k) (U := U) p hp w hw r).2.2.1
  rw [← hrows]
  exact (appendPowRows p w hw (powBaseDAG k U) (by rw [powBaseDAG_size])
    ⟨k, by rw [powBaseDAG_size]; omega⟩ r).dag.rep

end BlockFlow.Word.Applications.Direct
