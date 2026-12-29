import BlockFlow.Word.Applications.Direct.PowEmitter
import BlockFlow.Word.Program.Core

/-!
# Direct application `T-pow`: powers of overlapping weighted load totals

Instantiates `CoreProvider PowInput CircuitStore` using the binary-exponentiation DAGs from
`PowCircuit.lean` and the compiled front codec `powFrontRegion` from `PowEmitter.lean`, then
derives `tPow (a : ℕ) : TPow a` from `tCore` + `acceptsCompare_of_acceptsDual`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Formalgo Formalgo.Lib.IR
open Engine Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word.Eval
open BlockFlow.Word.Program

/-! ## 1. Helper lemmas for `PowData` -/

private theorem J_le_m_pow (d : PowData) (ho : Function.Surjective d.group) : d.J ≤ d.m := by
  have hcard : Fintype.card (Fin d.J) ≤ Fintype.card (Fin d.m) :=
    Fintype.card_le_of_surjective d.group ho
  simpa using hcard

private theorem row_nonneg (d : PowData) (B : Fin d.K) (i : Fin d.r) (j : Fin d.J) :
    0 ≤ d.row B i j := by
  unfold PowData.row
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

private theorem sum_row_mul_eq (d : PowData) (B : Fin d.K) (i : Fin d.r) (u : Fin d.J → ℝ) :
    (∑ j : Fin d.J, d.row B i j * u j) =
      ∑ t : Fin (members d.block B).card,
        (d.weight B i t : ℝ) / d.U * u (member d.block B t) := by
  unfold PowData.row
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (member d.block B t)]
  · simp
  · intro j _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pow_row_cost_eq (d : PowData) (B : Fin d.K) (u : Fin d.J → ℝ) :
    (∑ i : Fin d.r, (∑ j : Fin d.J, d.row B i j * u j) ^ d.p) =
      ∑ i : Fin d.r,
        (∑ t : Fin (members d.block B).card,
          (powWeightFn d B i.val t.val : ℝ) / d.U * u (member d.block B t)) ^ d.p := by
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_row_mul_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp [powWeightFn, i.isLt, t.isLt]

private theorem pow_weightFn_le (d : PowData) (hv : d.Valid) (B : Fin d.K)
    (i t : ℕ) (ht : t < (members d.block B).card) :
    powWeightFn d B i t ≤ d.U ^ 2 := by
  by_cases hi : i < d.r
  · simp only [powWeightFn, hi, ht, ↓reduceDIte]
    exact hv.weight_le B ⟨i, hi⟩ ⟨t, ht⟩
  · simp only [powWeightFn, hi, ↓reduceDIte]
    exact Nat.zero_le _

/-! ## 2. Zero-row branch (`r = 0`) -/

private noncomputable def powZeroCircuit1 : Circuit 1 :=
  ⟨1, Circuit.DAG.empty.snoc (.constant 0 le_rfl), ⟨0, by decide⟩⟩

private theorem powZeroCircuit1_cost (z : Fin 1 → ℝ) : powZeroCircuit1.cost z = 0 := by
  unfold powZeroCircuit1 Circuit.cost
  simp [Circuit.DAG.values, Circuit.Gate.eval]

private theorem powZeroCircuit1_safe : powZeroCircuit1.SafeAtZero := ⟨trivial, trivial⟩

private theorem powZeroCircuit1_degrees (i : Fin 1) : powZeroCircuit1.dag.degrees[i.val] ≤ 1 := by
  fin_cases i
  simp [powZeroCircuit1, Circuit.DAG.degrees, Circuit.Gate.degree]

private theorem powZeroCircuit1_rowsRep (U : ℕ) :
    Rational.RowsRep (2 * Nat.clog 2 U + 1) powZeroCircuit1.dag [(1, 0, 0, ((0, 0), 1))] := by
  have hfit : SignedRatio.Fits ((0, 0), 1) (2 * Nat.clog 2 U + 1) :=
    ⟨by change 0 + 0 ≤ _; exact Nat.zero_le _, by change 1 ≤ _; exact Nat.one_le_two_pow⟩
  exact Rational.RowsRep.snoc Rational.RowsRep.nil
    (g := Circuit.Gate.constant 0 le_rfl) (r := (1, 0, 0, ((0, 0), 1)))
    ⟨hfit, rfl, rfl, rfl, by simpa using ratio_model_grid 0 1⟩

private def powZeroJ (m : ℕ) : ℕ := if m = 0 then 0 else 1

private def powZeroGroup (m : ℕ) (e : Fin m) : Fin (powZeroJ m) :=
  ⟨0, by
    by_cases hm : m = 0
    · exfalso; have := e.isLt; omega
    · simp [powZeroJ, hm]⟩

private theorem powZeroGroup_surj (m : ℕ) : Function.Surjective (powZeroGroup m) := by
  intro j
  by_cases hm : m = 0
  · exfalso; have := j.isLt; simp [powZeroJ, hm] at this
  · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
    have := j.isLt; simp [powZeroJ, hm] at this; dsimp [powZeroGroup]; omega

private theorem powZero_members_card (m : ℕ) (B : Fin (powZeroJ m)) :
    (members (id : Fin (powZeroJ m) → Fin (powZeroJ m)) B).card = 1 := by
  have h : members (id : Fin (powZeroJ m) → Fin (powZeroJ m)) B = {B} := by
    ext j; simp [members]
  rw [h, Finset.card_singleton]

private theorem nonneg_convex_local (n : ℕ) : Convex ℝ (BlockFlow.Nonneg n) :=
  fun _ hx _ hy _ _ ha hb _ i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private noncomputable def powZeroBlocks (m : ℕ) : CircuitBlocks where
  K := powZeroJ m
  width := fun _ => 1
  circuit := fun _ => powZeroCircuit1
  safe := fun _ => powZeroCircuit1_safe
  Q := 1
  one_le := le_rfl
  size_le := fun _ => le_rfl
  degree_le := fun _ i => powZeroCircuit1_degrees i

private def powZeroStore (m : ℕ) : CircuitStore :=
  (1, if m = 0 then [] else [(0, 1, 0)], if m = 0 then [] else [(1, 0, 0, ((0, 0), 1))])

private theorem powZeroStore_encodes (m U : ℕ) :
    (powZeroStore m).Encodes (powZeroBlocks m) (2 * Nat.clog 2 U + 1) := by
  refine ⟨rfl, by dsimp only [powZeroStore, powZeroBlocks, powZeroJ]; split_ifs <;> simp, fun B => ?_⟩
  by_cases hm : m = 0
  · exfalso; have := B.isLt; simp [powZeroBlocks, powZeroJ, hm] at this
  · have hB0 : B.val = 0 := by
      have h := B.isLt; simp only [powZeroBlocks, powZeroJ, hm, ↓reduceIte] at h; omega
    refine ⟨0, ?_, ?_⟩
    · dsimp only [powZeroStore, powZeroBlocks]
      simp only [hm, ↓reduceIte, hB0, List.getD_eq_getElem?_getD]
      rfl
    · dsimp only [powZeroStore, powZeroBlocks]
      simp only [hm, ↓reduceIte, List.drop_zero]
      exact powZeroCircuit1_rowsRep U

private noncomputable def powZeroCoreInstance (A : ℕ) (x : PowInput) (hr0 : x.1.r = 0) :
    CoreInstance CircuitStore :=
  let d := x.1
  let hv := x.2
  have hU1 : 1 ≤ d.U := hv.net.eps_pos.trans hv.net.eps_le
  { net := d.toNetData
    valid := hv.net
    J := powZeroJ d.m
    K := powZeroJ d.m
    group := powZeroGroup d.m
    onto := powZeroGroup_surj d.m
    coeff := fun _ => d.U
    coeff_pos := fun _ => hU1
    coeff_le := fun _ => by nlinarith
    block := id
    cost := fun _ _ => 0
    cost_local := fun _ _ _ _ => rfl
    cost_nonneg := fun _ _ _ => le_rfl
    cost_convex := fun _ => convexOn_const 0 (nonneg_convex_local _)
    cost_continuous := fun _ => continuousOn_const
    Lnum := 1
    Lden := 1
    Lden_pos := Nat.one_pos
    Lden_le := by nlinarith
    L_one_le := le_rfl
    smooth := by
      refine ⟨by norm_num, fun _ => ?_⟩
      simp only [Nat.cast_one, div_one]
      have h0 : (fun _ : Fin (powZeroJ d.m) → ℝ => (0 : ℝ)) =
          fun z => ∑ j : Fin (powZeroJ d.m), (0 : ℝ) * z j := by
        ext z; simp
      change Gen.Curvature.CurvatureBound (1 : ℝ) (fun _ : Fin (powZeroJ d.m) → ℝ => (0 : ℝ))
      rw [h0]
      exact Gen.Curvature.linear_cost_curvatureBound (fun _ => 0) (fun _ => le_rfl)
    start_cost := by
      change (∑ _B : Fin (powZeroJ d.m), (0 : ℝ)) ≤ (d.U : ℝ)
      simp only [Finset.sum_const_zero]
      exact Nat.cast_nonneg d.U
    family := (powZeroBlocks d.m).family
    view :=
      { count := rfl
        member := fun B _ => B
        injective := fun _ a b _ => Fin.ext (by
          have ha : a.val < 1 := a.isLt
          have hb : b.val < 1 := b.isLt
          omega)
        covers := fun B j => ⟨fun h => ⟨⟨0, Nat.one_pos⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        cost := fun B z => by
          dsimp only [powZeroBlocks, CircuitBlocks.family, NetData.problem]
          exact (powZeroCircuit1_cost _).symm }
    view_asc := fun B => by
      have hcard : (members (id : Fin (powZeroJ d.m) → Fin (powZeroJ d.m)) B).card = 1 :=
        powZero_members_card d.m B
      apply List.ext_getElem
      · simp [hcard, powZeroBlocks, CircuitBlocks.family]
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        have hi1 : i < 1 := by simpa [powZeroBlocks, CircuitBlocks.family] using h1
        have hmem := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem
          (members (id : Fin (powZeroJ d.m) → Fin (powZeroJ d.m)) B) rfl
          ⟨i, by rw [hcard]; exact hi1⟩)).2
        change B.val = (member (id : Fin (powZeroJ d.m) → Fin (powZeroJ d.m)) B ⟨i, _⟩).val
        rw [show member (id : Fin (powZeroJ d.m) → Fin (powZeroJ d.m)) B ⟨i, _⟩ = B from hmem]
    store := powZeroStore d.m
    κ := 512 * ((1 : ℕ) : ℝ) ^ 4
    W₀ := 2 * Nat.clog 2 d.U + 1
    Tbase := 1
    queryWork := circuitWorkTight A 1 1 1
    queryExp := circuitExponent 1 }

/-! ## 3. Positive-row branch (`r ≥ 1`) -/

private def powPosSMax (d : PowData) : ℕ :=
  powBlockSize (blockArity d.block) d.r d.p

private def powPosQ (d : PowData) : ℕ :=
  max (2 * d.p + 1) (powPosSMax d)

private noncomputable def powPosBlocks (x : PowInput) (_hr : 1 ≤ x.1.r) : CircuitBlocks where
  K := x.1.K
  width := fun B => (members x.1.block B).card
  circuit B :=
    powBlockCircuit x.1.r x.1.p x.1.U (powWeightFn x.1 B) (pow_weightFn_le x.1 x.2 B)
  safe B := powBlockCircuit_safe _ _ _ _ _
  Q := powPosQ x.1
  one_le := le_trans (by omega : 1 ≤ 2 * x.1.p + 1) (le_max_left _ _)
  size_le B := by
    rw [powBlockCircuit_size _ _ _ x.2.exponent]
    refine le_trans ?_ (le_max_right _ _)
    unfold powPosSMax powBlockSize
    have hkB : (members x.1.block B).card ≤ blockArity x.1.block := by
      unfold blockArity
      exact le_trans (Finset.le_sup (f := fun B' => (members x.1.block B').card) (Finset.mem_univ B))
        (le_max_right _ _)
    have hmul : x.1.r * (3 * (members x.1.block B).card + powGateCount x.1.p + 1) ≤
        x.1.r * (3 * blockArity x.1.block + powGateCount x.1.p + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  degree_le B i := by
    have hd := powBlockCircuit_degrees x.1.r x.1.p x.1.U x.2.exponent _ _ i
    exact hd.trans (le_max_left _ _)

private def powPosStore (d : PowData) : CircuitStore :=
  (powPosQ d, powDir d, powRows d)

private theorem clog2_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  have h1 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  exact (Nat.clog_mono_right 2 h1).trans (by rw [Nat.clog_pow _ _ (by decide)])

private theorem powPosStore_encodes (x : PowInput) (hr : 1 ≤ x.1.r) :
    (powPosStore x.1).Encodes (powPosBlocks x hr) (2 * Nat.clog 2 x.1.U + 1) := by
  refine ⟨rfl, by simp [powPosStore, powPosBlocks, powDir], fun B => ?_⟩
  let B' : Fin x.1.K := B
  refine ⟨powGateOff x.1 B'.val, ?_, ?_⟩
  · dsimp only [powPosStore, powPosBlocks]
    have hsz := powBlockCircuit_size x.1.r x.1.p x.1.U x.2.exponent (powWeightFn x.1 B')
      (pow_weightFn_le x.1 x.2 B')
    have hout := powBlockCircuit_out x.1.r x.1.p x.1.U hr x.2.exponent (powWeightFn x.1 B')
      (pow_weightFn_le x.1 x.2 B')
    change (powDir x.1).getD B'.val default =
      (powGateOff x.1 B'.val,
        (powBlockCircuit x.1.r x.1.p x.1.U (powWeightFn x.1 B') (pow_weightFn_le x.1 x.2 B')).size,
        (powBlockCircuit x.1.r x.1.p x.1.U (powWeightFn x.1 B') (pow_weightFn_le x.1 x.2 B')).out.val)
    simp only [powDir, List.getD_eq_getElem?_getD, List.getElem?_ofFn, B'.isLt, ↓reduceDIte,
      Option.getD_some, Fin.eta]
    exact Prod.ext rfl (Prod.ext hsz.symm hout.symm)
  · dsimp only [powPosStore, powPosBlocks]
    set L := List.ofFn fun B0 : Fin x.1.K =>
      powBlockRows (members x.1.block B0).card x.1.r x.1.p x.1.U (powWeightFn x.1 B0)
    have htakeLen : (L.take B'.val).flatten.length = powGateOff x.1 B'.val := by
      have hlenTake : ∀ n (hn : n ≤ x.1.K), (L.take n).flatten.length = powGateOff x.1 n := by
        intro n
        induction n with
        | zero =>
          intro _
          simp only [List.take_zero, List.flatten_nil, List.length_nil, powGateOff]
          symm
          exact Finset.sum_eq_zero fun ⟨j, hj⟩ _ => by omega
        | succ n ih =>
          intro hn
          have hlt : n < L.length := by simp [L]; omega
          rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
            List.flatten_append, List.length_append, ih (by omega), List.flatten_singleton]
          have hgetL : L[n]'hlt = powBlockRows (members x.1.block ⟨n, hn⟩).card x.1.r x.1.p x.1.U
              (powWeightFn x.1 ⟨n, hn⟩) := by simp [L]
          rw [hgetL, powBlockRows_length, powGateOff_succ x.1 n hn]
      exact hlenTake B'.val (Nat.le_of_lt B'.isLt)
    have hBL : B'.val < L.length := by simp [L]
    have hsplit : L = L.take B'.val ++ L[B'.val]'hBL :: L.drop (B'.val + 1) := by
      rw [← List.drop_eq_getElem_cons hBL, List.take_append_drop]
    have hElem : L[B'.val]'hBL = powBlockRows (members x.1.block B').card x.1.r x.1.p x.1.U
        (powWeightFn x.1 B') := by simp [L]
    have hslice : ((powRows x.1).drop (powGateOff x.1 B'.val)).take
        (powBlockCircuit x.1.r x.1.p x.1.U (powWeightFn x.1 B') (pow_weightFn_le x.1 x.2 B')).size =
        powBlockRows (members x.1.block B').card x.1.r x.1.p x.1.U (powWeightFn x.1 B') := by
      rw [powBlockCircuit_size _ _ _ x.2.exponent]
      change (L.flatten.drop (powGateOff x.1 B'.val)).take _ = _
      conv_lhs => rw [hsplit]
      rw [List.flatten_append, List.flatten_cons, hElem, List.drop_append,
        List.drop_eq_nil_of_le (le_of_eq htakeLen), List.nil_append, htakeLen, Nat.sub_self,
        List.drop_zero, List.take_left' (powBlockRows_length _ _ _ _ _)]
    rw [hslice]
    exact powBlockCircuit_rowsRep x.1.r x.1.p x.1.U x.2.exponent _ _

private theorem convexOn_finset_sum_local {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ (BlockFlow.Nonneg n) (f i)) :
    ConvexOn ℝ (BlockFlow.Nonneg n) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) (nonneg_convex_local n)
  | @insert a t ha ih =>
    have h1 : ConvexOn ℝ (BlockFlow.Nonneg n) (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : ConvexOn ℝ (BlockFlow.Nonneg n) (fun x => ∑ i ∈ t, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private noncomputable def powPosCoreInstance (A : ℕ) (x : PowInput) (hr : 1 ≤ x.1.r) :
    CoreInstance CircuitStore :=
  let d := x.1
  let hv := x.2
  let costFn : Fin d.K → (Fin d.J → ℝ) → ℝ :=
    fun B u => ∑ i : Fin d.r, (∑ j : Fin d.J, d.row B i j * u j) ^ d.p
  have hlocal : ∀ B u v, (∀ j, d.block j = B → u j = v j) → costFn B u = costFn B v :=
    fun B u v h => by
      dsimp only [costFn]
      rw [pow_row_cost_eq d B u, pow_row_cost_eq d B v]
      apply Finset.sum_congr rfl; intro i _
      congr 1; apply Finset.sum_congr rfl; intro t _
      have hmem : d.block (member d.block B t) = B :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (members d.block B) rfl t)).2
      rw [h _ hmem]
  have hnonneg : ∀ B u, u ∈ BlockFlow.Nonneg d.J → 0 ≤ costFn B u := fun B u hu =>
    Finset.sum_nonneg fun i _ => pow_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (row_nonneg d B i j) (hu j)) _
  have hconvex : ∀ B, ConvexOn ℝ (BlockFlow.Nonneg d.J) (costFn B) := fun B =>
    convexOn_finset_sum_local Finset.univ (fun i u => (∑ j : Fin d.J, d.row B i j * u j) ^ d.p)
      fun i _ => Applications.Power.convex (d.row B i) d.p (row_nonneg d B i)
  have hcont : ∀ B, ContinuousOn (costFn B) (BlockFlow.Nonneg d.J) := fun B =>
    continuousOn_finsetSum _ fun i _ =>
      ((continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (continuous_apply j).continuousOn).pow d.p)
  { net := d.toNetData
    valid := hv.net
    J := d.J
    K := d.K
    group := d.group
    onto := hv.onto
    coeff := d.coeff
    coeff_pos := hv.coeff_pos
    coeff_le := hv.coeff_le
    block := d.block
    cost := costFn
    cost_local := hlocal
    cost_nonneg := hnonneg
    cost_convex := hconvex
    cost_continuous := hcont
    Lnum := d.p
    Lden := 1
    Lden_pos := Nat.one_pos
    Lden_le := by have hU1 : 1 ≤ d.U := hv.net.eps_pos.trans hv.net.eps_le; nlinarith
    L_one_le := hv.exponent
    smooth := by
      refine ⟨by simp only [Nat.cast_one, div_one]; exact_mod_cast hv.exponent, fun B => ?_⟩
      simp only [Nat.cast_one, div_one]
      exact Gen.Curvature.curvatureBound_finsum (by exact_mod_cast hv.exponent) fun i =>
        Applications.Power.curvature (d.row B i) d.p (row_nonneg d B i) hv.exponent
    start_cost := hv.start_cost
    family := (powPosBlocks x hr).family
    view :=
      { count := rfl
        member := fun B t => member d.block B t
        injective := fun B => ((members d.block B).orderEmbOfFin rfl).injective
        covers := fun B j => by
          constructor
          · intro hj
            have hm : j ∈ members d.block B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            let t := ((members d.block B).orderIsoOfFin rfl).symm ⟨j, hm⟩
            exact ⟨t, congrArg Subtype.val
              (((members d.block B).orderIsoOfFin rfl).apply_symm_apply ⟨j, hm⟩)⟩
          · rintro ⟨t, rfl⟩
            exact (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem (members d.block B) rfl t)).2
        cost := fun B z => by
          let B' : Fin d.K := B
          change (∑ i : Fin d.r, (∑ j : Fin d.J, d.row B' i j * z j) ^ d.p) =
            (powBlockCircuit d.r d.p d.U (powWeightFn d B') (pow_weightFn_le d hv B')).cost
              (fun t => z (member d.block B' t))
          rw [pow_row_cost_eq d B' z, powBlockCircuit_cost _ _ _ hv.exponent]
          rfl }
    view_asc := fun _ => rfl
    store := powPosStore d
    κ := 512 * ((powPosQ d : ℕ) : ℝ) ^ 4
    W₀ := 2 * Nat.clog 2 d.U + 1
    Tbase := powPosSMax d + blockArity d.block + 1
    queryWork := circuitWorkTight A (powPosSMax d) (blockArity d.block) (powPosQ d)
    queryExp := circuitExponent (powPosQ d) }

/-! ## 4. Unified `powCoreInstance` and `CoreProvider PowInput CircuitStore` -/

noncomputable def powCoreInstance (A : ℕ) (x : PowInput) : CoreInstance CircuitStore :=
  if hr : x.1.r = 0 then powZeroCoreInstance A x hr else powPosCoreInstance A x (by omega)

theorem powCoreInstance_net (A : ℕ) (x : PowInput) :
    (powCoreInstance A x).net = x.1.toNetData := by
  unfold powCoreInstance; split_ifs <;> rfl

theorem powCoreInstance_accepts (A : ℕ) (x : PowInput) (y : Output)
    (h : AcceptsCompare (powCoreInstance A x).net
      (fun f => (powCoreInstance A x).inst.objective f)
      (powCoreInstance A x).net.ε (powCoreInstance A x).net.δ y) :
    x.accepts y := by
  generalize hC : powCoreInstance A x = C at h
  by_cases hr : x.1.r = 0
  · have hEq : C = powZeroCoreInstance A x hr := by rw [← hC, powCoreInstance, dif_pos hr]
    subst hEq
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hobj : ∀ f : Fin x.1.m → ℝ, (powZeroCoreInstance A x hr).inst.objective f = x.1.energy f :=
      fun f => by
        change (∑ _B : Fin (powZeroJ x.1.m), (0 : ℝ)) = ∑ B : Fin x.1.K, ∑ i : Fin x.1.r, _
        haveI : IsEmpty (Fin x.1.r) := by rw [hr]; infer_instance
        simp
    refine ⟨h1, h2, h3, fun g hg => ?_⟩
    have hle := h4 g hg
    dsimp only at hle
    rwa [hobj, hobj] at hle
  · have hEq : C = powPosCoreInstance A x (by omega) := by rw [← hC, powCoreInstance, dif_neg hr]
    subst hEq
    exact h

private theorem pow_sections_length (d : PowData) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).length =
      18 + 12 * d.m + 3 * d.n + 2 * d.J + d.K + d.r * (d.K + d.J) := by
  have hsec : d.sections = d.toNetData.sections ++
      ([[[d.J, d.K, d.r, d.p]],
        List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e],
        List.ofFn fun j : Fin d.J => [(d.block j).val]] ++
       List.ofFn fun B : Fin d.K => List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i)) := by
    simp [PowData.sections, List.append_assoc]
  rw [hsec, netSections_prefix_length]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]
  have h0 : (encodeSec [[d.J, d.K, d.r, d.p]]).length = 6 := rfl
  have h1 : (encodeSec (List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e])).length =
      1 + 3 * d.m := by
    unfold encodeSec; rw [List.length_cons]
    have hf := flatMap_ofFn_uniform_length (w := 2)
      (fun e : Fin d.m => [(d.group e).val, d.coeff e]) (fun _ => rfl)
    omega
  have h2 : (encodeSec (List.ofFn fun j : Fin d.J => [(d.block j).val])).length = 1 + 2 * d.J := by
    unfold encodeSec; rw [List.length_cons]
    have hf := flatMap_ofFn_uniform_length (w := 1)
      (fun j : Fin d.J => [(d.block j).val]) (fun _ => rfl)
    omega
  have h3 : ((List.ofFn fun B : Fin d.K =>
      List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i)).flatMap encodeSec).length =
      d.K + d.r * (d.K + d.J) := by
    rw [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
    have hB : ∀ B : Fin d.K,
        (encodeSec (List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i))).length =
          1 + d.r * (1 + (members d.block B).card) := fun B => by
      unfold encodeSec; rw [List.length_cons, List.length_flatMap, List.map_ofFn, List.sum_ofFn]
      have hi : ∀ i : Fin d.r, (List.ofFn (d.weight B i)).length + 1 =
          1 + (members d.block B).card := fun i => by simp; omega
      simp only [Function.comp, List.length_cons, hi]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    simp only [Function.comp, hB, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [powSumMembers d]
  rw [h0, h1, h2, h3]
  unfold netEnd
  omega

private theorem pow_Q_le (x : PowInput) :
    powPosQ x.1 ≤ 8 * (PublicInput.R x + 2) ^ 2 := by
  let R := PublicInput.R x
  have hN : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) ≤ R :=
    Nat.mul_le_mul_left 2 (le_max_left _ _)
  have hp : 2 * x.1.p ≤ R := Nat.mul_le_mul_left 2 (le_max_right _ _)
  have hJm : x.1.J ≤ x.1.m := J_le_m_pow x.1 x.2.onto
  have hk_le : blockArity x.1.block ≤ x.1.J + 1 := by
    unfold blockArity
    refine max_le (by omega) (Finset.sup_le fun B _ => ?_)
    have hc : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hc; omega
  have hkR : blockArity x.1.block ≤ R := by omega
  have hpg : powGateCount x.1.p ≤ 2 * (Nat.log 2 x.1.p + 1) :=
    powGateCount_le x.1.p x.2.exponent
  have hlog_le : Nat.log 2 x.1.p ≤ x.1.p := Nat.log_le_self 2 x.1.p
  have hpgR : powGateCount x.1.p ≤ R + 2 := by omega
  unfold powPosQ powPosSMax powBlockSize
  refine max_le (by nlinarith) ?_
  have hrR : x.1.r ≤ R + 2 := by omega
  have hinner : 3 * blockArity x.1.block + powGateCount x.1.p + 1 ≤ 5 * (R + 2) := by omega
  have hmul : x.1.r * (3 * blockArity x.1.block + powGateCount x.1.p + 1) ≤
      (R + 2) * (5 * (R + 2)) := Nat.mul_le_mul hrR hinner
  nlinarith

set_option maxHeartbeats 1600000 in -- CoreProvider packaging across r = 0 and r ≥ 1 branches
theorem powProvider_exists :
    ∃ (A : ℕ) (P : CoreProvider PowInput CircuitStore),
      ∀ x : PowInput, P.core x = powCoreInstance A x := by
  obtain ⟨E_circ, A, _, hcirc⟩ := circuit_implements_tight
  obtain ⟨copyS, measureS, C_ops, hcopy, hmeas⟩ := circuitStore_ops
  let C_front : ℕ := max 600 (max (10 * A + 100) (20 * (C_ops + 1)))
  have hsz_basic : ∀ x : PowInput,
      x.1.n + x.1.m + x.1.J + x.1.K + 1 ≤ 2 * PublicInput.size x ∧
      x.1.r * x.1.J ≤ PublicInput.size x ∧
      x.1.K * (x.1.r * (Nat.clog 2 x.1.p + 1) + 1) ≤ PublicInput.size x := by
    intro x
    have hJm : x.1.J ≤ x.1.m := J_le_m_pow x.1 x.2.onto
    have hk1 : 1 ≤ blockArity x.1.block := le_max_left _ _
    have hp1 : 1 ≤ x.1.p := x.2.exponent
    have hsq1 : 1 ≤ Nat.sqrt (x.1.U / x.1.eps) + 1 := by omega
    have h1 : x.1.m ≤ x.1.m * (blockArity x.1.block) ^ 2 *
        ((blockArity x.1.block) ^ 2 +
          (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) := by
      have hk2 : 1 ≤ (blockArity x.1.block) ^ 2 := by nlinarith
      have : 1 ≤ (blockArity x.1.block) ^ 2 *
          ((blockArity x.1.block) ^ 2 +
            (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) :=
        Nat.mul_pos hk2 (by omega)
      calc x.1.m = x.1.m * 1 := (Nat.mul_one _).symm
        _ ≤ x.1.m * ((blockArity x.1.block) ^ 2 *
            ((blockArity x.1.block) ^ 2 +
              (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1))) :=
          Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have h2 : x.1.r * x.1.J ≤ x.1.m * (blockArity x.1.block) ^ 2 *
        ((blockArity x.1.block) ^ 2 +
          (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) := by
      have hrm : x.1.r * x.1.J ≤ x.1.m * x.1.r := by
        rw [Nat.mul_comm x.1.r]; exact Nat.mul_le_mul_right _ hJm
      have hk2 : 1 ≤ (blockArity x.1.block) ^ 2 := by nlinarith
      have hterm : x.1.r ≤ (blockArity x.1.block) ^ 2 +
          (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1) := by
        have : x.1.r ≤ x.1.r * blockArity x.1.block := Nat.le_mul_of_pos_right _ hk1
        omega
      calc x.1.r * x.1.J ≤ x.1.m * x.1.r := hrm
        _ ≤ (x.1.m * (blockArity x.1.block) ^ 2) *
            ((blockArity x.1.block) ^ 2 +
              (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hk2) hterm
    have h3 : x.1.K * (x.1.r * (Nat.clog 2 x.1.p + 1) + 1) ≤
        x.1.K * (1 + (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : x.1.K ≤ x.1.K * (1 + (x.1.r * blockArity x.1.block +
        x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    have hbase : x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
          ((blockArity x.1.block) ^ 2 +
            (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) +
          x.1.K * (1 + (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) + 1 ≤
        PublicInput.size x := by
      change _ ≤ solverSize _ _ _ _ _ _ _ _
      unfold solverSize
      have hfac : 1 ≤ x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1) := Nat.mul_pos hp1 hsq1
      rw [Nat.mul_assoc _ x.1.p]
      exact Nat.le_mul_of_pos_right _ hfac
    exact ⟨by omega, h2.trans (by omega), h3.trans (by omega)⟩
  refine ⟨A, {
    evaluator := E_circ
    copyStore := copyS
    measureStore := measureS
    front := powFront
    frontRegion := powFrontRegion
    core := powCoreInstance A
    C_front := C_front
    d_front := 2
    C_eval := 100 * A + 100
    d_eval := 1
    C_κ := 17
    C_W₀ := 4
    C_H := 400
    d_H := 12
    C_size := 12
    minTape := fun _ => 0
    minTape_le := fun _ => Nat.zero_le _
    implements := fun x => by
      unfold powCoreInstance
      split_ifs with hr
      · dsimp only [powZeroCoreInstance]
        exact hcirc (powZeroBlocks x.1.m) (powZeroStore x.1.m) (2 * Nat.clog 2 x.1.U + 1) 1 1
          (powZeroStore_encodes x.1.m x.1.U)
          (fun _ => le_rfl)
          (fun _ => le_rfl)
      · dsimp only [powPosCoreInstance]
        exact hcirc (powPosBlocks x (by omega)) (powPosStore x.1) (2 * Nat.clog 2 x.1.U + 1)
          (blockArity x.1.block) (powPosSMax x.1)
          (powPosStore_encodes x (by omega))
          (fun B => by
            unfold blockArity
            exact le_trans (Finset.le_sup (f := fun B' => (members x.1.block B').card)
              (Finset.mem_univ B)) (le_max_right _ _))
          (fun B => by
            dsimp only [powPosBlocks]
            rw [powBlockCircuit_size _ _ _ x.2.exponent]
            unfold powPosSMax powBlockSize
            have hkB : (members x.1.block B).card ≤ blockArity x.1.block := by
              unfold blockArity
              exact le_trans (Finset.le_sup (f := fun B' => (members x.1.block B').card)
                (Finset.mem_univ B)) (le_max_right _ _)
            have hmul := Nat.mul_le_mul_left x.1.r (show 3 * (members x.1.block B).card +
              powGateCount x.1.p + 1 ≤ 3 * blockArity x.1.block + powGateCount x.1.p + 1 by omega)
            omega)
    front_eq := fun x tapeLen _ => by
      let extra : List (List (List ℕ)) :=
        [[[x.1.J, x.1.K, x.1.r, x.1.p]],
          List.ofFn fun e : Fin x.1.m => [(x.1.group e).val, x.1.coeff e],
          List.ofFn fun j : Fin x.1.J => [(x.1.block j).val]] ++
         List.ofFn fun B : Fin x.1.K => List.ofFn fun i : Fin x.1.r => List.ofFn (x.1.weight B i)
      have hsec : x.1.sections = x.1.toNetData.sections ++ extra := by
        simp [extra, PowData.sections, List.append_assoc]
      have hhdr := netHeader_getD x.1.toNetData extra
      rw [← hsec] at hhdr
      have hext := powSections_extra_getD x.1
      have hread : powReadHdr (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen) =
          (Formalgo.Code.encode (Value := ℕ) x.1.sections,
            (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p)) := by
        unfold powReadHdr
        dsimp only
        dsimp only [netEnd] at hext
        rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2,
          hext.1, hext.2.1, hext.2.2.1, hext.2.2.2.1]
      have hdem := demandList_eq x.1.toNetData extra
      rw [← hsec] at hdem
      change powFront (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen) = _
      unfold powFront powCoreInstance
      rw [hread]
      by_cases hr : x.1.r = 0
      · -- r = 0 branch
        have hfl : (if (Formalgo.Code.encode (Value := ℕ) x.1.sections,
            (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p)).2.2.2.2.2.2.2.2.1 = 0
            then powFrontZero (Formalgo.Code.encode (Value := ℕ) x.1.sections,
              (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p))
            else powFrontPos (Formalgo.Code.encode (Value := ℕ) x.1.sections,
              (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p))) =
            powFrontZero (Formalgo.Code.encode (Value := ℕ) x.1.sections,
              (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p)) := if_pos hr
        change _ = ((if h : x.1.r = 0 then powZeroCoreInstance A x h
            else powPosCoreInstance A x (by omega)).toParsed (PublicInput.R x),
          (if h : x.1.r = 0 then powZeroCoreInstance A x h
            else powPosCoreInstance A x (by omega)).store)
        rw [dif_pos hr]
        refine Eq.trans hfl ?_
        have hedg := edgeListZero_eq x.1.toNetData extra
        rw [← hsec] at hedg
        have hblks : (if x.1.m = 0 then ([] : List ℕ) else [0]) =
            List.ofFn fun j : Fin (powZeroJ x.1.m) => (id j).val := by
          unfold powZeroJ; split_ifs <;> simp
        have harty : blockArity (id : Fin (powZeroJ x.1.m) → Fin (powZeroJ x.1.m)) = 1 := by
          unfold blockArity
          refine le_antisymm (max_le le_rfl (Finset.sup_le fun B _ => ?_)) (le_max_left _ _)
          rw [powZero_members_card]
        have hgroup : (List.ofFn fun e : Fin x.1.m =>
            (((x.1.tail e).val, (x.1.head e).val),
             (((x.1.lower e).toNat, (-x.1.lower e).toNat),
              ((x.1.upper e).toNat, (-x.1.upper e).toNat),
              ((x.1.start e).toNat, (-x.1.start e).toNat)),
             (0, x.1.U))) =
            List.ofFn fun e : Fin x.1.m =>
            (((x.1.tail e).val, (x.1.head e).val),
             (((x.1.lower e).toNat, (-x.1.lower e).toNat),
              ((x.1.upper e).toNat, (-x.1.upper e).toNat),
              ((x.1.start e).toNat, (-x.1.start e).toNat)),
             ((powZeroGroup x.1.m e).val, x.1.U)) := by
          apply List.ext_getElem <;> simp [powZeroGroup]
        unfold powFrontZero powZeroCoreInstance CoreInstance.toParsed CoreInstance.arity
          powZeroStore
        dsimp only
        rw [hedg, hdem, harty, hgroup, ← hblks]
        rfl
      · -- r ≥ 1 branch
        have hfl : (if (Formalgo.Code.encode (Value := ℕ) x.1.sections,
            (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p)).2.2.2.2.2.2.2.2.1 = 0
            then powFrontZero (Formalgo.Code.encode (Value := ℕ) x.1.sections,
              (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p))
            else powFrontPos (Formalgo.Code.encode (Value := ℕ) x.1.sections,
              (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p))) =
            powFrontPos (Formalgo.Code.encode (Value := ℕ) x.1.sections,
              (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p)) := if_neg hr
        change _ = ((if h : x.1.r = 0 then powZeroCoreInstance A x h
            else powPosCoreInstance A x (by omega)).toParsed (PublicInput.R x),
          (if h : x.1.r = 0 then powZeroCoreInstance A x h
            else powPosCoreInstance A x (by omega)).store)
        rw [dif_neg hr]
        refine Eq.trans hfl ?_
        have hedg : edgeListGC (Formalgo.Code.encode (Value := ℕ) x.1.sections, x.1.m,
            netEnd x.1.n x.1.m + 7) =
            List.ofFn fun e : Fin x.1.m =>
              (((x.1.tail e).val, (x.1.head e).val),
               (((x.1.lower e).toNat, (-x.1.lower e).toNat),
                ((x.1.upper e).toNat, (-x.1.upper e).toNat),
                ((x.1.start e).toNat, (-x.1.start e).toNat)),
               ((x.1.group e).val, x.1.coeff e)) := by
          apply List.ext_getElem
          · simp [edgeListGC]
          · intro i h1 h2
            simp only [edgeListGC, List.getElem_map, List.getElem_range, List.getElem_ofFn]
            have hi : i < x.1.m := by simpa using h2
            have he := netEdge_getD x.1.toNetData extra ⟨i, hi⟩
            rw [← hsec] at he
            have hgc := hext.2.2.2.2.1 ⟨i, hi⟩
            unfold edgeEntryGC
            simp only [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
              he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2, hgc.1, hgc.2]
        have hblks := powBlkList_eq x.1
        have hscan := blockScan_spec x.1.block
        have hcnt : ∀ B : Fin x.1.K,
            (blockScan (x.1.K, List.ofFn fun j : Fin x.1.J => (x.1.block j).val)).2.1.getD B.val 0 =
              (members x.1.block B).card := fun B => hscan.2.2.2.1 B
        have hemit := powEmitCircuits_eq x.1 (by omega) x.2.exponent _ hcnt
        unfold powFrontPos powPosCoreInstance CoreInstance.toParsed CoreInstance.arity
          powPosStore powPosQ powPosSMax powBlockSize
        dsimp only
        dsimp only [netEnd] at hedg hblks hscan hcnt hemit
        rw [hedg, hdem, hblks, hscan.1, hscan.2.2.2.2.2, powGateCountIter_eq, hemit]
        rfl
    front_cost := fun x tapeLen => by
      let extra : List (List (List ℕ)) :=
        [[[x.1.J, x.1.K, x.1.r, x.1.p]],
          List.ofFn fun e : Fin x.1.m => [(x.1.group e).val, x.1.coeff e],
          List.ofFn fun j : Fin x.1.J => [(x.1.block j).val]] ++
         List.ofFn fun B : Fin x.1.K => List.ofFn fun i : Fin x.1.r => List.ofFn (x.1.weight B i)
      have hsec : x.1.sections = x.1.toNetData.sections ++ extra := by
        simp [extra, PowData.sections, List.append_assoc]
      have hhdr := netHeader_getD x.1.toNetData extra
      rw [← hsec] at hhdr
      have hext := powSections_extra_getD x.1
      have hread : powReadHdr (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen) =
          (Formalgo.Code.encode (Value := ℕ) x.1.sections,
            (x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta, x.1.J, x.1.K, x.1.r, x.1.p)) := by
        unfold powReadHdr
        dsimp only
        dsimp only [netEnd] at hext
        rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2,
          hext.1, hext.2.1, hext.2.2.1, hext.2.2.2.1]
      have hcost := powFrontRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections, tapeLen)
      dsimp only at hcost
      rw [hread] at hcost
      obtain ⟨hsz1, hsz2, hsz3⟩ := hsz_basic x
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      have hlog2 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ hlog1
      have hCf : 600 ≤ C_front := le_max_left _ _
      split_ifs at hcost with hr
      · calc powFrontRegion.plan.cost _
            ≤ 6 * x.1.m + 6 * x.1.n + 60 := hcost
          _ ≤ 60 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) := by omega
          _ ≤ 60 * (2 * PublicInput.size x) := Nat.mul_le_mul_left 60 hsz1
          _ ≤ C_front * (PublicInput.size x + 1) := by nlinarith
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
            Nat.le_mul_of_pos_right _ (by omega)
      · have hpR : x.1.p ≤ PublicInput.R x := by
          change x.1.p ≤ 2 * max _ x.1.p; have := le_max_right x.1.N x.1.p; omega
        have hlogp : Nat.log 2 x.1.p + 1 ≤ logScale x := by
          have h1 : Nat.log 2 x.1.p ≤ Nat.clog 2 x.1.p := Nat.log_le_clog 2 x.1.p
          have h2 : Nat.clog 2 x.1.p ≤ logScale x := clog_le_logScale x x.1.p hpR
          unfold logScale at h2 ⊢
          have h3 : Nat.clog 2 x.1.p ≤ Nat.clog 2 (PublicInput.R x) := Nat.clog_mono_right 2 hpR
          omega
        have hpg : powGateCount x.1.p ≤ 2 * (Nat.clog 2 x.1.p + 1) :=
          (powGateCount_le x.1.p x.2.exponent).trans
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_clog 2 x.1.p) 1))
        have hKr : x.1.r * (x.1.K * (powGateCount x.1.p + 1)) ≤ 3 * PublicInput.size x := by
          have h1 : powGateCount x.1.p + 1 ≤ 3 * (Nat.clog 2 x.1.p + 1) := by omega
          have h2 : x.1.r * (x.1.K * (powGateCount x.1.p + 1)) ≤
              3 * (x.1.K * (x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) := by
            have := Nat.mul_le_mul_left (x.1.r * x.1.K) h1
            nlinarith
          omega
        have htot : x.1.J + 2 * x.1.K + x.1.r * (3 * x.1.J + x.1.K * (powGateCount x.1.p + 1)) ≤
            10 * PublicInput.size x := by
          have hdist : x.1.r * (3 * x.1.J + x.1.K * (powGateCount x.1.p + 1)) =
              3 * (x.1.r * x.1.J) + x.1.r * (x.1.K * (powGateCount x.1.p + 1)) := by ring
          omega
        have hsum : 6 * x.1.m + 6 * x.1.n + 16 * x.1.J + 16 * x.1.K + 3 * (Nat.log 2 x.1.p + 1) +
            20 * (x.1.J + 2 * x.1.K + x.1.r * (3 * x.1.J + x.1.K * (powGateCount x.1.p + 1))) + 80 ≤
            400 * (PublicInput.size x + 1) * logScale x := by
          have hls : 1 ≤ PublicInput.size x + 1 := by omega
          have hterm1 : 6 * x.1.m + 6 * x.1.n + 16 * x.1.J + 16 * x.1.K + 80 ≤
              160 * PublicInput.size x := by omega
          have hterm2 : 3 * (Nat.log 2 x.1.p + 1) ≤ 3 * (PublicInput.size x + 1) * logScale x := by
            nlinarith
          nlinarith
        calc powFrontRegion.plan.cost _
            ≤ 400 * (PublicInput.size x + 1) * logScale x := hcost.trans hsum
          _ ≤ C_front * (PublicInput.size x + 1) * logScale x :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
            Nat.mul_le_mul_left _ (by nlinarith)
    copyStore_cost := fun x => by
      obtain ⟨hsz1, hsz2, hsz3⟩ := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 20 * (C_ops + 1) ≤ C_front :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      unfold powCoreInstance
      split_ifs with hr
      · dsimp only [powZeroCoreInstance]
        refine (hcopy (powZeroStore x.1.m)).trans ?_
        have hlen : (powZeroStore x.1.m).2.1.length + (powZeroStore x.1.m).2.2.length + 1 ≤ 3 := by
          unfold powZeroStore; split_ifs <;> simp
        calc C_ops * ((powZeroStore x.1.m).2.1.length + (powZeroStore x.1.m).2.2.length + 1)
            ≤ C_ops * 3 := Nat.mul_le_mul_left _ hlen
          _ ≤ C_front * (PublicInput.size x + 1) := by nlinarith
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
            Nat.le_mul_of_pos_right _ (by omega)
      · dsimp only [powPosCoreInstance]
        refine (hcopy (powPosStore x.1)).trans ?_
        have hpg : powGateCount x.1.p ≤ 2 * (Nat.clog 2 x.1.p + 1) :=
          (powGateCount_le x.1.p x.2.exponent).trans
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_clog 2 x.1.p) 1))
        have htot_le : powGateOff x.1 x.1.K ≤ 10 * PublicInput.size x := by
          rw [powTotalGates_eq]
          have h1 : powGateCount x.1.p + 1 ≤ 3 * (Nat.clog 2 x.1.p + 1) := by omega
          have hKr : x.1.r * (x.1.K * (powGateCount x.1.p + 1)) ≤ 3 * PublicInput.size x := by
            have := Nat.mul_le_mul_left (x.1.r * x.1.K) h1
            nlinarith
          have hdist : x.1.r * (3 * x.1.J + x.1.K * (powGateCount x.1.p + 1)) =
              3 * (x.1.r * x.1.J) + x.1.r * (x.1.K * (powGateCount x.1.p + 1)) := by ring
          omega
        have hlen : (powPosStore x.1).2.1.length + (powPosStore x.1).2.2.length + 1 ≤
            15 * (PublicInput.size x + 1) := by
          simp only [powPosStore, powDir, List.length_ofFn, powRows_length]
          omega
        calc C_ops * ((powPosStore x.1).2.1.length + (powPosStore x.1).2.2.length + 1)
            ≤ C_ops * (15 * (PublicInput.size x + 1)) := Nat.mul_le_mul_left _ hlen
          _ ≤ C_front * (PublicInput.size x + 1) := by nlinarith
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
            Nat.le_mul_of_pos_right _ (by omega)
    measureStore_cost := fun x => by
      obtain ⟨hsz1, hsz2, hsz3⟩ := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 20 * (C_ops + 1) ≤ C_front :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      unfold powCoreInstance
      split_ifs with hr
      · dsimp only [powZeroCoreInstance]
        refine (hmeas (powZeroStore x.1.m)).trans ?_
        have hlen : (powZeroStore x.1.m).2.1.length + (powZeroStore x.1.m).2.2.length + 1 ≤ 3 := by
          unfold powZeroStore; split_ifs <;> simp
        calc C_ops * ((powZeroStore x.1.m).2.1.length + (powZeroStore x.1.m).2.2.length + 1)
            ≤ C_ops * 3 := Nat.mul_le_mul_left _ hlen
          _ ≤ C_front * (PublicInput.size x + 1) := by nlinarith
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
            Nat.le_mul_of_pos_right _ (by omega)
      · dsimp only [powPosCoreInstance]
        refine (hmeas (powPosStore x.1)).trans ?_
        have hpg : powGateCount x.1.p ≤ 2 * (Nat.clog 2 x.1.p + 1) :=
          (powGateCount_le x.1.p x.2.exponent).trans
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_clog 2 x.1.p) 1))
        have htot_le : powGateOff x.1 x.1.K ≤ 10 * PublicInput.size x := by
          rw [powTotalGates_eq]
          have h1 : powGateCount x.1.p + 1 ≤ 3 * (Nat.clog 2 x.1.p + 1) := by omega
          have hKr : x.1.r * (x.1.K * (powGateCount x.1.p + 1)) ≤ 3 * PublicInput.size x := by
            have := Nat.mul_le_mul_left (x.1.r * x.1.K) h1
            nlinarith
          have hdist : x.1.r * (3 * x.1.J + x.1.K * (powGateCount x.1.p + 1)) =
              3 * (x.1.r * x.1.J) + x.1.r * (x.1.K * (powGateCount x.1.p + 1)) := by ring
          omega
        have hlen : (powPosStore x.1).2.1.length + (powPosStore x.1).2.2.length + 1 ≤
            15 * (PublicInput.size x + 1) := by
          simp only [powPosStore, powDir, List.length_ofFn, powRows_length]
          omega
        calc C_ops * ((powPosStore x.1).2.1.length + (powPosStore x.1).2.2.length + 1)
            ≤ C_ops * (15 * (PublicInput.size x + 1)) := Nat.mul_le_mul_left _ hlen
          _ ≤ C_front * (PublicInput.size x + 1) := by nlinarith
          _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
            Nat.le_mul_of_pos_right _ (by omega)
    store_metric := fun x => by
      let R := PublicInput.R x
      have hR4 : 4 ≤ R := by
        change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
        have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
      have hN : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) ≤ R :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hCf : 600 ≤ C_front := le_max_left _ _
      have hRpow : 100 * (R + 2) ^ 2 ≤ (R + 2) ^ C_front := by
        have h6 : 100 ≤ (R + 2) ^ 3 := by
          calc 100 ≤ 6 ^ 3 := by decide
            _ ≤ (R + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        calc 100 * (R + 2) ^ 2 ≤ (R + 2) ^ 3 * (R + 2) ^ 2 := Nat.mul_le_mul_right _ h6
          _ = (R + 2) ^ 5 := by ring
          _ ≤ (R + 2) ^ C_front := Nat.pow_le_pow_right (by omega) (by omega)
      unfold powCoreInstance
      split_ifs with hr
      · change inputMetric (powZeroStore x.1.m) ≤ (R + 2) ^ C_front * (PublicInput.size x + 1)
        have hmet := circuitStore_inputMetric_le (powZeroStore x.1.m) 10
          (by change 1 ≤ 10; decide)
          (by unfold powZeroStore; split_ifs <;> simp)
          (fun d hd => by
            unfold powZeroStore at hd; split_ifs at hd <;> simp at hd; rcases hd with rfl
            dsimp only; omega)
          (by unfold powZeroStore; split_ifs <;> simp)
          (fun r hr' => by
            unfold powZeroStore at hr'; split_ifs at hr' <;> simp at hr'; rcases hr' with rfl
            dsimp only; omega)
        have hcap : max 10 (3 + 3 * (powZeroStore x.1.m).2.1.length +
            6 * (powZeroStore x.1.m).2.2.length) ≤ 15 := by
          unfold powZeroStore; split_ifs <;> simp
        have h15 : 15 ≤ (R + 2) ^ C_front := le_trans (by nlinarith) hRpow
        exact hmet.trans (hcap.trans (h15.trans (Nat.le_mul_of_pos_right _ (by omega))))
      · change inputMetric (powPosStore x.1) ≤ (R + 2) ^ C_front * (PublicInput.size x + 1)
        have hQ : powPosQ x.1 ≤ 8 * (R + 2) ^ 2 := pow_Q_le x
        have hJm : x.1.J ≤ x.1.m := J_le_m_pow x.1 x.2.onto
        obtain ⟨hsz1, hsz2, hsz3⟩ := hsz_basic x
        have hpg : powGateCount x.1.p ≤ 2 * (Nat.clog 2 x.1.p + 1) :=
          (powGateCount_le x.1.p x.2.exponent).trans
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_clog 2 x.1.p) 1))
        have htot_le : powGateOff x.1 x.1.K ≤ 10 * PublicInput.size x := by
          rw [powTotalGates_eq]
          have h1 : powGateCount x.1.p + 1 ≤ 3 * (Nat.clog 2 x.1.p + 1) := by omega
          have hKr : x.1.r * (x.1.K * (powGateCount x.1.p + 1)) ≤ 3 * PublicInput.size x := by
            have := Nat.mul_le_mul_left (x.1.r * x.1.K) h1
            nlinarith
          have hdist : x.1.r * (3 * x.1.J + x.1.K * (powGateCount x.1.p + 1)) =
              3 * (x.1.r * x.1.J) + x.1.r * (x.1.K * (powGateCount x.1.p + 1)) := by ring
          omega
        set V := 10 * (R + 2) ^ 2 * (PublicInput.size x + 1)
        have hV10 : 10 ≤ V := by
          have : 1 ≤ (R + 2) ^ 2 := by nlinarith
          have : 10 ≤ 10 * (R + 2) ^ 2 := by nlinarith
          calc 10 ≤ 10 * (R + 2) ^ 2 := this
            _ ≤ 10 * (R + 2) ^ 2 * (PublicInput.size x + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hQ_V : powPosQ x.1 ≤ V := by
          have : 8 * (R + 2) ^ 2 ≤ 10 * (R + 2) ^ 2 * (PublicInput.size x + 1) := by nlinarith
          dsimp only [V]; omega
        have hK_V : x.1.K ≤ V := by
          have : x.1.K ≤ R + 2 := by omega
          dsimp only [V]; nlinarith
        have htot_V : powGateOff x.1 x.1.K ≤ V := by
          have : 1 ≤ (R + 2) ^ 2 := by nlinarith
          dsimp only [V]; nlinarith
        have hU2_V : x.1.U ^ 2 ≤ V := by
          have hUR : x.1.U ≤ R + 2 := by omega
          have := Nat.pow_le_pow_left hUR 2
          dsimp only [V]; nlinarith
        have hmet := circuitStore_inputMetric_le (powPosStore x.1) V hQ_V
          (by simp [powPosStore, powDir]; exact hK_V)
          (fun d hd => by
            simp only [powPosStore, powDir, List.mem_ofFn] at hd
            obtain ⟨B, rfl⟩ := hd
            have hoff := powGateOff_mono x.1 x.1.K le_rfl B.val (Nat.le_of_lt B.isLt)
            have hszB : powBlockSize (members x.1.block B).card x.1.r x.1.p ≤ powPosQ x.1 := by
              refine le_trans ?_ (le_max_right _ _)
              unfold powPosSMax powBlockSize
              have hkB : (members x.1.block B).card ≤ blockArity x.1.block := by
                unfold blockArity
                exact le_trans (Finset.le_sup (f := fun B' => (members x.1.block B').card)
                  (Finset.mem_univ B)) (le_max_right _ _)
              have := Nat.mul_le_mul_left x.1.r (show 3 * (members x.1.block B).card +
                powGateCount x.1.p + 1 ≤ 3 * blockArity x.1.block + powGateCount x.1.p + 1 by omega)
              omega
            dsimp only; omega)
          (by simp [powPosStore, powRows_length]; exact htot_V)
          (fun row hrow => by
            have hrow_mem : ∃ B : Fin x.1.K,
                row ∈ powBlockRows (members x.1.block B).card x.1.r x.1.p x.1.U
                  (powWeightFn x.1 B) := by
              simp only [powPosStore, powRows, List.mem_flatten, List.mem_ofFn] at hrow
              obtain ⟨l, ⟨B, rfl⟩, hl⟩ := hrow
              exact ⟨B, hl⟩
            obtain ⟨B, hB⟩ := hrow_mem
            have hszB_V : powBlockSize (members x.1.block B).card x.1.r x.1.p ≤ V := by
              have hszB : powBlockSize (members x.1.block B).card x.1.r x.1.p ≤ powPosQ x.1 := by
                refine le_trans ?_ (le_max_right _ _)
                unfold powPosSMax powBlockSize
                have hkB : (members x.1.block B).card ≤ blockArity x.1.block := by
                  unfold blockArity
                  exact le_trans (Finset.le_sup (f := fun B' => (members x.1.block B').card)
                    (Finset.mem_univ B)) (le_max_right _ _)
                have := Nat.mul_le_mul_left x.1.r (show 3 * (members x.1.block B).card +
                  powGateCount x.1.p + 1 ≤ 3 * blockArity x.1.block + powGateCount x.1.p + 1 by omega)
                omega
              exact hszB.trans hQ_V
            have hlin_mem : ∀ (w : ℕ → ℕ) (hw : ∀ t < (members x.1.block B).card, w t ≤ x.1.U ^ 2)
                (sz acc m : ℕ) (hm : m ≤ (members x.1.block B).card)
                (hacc : acc ≤ sz) (r' : Rational.RatRow)
                (hr' : r' ∈ (linCombRows x.1.U w sz acc m).2.2),
                r'.1 ≤ 3 ∧ r'.2.1 ≤ sz + 3 * m ∧ r'.2.2.1 ≤ sz + 3 * m ∧
                r'.2.2.2.1.1 ≤ x.1.U ^ 2 ∧ r'.2.2.2.1.2 = 0 ∧ r'.2.2.2.2 ≤ x.1.U := by
              intro w hw sz acc m
              induction m with
              | zero => intro _ _ _ h; simp [linCombRows] at h
              | succ m ih =>
                intro hm hacc r' hr'
                simp only [linCombRows, List.mem_append, List.mem_cons, List.not_mem_nil,
                  or_false] at hr'
                have hsp := (linCombRows_spec x.1.U w sz acc m).1
                have hout_le : (linCombRows x.1.U w sz acc m).2.1 ≤ sz + 3 * m := by
                  cases m with
                  | zero => simp [linCombRows]; omega
                  | succ m' =>
                    have hsp' := (linCombRows_spec x.1.U w sz acc m').1
                    simp only [linCombRows]; omega
                rcases hr' with hr' | rfl | rfl | rfl
                · have hrec := ih (by omega) hacc r' hr'
                  omega
                · dsimp only; exact ⟨by omega, by omega, by omega, hw m hm, rfl, le_rfl⟩
                · dsimp only; exact ⟨by omega, by omega, by omega, by omega, rfl, by omega⟩
                · dsimp only; exact ⟨by omega, by omega, by omega, by omega, rfl, by omega⟩
            have hexp_mem : ∀ (e sz acc cur : ℕ) (hacc : acc ≤ sz) (hcur : cur ≤ sz)
                (r' : Rational.RatRow) (hr' : r' ∈ (powExpRows sz acc cur e).2.2),
                r'.1 ≤ 3 ∧ r'.2.1 ≤ sz + powGateCount e ∧ r'.2.2.1 ≤ sz + powGateCount e ∧
                r'.2.2.2.1.1 = 0 ∧ r'.2.2.2.1.2 = 0 ∧ r'.2.2.2.2 = 0 := by
              intro e
              induction e using Nat.strongRecOn with
              | ind n ih =>
                intro sz acc cur hacc hcur r' hr'
                cases n with
                | zero => simp [powExpRows] at hr'
                | succ m =>
                  rw [powExpRows] at hr'
                  rw [powGateCount]
                  dsimp only at hr' ⊢
                  have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
                  simp only [List.mem_append] at hr'
                  rcases hr' with (hr1 | hr2) | hr3
                  · split_ifs at hr1
                    · simp only [List.mem_singleton] at hr1; subst hr1
                      dsimp only; refine ⟨by omega, by omega, by omega, rfl, rfl, rfl⟩
                    · simp at hr1
                  · split_ifs at hr2
                    · simp only [List.mem_singleton] at hr2; subst hr2
                      dsimp only; refine ⟨by omega, by omega, by omega, rfl, rfl, rfl⟩
                    · simp at hr2
                  · have hrec := ih ((m + 1) / 2) hlt _ _ _
                      (by split_ifs <;> omega) (by split_ifs <;> omega) r' hr3
                    split_ifs at hrec ⊢ <;> omega
            have hrows_mem : ∀ (r0 : ℕ) (hr0 : r0 ≤ x.1.r)
                (r' : Rational.RatRow) (hr' : r' ∈ (powRowsList (members x.1.block B).card x.1.p x.1.U
                  (powWeightFn x.1 B) ((members x.1.block B).card + 2)
                  (members x.1.block B).card r0).2.2),
                r'.1 ≤ 3 ∧ r'.2.1 ≤ powBlockSize (members x.1.block B).card x.1.r x.1.p ∧
                r'.2.2.1 ≤ powBlockSize (members x.1.block B).card x.1.r x.1.p ∧
                r'.2.2.2.1.1 ≤ x.1.U ^ 2 ∧ r'.2.2.2.1.2 = 0 ∧ r'.2.2.2.2 ≤ x.1.U := by
              intro r0
              induction r0 with
              | zero => intro _ _ h; simp [powRowsList] at h
              | succ i ih =>
                intro hi r' hr'
                simp only [powRowsList, List.mem_append, List.mem_singleton] at hr'
                set kB := (members x.1.block B).card
                have hsp0 := (powRowsList_spec kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1
                have hsp1 := (linCombRows_spec x.1.U (powWeightFn x.1 B i)
                  (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 kB kB).1
                have hsp2 := (powExpRows_spec
                  (linCombRows x.1.U (powWeightFn x.1 B i)
                    (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 kB kB).1
                  (kB + 1)
                  (linCombRows x.1.U (powWeightFn x.1 B i)
                    (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 kB kB).2.1
                  x.1.p).1
                have hsz_le : (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 +
                    (3 * kB + powGateCount x.1.p + 1) ≤ powBlockSize kB x.1.r x.1.p := by
                  unfold powBlockSize
                  have : (i + 1) * (3 * kB + powGateCount x.1.p + 1) ≤
                      x.1.r * (3 * kB + powGateCount x.1.p + 1) := Nat.mul_le_mul_right _ hi
                  rw [Nat.succ_mul] at this; omega
                have hlin_out : (linCombRows x.1.U (powWeightFn x.1 B i)
                    (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 kB kB).2.1 ≤
                    (linCombRows x.1.U (powWeightFn x.1 B i)
                    (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 kB kB).1 := by
                  cases hkB : kB with
                  | zero => simp [linCombRows]
                  | succ k' =>
                    have hsp' := (linCombRows_spec x.1.U (powWeightFn x.1 B i)
                      (powRowsList (k' + 1) x.1.p x.1.U (powWeightFn x.1 B) (k' + 1 + 2)
                        (k' + 1) i).1 (k' + 1) k').1
                    simp only [linCombRows]; omega
                have hexp_out : ∀ e sz acc cur, acc ≤ sz → cur ≤ sz →
                    (powExpRows sz acc cur e).2.1 ≤ (powExpRows sz acc cur e).1 := by
                  intro e
                  induction e using Nat.strongRecOn with
                  | ind n ihe =>
                    intro sz acc cur ha hc
                    cases n with
                    | zero => simp [powExpRows]; exact ha
                    | succ m =>
                      rw [powExpRows]; dsimp only
                      exact ihe ((m + 1) / 2) (Nat.div_lt_self (by omega) (by decide))
                        _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
                have htot_out : (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).2.1 ≤
                    (powRowsList kB x.1.p x.1.U (powWeightFn x.1 B) (kB + 2) kB i).1 := by
                  cases i with
                  | zero => simp [powRowsList]
                  | succ i' => simp only [powRowsList]; omega
                rcases hr' with ((hr0 | hr1) | hr2) | rfl
                · exact ih (by omega) r' hr0
                · have h := hlin_mem (powWeightFn x.1 B i) (pow_weightFn_le x.1 x.2 B i)
                    _ kB kB le_rfl (by omega) r' hr1
                  omega
                · have h := hexp_mem x.1.p _ (kB + 1) _ (by omega) hlin_out r' hr2
                  omega
                · have ho := hexp_out x.1.p _ (kB + 1) _ (by omega) hlin_out
                  dsimp only; refine ⟨by omega, by omega, by omega, by omega, rfl, by omega⟩
            unfold powBlockRows at hB
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hB
            have hU1 : 1 ≤ x.1.U := x.2.net.eps_pos.trans x.2.net.eps_le
            have hUV : x.1.U ≤ V := (show x.1.U ≤ x.1.U ^ 2 by nlinarith).trans hU2_V
            rcases hB with ((⟨t, ht, rfl⟩ | rfl | rfl) | hrb)
            · have hkB_sz : (members x.1.block B).card ≤
                  powBlockSize (members x.1.block B).card x.1.r x.1.p := by
                unfold powBlockSize; omega
              dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
            · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
            · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
            · have h := hrows_mem x.1.r le_rfl row hrb
              exact ⟨by omega, by omega, by omega, h.2.2.2.1.trans hU2_V, by omega,
                h.2.2.2.2.2.trans hUV⟩)
        have hlen_cap : 3 + 3 * (powPosStore x.1).2.1.length +
            6 * (powPosStore x.1).2.2.length ≤ 100 * (R + 2) ^ 2 * (PublicInput.size x + 1) := by
          simp only [powPosStore, powDir, List.length_ofFn, powRows_length]
          have h1 : 1 ≤ (R + 2) ^ 2 := by nlinarith
          nlinarith
        have hmax : max V (3 + 3 * (powPosStore x.1).2.1.length +
            6 * (powPosStore x.1).2.2.length) ≤ 100 * (R + 2) ^ 2 * (PublicInput.size x + 1) :=
          max_le (by dsimp only [V]; nlinarith) hlen_cap
        exact hmet.trans (hmax.trans (Nat.mul_le_mul_right _ hRpow))
    queryWork_le := fun x W b => by
      unfold powCoreInstance
      split_ifs with hr
      · change circuitWorkTight A 1 1 1 W b ≤
          (100 * A + 100) * (1 + 1) * (b + W + logScale x) ^ 1
        unfold circuitWorkTight
        have hlog : 1 ≤ logScale x := by unfold logScale; omega
        have hclog : Nat.clog 2 1 = 0 := by decide
        rw [hclog, pow_one]; nlinarith
      · change circuitWorkTight A (powPosSMax x.1) (blockArity x.1.block) (powPosQ x.1) W b ≤
          (100 * A + 100) * (powPosSMax x.1 + blockArity x.1.block + 1 + 1) *
            (b + W + logScale x) ^ 1
        unfold circuitWorkTight
        rw [pow_one]
        have hQ : powPosQ x.1 ≤ 8 * (PublicInput.R x + 2) ^ 2 := pow_Q_le x
        have hR4 : 4 ≤ PublicInput.R x := by
          change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
          have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
        have hQ_pow : powPosQ x.1 ≤ (PublicInput.R x) ^ 5 := by
          have h1 : PublicInput.R x + 2 ≤ 2 * PublicInput.R x := by omega
          have h2 : (PublicInput.R x + 2) ^ 2 ≤ 4 * (PublicInput.R x) ^ 2 := by nlinarith
          have h3 : 32 ≤ (PublicInput.R x) ^ 3 := by
            calc 32 ≤ 4 ^ 3 := by decide
              _ ≤ (PublicInput.R x) ^ 3 := Nat.pow_le_pow_left hR4 3
          calc powPosQ x.1 ≤ 8 * (4 * (PublicInput.R x) ^ 2) := by omega
            _ = 32 * (PublicInput.R x) ^ 2 := by ring
            _ ≤ (PublicInput.R x) ^ 3 * (PublicInput.R x) ^ 2 := Nat.mul_le_mul_right _ h3
            _ = (PublicInput.R x) ^ 5 := by ring
        have hclog : Nat.clog 2 (powPosQ x.1) ≤ 5 * logScale x := by
          have hR_le : PublicInput.R x ≤ 2 ^ Nat.clog 2 (PublicInput.R x) :=
            Nat.le_pow_clog (by decide) _
          have hQ2 : powPosQ x.1 ≤ 2 ^ (5 * Nat.clog 2 (PublicInput.R x)) := by
            calc powPosQ x.1 ≤ (PublicInput.R x) ^ 5 := hQ_pow
              _ ≤ (2 ^ Nat.clog 2 (PublicInput.R x)) ^ 5 := Nat.pow_le_pow_left hR_le 5
              _ = 2 ^ (5 * Nat.clog 2 (PublicInput.R x)) := by rw [← pow_mul, Nat.mul_comm]
          have hc : Nat.clog 2 (powPosQ x.1) ≤ 5 * Nat.clog 2 (PublicInput.R x) := by
            exact (Nat.clog_mono_right 2 hQ2).trans (by rw [Nat.clog_pow _ _ (by decide)])
          unfold logScale; omega
        have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
        have hlin : b + W + Nat.clog 2 (powPosQ x.1) + 1 ≤ 7 * (b + W + logScale x) := by omega
        calc A * (powPosSMax x.1 + blockArity x.1.block + 1) *
              (b + W + Nat.clog 2 (powPosQ x.1) + 1)
            ≤ A * (powPosSMax x.1 + blockArity x.1.block + 1) * (7 * (b + W + logScale x)) :=
              Nat.mul_le_mul_left _ hlin
          _ = (7 * A) * (powPosSMax x.1 + blockArity x.1.block + 1) * (b + W + logScale x) := by
              ring
          _ ≤ (100 * A + 100) * (powPosSMax x.1 + blockArity x.1.block + 1 + 1) *
              (b + W + logScale x) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    kappa_le := fun x => by
      unfold powCoreInstance
      split_ifs with hr
      · dsimp only [powZeroCoreInstance]
        have hR4 : 4 ≤ PublicInput.R x := by
          change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
          have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
        have hnat : 512 * 1 ^ 4 ≤ (PublicInput.R x + 2) ^ 17 := by
          calc 512 * 1 ^ 4 ≤ 6 ^ 17 := by decide
            _ ≤ (PublicInput.R x + 2) ^ 17 := Nat.pow_le_pow_left (by omega) 17
        have hr' : (512 * ((1 : ℕ) : ℝ) ^ 4) ≤ ((PublicInput.R x + 2 : ℕ) : ℝ) ^ 17 := by
          exact_mod_cast hnat
        simpa [Nat.cast_add] using hr'
      · dsimp only [powPosCoreInstance]
        have hR4 : 4 ≤ PublicInput.R x := by
          change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
          have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
        have hQ : powPosQ x.1 ≤ 8 * (PublicInput.R x + 2) ^ 2 := pow_Q_le x
        have hnat : 512 * (powPosQ x.1) ^ 4 ≤ (PublicInput.R x + 2) ^ 17 := by
          have h1 : 512 * (powPosQ x.1) ^ 4 ≤ 512 * (8 * (PublicInput.R x + 2) ^ 2) ^ 4 :=
            Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hQ 4)
          have h2 : 512 * (8 * (PublicInput.R x + 2) ^ 2) ^ 4 =
              2097152 * (PublicInput.R x + 2) ^ 8 := by ring
          have h3 : 2097152 ≤ (PublicInput.R x + 2) ^ 9 := by
            calc 2097152 ≤ 6 ^ 9 := by decide
              _ ≤ (PublicInput.R x + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
          calc 512 * (powPosQ x.1) ^ 4 ≤ 2097152 * (PublicInput.R x + 2) ^ 8 := by omega
            _ ≤ (PublicInput.R x + 2) ^ 9 * (PublicInput.R x + 2) ^ 8 :=
              Nat.mul_le_mul_right _ h3
            _ = (PublicInput.R x + 2) ^ 17 := by ring
        have hr' : 512 * ((powPosQ x.1 : ℕ) : ℝ) ^ 4 ≤ ((PublicInput.R x + 2 : ℕ) : ℝ) ^ 17 := by
          exact_mod_cast hnat
        simpa [Nat.cast_add] using hr'
    W₀_le := fun x => by
      have hU : x.1.U ≤ PublicInput.R x := by
        change x.1.U ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
        have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
      have hclog := clog_le_logScale x x.1.U hU
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      unfold powCoreInstance
      split_ifs <;> (change 2 * Nat.clog 2 x.1.U + 1 ≤ 4 * logScale x; omega)
    H_le := fun x W b => by
      unfold powCoreInstance
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      have hR4 : 4 ≤ PublicInput.R x := by
        change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
        have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
      split_ifs with hr
      · change circuitExponent 1 W b ≤
          400 * (PublicInput.R x + 2) ^ 12 * (W + b + logScale x) ^ 12
        unfold circuitExponent
        have hclog : Nat.clog 2 1 = 0 := by decide
        rw [hclog]
        have h1 : (2 * W + 1 + 1) * 1 + 2 * b + 2 * 0 + 2 * W + 6 ≤
            10 * (W + b + logScale x) := by omega
        have hpow1 : 1 ≤ (PublicInput.R x + 2) ^ 12 := Nat.one_le_pow _ _ (by omega)
        have hpow2 : W + b + logScale x ≤ (W + b + logScale x) ^ 12 :=
          le_self_pow₀ (by omega) (by decide)
        calc (2 * W + 1 + 1) * 1 + 2 * b + 2 * 0 + 2 * W + 6
            ≤ 10 * (W + b + logScale x) := h1
          _ ≤ (400 * 1) * (W + b + logScale x) ^ 12 := Nat.mul_le_mul (by omega) hpow2
          _ ≤ (400 * (PublicInput.R x + 2) ^ 12) * (W + b + logScale x) ^ 12 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 400 hpow1)
      · change circuitExponent (powPosQ x.1) W b ≤
          400 * (PublicInput.R x + 2) ^ 12 * (W + b + logScale x) ^ 12
        unfold circuitExponent
        have hQ : powPosQ x.1 ≤ 8 * (PublicInput.R x + 2) ^ 2 := pow_Q_le x
        have hclog_le : Nat.clog 2 (powPosQ x.1) ≤ powPosQ x.1 := clog2_le_self _
        have h1 : (2 * W + 1 + powPosQ x.1) * powPosQ x.1 + 2 * b +
            2 * Nat.clog 2 (powPosQ x.1) + 2 * W + 6 ≤
            (powPosQ x.1 + 2) ^ 2 * (2 * W + 2 * b + 2 * logScale x + 2) := by
          set q := powPosQ x.1
          have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ 2 * x.1.p + 1) (le_max_left _ _)
          have hA : (2 * W + 1 + q) * q + 2 * W + 2 * q + 6 ≤ (q + 2) ^ 2 * (2 * W + 2) := by
            have hW1 : (2 * W + 1) * q + 2 * W ≤ (q + 2) * (2 * W + 2) := by
              have : (q + 2) * (2 * W + 2) = (2 * W + 2) * q + 4 * W + 4 := by ring
              have : (2 * W + 1) * q ≤ (2 * W + 2) * q := Nat.mul_le_mul_right q (by omega)
              omega
            have hq2 : q * q + 2 * q + 6 ≤ (q + 1) * (q + 2) * 2 := by
              have : (q + 1) * (q + 2) * 2 = 2 * (q * q) + 6 * q + 4 := by ring
              have : 1 ≤ q * q := Nat.mul_pos hq1 hq1
              omega
            have hq2' : (q + 1) * (q + 2) * 2 ≤ (q + 1) * (q + 2) * (2 * W + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            have hexp : (q + 2) ^ 2 * (2 * W + 2) =
                (q + 2) * (2 * W + 2) + (q + 1) * (q + 2) * (2 * W + 2) := by ring
            have hadd : (2 * W + 1 + q) * q = (2 * W + 1) * q + q * q := Nat.add_mul _ _ _
            omega
          have hB : 2 * b ≤ (q + 2) ^ 2 * (2 * b + 2 * logScale x) := by
            have : 1 ≤ (q + 2) ^ 2 := by nlinarith
            calc 2 * b ≤ 2 * b + 2 * logScale x := by omega
              _ ≤ (q + 2) ^ 2 * (2 * b + 2 * logScale x) := Nat.le_mul_of_pos_left _ this
          have hdist : (q + 2) ^ 2 * (2 * W + 2 * b + 2 * logScale x + 2) =
              (q + 2) ^ 2 * (2 * W + 2) + (q + 2) ^ 2 * (2 * b + 2 * logScale x) := by ring
          omega
        have hQ2 : powPosQ x.1 + 2 ≤ 9 * (PublicInput.R x + 2) ^ 2 := by
          have : 2 ≤ (PublicInput.R x + 2) ^ 2 := by nlinarith
          omega
        have hsq : (powPosQ x.1 + 2) ^ 2 ≤ 81 * (PublicInput.R x + 2) ^ 4 := by
          have := Nat.pow_le_pow_left hQ2 2
          calc (powPosQ x.1 + 2) ^ 2 ≤ (9 * (PublicInput.R x + 2) ^ 2) ^ 2 := this
            _ = 81 * (PublicInput.R x + 2) ^ 4 := by ring
        have hR4_12 : (PublicInput.R x + 2) ^ 4 ≤ (PublicInput.R x + 2) ^ 12 :=
          Nat.pow_le_pow_right (by omega) (by decide)
        have hW : 2 * W + 2 * b + 2 * logScale x + 2 ≤ 4 * (W + b + logScale x) := by omega
        have hW12 : W + b + logScale x ≤ (W + b + logScale x) ^ 12 :=
          le_self_pow₀ (by omega) (by decide)
        have h81 : 81 * (PublicInput.R x + 2) ^ 4 * (4 * (W + b + logScale x)) ≤
            324 * (PublicInput.R x + 2) ^ 12 * (W + b + logScale x) ^ 12 := by
          have h1' : 81 * (PublicInput.R x + 2) ^ 4 ≤ 81 * (PublicInput.R x + 2) ^ 12 :=
            Nat.mul_le_mul_left 81 hR4_12
          have h2' : 4 * (W + b + logScale x) ≤ 4 * (W + b + logScale x) ^ 12 :=
            Nat.mul_le_mul_left 4 hW12
          calc _ ≤ (81 * (PublicInput.R x + 2) ^ 12) * (4 * (W + b + logScale x) ^ 12) :=
              Nat.mul_le_mul h1' h2'
            _ = 324 * (PublicInput.R x + 2) ^ 12 * (W + b + logScale x) ^ 12 := by ring
        have hmul : (powPosQ x.1 + 2) ^ 2 * (2 * W + 2 * b + 2 * logScale x + 2) ≤
            81 * (PublicInput.R x + 2) ^ 4 * (4 * (W + b + logScale x)) :=
          Nat.mul_le_mul hsq hW
        have h324 : 324 * (PublicInput.R x + 2) ^ 12 * (W + b + logScale x) ^ 12 ≤
            400 * (PublicInput.R x + 2) ^ 12 * (W + b + logScale x) ^ 12 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        exact h1.trans (hmul.trans (h81.trans h324))
    R_two := fun x => by
      change 2 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
      have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
    R_dims := fun x => by
      have hN : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) ≤ PublicInput.R x :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      unfold powCoreInstance
      split_ifs with hr
      · change x.1.n + x.1.m + powZeroJ x.1.m + 2 * x.1.U ≤ PublicInput.R x
        unfold powZeroJ; split_ifs <;> omega
      · change x.1.n + x.1.m + x.1.K + 2 * x.1.U ≤ PublicInput.R x
        omega
    R_curv := fun x => by
      have hp : 2 * x.1.p ≤ PublicInput.R x := Nat.mul_le_mul_left 2 (le_max_right _ _)
      have hN : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) ≤ PublicInput.R x :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      unfold powCoreInstance
      split_ifs with hr
      · change ((1 : ℕ) : ℝ) / (1 : ℕ) ≤ PublicInput.R x
        rw [Nat.cast_one, div_one]; exact_mod_cast (by omega : 1 ≤ PublicInput.R x)
      · change ((x.1.p : ℕ) : ℝ) / (1 : ℕ) ≤ PublicInput.R x
        rw [Nat.cast_one, div_one]; exact_mod_cast (by omega : x.1.p ≤ PublicInput.R x)
    size_dom := fun x => by
      unfold powCoreInstance
      split_ifs with hr
      · dsimp only [powZeroCoreInstance, CoreInstance.arity]
        have harty : blockArity (id : Fin (powZeroJ x.1.m) → Fin (powZeroJ x.1.m)) = 1 := by
          unfold blockArity
          refine le_antisymm (max_le le_rfl (Finset.sup_le fun B _ => ?_)) (le_max_left _ _)
          rw [powZero_members_card]
        rw [harty, show (1 + 1 - 1) / 1 = 1 by decide]
        change solverSize x.1.n x.1.m (powZeroJ x.1.m) 1 1 1 x.1.U x.1.eps ≤
          12 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
            (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1) x.1.p x.1.U x.1.eps
        unfold solverSize
        have hJle : powZeroJ x.1.m ≤ x.1.m := by unfold powZeroJ; split_ifs <;> omega
        have hk1 : 1 ≤ blockArity x.1.block := le_max_left _ _
        have hp1 : 1 ≤ x.1.p := x.2.exponent
        have hbase : x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + powZeroJ x.1.m * (1 + 1) + 1 ≤
            2 * (x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
              ((blockArity x.1.block) ^ 2 +
                (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) +
              x.1.K * (1 + (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) + 1) := by
          have h1 : 2 * x.1.m ≤ x.1.m * (blockArity x.1.block) ^ 2 *
              ((blockArity x.1.block) ^ 2 +
                (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) := by
            have hk2 : 1 ≤ (blockArity x.1.block) ^ 2 := Nat.one_le_pow _ _ hk1
            have : 2 ≤ (blockArity x.1.block) ^ 2 *
                ((blockArity x.1.block) ^ 2 +
                  (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) := by
              calc 2 = 1 * 2 := rfl
                _ ≤ (blockArity x.1.block) ^ 2 *
                    ((blockArity x.1.block) ^ 2 +
                      (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)) :=
                  Nat.mul_le_mul hk2 (by omega)
            calc 2 * x.1.m = x.1.m * 2 := Nat.mul_comm _ _
              _ ≤ x.1.m * ((blockArity x.1.block) ^ 2 *
                  ((blockArity x.1.block) ^ 2 +
                    (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1))) :=
                Nat.mul_le_mul_left _ this
              _ = _ := by ring
          omega
        have hmul1 := Nat.mul_le_mul hbase hp1
        have hmul2 := Nat.mul_le_mul_right (Nat.sqrt (x.1.U / x.1.eps) + 1) hmul1
        nlinarith
      · dsimp only [powPosCoreInstance, CoreInstance.arity]
        rw [show (x.1.p + 1 - 1) / 1 = x.1.p by omega]
        change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
            (powPosSMax x.1 + blockArity x.1.block + 1) x.1.p x.1.U x.1.eps ≤
          12 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
            (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)
            x.1.p x.1.U x.1.eps
        have hT : powPosSMax x.1 + blockArity x.1.block + 1 ≤
            8 * (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1) := by
          have hs := powBlockSize_le (blockArity x.1.block) (blockArity x.1.block) x.1.r x.1.p
            le_rfl (by omega) x.2.exponent
          have hk : blockArity x.1.block ≤ x.1.r * blockArity x.1.block :=
            Nat.le_mul_of_pos_left _ (by omega)
          unfold powPosSMax; omega
        unfold solverSize
        set T := x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1
        set k := blockArity x.1.block
        have hbase : x.1.n + x.1.m * k ^ 2 * (k ^ 2 + (powPosSMax x.1 + k + 1)) +
            x.1.K * (1 + (powPosSMax x.1 + k + 1)) + 1 ≤
            8 * (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T) + x.1.K * (1 + T) + 1) := by
          have h1 : x.1.m * k ^ 2 * (k ^ 2 + (powPosSMax x.1 + k + 1)) ≤
              8 * (x.1.m * k ^ 2 * (k ^ 2 + T)) := by
            have := Nat.mul_le_mul_left (x.1.m * k ^ 2)
              (show k ^ 2 + (powPosSMax x.1 + k + 1) ≤ 8 * (k ^ 2 + T) by omega)
            nlinarith
          have h2 : x.1.K * (1 + (powPosSMax x.1 + k + 1)) ≤ 8 * (x.1.K * (1 + T)) := by
            have := Nat.mul_le_mul_left x.1.K (show 1 + (powPosSMax x.1 + k + 1) ≤ 8 * (1 + T) by omega)
            nlinarith
          omega
        have hmul := Nat.mul_le_mul_right (x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1)) hbase
        rw [Nat.mul_assoc _ x.1.p, Nat.mul_assoc _ x.1.p]
        calc _ ≤ (8 * (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T) + x.1.K * (1 + T) + 1)) *
              (x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1)) := hmul
          _ = 8 * ((x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T) + x.1.K * (1 + T) + 1) *
              (x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1))) := Nat.mul_assoc _ _ _
          _ ≤ 12 * ((x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T) + x.1.K * (1 + T) + 1) *
              (x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1))) :=
            Nat.mul_le_mul_right _ (by decide)
    size_le_R := fun x => by
      change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
          (x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1)
          x.1.p x.1.U x.1.eps ≤ (PublicInput.R x + 2) ^ 12
      unfold solverSize
      let R := PublicInput.R x
      have hR4 : 4 ≤ R := by
        change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
        have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
      have hN : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) ≤ R :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hp : 2 * x.1.p ≤ R := Nat.mul_le_mul_left 2 (le_max_right _ _)
      have hJm : x.1.J ≤ x.1.m := J_le_m_pow x.1 x.2.onto
      have hk_le : blockArity x.1.block ≤ x.1.J + 1 := by
        unfold blockArity
        refine max_le (by omega) (Finset.sup_le fun B _ => ?_)
        have hc : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hc; omega
      have hsq : Nat.sqrt (x.1.U / x.1.eps) ≤ x.1.U :=
        (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      have hcp : Nat.clog 2 x.1.p ≤ x.1.p := clog2_le_self _
      set T := x.1.r * blockArity x.1.block + x.1.r * (Nat.clog 2 x.1.p + 1) + 1
      have hT : T ≤ (R + 2) ^ 2 := by
        have h1 : 2 * (x.1.r * blockArity x.1.block) ≤ R * R := by
          have := Nat.mul_le_mul (show 2 * x.1.r ≤ R by omega) (show blockArity x.1.block ≤ R by omega)
          linarith
        have h2 : 2 * (x.1.r * (Nat.clog 2 x.1.p + 1)) ≤ R * R := by
          have := Nat.mul_le_mul (show 2 * x.1.r ≤ R by omega)
            (show Nat.clog 2 x.1.p + 1 ≤ R by omega)
          linarith
        have h3 : (R + 2) ^ 2 = R * R + 4 * R + 4 := by ring
        dsimp only [T]; omega
      have h1 : x.1.m * (blockArity x.1.block) ^ 2 * ((blockArity x.1.block) ^ 2 + T) ≤
          (R + 2) ^ 6 := by
        have ha : x.1.m ≤ R + 2 := by omega
        have hb : (blockArity x.1.block) ^ 2 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hc : (blockArity x.1.block) ^ 2 + T ≤ (R + 2) ^ 3 := by
          have : 2 * (R + 2) ^ 2 ≤ (R + 2) ^ 3 := by
            have : (R + 2) ^ 3 = (R + 2) * (R + 2) ^ 2 := by ring
            rw [this]; nlinarith
          omega
        calc _ ≤ (R + 2) * (R + 2) ^ 2 * (R + 2) ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
          _ = (R + 2) ^ 6 := by ring
      have h2 : x.1.K * (1 + T) ≤ (R + 2) ^ 4 := by
        have hK : x.1.K ≤ R + 2 := by omega
        have h1T : 1 + T ≤ (R + 2) ^ 3 := by
          have : (R + 2) ^ 2 + 1 ≤ (R + 2) ^ 3 := by
            have : (R + 2) ^ 3 = (R + 2) * (R + 2) ^ 2 := by ring
            rw [this]; nlinarith
          omega
        calc x.1.K * (1 + T) ≤ (R + 2) * (R + 2) ^ 3 := Nat.mul_le_mul hK h1T
          _ = (R + 2) ^ 4 := by ring
      have h3 : x.1.n + x.1.m * (blockArity x.1.block) ^ 2 * ((blockArity x.1.block) ^ 2 + T) +
          x.1.K * (1 + T) + 1 ≤ (R + 2) ^ 7 := by
        have hp1 : (R + 2) ^ 4 ≤ (R + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have hp2 : R + 2 ≤ (R + 2) ^ 6 := le_self_pow₀ (by omega) (by decide)
        have hp3 : 4 * (R + 2) ^ 6 ≤ (R + 2) ^ 7 := by rw [pow_succ]; nlinarith
        omega
      have h4 : x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ (R + 2) ^ 5 := by
        have hpR : x.1.p ≤ R + 2 := by omega
        have hsqR : Nat.sqrt (x.1.U / x.1.eps) + 1 ≤ R + 2 := by omega
        have h2' : x.1.p * (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ (R + 2) ^ 2 := by
          calc _ ≤ (R + 2) * (R + 2) := Nat.mul_le_mul hpR hsqR
            _ = (R + 2) ^ 2 := by ring
        exact h2'.trans (Nat.pow_le_pow_right (by omega) (by decide))
      rw [Nat.mul_assoc]
      calc _ ≤ (R + 2) ^ 7 * (R + 2) ^ 5 := Nat.mul_le_mul h3 h4
        _ = (R + 2) ^ 12 := by ring
    encode_len := fun x => by
      change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤
        C_front * (PublicInput.size x + 1) * (logScale x) ^ 2
      rw [pow_sections_length]
      obtain ⟨hsz1, hsz2, hsz3⟩ := hsz_basic x
      have hKr : x.1.r * x.1.K ≤ PublicInput.size x := by
        have h1 : x.1.r ≤ x.1.r * (Nat.clog 2 x.1.p + 1) + 1 := by
          have := Nat.le_mul_of_pos_right x.1.r (by omega : 1 ≤ Nat.clog 2 x.1.p + 1); omega
        calc x.1.r * x.1.K = x.1.K * x.1.r := Nat.mul_comm _ _
          _ ≤ x.1.K * (x.1.r * (Nat.clog 2 x.1.p + 1) + 1) := Nat.mul_le_mul_left _ h1
          _ ≤ PublicInput.size x := hsz3
      have hdist : x.1.r * (x.1.K + x.1.J) = x.1.r * x.1.K + x.1.r * x.1.J := by ring
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 600 ≤ C_front := le_max_left _ _
      have h1 : 18 + 12 * x.1.m + 3 * x.1.n + 2 * x.1.J + x.1.K + x.1.r * (x.1.K + x.1.J) ≤
          50 * (PublicInput.size x + 1) := by omega
      calc _ ≤ 50 * (PublicInput.size x + 1) := h1
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    encode_metric := fun x => by
      let R := PublicInput.R x
      let S := R + PublicInput.size x + 2
      have hR4 : 4 ≤ R := by
        change 4 ≤ 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p
        have := le_max_left (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) x.1.p; omega
      have hN : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.r) ≤ R :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hp : 2 * x.1.p ≤ R := Nat.mul_le_mul_left 2 (le_max_right _ _)
      have hJm : x.1.J ≤ x.1.m := J_le_m_pow x.1 x.2.onto
      have hS6 : 6 ≤ S := by dsimp only [S]; omega
      let cap := 60 * S ^ 2
      have h8 : 8 ≤ cap := by dsimp only [cap]; nlinarith
      have hn : x.1.n ≤ cap := by have : x.1.n ≤ S := by dsimp only [S]; omega
                                  dsimp only [cap]; nlinarith
      have hm : x.1.m ≤ cap := by have : x.1.m ≤ S := by dsimp only [S]; omega
                                  dsimp only [cap]; nlinarith
      have hJ : x.1.J ≤ cap := by have : x.1.J ≤ S := by dsimp only [S]; omega
                                  dsimp only [cap]; nlinarith
      have hK : x.1.K ≤ cap := by have : x.1.K ≤ S := by dsimp only [S]; omega
                                  dsimp only [cap]; nlinarith
      have hr : x.1.r ≤ cap := by have : x.1.r ≤ S := by dsimp only [S]; omega
                                  dsimp only [cap]; nlinarith
      have hpC : x.1.p ≤ cap := by have : x.1.p ≤ S := by dsimp only [S]; omega
                                   dsimp only [cap]; nlinarith
      have hU2 : x.1.U ^ 2 ≤ cap := by
        have hUS : x.1.U ≤ S := by dsimp only [S]; omega
        have := Nat.pow_le_pow_left hUS 2
        dsimp only [cap]; omega
      have hnet := netSections_fits x.1.toNetData x.2.net cap h8 hn hm hU2
      have hlen : (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ cap := by
        rw [pow_sections_length]
        obtain ⟨hsz1, hsz2, hsz3⟩ := hsz_basic x
        have hKr : x.1.r * x.1.K ≤ PublicInput.size x := by
          have h1 : x.1.r ≤ x.1.r * (Nat.clog 2 x.1.p + 1) + 1 := by
            have := Nat.le_mul_of_pos_right x.1.r (by omega : 1 ≤ Nat.clog 2 x.1.p + 1); omega
          calc x.1.r * x.1.K = x.1.K * x.1.r := Nat.mul_comm _ _
            _ ≤ x.1.K * (x.1.r * (Nat.clog 2 x.1.p + 1) + 1) := Nat.mul_le_mul_left _ h1
            _ ≤ PublicInput.size x := hsz3
        have hdist : x.1.r * (x.1.K + x.1.J) = x.1.r * x.1.K + x.1.r * x.1.J := by ring
        have h50 : 18 + 12 * x.1.m + 3 * x.1.n + 2 * x.1.J + x.1.K + x.1.r * (x.1.K + x.1.J) ≤
            50 * S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hK6 : 6 + x.1.K ≤ cap := by
        have : x.1.K ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hfits : WordMetric.Fits cap x.1.sections := by
        refine WordMetric.list (by unfold PowData.sections NetData.sections; simp; omega) ?_
        intro sec hsec
        unfold PowData.sections at hsec
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsec
        rcases hsec with (hsec | rfl | rfl | rfl) | hsec
        · exact hnet sec hsec
        · refine WordMetric.list (by simp; omega) fun r' hr' => ?_
          rw [List.mem_singleton] at hr'; subst hr'
          refine WordMetric.list (by simp; omega) fun w hw => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
        · refine WordMetric.list (by simpa using hm) fun r' hr' => ?_
          rw [List.mem_ofFn] at hr'; obtain ⟨e, rfl⟩ := hr'
          refine WordMetric.list (by simp; omega) fun w hw => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact WordMetric.nat ((x.1.group e).isLt.le.trans hJ)
          · exact WordMetric.nat ((x.2.coeff_le e).trans hU2)
        · refine WordMetric.list (by simpa using hJ) fun r' hr' => ?_
          rw [List.mem_ofFn] at hr'; obtain ⟨j, rfl⟩ := hr'
          refine WordMetric.list (by simp; omega) fun w hw => ?_
          rw [List.mem_singleton] at hw; subst hw
          exact WordMetric.nat ((x.1.block j).isLt.le.trans hK)
        · rw [List.mem_ofFn] at hsec; obtain ⟨B, rfl⟩ := hsec
          refine WordMetric.list (by simpa using hr) fun row hrow => ?_
          rw [List.mem_ofFn] at hrow; obtain ⟨i, rfl⟩ := hrow
          have hcard : (members x.1.block B).card ≤ cap := by
            have hc : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
            rw [Fintype.card_fin] at hc; exact hc.trans hJ
          refine WordMetric.list (by simpa using hcard) fun w hw => ?_
          rw [List.mem_ofFn] at hw; obtain ⟨t, rfl⟩ := hw
          exact WordMetric.nat ((x.2.weight_le B i t).trans hU2)
      have hmet := WordMetric.metric_le hfits hlen
      have hCf : 60 ≤ C_front := le_trans (by decide) (le_max_left _ _)
      exact hmet.trans (Nat.mul_le_mul_right _ hCf)
  }, fun _ => rfl⟩

/-- **T-pow:** `(1 + ε)OPT + δ` powers of overlapping weighted load totals. -/
theorem tPow (a : ℕ) : TPow a := by
  obtain ⟨A, P, hcore⟩ := powProvider_exists
  refine tCore P (fun x y hy => ?_) a
  have hcomp := acceptsCompare_of_acceptsDual (P.core x) y hy
  rw [hcore] at hcomp
  exact powCoreInstance_accepts A x y hcomp

end BlockFlow.Word.Applications.Direct
