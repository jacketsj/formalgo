import BlockFlow.Word.Applications.Multi.KMultiMath

/-!
# General Directed `(s_i, t_i)`-Pair `k`-Commodity Flow: Math (`Multi/KCommPairMath.lean`)

Defines `KCommodityPairData` (directed `(s_i, t_i)`-pair minimum-congestion `k`-commodity flow
with **no `start` field and no `start_pos` assumption**, working on arbitrary directed graphs
including DAGs, disconnected graphs, dead-ends, and infeasible instances) and proves:

1. **Public specification (`KCommodityPairData`, `KCommodityPairInput`,
   `KCommodityPairInput.accepts`, `TKCommodityPair`)**:
   - If every `(src i, sink i)` is reachable (a feasible flow exists), accepts a feasible
     `k`-commodity flow with `congestion f ≤ (1 + ε) * congestion g` for all feasible `g`.
   - If some `(src i, sink i)` is unreachable (infeasible instance), accepts `(1, 1, [], [])`
     certifying `¬ ∃ g, x.1.Feasible g`.
2. **Exact stream prefix bridge (`pairToMultiRaw`, `pairToMultiRaw_eq`)**:
   Maps `Code.encode d.sections` to `Code.encode d.toMultiflow.sections` in `O(m + k)` time,
   enabling direct reuse of `KMultiFlow.prepAllComms` / `MultiPrepSpec` with zero duplication.
3. **Infeasibility & all-active classification (`kPair_infeasible_accepts`,
   `kPair_allActive_ids`)**:
   - `prep.1.1 < d.k` implies some commodity is inactive, yielding a directed cut and
     `¬ ∃ g, d.Feasible g`.
   - `prep.1.1 = d.k` implies all `k` commodities are active (`ids[a] = a`, `1 ≤ d.m`,
     `1 ≤ M_keep`, `1 ≤ K_act`).
4. **High-power reduction (`kPairHighData`, `kPairToHigh`, `kPairPost_accepts`)**:
   Given an augmented integer starting flow `sf2` routing `d.m` units for every commodity `i`
   with `1 ≤ sf2[i*m + e] ≤ 3*d.m + 1` on `E_i` (`PairStartSpec`), reduces directly to a single
   `HighInput` with polynomial scale `U_h = 8 * (k + 1) * (3*m + 2) * U^2 * m * U`,
   constant `h.ε = 1 / 2` (`h.U / h.eps = 2`), and scatter post-processing (no rescaling needed),
   achieving genuine `Õ(k · (n + m) / ε)` word-RAM time.
5. **PublicInput regularity**: `size_pos`, `R_two`, `dims_le_size`, `size_le_R`,
   `encode_len_bound`, `encode_metric_bound`, `R_ge`, `R_poly`, `size_le`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.BlockConvexFlow.Word.HighData
open BlockFlow BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Word.Setup BlockFlow.Word.Applications.Direct

/-! ## 1. Public Input Specification: `KCommodityPairData` and `KCommodityPairInput` -/

/-- `k` directed `(src i, sink i)` commodities with demands `demand i / U` sharing a directed
capacitated graph `G` with capacities `cap e / U`. No starting flow is assumed. -/
structure KCommodityPairData where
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
  demand : Fin k → ℕ

namespace KCommodityPairData
variable (d : KCommodityPairData)

/-- Underlying `KMultiflowData` obtained by forgetting `demand`. -/
def toMultiflow : KMultiflowData where
  n := d.n
  m := d.m
  k := d.k
  U := d.U
  eps := d.eps
  tail := d.tail
  head := d.head
  cap := d.cap
  src := d.src
  sink := d.sink

def graph : Digraph d.n d.m := ⟨d.tail, d.head⟩
noncomputable def ε : ℝ := (d.eps : ℝ) / d.U
def N : ℕ := 2 + d.k * d.n + d.k * d.m + d.U
/-- Approximation exponent `p = 4 * (U / eps + 1) * (clog 2 (m + 2) + 1)` for `ℓ_p` smoothing. -/
def pExp : ℕ := 4 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1)
def R : ℕ := 2 * max d.N d.pExp

/-- Valid `(s_i, t_i)`-pair `k`-commodity flow instance: no `start` field or `start_pos`. -/
structure Valid : Prop where
  k_pos : 1 ≤ d.k
  eps_pos : 1 ≤ d.eps
  eps_le : d.eps ≤ d.U
  cap_pos : ∀ e, 1 ≤ d.cap e
  cap_le : ∀ e, d.cap e ≤ d.U ^ 2
  demand_pos : ∀ i, 1 ≤ d.demand i
  demand_le : ∀ i, d.demand i ≤ d.U ^ 2
  distinct : ∀ i, d.src i ≠ d.sink i

variable {d} in
theorem Valid.toMultiflow (hv : d.Valid) : d.toMultiflow.Valid :=
  ⟨hv.k_pos, hv.eps_pos, hv.eps_le, hv.cap_pos, hv.cap_le, hv.distinct⟩

/-- Nonnegative `k`-commodity flow routing exact demand `demand i / U` from `src i` to `sink i`. -/
def Feasible (f : Fin d.k → Fin d.m → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧
  (∀ i v, d.graph.inflow (f i) v =
    if v = d.sink i then (d.demand i : ℝ) / d.U
    else if v = d.src i then -((d.demand i : ℝ) / d.U)
    else 0)

/-- Maximum edge congestion `max_e (∑_i f i e) / (cap e / U)` (zero when `m = 0`). -/
noncomputable def congestion (f : Fin d.k → Fin d.m → ℝ) : ℝ :=
  if h : 0 < d.m then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun e =>
      (∑ i, f i e) / ((d.cap e : ℝ) / d.U)
  else 0

/-- Encoding into 4 sections: the 3 sections of `KMultiflowData` followed by per-commodity
demands. -/
def sections : List (List (List ℕ)) :=
  d.toMultiflow.sections ++ [List.ofFn fun i => [d.demand i]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, k, U, eps, t, h, c, s, tk, dem⟩
    ⟨n', m', k', U', eps', t', h', c', s', tk', dem'⟩ e
  unfold sections at e
  obtain ⟨hmul, hdem⟩ := List.append_inj e (by rfl)
  have hmf := KMultiflowData.sections_injective hmul
  cases hmf
  simp only [List.cons.injEq, and_true] at hdem
  have hdem' := List.ofFn_injective hdem
  have hd : dem = dem' := funext fun i => by
    have := congrFun hdem' i
    simp only [List.cons.injEq, and_true] at this
    exact this
  subst hd
  rfl

def emptyData : KCommodityPairData :=
  ⟨2, 0, 1, 1, 1, Fin.elim0, Fin.elim0, Fin.elim0,
    fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩, fun _ => 1⟩

theorem emptyData_valid : emptyData.Valid :=
  ⟨le_rfl, le_rfl, le_rfl, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
    fun _ => le_rfl, fun _ => le_rfl, fun _ h => by
      have h0 : (0 : ℕ) = 1 := congrArg Fin.val h; omega⟩

end KCommodityPairData

abbrev KCommodityPairInput := {d : KCommodityPairData // d.Valid}

noncomputable instance : PublicInput KCommodityPairInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (KCommodityPairData.sections_injective h)
  witness := ⟨KCommodityPairData.emptyData, KCommodityPairData.emptyData_valid⟩
  R x := x.1.R
  size x :=
    let d := x.1
    solverSize (d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1

/-- Acceptance predicate for general `(s_i, t_i)`-pair `k`-commodity flow:
either returns a feasible `(1 + ε)`-approximate minimum-congestion flow,
or returns `(1, 1, [], [])` certifying that no feasible flow exists. -/
def KCommodityPairInput.accepts (x : KCommodityPairInput) (y : Output) : Prop :=
  (0 < y.2.1 ∧ y.2.2.1.length = x.1.k * x.1.m ∧
    x.1.Feasible (y.commFlow (k := x.1.k) (m := x.1.m)) ∧
    ∀ g, x.1.Feasible g →
      x.1.congestion (y.commFlow (k := x.1.k) (m := x.1.m)) ≤
        (1 + x.1.ε) * x.1.congestion g) ∨
  (y.2.1 = 1 ∧ y.2.2.1 = [] ∧ ¬ ∃ g, x.1.Feasible g)

/-- **T-k-commodity-pair:** `(1 + ε)`-approximate minimum-congestion directed `(s_i, t_i)`-pair
`k`-commodity flow (with infeasibility detection and NO `start_pos` assumption) in
`Õ(k · (n + m) / ε)` word-RAM time. -/
def TKCommodityPair (a : ℕ) : Prop :=
  SolvesNearLinear KCommodityPairInput KCommodityPairInput.accepts a

/-! ## 2. Basic Properties & Flat-Stream Layout -/

theorem kPair_n_ge_two {d : KCommodityPairData} (hv : d.Valid) : 2 ≤ d.n :=
  kMulti_n_ge_two hv.toMultiflow

theorem kPair_U_pos {d : KCommodityPairData} (hv : d.Valid) : 1 ≤ d.U :=
  hv.eps_pos.trans hv.eps_le

theorem kPair_U_pos_real {d : KCommodityPairData} (hv : d.Valid) : (0 : ℝ) < (d.U : ℝ) := by
  exact_mod_cast kPair_U_pos hv

theorem kPair_cap_pos_real {d : KCommodityPairData} (hv : d.Valid) (e : Fin d.m) :
    (0 : ℝ) < (d.cap e : ℝ) / d.U :=
  div_pos (by exact_mod_cast hv.cap_pos e) (kPair_U_pos_real hv)

theorem kPair_congestion_nonneg {d : KCommodityPairData} (hv : d.Valid)
    {f : Fin d.k → Fin d.m → ℝ} (hf : ∀ i e, 0 ≤ f i e) :
    0 ≤ d.congestion f := by
  unfold KCommodityPairData.congestion
  split_ifs with hm
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun e : Fin d.m => (∑ i, f i e) / ((d.cap e : ℝ) / d.U))
      (Finset.mem_univ (⟨0, hm⟩ : Fin d.m)))
    exact div_nonneg (Finset.sum_nonneg fun i _ => hf i _) (kPair_cap_pos_real hv _).le
  · exact le_rfl

theorem kPair_edge_le_congestion {d : KCommodityPairData} (_hv : d.Valid)
    (f : Fin d.k → Fin d.m → ℝ) (e : Fin d.m) :
    (∑ i, f i e) / ((d.cap e : ℝ) / d.U) ≤ d.congestion f := by
  have hm : 0 < d.m := Nat.pos_of_ne_zero (fun h0 => by have := e.isLt; omega)
  unfold KCommodityPairData.congestion
  rw [dif_pos hm]
  exact Finset.le_sup' (f := fun e' : Fin d.m => (∑ i, f i e') / ((d.cap e' : ℝ) / d.U))
    (Finset.mem_univ e)

theorem kPair_congestion_le_of_forall {d : KCommodityPairData} {f : Fin d.k → Fin d.m → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ e : Fin d.m, (∑ i, f i e) / ((d.cap e : ℝ) / d.U) ≤ B) :
    d.congestion f ≤ B := by
  unfold KCommodityPairData.congestion
  split_ifs with hm
  · exact Finset.sup'_le _ _ fun e _ => h e
  · exact hB

/-- Slice the flat encoding of `KCommodityPairData` down to the exact flat encoding of its
underlying `KMultiflowData` (`9 + 4 * m + 1 + 3 * k` words, with header count `3`). -/
def pairToMultiRaw (raw : List ℕ) : List ℕ :=
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let len := 9 + 4 * m + 1 + 3 * k
  (List.range len).map fun idx => if idx = 0 then 3 else raw.getD idx 0

theorem kPair_encode_length (d : KCommodityPairData) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).length =
      9 + 4 * d.m + 1 + 3 * d.k + 1 + 2 * d.k := by
  rw [code_encode_sections]
  unfold KCommodityPairData.sections KMultiflowData.sections KCommodityPairData.toMultiflow
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, encodeSec]
  have hE : ((List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cap e]).flatMap
      (fun r => r.length :: r)).length = d.m * 4 :=
    flatMap_ofFn_uniform_length (w := 3) _ (fun _ => rfl)
  have hT : ((List.ofFn fun i : Fin d.k => [(d.src i).val, (d.sink i).val]).flatMap
      (fun r => r.length :: r)).length = d.k * 3 :=
    flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)
  have hD : ((List.ofFn fun i : Fin d.k => [d.demand i]).flatMap
      (fun r => r.length :: r)).length = d.k * 2 :=
    flatMap_ofFn_uniform_length (w := 1) _ (fun _ => rfl)
  rw [hE, hT, hD]; omega

theorem kPairHeader_getD (d : KCommodityPairData) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    s.getD 3 0 = d.n ∧ s.getD 4 0 = d.m ∧ s.getD 5 0 = d.k ∧
      s.getD 6 0 = d.U ∧ s.getD 7 0 = d.eps := by
  intro s
  have hs : s = 4 :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps ::
      ((encodeSec (List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cap e])) ++
       (encodeSec (List.ofFn fun i => [(d.src i).val, (d.sink i).val])) ++
       (encodeSec (List.ofFn fun i => [d.demand i]))) := by
    dsimp only [s]
    rw [code_encode_sections]
    unfold KCommodityPairData.sections KMultiflowData.sections KCommodityPairData.toMultiflow
    simp [encodeSec, List.cons_append, List.append_assoc]
  rw [hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pairToMultiRaw_eq (d : KCommodityPairData) :
    pairToMultiRaw (Formalgo.Code.encode (Value := ℕ) d.sections) =
      Formalgo.Code.encode (Value := ℕ) d.toMultiflow.sections := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set rawM := Formalgo.Code.encode (Value := ℕ) d.toMultiflow.sections
  have hhdr := kPairHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧ _ at hhdr
  have hlenM : rawM.length = 9 + 4 * d.m + 1 + 3 * d.k := kMulti_encode_length d.toMultiflow
  have hrawM_eq : rawM = 3 :: d.toMultiflow.sections.flatMap encodeSec := by
    dsimp only [rawM]; rw [code_encode_sections]
    unfold KMultiflowData.sections; rfl
  have hraw_eq : raw = 4 :: (d.toMultiflow.sections.flatMap encodeSec ++
      encodeSec (List.ofFn fun i => [d.demand i])) := by
    dsimp only [raw]; rw [code_encode_sections]
    unfold KCommodityPairData.sections
    rw [List.length_append, List.flatMap_append]
    simp only [List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h3 : d.toMultiflow.sections.length = 3 := rfl
    rw [h3]
  have hfmLen : (d.toMultiflow.sections.flatMap encodeSec).length = 9 + 4 * d.m + 3 * d.k := by
    have := congrArg List.length hrawM_eq
    simp only [List.length_cons] at this
    omega
  apply List.ext_getElem
  · unfold pairToMultiRaw; dsimp only
    rw [hhdr.2.1, hhdr.2.2.1, hlenM, List.length_map, List.length_range]
  · intro idx h1 h2
    unfold pairToMultiRaw; dsimp only
    rw [List.getElem_map, List.getElem_range]
    by_cases h0 : idx = 0
    · subst h0
      rw [if_pos rfl]
      simp [hrawM_eq]
    · rw [if_neg h0]
      have hidx_lt : idx < 9 + 4 * d.m + 1 + 3 * d.k := by rwa [hlenM] at h2
      have hsub_lt : idx - 1 < (d.toMultiflow.sections.flatMap encodeSec).length := by omega
      have hraw_lt : idx < raw.length := by
        rw [kPair_encode_length]; omega
      rw [List.getD_eq_getElem _ _ hraw_lt]
      cases idx with
      | zero => exact absurd rfl h0
      | succ j =>
        simp only [hraw_eq, hrawM_eq, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]

theorem kPairEdge_getD (d : KCommodityPairData) (e : Fin d.m) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    s.getD (9 + 4 * e.val + 1) 0 = (d.tail e).val ∧
    s.getD (9 + 4 * e.val + 2) 0 = (d.head e).val ∧
    s.getD (9 + 4 * e.val + 3) 0 = d.cap e := by
  intro s
  have hpm := pairToMultiRaw_eq d
  have hhdr := kPairHeader_getD d
  have hme := kMultiEdge_getD d.toMultiflow e
  have hget : ∀ idx, 1 ≤ idx → idx < 9 + 4 * d.m + 1 + 3 * d.k →
      (Formalgo.Code.encode (Value := ℕ) d.toMultiflow.sections).getD idx 0 = s.getD idx 0 := by
    intro idx h1 h2
    rw [← hpm]
    unfold pairToMultiRaw; dsimp only
    have h4 : s.getD 4 0 = d.m := hhdr.2.1
    have h5 : s.getD 5 0 = d.k := hhdr.2.2.1
    rw [h4, h5]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      if_neg (by omega)]
  have he := e.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [← hget (9 + 4 * e.val + 1) (by omega) (by omega)]; exact hme.1
  · rw [← hget (9 + 4 * e.val + 2) (by omega) (by omega)]; exact hme.2.1
  · rw [← hget (9 + 4 * e.val + 3) (by omega) (by omega)]; exact hme.2.2

theorem kPairTerm_getD (d : KCommodityPairData) (i : Fin d.k) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let o := 9 + 4 * d.m + 1 + 3 * i.val
    s.getD (o + 1) 0 = (d.src i).val ∧
    s.getD (o + 2) 0 = (d.sink i).val := by
  intro s o
  have hpm := pairToMultiRaw_eq d
  have hhdr := kPairHeader_getD d
  have hmt := kMultiTerm_getD d.toMultiflow i
  have hget : ∀ idx, 1 ≤ idx → idx < 9 + 4 * d.m + 1 + 3 * d.k →
      (Formalgo.Code.encode (Value := ℕ) d.toMultiflow.sections).getD idx 0 = s.getD idx 0 := by
    intro idx h1 h2
    rw [← hpm]
    unfold pairToMultiRaw; dsimp only
    have h4 : s.getD 4 0 = d.m := hhdr.2.1
    have h5 : s.getD 5 0 = d.k := hhdr.2.2.1
    rw [h4, h5]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      if_neg (by omega)]
  have hi := i.isLt
  refine ⟨?_, ?_⟩
  · rw [← hget (o + 1) (by omega) (by omega)]; exact hmt.1
  · rw [← hget (o + 2) (by omega) (by omega)]; exact hmt.2

theorem kPairDemand_getD (d : KCommodityPairData) (i : Fin d.k) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).getD
        (9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i.val) 0 =
      d.demand i := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hlenM : (Formalgo.Code.encode (Value := ℕ) d.toMultiflow.sections).length =
      9 + 4 * d.m + 1 + 3 * d.k := kMulti_encode_length d.toMultiflow
  have hrawM_eq : Formalgo.Code.encode (Value := ℕ) d.toMultiflow.sections =
      3 :: d.toMultiflow.sections.flatMap encodeSec := by
    rw [code_encode_sections]; unfold KMultiflowData.sections; rfl
  have hfmLen : (d.toMultiflow.sections.flatMap encodeSec).length = 9 + 4 * d.m + 3 * d.k := by
    have := congrArg List.length hrawM_eq
    simp only [List.length_cons] at this
    omega
  have hraw_eq : raw = 4 :: (d.toMultiflow.sections.flatMap encodeSec ++
      encodeSec (List.ofFn fun i => [d.demand i])) := by
    dsimp only [raw]; rw [code_encode_sections]
    unfold KCommodityPairData.sections
    rw [List.length_append, List.flatMap_append]
    simp only [List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h3 : d.toMultiflow.sections.length = 3 := rfl
    rw [h3]
  rw [hraw_eq]
  have hidx : 9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i.val =
      (9 + 4 * d.m + 3 * d.k + (2 * i.val + 2)) + 1 := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega), hfmLen, Nat.add_sub_cancel_left]
  unfold encodeSec
  rw [show 2 * i.val + 2 = (2 * i.val + 1) + 1 by omega, List.getElem?_cons_succ,
    ← List.getD_eq_getElem?_getD]
  have huni := flatMap_ofFn_uniform_getD (w := 1) (fun j : Fin d.k => [d.demand j])
    (fun _ => rfl) i 0 (by decide)
  rw [show 2 * i.val + 1 = i.val * (1 + 1) + 1 + 0 by omega]
  simpa using huni

/-! ## 3. Infeasibility Certificate & All-Active Characterization -/

/-- If `prep.1.1 < d.k` (some commodity is inactive), then no feasible flow exists and
`(1, 1, [], [])` is accepted. -/
theorem kPair_infeasible_accepts (x : KCommodityPairInput) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec x.1.toMultiflow prep)
    (hinfeas : prep.1.1 < x.1.k) :
    KCommodityPairInput.accepts x (1, 1, [], []) := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hinfeas ⊢
  right
  refine ⟨rfl, rfl, fun ⟨g, hg⟩ => ?_⟩
  -- Pigeonhole: since `prep.1.1 < d.k`, some `i : Fin d.k` is missing from `ids[0..prep.1.1-1]`
  let img : Finset (Fin d.k) := (Finset.range prep.1.1).image fun a =>
    if ha : a < prep.1.1 then ⟨prep.2.1.getD a 0, hspec.ids_lt a ha⟩ else ⟨0, hv.k_pos⟩
  have hcard : img.card < (Finset.univ : Finset (Fin d.k)).card := by
    calc img.card ≤ (Finset.range prep.1.1).card := Finset.card_image_le
      _ = prep.1.1 := Finset.card_range _
      _ < d.k := hinfeas
      _ = (Finset.univ : Finset (Fin d.k)).card := (Finset.card_fin d.k).symm
  have hne : img ≠ Finset.univ := fun h => by rw [h] at hcard; exact lt_irrefl _ hcard
  have hex : ∃ i : Fin d.k, i ∉ img := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi_not⟩ := hex
  have hi_inact : ∀ a < prep.1.1, prep.2.1.getD a 0 ≠ i.val := by
    intro a ha hEq
    apply hi_not
    refine Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, ?_⟩
    rw [dif_pos ha]
    exact Fin.ext hEq
  obtain ⟨_, R, hRs, hRt, hRcl⟩ := hspec.inactive_cut i hi_inact
  have hle0 : d.graph.inflow (g i) (d.sink i) ≤ 0 := by
    refine kMulti_cut_inflow_le_zero d.graph (d.src i) (d.sink i) (g i) (hg.1 i)
      (fun v hvs hvt => ?_) ?_ R hRs hRt hRcl
    · rw [hg.2 i v, if_neg hvt, if_neg hvs]
    · rw [hg.2 i (d.src i), hg.2 i (d.sink i), if_neg (hv.distinct i), if_pos rfl, if_pos rfl]
  rw [hg.2 i (d.sink i), if_pos rfl] at hle0
  have hpos : (0 : ℝ) < (d.demand i : ℝ) / d.U :=
    div_pos (by exact_mod_cast hv.demand_pos i) (kPair_U_pos_real hv)
  linarith

/-- When all `k` commodities are active (`prep.1.1 = d.k`), `ids[a] = a` for all `a < d.k`,
and `1 ≤ d.m`, `1 ≤ M_keep`, `1 ≤ K_act`. -/
theorem kPair_allActive_ids {d : KCommodityPairData} (hv : d.Valid) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec d.toMultiflow prep) (hAll : prep.1.1 = d.k) :
    (∀ a < d.k, prep.2.1.getD a 0 = a) ∧
    1 ≤ d.m ∧ 1 ≤ prep.1.2.1 ∧ 1 ≤ prep.1.2.2 := by
  have hge : ∀ a < d.k, a ≤ prep.2.1.getD a 0 := by
    intro a
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have h2 := hspec.ids_strict a (a + 1) (by omega) (by omega)
      omega
  have hle_rev : ∀ r, r < d.k → prep.2.1.getD (d.k - 1 - r) 0 + r < d.k := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h1 : prep.2.1.getD (d.k - 1) 0 < d.k := hspec.ids_lt (d.k - 1) (by omega)
      simpa using h1
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hspec.ids_strict (d.k - 1 - (r + 1)) (d.k - 1 - r) (by omega) (by omega)
      omega
  have hids : ∀ a < d.k, prep.2.1.getD a 0 = a := by
    intro a ha
    have h1 := hge a ha
    have h2 := hle_rev (d.k - 1 - a) (by omega)
    rw [show d.k - 1 - (d.k - 1 - a) = a by omega] at h2
    omega
  have hm : 1 ≤ d.m := by
    have h0 : 1 ≤ prep.2.2.1.getD 0 0 ∧ prep.2.2.1.getD 0 0 ≤ d.m :=
      hspec.kepts_pos 0 (by have := hv.k_pos; omega)
    omega
  have hdims := kMulti_active_dims hspec (by have := hv.k_pos; omega) hm
  exact ⟨hids, hm, hdims.1, hdims.2⟩

/-! ## 4. Augmented Starting Flow Spec & `HighData` Reduction -/

/-- Specification of the augmented integer starting flow `sf2` (length `k * m`):
same support as `prep`'s `startFlows`, entries in `[1, 3*m + 1]` on `E_i` and `0` outside,
and exact integer flow value `d.m` from `src i` to `sink i` for EVERY commodity `i`. -/
structure PairStartSpec (d : KCommodityPairData) (prep : MultiPrepResult) (sf2 : List ℕ) :
    Prop where
  len : sf2.length = d.k * d.m
  support_iff : ∀ (i : Fin d.k) (e : Fin d.m),
    0 < sf2.getD (i.val * d.m + e.val) 0 ↔
      0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
  val_le : ∀ (i : Fin d.k) (e : Fin d.m),
    sf2.getD (i.val * d.m + e.val) 0 ≤ 3 * d.m + 1
  inflow_eq : ∀ (i : Fin d.k) (v : Fin d.n),
    d.graph.inflow (fun e => (sf2.getD (i.val * d.m + e.val) 0 : ℤ)) v =
      if v = d.sink i then (d.m : ℤ)
      else if v = d.src i then -(d.m : ℤ)
      else 0

def kPairMult (d : KCommodityPairData) : ℕ := (d.k + 1) * (3 * d.m + 2) * d.U ^ 2
def kPairScale (d : KCommodityPairData) : ℕ := 8 * kPairMult d
def kPairUh (d : KCommodityPairData) : ℕ := kPairScale d * d.m * d.U

theorem kPairMult_pos {d : KCommodityPairData} (hv : d.Valid) : 1 ≤ kPairMult d := by
  have hU := kPair_U_pos hv
  unfold kPairMult
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hU)

theorem kPairScale_pos {d : KCommodityPairData} (hv : d.Valid) : 1 ≤ kPairScale d := by
  have := kPairMult_pos hv
  unfold kPairScale; omega

theorem kPairUh_pos {d : KCommodityPairData} (hv : d.Valid) (hm : 1 ≤ d.m) : 1 ≤ kPairUh d :=
  Nat.mul_pos (Nat.mul_pos (kPairScale_pos hv) hm) (kPair_U_pos hv)

/-- Construct the `HighData` instance when all `k` commodities are active (`prep.1.1 = d.k`). -/
noncomputable def kPairHighData (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (_hsf2 : PairStartSpec d prep sf2) : HighData :=
  have hact := kPair_allActive_ids hv hspec hAll
  have hm : 1 ≤ d.m := hact.2.1
  let M_keep := prep.1.2.1
  let K_act := prep.1.2.2
  let gOfE := prep.2.2.2.1
  let eOfG := prep.2.2.2.2.1
  let koi := prep.2.2.2.2.2.1
  let S := kPairScale d
  let U_h := kPairUh d
  have hUh : 1 ≤ U_h := kPairUh_pos hv hm
  have hn : 1 ≤ d.n := by have := kPair_n_ge_two hv; omega
  { n := d.k * d.n
    m := M_keep
    U := U_h
    eps := 4 * kPairMult d * d.m * d.U
    delta := 1
    tail := fun e' =>
      let orig := koi.getD e'.val 0
      have horig : orig < d.k * d.m := hspec.koi_lt e'.val e'.isLt
      let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
      let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
      ⟨i.val * d.n + (d.tail e).val, kMulti_flat_lt i.isLt (d.tail e).isLt⟩
    head := fun e' =>
      let orig := koi.getD e'.val 0
      have horig : orig < d.k * d.m := hspec.koi_lt e'.val e'.isLt
      let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
      let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
      ⟨i.val * d.n + (d.head e).val, kMulti_flat_lt i.isLt (d.head e).isLt⟩
    lower := fun _ => 0
    upper := fun _ => ((8 * d.k * d.U ^ 3 * U_h : ℕ) : ℤ)
    start := fun e' =>
      let orig := koi.getD e'.val 0
      have horig : orig < d.k * d.m := hspec.koi_lt e'.val e'.isLt
      let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
      ((sf2.getD orig 0 * d.demand i * S : ℕ) : ℤ)
    demand := fun v' =>
      let i : Fin d.k := ⟨v'.val / d.n, kMulti_div_lt hn v'.isLt⟩
      let v : Fin d.n := ⟨v'.val % d.n, Nat.mod_lt _ hn⟩
      if v = d.sink i then ((d.demand i * d.m * S : ℕ) : ℤ)
      else if v = d.src i then -((d.demand i * d.m * S : ℕ) : ℤ)
      else 0
    J := K_act
    K := K_act
    group := fun e' =>
      let orig := koi.getD e'.val 0
      have horig : orig < d.k * d.m := hspec.koi_lt e'.val e'.isLt
      let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
      let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
      have hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 := by
        have hfl : i.val * d.m + e.val = orig := by
          dsimp only [i, e]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
        rw [hfl]; exact hspec.koi_pos e'.val e'.isLt
      ⟨gOfE.getD e.val 0, (hspec.active_in_grp i e hpos).1⟩
    coeff := fun _ => U_h
    block := id
    cost := fun b =>
      let e : Fin d.m := ⟨eOfG.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
      divBlockCost id b b rfl (((d.cap e * (S * d.m) : ℕ) : ℝ) / U_h)
        (div_pos (by exact_mod_cast Nat.mul_pos (hv.cap_pos e) (Nat.mul_pos (kPairScale_pos hv) hm))
          (by exact_mod_cast hUh))
    p := d.pExp
    lo := 1
    hi := 8 * d.k * d.U ^ 2 * U_h }

/-! ## 5. Exact Flow Algebra on `kPairHighData` -/

/-- Extract a `k`-commodity flow `Fin d.k → Fin d.m → ℝ` from a kept-edge flow
`f : Fin M_keep → ℝ`. -/
def kPairExtractFlow (d : KCommodityPairData) (prep : MultiPrepResult)
    (f : Fin prep.1.2.1 → ℝ) : Fin d.k → Fin d.m → ℝ :=
  fun i e =>
    ∑ t : Fin prep.1.2.1,
      if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f t else 0

theorem kPairExtractFlow_at_koi {d : KCommodityPairData} {prep : MultiPrepResult}
    (hspec : MultiPrepSpec d.toMultiflow prep) (hm : 1 ≤ d.m)
    (f : Fin prep.1.2.1 → ℝ) (t : Fin prep.1.2.1) :
    let orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
    let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
    kPairExtractFlow d prep f i e = f t := by
  intro orig horig i e
  have hflat : i.val * d.m + e.val = orig := by
    dsimp only [i, e]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
  unfold kPairExtractFlow
  rw [hflat, Finset.sum_eq_single t]
  · simp [orig]
  · intro t' _ hne
    rw [if_neg]
    intro hEq
    have : t'.val ≠ t.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne this with hlt | hgt
    · have := hspec.koi_strict t'.val t.val hlt t.isLt; omega
    · have := hspec.koi_strict t.val t'.val hgt t'.isLt; omega
  · intro h; exact absurd (Finset.mem_univ t) h

theorem kPairExtractFlow_zero_of_unkept {d : KCommodityPairData} {prep : MultiPrepResult}
    (hspec : MultiPrepSpec d.toMultiflow prep)
    (f : Fin prep.1.2.1 → ℝ) (i : Fin d.k) (e : Fin d.m)
    (h0 : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0) :
    kPairExtractFlow d prep f i e = 0 := by
  unfold kPairExtractFlow
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [if_neg]
  intro hEq
  have := hspec.koi_pos t.val t.isLt
  rw [hEq] at this; omega

theorem kPairHighData_inflow {R : Type*} [AddCommGroup R]
    (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2)
    (f : Fin prep.1.2.1 → R) (i : Fin d.k) (v : Fin d.n) :
    let h := kPairHighData d hv prep hspec hAll sf2 hsf2
    let g : Fin d.m → R := fun e =>
      ∑ t : Fin prep.1.2.1,
        if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f t else 0
    h.toNetData.graph.inflow f ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ =
      d.graph.inflow g v := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hn : 1 ≤ d.n := by have := kPair_n_ge_two hv; omega
  intro h g
  unfold Digraph.inflow
  have hhead : (∑ e' : Fin prep.1.2.1,
      if h.toNetData.graph.head e' = ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ then f e' else 0) =
      ∑ e : Fin d.m, if d.graph.head e = v then g e else 0 := by
    have hsplit : ∀ e : Fin d.m,
        (if d.graph.head e = v then g e else 0) =
          ∑ t : Fin prep.1.2.1,
            if d.graph.head e = v ∧ prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f t else 0 := by
      intro e
      by_cases hh : d.graph.head e = v
      · rw [if_pos hh]; refine Finset.sum_congr rfl fun t _ => by simp [hh]
      · rw [if_neg hh]; symm; refine Finset.sum_eq_zero fun t _ => by simp [hh]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    set orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
    let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
    have hflat : i0.val * d.m + e0.val = orig := by
      dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
    by_cases hi0 : i0 = i
    · have hi0_val : orig / d.m = i.val := congrArg Fin.val hi0
      rw [Finset.sum_eq_single e0]
      · have hcond : (h.toNetData.graph.head t = ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩) ↔
            (d.graph.head e0 = v) := by
          constructor
          · intro hEq
            have hv_eq : (orig / d.m) * d.n + (d.head e0).val = i.val * d.n + v.val :=
              congrArg Fin.val hEq
            rw [hi0_val] at hv_eq
            apply Fin.ext
            change (d.head e0).val = v.val
            omega
          · intro hEq
            apply Fin.ext
            dsimp only [h, kPairHighData, NetData.graph]
            have hEq' : d.head e0 = v := hEq
            change (orig / d.m) * d.n + (d.head e0).val = i.val * d.n + v.val
            rw [hi0_val, hEq']
        have hflat' : orig = i.val * d.m + e0.val := by
          rw [← hi0_val]; exact hflat.symm
        simp only [hcond, hflat', and_true]
      · intro e _ hne
        rw [if_neg]; rintro ⟨_, hEq⟩
        have hr : orig % d.m = e.val := by
          rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        exact hne (Fin.ext hr.symm)
      · intro hm'; exact absurd (Finset.mem_univ e0) hm'
    · have hneq : h.toNetData.graph.head t ≠ ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ := by
        intro hEq
        have hv_eq := congrArg Fin.val hEq
        dsimp only [h, kPairHighData, NetData.graph] at hv_eq
        have hd := congrArg (· / d.n) hv_eq
        rw [Nat.mul_comm (orig / d.m) d.n, Nat.mul_add_div hn,
          Nat.div_eq_of_lt (d.head _).isLt, Nat.add_zero,
          Nat.mul_comm i.val d.n, Nat.mul_add_div hn,
          Nat.div_eq_of_lt v.isLt, Nat.add_zero] at hd
        exact hi0 (Fin.ext hd)
      rw [if_neg hneq]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg]; rintro ⟨_, hEq⟩
      have hq : orig / d.m = i.val := by
        rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
      exact hi0 (Fin.ext hq)
  have htail : (∑ e' : Fin prep.1.2.1,
      if h.toNetData.graph.tail e' = ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ then f e' else 0) =
      ∑ e : Fin d.m, if d.graph.tail e = v then g e else 0 := by
    have hsplit : ∀ e : Fin d.m,
        (if d.graph.tail e = v then g e else 0) =
          ∑ t : Fin prep.1.2.1,
            if d.graph.tail e = v ∧ prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f t else 0 := by
      intro e
      by_cases hh : d.graph.tail e = v
      · rw [if_pos hh]; refine Finset.sum_congr rfl fun t _ => by simp [hh]
      · rw [if_neg hh]; symm; refine Finset.sum_eq_zero fun t _ => by simp [hh]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    set orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
    let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
    have hflat : i0.val * d.m + e0.val = orig := by
      dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
    by_cases hi0 : i0 = i
    · have hi0_val : orig / d.m = i.val := congrArg Fin.val hi0
      rw [Finset.sum_eq_single e0]
      · have hcond : (h.toNetData.graph.tail t = ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩) ↔
            (d.graph.tail e0 = v) := by
          constructor
          · intro hEq
            have hv_eq : (orig / d.m) * d.n + (d.tail e0).val = i.val * d.n + v.val :=
              congrArg Fin.val hEq
            rw [hi0_val] at hv_eq
            apply Fin.ext
            change (d.tail e0).val = v.val
            omega
          · intro hEq
            apply Fin.ext
            dsimp only [h, kPairHighData, NetData.graph]
            have hEq' : d.tail e0 = v := hEq
            change (orig / d.m) * d.n + (d.tail e0).val = i.val * d.n + v.val
            rw [hi0_val, hEq']
        have hflat' : orig = i.val * d.m + e0.val := by
          rw [← hi0_val]; exact hflat.symm
        simp only [hcond, hflat', and_true]
      · intro e _ hne
        rw [if_neg]; rintro ⟨_, hEq⟩
        have hr : orig % d.m = e.val := by
          rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        exact hne (Fin.ext hr.symm)
      · intro hm'; exact absurd (Finset.mem_univ e0) hm'
    · have hneq : h.toNetData.graph.tail t ≠ ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ := by
        intro hEq
        have hv_eq := congrArg Fin.val hEq
        dsimp only [h, kPairHighData, NetData.graph] at hv_eq
        have hd := congrArg (· / d.n) hv_eq
        rw [Nat.mul_comm (orig / d.m) d.n, Nat.mul_add_div hn,
          Nat.div_eq_of_lt (d.tail _).isLt, Nat.add_zero,
          Nat.mul_comm i.val d.n, Nat.mul_add_div hn,
          Nat.div_eq_of_lt v.isLt, Nat.add_zero] at hd
        exact hi0 (Fin.ext hd)
      rw [if_neg hneq]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg]; rintro ⟨_, hEq⟩
      have hq : orig / d.m = i.val := by
        rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
      exact hi0 (Fin.ext hq)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) hhead htail

theorem kPairHighData_load (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2)
    (f : Fin prep.1.2.1 → ℝ) (b : Fin prep.1.2.2) :
    let e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
    (kPairHighData d hv prep hspec hAll sf2 hsf2).load f b =
      ∑ i : Fin d.k, kPairExtractFlow d prep f i e := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hUh_pos : (0 : ℝ) < (kPairUh d : ℝ) := by exact_mod_cast kPairUh_pos hv hm
  intro e
  unfold CircData.load
  rw [Finset.sum_filter]
  have hcoef : ∀ e' : Fin (kPairHighData d hv prep hspec hAll sf2 hsf2).m,
      ((kPairHighData d hv prep hspec hAll sf2 hsf2).coeff e' : ℝ) /
        ((kPairHighData d hv prep hspec hAll sf2 hsf2).U : ℝ) = 1 := fun _ => by
    dsimp only [kPairHighData]; exact div_self hUh_pos.ne'
  have hlow : ∀ e' : Fin (kPairHighData d hv prep hspec hAll sf2 hsf2).m,
      (kPairHighData d hv prep hspec hAll sf2 hsf2).toNetData.val
        ((kPairHighData d hv prep hspec hAll sf2 hsf2).lower e') = 0 := fun _ => by
    unfold NetData.val; dsimp only [kPairHighData]; simp
  change (∑ t : Fin prep.1.2.1,
      if (kPairHighData d hv prep hspec hAll sf2 hsf2).group t = b then
        (((kPairHighData d hv prep hspec hAll sf2 hsf2).coeff t : ℝ) /
          ((kPairHighData d hv prep hspec hAll sf2 hsf2).U : ℝ)) *
          (f t - (kPairHighData d hv prep hspec hAll sf2 hsf2).toNetData.val
            ((kPairHighData d hv prep hspec hAll sf2 hsf2).lower t)) else 0) = _
  simp_rw [hcoef, hlow, one_mul, sub_zero]
  unfold kPairExtractFlow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  set orig := prep.2.2.2.2.2.1.getD t.val 0
  have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
  let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
  let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
  have hflat : i0.val * d.m + e0.val = orig := by
    dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
  have hpos0 : 0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e0.val) 0 := by
    rw [hflat]; exact hspec.koi_pos t.val t.isLt
  have hgrp_eq : ((kPairHighData d hv prep hspec hAll sf2 hsf2).group t = b) ↔ e0 = e := by
    constructor
    · intro hEq
      have hv_eq := congrArg Fin.val hEq
      dsimp only [kPairHighData] at hv_eq
      have hinv := (hspec.active_in_grp i0 e0 hpos0).2
      apply Fin.ext
      change e0.val = prep.2.2.2.2.1.getD b.val 0
      rw [← hinv, hv_eq]
    · intro hEq
      apply Fin.ext
      dsimp only [kPairHighData]
      have hev : orig % d.m = prep.2.2.2.2.1.getD b.val 0 := congrArg Fin.val hEq
      rw [hev]
      exact hspec.gOfE_inv b.val b.isLt
  by_cases he : e0 = e
  · rw [if_pos (hgrp_eq.mpr he)]
    symm
    rw [Finset.sum_eq_single i0]
    · rw [if_pos]; rw [← he, hflat]
    · intro i _ hne
      rw [if_neg]; intro hEq
      have hq : orig / d.m = i.val := by
        rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
      exact hne (Fin.ext hq.symm)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg (fun h => he (hgrp_eq.mp h))]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro hEq
    have hr : orig % d.m = e.val := by
      rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    exact he (Fin.ext hr)

theorem kPairHighData_values (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2)
    (f : Fin prep.1.2.1 → ℝ) (b : Fin prep.1.2.2) :
    let e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
    (kPairHighData d hv prep hspec hAll sf2 hsf2).values f b =
      (∑ i : Fin d.k, kPairExtractFlow d prep f i e) / ((d.cap e : ℝ) / d.U) := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hS_pos : (0 : ℝ) < (kPairScale d : ℝ) := by exact_mod_cast kPairScale_pos hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  intro e
  have hval : (kPairHighData d hv prep hspec hAll sf2 hsf2).values f b =
      (kPairHighData d hv prep hspec hAll sf2 hsf2).load f b /
        (((d.cap e * (kPairScale d * d.m) : ℕ) : ℝ) / kPairUh d) := by
    unfold CircData.values
    exact divCircuit_cost prep.1.2.2 b _ _ ((kPairHighData d hv prep hspec hAll sf2 hsf2).load f)
  rw [hval, kPairHighData_load]
  congr 1
  have hcap_eq : ((d.cap e * (kPairScale d * d.m) : ℕ) : ℝ) / (kPairUh d : ℝ) =
      (d.cap e : ℝ) / (d.U : ℝ) := by
    unfold kPairUh
    push_cast
    field_simp [hS_pos.ne', hm_pos.ne', hU_pos.ne']
  exact hcap_eq

theorem kPairHighData_eps (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2) :
    (kPairHighData d hv prep hspec hAll sf2 hsf2).ε = 1 / 2 := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hM_pos : (0 : ℝ) < (kPairMult d : ℝ) := by exact_mod_cast kPairMult_pos hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  unfold NetData.ε
  dsimp only [kPairHighData]
  unfold kPairUh kPairScale
  push_cast
  field_simp [hM_pos.ne', hm_pos.ne', hU_pos.ne']
  ring

theorem kPairHighData_size (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2) :
    (kPairHighData d hv prep hspec hAll sf2 hsf2).size = 3 := by
  have hK : 1 ≤ prep.1.2.2 := (kPair_allActive_ids hv hspec hAll).2.2.2
  unfold CircData.size
  apply le_antisymm
  · refine Finset.sup_le fun b _ => ?_
    dsimp only [kPairHighData, divBlockCost, divCircuit]
    exact le_rfl
  · refine le_trans ?_ (Finset.le_sup (f := fun b =>
        ((kPairHighData d hv prep hspec hAll sf2 hsf2).cost b).circuit.size)
      (Finset.mem_univ (⟨0, hK⟩ : Fin prep.1.2.2)))
    dsimp only [kPairHighData, divBlockCost, divCircuit]
    exact le_rfl

theorem kPairHighData_degree (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2) :
    (kPairHighData d hv prep hspec hAll sf2 hsf2).degree = 2 := by
  have hK : 1 ≤ prep.1.2.2 := (kPair_allActive_ids hv hspec hAll).2.2.2
  unfold CircData.degree
  apply le_antisymm
  · refine max_le (by decide) (Finset.sup_le fun b _ => ?_)
    dsimp only [kPairHighData, divBlockCost]
    rw [divCircuit_formalDegree]
  · refine le_trans ?_ (le_max_right 1 _)
    refine le_trans ?_ (Finset.le_sup (f := fun b =>
        ((kPairHighData d hv prep hspec hAll sf2 hsf2).cost b).circuit.formalDegree)
      (Finset.mem_univ (⟨0, hK⟩ : Fin prep.1.2.2)))
    dsimp only [kPairHighData, divBlockCost]
    rw [divCircuit_formalDegree]

/-! ## 6. Feasibility, Starting Flow Congestion, and `HighData.Valid` -/

theorem kPairHighData_startFlow_extract (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2)
    (i : Fin d.k) (e : Fin d.m) :
    kPairExtractFlow d prep (kPairHighData d hv prep hspec hAll sf2 hsf2).startFlow i e =
      ((sf2.getD (i.val * d.m + e.val) 0 : ℝ) / (d.m : ℝ)) * ((d.demand i : ℝ) / (d.U : ℝ)) := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hS_pos : (0 : ℝ) < (kPairScale d : ℝ) := by exact_mod_cast kPairScale_pos hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
  · obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i e hpos
    change prep.2.2.2.2.2.1.getD t 0 = i.val * d.m + e.val at hkoi
    have hq : prep.2.2.2.2.2.1.getD t 0 / d.m = i.val := by
      rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
    have hr : prep.2.2.2.2.2.1.getD t 0 % d.m = e.val := by
      rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    have hat := kPairExtractFlow_at_koi hspec hm
      (kPairHighData d hv prep hspec hAll sf2 hsf2).startFlow ⟨t, ht⟩
    dsimp only at hat
    have hi_eq : (⟨prep.2.2.2.2.2.1.getD t 0 / d.m, kMulti_div_lt hm (hspec.koi_lt t ht)⟩ : Fin d.k) = i :=
      Fin.ext hq
    have he_eq : (⟨prep.2.2.2.2.2.1.getD t 0 % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
      Fin.ext hr
    rw [hi_eq, he_eq] at hat
    rw [hat]
    unfold NetData.startFlow NetData.val
    dsimp only [kPairHighData]
    rw [hi_eq, hkoi]
    unfold kPairUh
    push_cast
    field_simp [hS_pos.ne', hm_pos.ne', hU_pos.ne']
  · have h0 : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0 := by omega
    rw [kPairExtractFlow_zero_of_unkept hspec _ i e h0]
    have hsf0 : sf2.getD (i.val * d.m + e.val) 0 = 0 := by
      by_contra hne
      have := (hsf2.support_iff i e).mp (Nat.pos_of_ne_zero hne)
      omega
    rw [hsf0]; simp

theorem kPair_start_edge_le (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2) (e : Fin d.m) :
    (∑ i : Fin d.k,
      kPairExtractFlow d prep (kPairHighData d hv prep hspec hAll sf2 hsf2).startFlow i e) /
        ((d.cap e : ℝ) / d.U) ≤ 4 * (d.k : ℝ) * (d.U : ℝ) ^ 2 := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  have hcap_ge : 1 / (d.U : ℝ) ≤ (d.cap e : ℝ) / d.U :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv.cap_pos e) hU_pos.le
  have hsum_le : ∑ i : Fin d.k,
      kPairExtractFlow d prep (kPairHighData d hv prep hspec hAll sf2 hsf2).startFlow i e ≤
      4 * (d.k : ℝ) * (d.U : ℝ) := by
    calc ∑ i : Fin d.k,
          kPairExtractFlow d prep (kPairHighData d hv prep hspec hAll sf2 hsf2).startFlow i e
        ≤ ∑ _i : Fin d.k, 4 * (d.U : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [kPairHighData_startFlow_extract]
          have hsf : (sf2.getD (i.val * d.m + e.val) 0 : ℝ) / (d.m : ℝ) ≤ 4 := by
            rw [div_le_iff₀ hm_pos]
            have h1 : sf2.getD (i.val * d.m + e.val) 0 ≤ 4 * d.m := by
              have := hsf2.val_le i e; omega
            exact_mod_cast h1
          have hdem : (d.demand i : ℝ) / (d.U : ℝ) ≤ (d.U : ℝ) := by
            rw [div_le_iff₀ hU_pos]
            have h1 : (d.demand i : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast hv.demand_le i
            linarith [sq (d.U : ℝ)]
          exact mul_le_mul hsf hdem (by positivity) (by positivity)
      _ = 4 * (d.k : ℝ) * (d.U : ℝ) := by simp; ring
  rw [div_le_iff₀ (kPair_cap_pos_real hv e)]
  calc _ ≤ 4 * (d.k : ℝ) * (d.U : ℝ) := hsum_le
    _ = (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) * (1 / (d.U : ℝ)) := by field_simp [hU_pos.ne']
    _ ≤ (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) * ((d.cap e : ℝ) / d.U) :=
        mul_le_mul_of_nonneg_left hcap_ge (by positivity)

private theorem kPair_inflow_abs_le_sum {n m : ℕ} (G : Digraph n m) {f : Fin m → ℝ}
    (hf : ∀ e, 0 ≤ f e) (v : Fin n) :
    |G.inflow f v| ≤ ∑ e : Fin m, f e := by
  unfold Digraph.inflow
  have hle1 : ∑ e : Fin m, ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) ≤
      ∑ e : Fin m, f e := by
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs <;> linarith [hf e]
  have hle2 : -(∑ e : Fin m, f e) ≤
      ∑ e : Fin m, ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs <;> linarith [hf e]
  exact abs_le.mpr ⟨hle2, hle1⟩

theorem kPair_congestion_lower {d : KCommodityPairData} (hv : d.Valid) (hm : 1 ≤ d.m)
    {g : Fin d.k → Fin d.m → ℝ} (hg : d.Feasible g) :
    1 / ((d.m : ℝ) * (d.U : ℝ) ^ 2) ≤ d.congestion g := by
  let i0 : Fin d.k := ⟨0, hv.k_pos⟩
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hval_ge : 1 / (d.U : ℝ) ≤ d.graph.inflow (g i0) (d.sink i0) := by
    rw [hg.2 i0 (d.sink i0), if_pos rfl]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv.demand_pos i0) hU_pos.le
  have hsum_ge : 1 / (d.U : ℝ) ≤ ∑ e : Fin d.m, ∑ i : Fin d.k, g i e := by
    calc 1 / (d.U : ℝ)
        ≤ d.graph.inflow (g i0) (d.sink i0) := hval_ge
      _ ≤ |d.graph.inflow (g i0) (d.sink i0)| := le_abs_self _
      _ ≤ ∑ e : Fin d.m, g i0 e := kPair_inflow_abs_le_sum d.graph (hg.1 i0) (d.sink i0)
      _ ≤ ∑ e : Fin d.m, ∑ i : Fin d.k, g i e :=
          Finset.sum_le_sum fun e _ =>
            Finset.single_le_sum (f := fun i => g i e) (fun i _ => hg.1 i e) (Finset.mem_univ i0)
  have hsum_le : ∑ e : Fin d.m, ∑ i : Fin d.k, g i e ≤
      (d.m : ℝ) * (d.U : ℝ) * d.congestion g := by
    have hcong_nn : 0 ≤ d.congestion g := kPair_congestion_nonneg hv hg.1
    calc ∑ e : Fin d.m, ∑ i : Fin d.k, g i e
        ≤ ∑ e : Fin d.m, ((d.cap e : ℝ) / d.U) * d.congestion g := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h1 := kPair_edge_le_congestion hv g e
          rwa [div_le_iff₀ (kPair_cap_pos_real hv e), mul_comm] at h1
      _ ≤ ∑ _e : Fin d.m, (d.U : ℝ) * d.congestion g := by
          refine Finset.sum_le_sum fun e _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ hcong_nn
          rw [div_le_iff₀ hU_pos]
          have hc : (d.cap e : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast hv.cap_le e
          linarith [sq (d.U : ℝ)]
      _ = (d.m : ℝ) * (d.U : ℝ) * d.congestion g := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d.m : ℝ) * (d.U : ℝ) ^ 2)]
  have hmul : (1 : ℝ) ≤ (d.U : ℝ) * ((d.m : ℝ) * (d.U : ℝ) * d.congestion g) := by
    have h1 := hsum_ge.trans hsum_le
    rw [div_le_iff₀ hU_pos] at h1
    linarith
  nlinarith

theorem kPairHighData_feasible_to_pair (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2)
    {f : Fin prep.1.2.1 → ℝ}
    (hf : (kPairHighData d hv prep hspec hAll sf2 hsf2).toNetData.Feasible f) :
    d.Feasible (kPairExtractFlow d prep f) := by
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hn : 1 ≤ d.n := by have := kPair_n_ge_two hv; omega
  have hS_pos : (0 : ℝ) < (kPairScale d : ℝ) := by exact_mod_cast kPairScale_pos hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  refine ⟨fun i e => ?_, fun i v => ?_⟩
  · unfold kPairExtractFlow
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · have h0 := (hf.1 t).1
      dsimp only [kPairHighData, NetData.val] at h0
      simpa using h0
    · exact le_rfl
  · unfold kPairExtractFlow
    rw [← kPairHighData_inflow d hv prep hspec hAll sf2 hsf2 f i v]
    rw [hf.2 ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩]
    unfold NetData.val
    dsimp only [kPairHighData]
    have hq : (i.val * d.n + v.val) / d.n = i.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hr : (i.val * d.n + v.val) % d.n = v.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hi_eq : (⟨(i.val * d.n + v.val) / d.n,
        kMulti_div_lt hn (kMulti_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i := Fin.ext hq
    have hv_eq : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn⟩ : Fin d.n) = v := Fin.ext hr
    rw [hi_eq, hv_eq]
    unfold kPairUh
    split_ifs
    · push_cast; field_simp [hS_pos.ne', hm_pos.ne', hU_pos.ne']
    · push_cast; field_simp [hS_pos.ne', hm_pos.ne', hU_pos.ne']
    · simp

/-- Restrict any feasible `k`-commodity flow `g` to the kept edges `E_i` and embed into
`kPairHighData` when `congestion g ≤ 4 * k * U^2`. -/
theorem kPairHighData_feasible_of_pair (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2)
    {g : Fin d.k → Fin d.m → ℝ} (hg : d.Feasible g)
    (hcong : d.congestion g ≤ 4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) :
    ∃ f : Fin prep.1.2.1 → ℝ,
      (kPairHighData d hv prep hspec hAll sf2 hsf2).toNetData.Feasible f ∧
      ∀ i e, 0 ≤ kPairExtractFlow d prep f i e ∧ kPairExtractFlow d prep f i e ≤ g i e := by
  classical
  have hact := kPair_allActive_ids hv hspec hAll
  have hids := hact.1
  have hm : 1 ≤ d.m := hact.2.1
  have hn : 1 ≤ d.n := by have := kPair_n_ge_two hv; omega
  have hS_pos : (0 : ℝ) < (kPairScale d : ℝ) := by exact_mod_cast kPairScale_pos hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kPair_U_pos_real hv
  have hUh_pos : (0 : ℝ) < (kPairUh d : ℝ) := by exact_mod_cast kPairUh_pos hv hm
  -- Restrict each commodity `i` to its active subgraph `E_i = {e | sf[i*m + e] > 0}`
  let g' : Fin d.k → Fin d.m → ℝ :=
    fun i e => if 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 then g i e else 0
  have hg'_props : ∀ i : Fin d.k,
      (∀ e, 0 ≤ g' i e ∧ g' i e ≤ g i e) ∧
      (∀ v, d.graph.inflow (g' i) v = d.graph.inflow (g i) v) := by
    intro i
    have hact_i := hspec.active_flow i.val (by omega)
    have hid_i : (⟨prep.2.1.getD i.val 0, hspec.ids_lt i.val (by omega)⟩ : Fin d.k) = i :=
      Fin.ext (hids i.val i.isLt)
    dsimp only [KCommodityPairData.toMultiflow] at hact_i
    rw [hid_i, hids i.val i.isLt] at hact_i
    obtain ⟨R, B, hRs, hRt, hBt, hRcl, hBcl, hsupp, _, _, _⟩ := hact_i
    have hBs : B (d.src i) := by
      -- Since `sf[i*m + e] > 0` on some edge (as `kepts[i] ≥ 1`) and `inflow(src i) = -kepts[i] < 0`,
      -- some edge leaving `src i` is in `E_i`, hence `B (head e)` and by backward closure `B (src i)`.
      have hkp : 1 ≤ prep.2.2.1.getD i.val 0 := (hspec.kepts_pos i.val (by omega)).1
      by_contra hnB
      have hsrc_in : d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ))
          (d.src i) = -(prep.2.2.1.getD i.val 0 : ℤ) := by
        have hact2 := hspec.active_flow i.val (by omega)
        dsimp only [KCommodityPairData.toMultiflow] at hact2
        rw [hid_i, hids i.val i.isLt] at hact2
        obtain ⟨_, _, _, _, _, _, _, _, _, hsrc, _⟩ := hact2
        exact hsrc
      have hnn : 0 ≤ d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ))
          (d.src i) := by
        unfold Digraph.inflow
        refine Finset.sum_nonneg fun e _ => ?_
        have htail0 : (if d.graph.tail e = d.src i then
            (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ) else 0) = 0 := by
          split_ifs with ht
          · have hnotB : ¬ B (d.head e) := fun hBh => hnB (ht ▸ hBcl e hBh)
            have h0 := (hsupp e).2 (fun hRB => hnotB hRB.2)
            exact_mod_cast h0
          · rfl
        rw [htail0, sub_zero]
        split_ifs <;> positivity
      omega
    have hrest := kMulti_restrict_comm d.graph (d.src i) (d.sink i) (g i) (hg.1 i)
      (fun v hvs hvt => by rw [hg.2 i v, if_neg hvt, if_neg hvs])
      R B hRs hRt hBs hBt hRcl hBcl
    have hEq_g' : g' i = fun e => if R (d.graph.tail e) ∧ B (d.graph.head e) then g i e else 0 := by
      funext e
      dsimp only [g']
      by_cases hRB : R (d.graph.tail e) ∧ B (d.graph.head e)
      · have hpos := (hsupp e).1 hRB
        rw [if_pos (by omega), if_pos hRB]
      · have h0 := (hsupp e).2 hRB
        rw [if_neg (by omega), if_neg hRB]
    rw [hEq_g']
    refine ⟨hrest.1, fun v => ?_⟩
    by_cases hvs : v = d.src i
    · subst hvs; exact hrest.2.2.1
    · by_cases hvt : v = d.sink i
      · subst hvt; exact hrest.2.2.2
      · rw [hrest.2.1 v hvs hvt, hg.2 i v, if_neg hvt, if_neg hvs]
  let f : Fin prep.1.2.1 → ℝ := fun t =>
    let orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    g' ⟨orig / d.m, kMulti_div_lt hm horig⟩ ⟨orig % d.m, Nat.mod_lt _ hm⟩
  have hextr : ∀ i e, kPairExtractFlow d prep f i e = g' i e := fun i e => by
    by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
    · obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i e hpos
      change prep.2.2.2.2.2.1.getD t 0 = i.val * d.m + e.val at hkoi
      have hq : prep.2.2.2.2.2.1.getD t 0 / d.m = i.val := by
        rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
      have hr : prep.2.2.2.2.2.1.getD t 0 % d.m = e.val := by
        rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
      have hat := kPairExtractFlow_at_koi hspec hm f ⟨t, ht⟩
      dsimp only at hat
      have hi_eq : (⟨prep.2.2.2.2.2.1.getD t 0 / d.m, kMulti_div_lt hm (hspec.koi_lt t ht)⟩ : Fin d.k) = i :=
        Fin.ext hq
      have he_eq : (⟨prep.2.2.2.2.2.1.getD t 0 % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
        Fin.ext hr
      rw [hi_eq, he_eq] at hat
      rw [hat]
      dsimp only [f]
      rw [hi_eq, he_eq]
    · have h0 : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0 := by omega
      rw [kPairExtractFlow_zero_of_unkept hspec f i e h0]
      dsimp only [g']; rw [if_neg (by omega)]
  refine ⟨f, ⟨fun t => ?_, fun v' => ?_⟩, fun i e => ?_⟩
  · -- Bounds `0 ≤ f t ≤ 8 * k * U^3`
    set orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
    let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
    have hft : f t = g' i0 e0 := rfl
    rw [hft]
    dsimp only [kPairHighData, NetData.val]
    simp only [Int.cast_zero, zero_div]
    refine ⟨((hg'_props i0).1 e0).1, ?_⟩
    have hgle : g' i0 e0 ≤ g i0 e0 := ((hg'_props i0).1 e0).2
    have hsingle : g i0 e0 ≤ ∑ i : Fin d.k, g i e0 :=
      Finset.single_le_sum (f := fun i => g i e0) (fun i _ => hg.1 i e0) (Finset.mem_univ i0)
    have hcap_le : (d.cap e0 : ℝ) / (d.U : ℝ) ≤ (d.U : ℝ) := by
      rw [div_le_iff₀ hU_pos]
      have : (d.cap e0 : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast hv.cap_le e0
      linarith [sq (d.U : ℝ)]
    have hedge : ∑ i : Fin d.k, g i e0 ≤ ((d.cap e0 : ℝ) / d.U) * d.congestion g := by
      have h1 := kPair_edge_le_congestion hv g e0
      rwa [div_le_iff₀ (kPair_cap_pos_real hv e0), mul_comm] at h1
    have hbound : g' i0 e0 ≤ 4 * (d.k : ℝ) * (d.U : ℝ) ^ 3 := by
      calc g' i0 e0 ≤ ∑ i : Fin d.k, g i e0 := hgle.trans hsingle
        _ ≤ ((d.cap e0 : ℝ) / d.U) * d.congestion g := hedge
        _ ≤ (d.U : ℝ) * (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) :=
            mul_le_mul hcap_le hcong (kPair_congestion_nonneg hv hg.1) hU_pos.le
        _ = 4 * (d.k : ℝ) * (d.U : ℝ) ^ 3 := by ring
    have hup_eq : (((8 * d.k * d.U ^ 3 * kPairUh d : ℕ) : ℤ) : ℝ) / (kPairUh d : ℝ) =
        8 * (d.k : ℝ) * (d.U : ℝ) ^ 3 := by
      push_cast; field_simp [hUh_pos.ne']
    rw [hup_eq]
    have hnn : 0 ≤ (d.k : ℝ) * (d.U : ℝ) ^ 3 := by positivity
    linarith
  · -- Balance at `v' = (i, v)`
    let i : Fin d.k := ⟨v'.val / d.n, kMulti_div_lt hn v'.isLt⟩
    let v : Fin d.n := ⟨v'.val % d.n, Nat.mod_lt _ hn⟩
    have hv'_eq : v' = ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ := by
      apply Fin.ext; dsimp only [i, v]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v'.val d.n).symm
    rw [hv'_eq, kPairHighData_inflow]
    have hfn : (fun e : Fin d.m => ∑ t : Fin prep.1.2.1,
        if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f t else 0) = g' i :=
      funext (hextr i)
    rw [hfn, (hg'_props i).2 v, hg.2 i v]
    unfold NetData.val
    dsimp only [kPairHighData]
    have hq : (i.val * d.n + v.val) / d.n = i.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hr : (i.val * d.n + v.val) % d.n = v.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hi_eq : (⟨(i.val * d.n + v.val) / d.n,
        kMulti_div_lt hn (kMulti_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i := Fin.ext hq
    have hv_eq : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn⟩ : Fin d.n) = v := Fin.ext hr
    rw [hi_eq, hv_eq]
    unfold kPairUh
    split_ifs
    · push_cast; field_simp [hS_pos.ne', hm_pos.ne', hU_pos.ne']
    · push_cast; field_simp [hS_pos.ne', hm_pos.ne', hU_pos.ne']
    · simp
  · rw [hextr i e]; exact (hg'_props i).1 e

theorem kPairHighData_valid (d : KCommodityPairData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) (sf2 : List ℕ) (hsf2 : PairStartSpec d prep sf2) :
    (kPairHighData d hv prep hspec hAll sf2 hsf2).Valid := by
  have hact := kPair_allActive_ids hv hspec hAll
  have hm : 1 ≤ d.m := hact.2.1
  have hM_keep : 1 ≤ prep.1.2.1 := hact.2.2.1
  have hK_act : 1 ≤ prep.1.2.2 := hact.2.2.2
  have hn : 1 ≤ d.n := by have := kPair_n_ge_two hv; omega
  have hU : 1 ≤ d.U := kPair_U_pos hv
  have hM_pos : 1 ≤ kPairMult d := kPairMult_pos hv
  have hS_pos : 1 ≤ kPairScale d := kPairScale_pos hv
  have hUh1 : 1 ≤ kPairUh d := kPairUh_pos hv hm
  set S := kPairScale d
  set U_h := kPairUh d
  have h8kU3_le_Uh : 8 * d.k * d.U ^ 3 ≤ U_h := by
    change 8 * d.k * d.U ^ 3 ≤ 8 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U
    have h1 : 1 ≤ (3 * d.m + 2) * d.m := Nat.mul_pos (by omega) hm
    have h2 : d.k ≤ (d.k + 1) * ((3 * d.m + 2) * d.m) :=
      (by omega : d.k ≤ d.k + 1).trans (Nat.le_mul_of_pos_right _ h1)
    have h3 : 8 * d.k * d.U ^ 3 ≤ 8 * ((d.k + 1) * ((3 * d.m + 2) * d.m)) * d.U ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h2)
    have h4 : 8 * ((d.k + 1) * ((3 * d.m + 2) * d.m)) * d.U ^ 3 =
        8 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := by ring
    omega
  have h8kU2_le_Uh : 8 * d.k * d.U ^ 2 ≤ U_h := by
    have h1 : 8 * d.k * d.U ^ 2 ≤ 8 * d.k * d.U ^ 3 := by
      have : d.U ^ 2 ≤ d.U ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hU
      exact Nat.mul_le_mul_left _ this
    exact h1.trans h8kU3_le_Uh
  have hU_le_Uh : d.U ≤ U_h := by
    have : d.U ≤ S * d.m * d.U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hS_pos hm)
    exact this
  -- 1. `NetData.Valid`
  have hnet : (kPairHighData d hv prep hspec hAll sf2 hsf2).toNetData.Valid :=
    { eps_pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hM_pos) hm) hU
      eps_le := by
        change 4 * kPairMult d * d.m * d.U ≤ 8 * kPairMult d * d.m * d.U
        have h1 : 4 * kPairMult d * d.m * d.U = 4 * (kPairMult d * d.m * d.U) := by ring
        have h2 : 8 * kPairMult d * d.m * d.U = 8 * (kPairMult d * d.m * d.U) := by ring
        omega
      delta_pos := le_rfl
      delta_le := hUh1
      lower_small := fun _ => by simp [NetData.Small, kPairHighData]
      upper_small := fun _ => by
        dsimp only [NetData.Small, kPairHighData]
        rw [Int.natAbs_natCast, sq U_h]
        exact Nat.mul_le_mul_right U_h h8kU3_le_Uh
      start_small := fun e' => by
        dsimp only [NetData.Small, kPairHighData]
        rw [Int.natAbs_natCast]
        set orig := prep.2.2.2.2.2.1.getD e'.val 0
        have horig : orig < d.k * d.m := hspec.koi_lt e'.val e'.isLt
        let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
        let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
        have hflat : i0.val * d.m + e0.val = orig := by
          dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
        have hsf_le : sf2.getD orig 0 ≤ 4 * d.m := by
          rw [← hflat]; have := hsf2.val_le i0 e0; omega
        have hdem_le : d.demand i0 ≤ d.U ^ 2 := hv.demand_le i0
        have hmul : sf2.getD orig 0 * d.demand i0 * S ≤ 4 * d.U * U_h := by
          calc sf2.getD orig 0 * d.demand i0 * S
              ≤ (4 * d.m) * d.U ^ 2 * S :=
                Nat.mul_le_mul_right S (Nat.mul_le_mul hsf_le hdem_le)
            _ = 4 * d.U * (S * d.m * d.U) := by ring
            _ = 4 * d.U * U_h := rfl
        have h4U : 4 * d.U ≤ U_h := by
          have : 4 * d.U ≤ 8 * d.k * d.U ^ 3 := by
            have hk1 : 1 ≤ d.k := hv.k_pos
            have hU2 : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
            have h1 : d.U ≤ d.k * d.U ^ 3 := by
              calc d.U = 1 * d.U := (Nat.one_mul _).symm
                _ ≤ (d.k * d.U ^ 2) * d.U := Nat.mul_le_mul_right d.U (Nat.mul_pos hk1 hU2)
                _ = d.k * d.U ^ 3 := by ring
            have h8 : 8 * d.k * d.U ^ 3 = 8 * (d.k * d.U ^ 3) := by ring
            omega
          exact this.trans h8kU3_le_Uh
        exact hmul.trans (by rw [sq U_h]; exact Nat.mul_le_mul_right U_h h4U)
      demand_small := fun v' => by
        dsimp only [NetData.Small, kPairHighData]
        let i0 : Fin d.k := ⟨v'.val / d.n, kMulti_div_lt hn v'.isLt⟩
        have hdem_le : d.demand i0 * d.m * S ≤ U_h ^ 2 := by
          calc d.demand i0 * d.m * S
              ≤ d.U ^ 2 * d.m * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_right d.m (hv.demand_le i0))
            _ = d.U * (S * d.m * d.U) := by ring
            _ = d.U * U_h := rfl
            _ ≤ U_h * U_h := Nat.mul_le_mul_right U_h hU_le_Uh
            _ = U_h ^ 2 := (sq U_h).symm
        split_ifs
        · rw [Int.natAbs_natCast]; exact hdem_le
        · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hdem_le
        · simp
      interior := fun e' => by
        dsimp only [kPairHighData]
        set orig := prep.2.2.2.2.2.1.getD e'.val 0
        have horig : orig < d.k * d.m := hspec.koi_lt e'.val e'.isLt
        let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
        let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
        have hflat : i0.val * d.m + e0.val = orig := by
          dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
        have hpos_sf : 0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e0.val) 0 := by
          rw [hflat]; exact hspec.koi_pos e'.val e'.isLt
        have hpos_sf2 : 0 < sf2.getD orig 0 := by
          rw [← hflat]; exact (hsf2.support_iff i0 e0).mpr hpos_sf
        have hsf_le : sf2.getD orig 0 ≤ 4 * d.m := by
          rw [← hflat]; have := hsf2.val_le i0 e0; omega
        have hdem_pos : 1 ≤ d.demand i0 := hv.demand_pos i0
        have hdem_le : d.demand i0 ≤ d.U ^ 2 := hv.demand_le i0
        constructor
        · exact_mod_cast Nat.mul_pos (Nat.mul_pos hpos_sf2 hdem_pos) hS_pos
        · have hlt : sf2.getD orig 0 * d.demand i0 * S < 8 * d.k * d.U ^ 3 * U_h := by
            have hmul : sf2.getD orig 0 * d.demand i0 * S ≤ 4 * d.U * U_h := by
              calc sf2.getD orig 0 * d.demand i0 * S
                  ≤ (4 * d.m) * d.U ^ 2 * S :=
                    Nat.mul_le_mul_right S (Nat.mul_le_mul hsf_le hdem_le)
                _ = 4 * d.U * U_h := by unfold U_h kPairUh; ring
            have h4lt8 : 4 * d.U < 8 * d.k * d.U ^ 3 := by
              have hk1 : 1 ≤ d.k := hv.k_pos
              have hU2 : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
              have h1 : d.U ≤ d.k * d.U ^ 3 := by
                calc d.U = 1 * d.U := (Nat.one_mul _).symm
                  _ ≤ (d.k * d.U ^ 2) * d.U := Nat.mul_le_mul_right d.U (Nat.mul_pos hk1 hU2)
                  _ = d.k * d.U ^ 3 := by ring
              have h8 : 8 * d.k * d.U ^ 3 = 8 * (d.k * d.U ^ 3) := by ring
              omega
            exact lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_right h4lt8 hUh1)
          exact_mod_cast hlt
      balance := fun v' => by
        let i : Fin d.k := ⟨v'.val / d.n, kMulti_div_lt hn v'.isLt⟩
        let v : Fin d.n := ⟨v'.val % d.n, Nat.mod_lt _ hn⟩
        have hv'_eq : v' = ⟨i.val * d.n + v.val, kMulti_flat_lt i.isLt v.isLt⟩ := by
          apply Fin.ext; dsimp only [i, v]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v'.val d.n).symm
        rw [hv'_eq]
        rw [kPairHighData_inflow (R := ℤ)]
        have hg_eq : (fun e : Fin d.m => ∑ t : Fin prep.1.2.1,
            if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then
              (kPairHighData d hv prep hspec hAll sf2 hsf2).start t else 0) =
            fun e : Fin d.m => ((d.demand i * S : ℕ) : ℤ) * (sf2.getD (i.val * d.m + e.val) 0 : ℤ) := by
          funext e
          by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
          · obtain ⟨t0, ht0, hkoi⟩ := hspec.koi_surj i e hpos
            change prep.2.2.2.2.2.1.getD t0 0 = i.val * d.m + e.val at hkoi
            rw [Finset.sum_eq_single (⟨t0, ht0⟩ : Fin prep.1.2.1)]
            · dsimp only
              rw [if_pos hkoi]
              dsimp only [kPairHighData]
              have hq : prep.2.2.2.2.2.1.getD t0 0 / d.m = i.val := by
                rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
              have hi_eq : (⟨prep.2.2.2.2.2.1.getD t0 0 / d.m,
                  kMulti_div_lt hm (hspec.koi_lt t0 ht0)⟩ : Fin d.k) = i := Fin.ext hq
              rw [hi_eq, hkoi]
              push_cast; ring
            · intro t _ hne
              rw [if_neg]; intro hEq
              have hkeq : prep.2.2.2.2.2.1.getD t.val 0 = prep.2.2.2.2.2.1.getD t0 0 :=
                hEq.trans hkoi.symm
              have hteq : t.val = t0 := by
                by_contra hne'
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · exact absurd hkeq (ne_of_lt (hspec.koi_strict t.val t0 hlt ht0))
                · exact absurd hkeq.symm (ne_of_lt (hspec.koi_strict t0 t.val hgt t.isLt))
              exact hne (Fin.ext hteq)
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · have h0 : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0 := by omega
            have hsf0 : sf2.getD (i.val * d.m + e.val) 0 = 0 := by
              by_contra hne
              have := (hsf2.support_iff i e).mp (Nat.pos_of_ne_zero hne); omega
            rw [hsf0, Nat.cast_zero, mul_zero]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [if_neg]; intro hEq
            have := hspec.koi_pos t.val t.isLt; rw [hEq] at this; omega
        rw [hg_eq]
        have hsmul : d.graph.inflow (fun e : Fin d.m => ((d.demand i * S : ℕ) : ℤ) *
            (sf2.getD (i.val * d.m + e.val) 0 : ℤ)) v =
            ((d.demand i * S : ℕ) : ℤ) *
              d.graph.inflow (fun e : Fin d.m => (sf2.getD (i.val * d.m + e.val) 0 : ℤ)) v := by
          change d.graph.inflow (((d.demand i * S : ℕ) : ℤ) •
            fun e : Fin d.m => (sf2.getD (i.val * d.m + e.val) 0 : ℤ)) v = _
          exact d.graph.inflow_smul ((d.demand i * S : ℕ) : ℤ) _ v
        rw [hsmul, hsf2.inflow_eq i v]
        dsimp only [kPairHighData]
        have hq : (i.val * d.n + v.val) / d.n = i.val := by
          rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
        have hr : (i.val * d.n + v.val) % d.n = v.val := by
          rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
        have hi_eq : (⟨(i.val * d.n + v.val) / d.n,
            kMulti_div_lt hn (kMulti_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i := Fin.ext hq
        have hv_eq : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn⟩ : Fin d.n) = v := Fin.ext hr
        rw [hi_eq, hv_eq]
        split_ifs
        · push_cast; ring
        · push_cast; ring
        · simp }
  -- 2. `CircData.Shape`
  have hshape : (kPairHighData d hv prep hspec hAll sf2 hsf2).toCircData.Shape :=
    { net := hnet
      onto := fun b => by
        let e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
        obtain ⟨i, hpos⟩ := hspec.eOfG_active b.val b.isLt
        obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i e hpos
        change prep.2.2.2.2.2.1.getD t 0 = i.val * d.m + e.val at hkoi
        refine ⟨⟨t, ht⟩, Fin.ext ?_⟩
        dsimp only [kPairHighData]
        have hr : prep.2.2.2.2.2.1.getD t 0 % d.m = e.val := by
          rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        rw [hr]
        exact hspec.gOfE_inv b.val b.isLt
      coeff_pos := fun _ => hUh1
      coeff_le := fun _ => by change U_h ≤ U_h ^ 2; nlinarith
      constants := fun b => by
        dsimp only [kPairHighData, divBlockCost]
        let e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
        have hle : d.cap e * (S * d.m) ≤ U_h ^ 2 := by
          calc d.cap e * (S * d.m)
              ≤ d.U ^ 2 * (S * d.m) := Nat.mul_le_mul_right _ (hv.cap_le e)
            _ = d.U * (S * d.m * d.U) := by ring
            _ = d.U * U_h := rfl
            _ ≤ U_h * U_h := Nat.mul_le_mul_right U_h hU_le_Uh
            _ = U_h ^ 2 := (sq U_h).symm
        exact divCircuit_gridConstants U_h prep.1.2.2 b (d.cap e * (S * d.m)) hle
      gates := fun b idx => by
        rw [kPairHighData_degree d hv prep hspec hAll sf2 hsf2]
        dsimp only [kPairHighData, divBlockCost]
        exact divCircuit_degrees_le prep.1.2.2 b _ _ idx }
  have hp1 : 1 ≤ d.pExp := by
    unfold KCommodityPairData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_ge_clog : Nat.clog 2 (d.m + 2) ≤ d.pExp := by
    unfold KCommodityPairData.pExp
    have h1 : 1 ≤ 4 * (d.U / d.eps + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    calc Nat.clog 2 (d.m + 2) ≤ Nat.clog 2 (d.m + 2) + 1 := Nat.le_succ _
      _ = 1 * (Nat.clog 2 (d.m + 2) + 1) := (Nat.one_mul _).symm
      _ ≤ 4 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1) := Nat.mul_le_mul_right _ h1
  -- 3. `start_value`
  have hstart_val : ∀ b,
      (kPairHighData d hv prep hspec hAll sf2 hsf2).values
        (kPairHighData d hv prep hspec hAll sf2 hsf2).startFlow b ≤ (U_h : ℝ) := by
    intro b
    rw [kPairHighData_values]
    refine (kPair_start_edge_le d hv prep hspec hAll sf2 hsf2 _).trans ?_
    have : 4 * d.k * d.U ^ 2 ≤ U_h := (by nlinarith : 4 * d.k * d.U ^ 2 ≤ 8 * d.k * d.U ^ 2).trans h8kU2_le_Uh
    exact_mod_cast this
  refine
    { shape := hshape
      exponent := hp1
      start_value := hstart_val
      lo_pos := le_rfl
      hi_le := by
        change 8 * d.k * d.U ^ 2 * U_h ≤ U_h ^ 2
        rw [sq U_h]; exact Nat.mul_le_mul_right U_h h8kU2_le_Uh
      bracket := ?_ }
  -- 4. Bracket proof
  set h := kPairHighData d hv prep hspec hAll sf2 hsf2
  have hUh_pos : (0 : ℝ) < (U_h : ℝ) := by exact_mod_cast hUh1
  have hp_pos : (0 : ℝ) < (d.pExp : ℝ) := by exact_mod_cast hp1
  have hstart_feas : h.toNetData.Feasible h.startFlow := by
    refine ⟨fun idx => ?_, fun v' => ?_⟩
    · have hi := hnet.interior idx
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi.1.le) hUh_pos.le,
        div_le_div_of_nonneg_right (by exact_mod_cast hi.2.le) hUh_pos.le⟩
    · unfold NetData.startFlow NetData.val Digraph.inflow
      have hsum : ∑ e : Fin h.m,
          ((if h.toNetData.graph.head e = v' then (h.start e : ℝ) / h.U else 0) -
           (if h.toNetData.graph.tail e = v' then (h.start e : ℝ) / h.U else 0)) =
          ((∑ e : Fin h.m,
            ((if h.toNetData.graph.head e = v' then h.start e else 0) -
             (if h.toNetData.graph.tail e = v' then h.start e else 0)) : ℤ) : ℝ) / h.U := by
        rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp [neg_div]
      rw [hsum]; congr 1; exact_mod_cast hnet.balance v'
  have hne : (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp).Nonempty :=
    ⟨Scaling.energy d.pExp (h.values h.startFlow), h.startFlow, hstart_feas, rfl⟩
  have hbdd : BddBelow (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) := by
    refine ⟨0, ?_⟩
    rintro c ⟨f, hf, rfl⟩
    refine Finset.sum_nonneg fun b _ => pow_nonneg ?_ _
    rw [kPairHighData_values]
    have hg := kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hf
    exact div_nonneg (Finset.sum_nonneg fun i _ => hg.1 i _) (kPair_cap_pos_real hv _).le
  constructor
  · -- Lower bound: `1 / U_h ≤ (sInf costSet) ^ (1 / p)`
    have hinf_ge : (1 / (U_h : ℝ)) ^ d.pExp ≤
        sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) := by
      refine le_csInf hne ?_
      rintro c ⟨f, hf, rfl⟩
      have hg := kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hf
      have hlow := kPair_congestion_lower hv hm hg
      have hmU2_le : (d.m : ℝ) * (d.U : ℝ) ^ 2 ≤ (U_h : ℝ) := by
        have : d.m * d.U ^ 2 ≤ U_h := by
          change d.m * d.U ^ 2 ≤ 8 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U
          have h1 : 1 ≤ 8 * (d.k + 1) * (3 * d.m + 2) * d.U :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) hU
          have h2 : d.m * d.U ^ 2 ≤ (8 * (d.k + 1) * (3 * d.m + 2) * d.U) * (d.m * d.U ^ 2) :=
            Nat.le_mul_of_pos_left _ h1
          have h3 : (8 * (d.k + 1) * (3 * d.m + 2) * d.U) * (d.m * d.U ^ 2) =
              8 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := by ring
          omega
        exact_mod_cast this
      have h1U : 1 / (U_h : ℝ) ≤ d.congestion (kPairExtractFlow d prep f) :=
        (one_div_le_one_div_of_le (by positivity) hmU2_le).trans hlow
      -- Congestion is strictly positive, hence attained at an active edge `eOfG[b₀]`
      have hpos_m : 0 < d.m := hm
      obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hpos_m⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin d.m)).Nonempty)
        (fun e : Fin d.m => (∑ i : Fin d.k, kPairExtractFlow d prep f i e) / ((d.cap e : ℝ) / d.U))
      have hcong_pos : 0 < (∑ i : Fin d.k, kPairExtractFlow d prep f i e₀) / ((d.cap e₀ : ℝ) / d.U) := by
        have hce : d.congestion (kPairExtractFlow d prep f) =
            (∑ i : Fin d.k, kPairExtractFlow d prep f i e₀) / ((d.cap e₀ : ℝ) / d.U) := by
          unfold KCommodityPairData.congestion; rw [dif_pos hpos_m, he₀]
        rw [← hce]
        exact lt_of_lt_of_le (by positivity) h1U
      have hsum_pos : 0 < ∑ i : Fin d.k, kPairExtractFlow d prep f i e₀ := by
        by_contra hle
        have hle' : ∑ i : Fin d.k, kPairExtractFlow d prep f i e₀ ≤ 0 := not_lt.mp hle
        have := div_nonpos_of_nonpos_of_nonneg hle' (kPair_cap_pos_real hv e₀).le
        linarith
      have hex_i : ∃ i₀ : Fin d.k, 0 < kPairExtractFlow d prep f i₀ e₀ := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ i : Fin d.k, kPairExtractFlow d prep f i e₀ ≤ 0 :=
          Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i₀, hi₀_pos⟩ := hex_i
      have hsf_pos : 0 < prep.2.2.2.2.2.2.getD (i₀.val * d.m + e₀.val) 0 := by
        by_contra h0
        have h0' : prep.2.2.2.2.2.2.getD (i₀.val * d.m + e₀.val) 0 = 0 := by omega
        rw [kPairExtractFlow_zero_of_unkept hspec f i₀ e₀ h0'] at hi₀_pos
        exact lt_irrefl 0 hi₀_pos
      have hgrp := hspec.active_in_grp i₀ e₀ hsf_pos
      let b₀ : Fin prep.1.2.2 := ⟨prep.2.2.2.1.getD e₀.val 0, hgrp.1⟩
      have he_eq : (⟨prep.2.2.2.2.1.getD b₀.val 0, hspec.eOfG_lt b₀.val b₀.isLt⟩ : Fin d.m) = e₀ :=
        Fin.ext hgrp.2
      have hval_b₀ : h.values f b₀ = d.congestion (kPairExtractFlow d prep f) := by
        rw [kPairHighData_values, he_eq]
        unfold KCommodityPairData.congestion; rw [dif_pos hpos_m, he₀]
      have hterm : (1 / (U_h : ℝ)) ^ d.pExp ≤ h.values f b₀ ^ d.pExp :=
        pow_le_pow_left₀ (by positivity) (hval_b₀ ▸ h1U) d.pExp
      refine hterm.trans ?_
      exact Finset.single_le_sum (f := fun b : Fin prep.1.2.2 => h.values f b ^ d.pExp)
        (fun b _ => pow_nonneg (by
          rw [kPairHighData_values]
          exact div_nonneg (Finset.sum_nonneg fun i _ => hg.1 i _) (kPair_cap_pos_real hv _).le) _)
        (Finset.mem_univ b₀)
    have hr := Real.rpow_le_rpow (by positivity) hinf_ge (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hr
    change ((1 : ℕ) : ℝ) / (U_h : ℝ) ≤
      (sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp)) ^ (1 / (d.pExp : ℝ))
    simpa only [Nat.cast_one] using hr
  · -- Upper bound: `(sInf costSet) ^ (1 / p) ≤ 8 * k * U^2`
    have hinf_le : sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) ≤
        (d.m : ℝ) * (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp := by
      refine (csInf_le hbdd ⟨h.startFlow, hstart_feas, rfl⟩).trans ?_
      calc ∑ b : Fin prep.1.2.2, h.values h.startFlow b ^ d.pExp
          ≤ ∑ _b : Fin prep.1.2.2, (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [kPairHighData_values]
            refine pow_le_pow_left₀ ?_ (kPair_start_edge_le d hv prep hspec hAll sf2 hsf2 _) d.pExp
            have hg0 := kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hstart_feas
            exact div_nonneg (Finset.sum_nonneg fun i _ => hg0.1 i _) (kPair_cap_pos_real hv _).le
        _ = (prep.1.2.2 : ℝ) * (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp := by simp
        _ ≤ (d.m : ℝ) * (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hspec.kAct_le) (by positivity)
    have hr := Real.rpow_le_rpow (le_csInf hne (by
        rintro c ⟨f, hf, rfl⟩
        refine Finset.sum_nonneg fun b _ => pow_nonneg ?_ _
        rw [kPairHighData_values]
        have hg := kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hf
        exact div_nonneg (Finset.sum_nonneg fun i _ => hg.1 i _) (kPair_cap_pos_real hv _).le))
      hinf_le (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    have hm2 : (d.m : ℝ) ^ (1 / (d.pExp : ℝ)) ≤ 2 := rpow_inv_le_two hp1 hp_ge_clog
    have hhi_eq : ((8 * d.k * d.U ^ 2 * U_h : ℕ) : ℝ) / (U_h : ℝ) =
        2 * (4 * (d.k : ℝ) * (d.U : ℝ) ^ 2) := by
      push_cast; field_simp [hUh_pos.ne']; ring
    change (sInf _) ^ (1 / (d.pExp : ℝ)) ≤ ((8 * d.k * d.U ^ 2 * U_h : ℕ) : ℝ) / (U_h : ℝ)
    rw [hhi_eq]
    exact hr.trans (mul_le_mul_of_nonneg_right hm2 (by positivity))

/-- All-active `KCommodityPairInput → HighInput`. -/
noncomputable def kPairToHigh (x : KCommodityPairInput) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec x.1.toMultiflow prep) (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2) : HighInput :=
  ⟨kPairHighData x.1 x.2 prep hspec hAll sf2 hsf2,
   kPairHighData_valid x.1 x.2 prep hspec hAll sf2 hsf2⟩

/-! ## 7. Soundness of Scatter Post-Processing (`kPairPost_accepts`) -/

/-- Bernoulli bound for constant-factor `ℓ_p` smoothing: with `p = 4 * (U / eps + 1) * (clog 2 (m + 2) + 1)`,
`((3 / 2) * m) ^ (1 / p) ≤ 1 + eps / U`. -/
private theorem kPair_lp_const_factor_le {m U eps : ℕ} (heps : 1 ≤ eps) (hle : eps ≤ U) :
    let p := 4 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
    ((3 / 2 : ℝ) * (m : ℝ)) ^ (1 / (p : ℝ)) ≤ 1 + (eps : ℝ) / U := by
  intro p
  set ε : ℝ := (eps : ℝ) / U
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast le_trans heps hle
  have hε_pos : 0 < ε := div_pos (by exact_mod_cast heps) hU_pos
  let q := 4 * (U / eps + 1)
  let L := Nat.clog 2 (m + 2) + 1
  have hp_eq : p = q * L := rfl
  have hp1 : 1 ≤ p :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hdiv_gt : (U : ℝ) < ((U / eps + 1 : ℕ) : ℝ) * (eps : ℝ) := by
    have hmod : U < (U / eps + 1) * eps := by
      have h1 := Nat.div_add_mod U eps
      have h2 : U % eps < eps := Nat.mod_lt U (by omega)
      have h3 : (U / eps + 1) * eps = eps * (U / eps) + eps := by ring
      omega
    exact_mod_cast hmod
  have hqε : (1 : ℝ) ≤ (q : ℝ) * ε := by
    have h1 : (1 : ℝ) < ((U / eps + 1 : ℕ) : ℝ) * ε := by
      dsimp only [ε]
      rw [← mul_div_assoc, one_lt_div hU_pos]
      exact hdiv_gt
    have hq_cast : (q : ℝ) = 4 * ((U / eps + 1 : ℕ) : ℝ) := by
      dsimp only [q]; push_cast; rfl
    rw [hq_cast]
    linarith
  have hbern : (2 : ℝ) ≤ (1 + ε) ^ q := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) q
    linarith
  have h2L : (3 / 2 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ L := by
    have hcl : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by decide) (m + 2)
    have hnat : 2 * (m + 2) ≤ 2 ^ L := by
      dsimp only [L]
      rw [pow_succ]
      omega
    have hreal : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hpow : (3 / 2 : ℝ) * (m : ℝ) ≤ (1 + ε) ^ p := by
    calc (3 / 2 : ℝ) * (m : ℝ)
        ≤ (2 : ℝ) ^ L := h2L
      _ ≤ ((1 + ε) ^ q) ^ L := pow_le_pow_left₀ (by positivity) hbern L
      _ = (1 + ε) ^ p := by rw [← pow_mul, hp_eq]
  calc ((3 / 2 : ℝ) * (m : ℝ)) ^ (1 / (p : ℝ))
      ≤ ((1 + ε) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = ((1 + ε) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by rw [Real.rpow_natCast]
    _ = (1 + ε) ^ ((p : ℝ) * (1 / (p : ℝ))) := by rw [← Real.rpow_mul (by positivity)]
    _ = 1 + ε := by rw [mul_one_div_cancel hp_pos.ne', Real.rpow_one]

theorem kPairPost_accepts (x : KCommodityPairInput) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec x.1.toMultiflow prep) (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2)
    (y : Output) (hy : HighInput.accepts (kPairToHigh x hspec hAll hsf2) y)
    (y_out : Output)
    (hden_out : 0 < y_out.2.1)
    (hlen_out : y_out.2.2.1.length = x.1.k * x.1.m)
    (hflow_out : ∀ (i : Fin x.1.k) (e : Fin x.1.m),
      y_out.commFlow (k := x.1.k) (m := x.1.m) i e =
        kPairExtractFlow x.1 prep (y.flow (m := prep.1.2.1)) i e) :
    KCommodityPairInput.accepts x y_out := by
  rcases x with ⟨d, hv⟩
  set h := kPairHighData d hv prep hspec hAll sf2 hsf2
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  obtain ⟨_, _, hfeas_y, hopt_y⟩ := hy
  have hfn_eq : y_out.commFlow (k := d.k) (m := d.m) =
      kPairExtractFlow d prep (y.flow (m := prep.1.2.1)) := by
    funext i e; exact hflow_out i e
  have hfeas_out : d.Feasible (y_out.commFlow (k := d.k) (m := d.m)) := by
    rw [hfn_eq]
    exact kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hfeas_y
  left
  refine ⟨hden_out, hlen_out, hfeas_out, fun g hg => ?_⟩
  have hp1 : 1 ≤ d.pExp := by
    unfold KCommodityPairData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_pos : (0 : ℝ) < (d.pExp : ℝ) := by exact_mod_cast hp1
  have hcomp_small : ∀ g', d.Feasible g' → d.congestion g' ≤ 4 * (d.k : ℝ) * (d.U : ℝ) ^ 2 →
      d.congestion (y_out.commFlow (k := d.k) (m := d.m)) ≤ (1 + d.ε) * d.congestion g' := by
    intro g' hg' hcg'
    obtain ⟨f', hf'_feas, hf'_le⟩ :=
      kPairHighData_feasible_of_pair d hv prep hspec hAll sf2 hsf2 hg' hcg'
    have hopt' := hopt_y f' hf'_feas
    change (∑ b : Fin prep.1.2.2, h.values y.flow b ^ d.pExp) ≤
      (1 + h.ε) * (∑ b : Fin prep.1.2.2, h.values f' b ^ d.pExp) + 0 at hopt'
    rw [add_zero, kPairHighData_eps] at hopt'
    have hcy_nn : 0 ≤ d.congestion (y_out.commFlow (k := d.k) (m := d.m)) :=
      kPair_congestion_nonneg hv hfeas_out.1
    have hcg'_nn : 0 ≤ d.congestion g' := kPair_congestion_nonneg hv hg'.1
    -- `congestion(y_out)^p ≤ ∑ b, (h.values y.flow b)^p`
    have hlhs : d.congestion (y_out.commFlow (k := d.k) (m := d.m)) ^ d.pExp ≤
        ∑ b : Fin prep.1.2.2, h.values y.flow b ^ d.pExp := by
      have hlow_y := kPair_congestion_lower hv hm hfeas_out
      have hpos_m : 0 < d.m := hm
      obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hpos_m⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin d.m)).Nonempty)
        (fun e : Fin d.m => (∑ i : Fin d.k, y_out.commFlow (k := d.k) (m := d.m) i e) /
          ((d.cap e : ℝ) / d.U))
      have hcong_e₀ : d.congestion (y_out.commFlow (k := d.k) (m := d.m)) =
          (∑ i : Fin d.k, kPairExtractFlow d prep (y.flow (m := prep.1.2.1)) i e₀) /
            ((d.cap e₀ : ℝ) / d.U) := by
        unfold KCommodityPairData.congestion
        rw [dif_pos hpos_m, he₀, hfn_eq]
      have hsum_pos : 0 < ∑ i : Fin d.k, kPairExtractFlow d prep (y.flow (m := prep.1.2.1)) i e₀ := by
        have hpos_ratio : 0 < (∑ i : Fin d.k, kPairExtractFlow d prep (y.flow (m := prep.1.2.1)) i e₀) /
            ((d.cap e₀ : ℝ) / d.U) := by
          rw [← hcong_e₀]
          have hU_pos := kPair_U_pos_real hv
          exact lt_of_lt_of_le (by positivity) hlow_y
        by_contra hle
        have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (kPair_cap_pos_real hv e₀).le
        linarith
      have hex_i : ∃ i₀ : Fin d.k, 0 < kPairExtractFlow d prep (y.flow (m := prep.1.2.1)) i₀ e₀ := by
        by_contra hall
        push Not at hall
        have := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin d.k))) fun i _ => hall i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hsf_pos : 0 < prep.2.2.2.2.2.2.getD (i₀.val * d.m + e₀.val) 0 := by
        by_contra h0
        have h0' : prep.2.2.2.2.2.2.getD (i₀.val * d.m + e₀.val) 0 = 0 := by omega
        rw [kPairExtractFlow_zero_of_unkept hspec _ i₀ e₀ h0'] at hi₀
        exact lt_irrefl 0 hi₀
      have hgrp := hspec.active_in_grp i₀ e₀ hsf_pos
      let b₀ : Fin prep.1.2.2 := ⟨prep.2.2.2.1.getD e₀.val 0, hgrp.1⟩
      have he_eq : (⟨prep.2.2.2.2.1.getD b₀.val 0, hspec.eOfG_lt b₀.val b₀.isLt⟩ : Fin d.m) = e₀ :=
        Fin.ext hgrp.2
      have hvb : h.values y.flow b₀ = d.congestion (y_out.commFlow (k := d.k) (m := d.m)) := by
        rw [kPairHighData_values, he_eq, hcong_e₀]
        rfl
      rw [← hvb]
      exact Finset.single_le_sum (f := fun b : Fin prep.1.2.2 => h.values y.flow b ^ d.pExp)
        (fun b _ => pow_nonneg (by
          rw [kPairHighData_values]
          have hg_y := kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hfeas_y
          exact div_nonneg (Finset.sum_nonneg fun i _ => hg_y.1 i _) (kPair_cap_pos_real hv _).le) _)
        (Finset.mem_univ b₀)
    -- `∑ b, (h.values f' b)^p ≤ m * congestion(g')^p`
    have hrhs : ∑ b : Fin prep.1.2.2, h.values f' b ^ d.pExp ≤
        (d.m : ℝ) * d.congestion g' ^ d.pExp := by
      calc ∑ b : Fin prep.1.2.2, h.values f' b ^ d.pExp
          ≤ ∑ _b : Fin prep.1.2.2, d.congestion g' ^ d.pExp := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [kPairHighData_values]
            let eb : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
            have hle_g : (∑ i : Fin d.k, kPairExtractFlow d prep f' i eb) / ((d.cap eb : ℝ) / d.U) ≤
                d.congestion g' := by
              refine (div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun i _ => (hf'_le i eb).2) (kPair_cap_pos_real hv eb).le).trans
                (kPair_edge_le_congestion hv g' eb)
            exact pow_le_pow_left₀
              (div_nonneg (Finset.sum_nonneg fun i _ => (hf'_le i eb).1) (kPair_cap_pos_real hv eb).le)
              hle_g d.pExp
        _ = (prep.1.2.2 : ℝ) * d.congestion g' ^ d.pExp := by simp
        _ ≤ (d.m : ℝ) * d.congestion g' ^ d.pExp :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hspec.kAct_le) (pow_nonneg hcg'_nn _)
    have hpow_le : d.congestion (y_out.commFlow (k := d.k) (m := d.m)) ^ d.pExp ≤
        ((3 / 2 : ℝ) * (d.m : ℝ)) * d.congestion g' ^ d.pExp := by
      calc _ ≤ (1 + 1 / 2 : ℝ) * ∑ b : Fin prep.1.2.2, h.values f' b ^ d.pExp := hlhs.trans hopt'
        _ ≤ (1 + 1 / 2 : ℝ) * ((d.m : ℝ) * d.congestion g' ^ d.pExp) :=
            mul_le_mul_of_nonneg_left hrhs (by norm_num)
        _ = ((3 / 2 : ℝ) * (d.m : ℝ)) * d.congestion g' ^ d.pExp := by ring
    have hr := Real.rpow_le_rpow (pow_nonneg hcy_nn _) hpow_le
      (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcy_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (pow_nonneg hcg'_nn _),
      ← Real.rpow_natCast, ← Real.rpow_mul hcg'_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    have hfac := kPair_lp_const_factor_le (m := d.m) hv.eps_pos hv.eps_le
    exact hr.trans (mul_le_mul_of_nonneg_right hfac hcg'_nn)
  by_cases hcg : d.congestion g ≤ 4 * (d.k : ℝ) * (d.U : ℝ) ^ 2
  · exact hcomp_small g hg hcg
  · push Not at hcg
    -- Compare via `g0 := extract(startFlow)`
    let g0 := kPairExtractFlow d prep h.startFlow
    have hg0 : d.Feasible g0 := by
      have hstart_feas : h.toNetData.Feasible h.startFlow := by
        have hval := kPairHighData_valid d hv prep hspec hAll sf2 hsf2
        have hnet := hval.shape.net
        have hUh_pos : (0 : ℝ) < (h.U : ℝ) := hnet.U_pos
        refine ⟨fun idx => ?_, fun v' => ?_⟩
        · have hi := hnet.interior idx
          exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi.1.le) hUh_pos.le,
            div_le_div_of_nonneg_right (by exact_mod_cast hi.2.le) hUh_pos.le⟩
        · unfold NetData.startFlow NetData.val Digraph.inflow
          have hsum : ∑ e : Fin h.m,
              ((if h.toNetData.graph.head e = v' then (h.start e : ℝ) / h.U else 0) -
               (if h.toNetData.graph.tail e = v' then (h.start e : ℝ) / h.U else 0)) =
              ((∑ e : Fin h.m,
                ((if h.toNetData.graph.head e = v' then h.start e else 0) -
                 (if h.toNetData.graph.tail e = v' then h.start e else 0)) : ℤ) : ℝ) / h.U := by
            rw [Int.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> simp [neg_div]
          rw [hsum]; congr 1; exact_mod_cast hnet.balance v'
      exact kPairHighData_feasible_to_pair d hv prep hspec hAll sf2 hsf2 hstart_feas
    have hst : d.congestion g0 ≤ 4 * (d.k : ℝ) * (d.U : ℝ) ^ 2 :=
      kPair_congestion_le_of_forall (by positivity)
        (kPair_start_edge_le d hv prep hspec hAll sf2 hsf2)
    have h1 := hcomp_small g0 hg0 hst
    have hε : 0 ≤ 1 + d.ε := by
      have : 0 ≤ d.ε := div_nonneg (Nat.cast_nonneg _) (kPair_U_pos_real hv).le
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hst.trans hcg.le) hε)

/-! ## 8. PublicInput Regularity & Scale/Size Domination -/

theorem kPair_R_two (x : KCommodityPairInput) : 2 ≤ PublicInput.R x := by
  change 2 ≤ 2 * max x.1.N x.1.pExp
  have : 2 ≤ x.1.N := by unfold KCommodityPairData.N; omega
  have := le_max_left x.1.N x.1.pExp
  omega

theorem kPair_dims_le_size (x : KCommodityPairInput) :
    x.1.k + x.1.n + x.1.m + x.1.k * x.1.n + x.1.k * x.1.m + 1 ≤ 4 * PublicInput.size x := by
  rcases x with ⟨d, hv⟩
  dsimp only
  have hn := kPair_n_ge_two hv
  have hk := hv.k_pos
  have hp1 : 1 ≤ d.pExp := by
    unfold KCommodityPairData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hbase : d.k * d.n + d.k * d.m + d.m + 1 ≤
      PublicInput.size (⟨d, hv⟩ : KCommodityPairInput) := by
    change _ ≤ solverSize (d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1
    unfold solverSize
    have h1 : d.k * d.m ≤ d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) := by
      simp only [one_pow, Nat.mul_one]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : d.m ≤ d.m * (1 + (Nat.clog 2 d.pExp + 4)) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : d.k * d.n + d.k * d.m + d.m + 1 ≤
        d.k * d.n + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
          d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1 := by omega
    have h4 : 1 ≤ d.pExp * (Nat.sqrt (1 / 1) + 1) := Nat.mul_pos hp1 (Nat.succ_pos _)
    rw [Nat.mul_assoc]
    exact h3.trans (Nat.le_mul_of_pos_right _ h4)
  have hk_le : d.k ≤ d.k * d.n := Nat.le_mul_of_pos_right _ (by omega)
  have hn_le : d.n ≤ d.k * d.n := Nat.le_mul_of_pos_left _ hk
  omega

theorem kPair_size_pos (x : KCommodityPairInput) : 1 ≤ PublicInput.size x := by
  have := kPair_dims_le_size x; omega

theorem kPair_size_le_R (x : KCommodityPairInput) :
    PublicInput.size x ≤ (PublicInput.R x + 2) ^ 5 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KCommodityPairInput)
  have hN : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hp : d.pExp ≤ R :=
    le_trans (le_max_right d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hkn : d.k * d.n ≤ R := by unfold KCommodityPairData.N at hN; omega
  have hkm : d.k * d.m ≤ R := by unfold KCommodityPairData.N at hN; omega
  have hm : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hclog : Nat.clog 2 d.pExp ≤ d.pExp :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hR2 : 2 ≤ R := kPair_R_two ⟨d, hv⟩
  have hsq : Nat.sqrt (1 / 1) + 1 ≤ R + 2 := by
    have : Nat.sqrt (1 / 1) = 1 := by decide
    omega
  have hA : d.k * d.n + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
      d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1 ≤ (R + 2) ^ 3 := by
    have hm1 : d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) ≤ R * (R + 5) := by
      simp only [one_pow, Nat.mul_one]
      exact Nat.mul_le_mul hkm (by omega)
    have hm2 : d.m * (1 + (Nat.clog 2 d.pExp + 4)) ≤ R * (R + 5) :=
      Nat.mul_le_mul hm (by omega)
    have hcube : (R + 2) ^ 3 = R * R * R + 6 * (R * R) + 12 * R + 8 := by ring
    have h1R : R * (R + 5) = R * R + 5 * R := by ring
    have hR3 : 2 * (R * R) ≤ R * R * R := by nlinarith only [hR2]
    nlinarith only [hkn, hm1, hm2, hcube, h1R, hR3, hR2]
  change solverSize (d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1 ≤
    (R + 2) ^ 5
  unfold solverSize
  calc _ ≤ (R + 2) ^ 3 * (R + 2) * (R + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (by omega)) hsq
    _ = (R + 2) ^ 5 := by ring

theorem kPair_encode_len_bound (x : KCommodityPairInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      40 * (PublicInput.size x + 1) * (logScale x) ^ 0 := by
  change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
  rw [kPair_encode_length, pow_zero, Nat.mul_one]
  have hdims := kPair_dims_le_size x
  omega

theorem kPair_encode_metric_bound (x : KCommodityPairInput) :
    inputMetric (PublicInput.encode x) ≤
      40 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KCommodityPairInput)
  set sz := PublicInput.size (⟨d, hv⟩ : KCommodityPairInput)
  set cap := 40 * (R + sz + 2) ^ 2
  have hN : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hkn : d.k * d.n ≤ R := by unfold KCommodityPairData.N at hN; omega
  have hkm : d.k * d.m ≤ R := by unfold KCommodityPairData.N at hN; omega
  have hk : d.k ≤ R := by
    have hn := kPair_n_ge_two hv
    have : d.k ≤ d.k * d.n := Nat.le_mul_of_pos_right _ (by omega); omega
  have hn : d.n ≤ R := by
    have : d.n ≤ d.k * d.n := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hm : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hU : d.U ≤ R := by unfold KCommodityPairData.N at hN; omega
  have heps : d.eps ≤ R := hv.eps_le.trans hU
  have hU2 : d.U ^ 2 ≤ cap := by
    have : d.U ^ 2 ≤ (R + sz + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    dsimp only [cap]; omega
  have hR_le : R + 10 ≤ cap := by
    have : (R + sz + 2) ≤ (R + sz + 2) ^ 2 := by nlinarith
    dsimp only [cap]; omega
  have hlen : (Formalgo.Code.encode (Value := ℕ)
      (PublicInput.encode (⟨d, hv⟩ : KCommodityPairInput))).length ≤ cap := by
    have h1 := kPair_encode_len_bound ⟨d, hv⟩
    rw [pow_zero, Nat.mul_one] at h1
    have h2 : sz + 1 ≤ (R + sz + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left 40 h2)
  refine WordMetric.metric_le ?_ hlen
  change WordMetric.Fits cap d.sections
  have hseclen : d.sections.length ≤ cap := by
    unfold KCommodityPairData.sections KMultiflowData.sections; simp; omega
  refine WordMetric.list hseclen fun sec hsec => ?_
  unfold KCommodityPairData.sections KMultiflowData.sections KCommodityPairData.toMultiflow at hsec
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hsec
  rcases hsec with rfl | rfl | rfl | rfl
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have ht : (d.tail e).val ≤ cap := (d.tail e).isLt.le.trans (by omega)
    have hh : (d.head e).val ≤ cap := (d.head e).isLt.le.trans (by omega)
    have hc : d.cap e ≤ cap := (hv.cap_le e).trans hU2
    rcases hw with rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hs : (d.src i).val ≤ cap := (d.src i).isLt.le.trans (by omega)
    have ht : (d.sink i).val ≤ cap := (d.sink i).isLt.le.trans (by omega)
    rcases hw with rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_singleton] at hw; subst hw
    exact WordMetric.nat ((hv.demand_le i).trans hU2)

theorem kPairToHigh_R_ge (x : KCommodityPairInput) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec x.1.toMultiflow prep) (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2) :
    PublicInput.R x ≤ PublicInput.R (kPairToHigh x hspec hAll hsf2) := by
  rcases x with ⟨d, hv⟩
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  set h := kPairHighData d hv prep hspec hAll sf2 hsf2
  change 2 * max d.N d.pExp ≤ 2 * max h.N h.powerDegree
  refine Nat.mul_le_mul_left 2 (max_le_max ?_ ?_)
  · unfold KCommodityPairData.N CircData.N
    have hU_le : d.k * d.m + d.U ≤ kPairUh d := by
      unfold kPairUh kPairScale kPairMult
      have hU := kPair_U_pos hv
      have hU2 : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
      have h1 : d.k * d.m ≤ (d.k + 1) * (3 * d.m + 2) := by nlinarith
      have h2 : (d.k + 1) * (3 * d.m + 2) ≤ (d.k + 1) * (3 * d.m + 2) * d.U ^ 2 :=
        Nat.le_mul_of_pos_right _ hU2
      have hpos : 1 ≤ (d.k + 1) * (3 * d.m + 2) * d.U ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hU2
      have h3 : (d.k + 1) * (3 * d.m + 2) * d.U ^ 2 ≤
          4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := by
        have h4mU : 1 ≤ 4 * d.m * d.U := Nat.mul_pos (Nat.mul_pos (by decide) hm) hU
        calc (d.k + 1) * (3 * d.m + 2) * d.U ^ 2
            = ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * 1 := (Nat.mul_one _).symm
          _ ≤ ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * (4 * d.m * d.U) := Nat.mul_le_mul_left _ h4mU
          _ = 4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := by ring
      have h4 : d.U ≤ 4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := by
        have h4m : 1 ≤ 4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m :=
          Nat.mul_pos (by omega) hm
        calc d.U = 1 * d.U := (Nat.one_mul _).symm
          _ ≤ 4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := Nat.mul_le_mul_right _ h4m
      have hsum : 8 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U =
          4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U +
          4 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := by ring
      omega
    dsimp only [h, kPairHighData]
    omega
  · unfold HighData.powerDegree
    rw [kPairHighData_degree d hv prep hspec hAll sf2 hsf2]
    dsimp only [h, kPairHighData]
    omega

theorem kPairToHigh_R_poly (x : KCommodityPairInput) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec x.1.toMultiflow prep) (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2) :
    PublicInput.R (kPairToHigh x hspec hAll hsf2) ≤ 96 * (PublicInput.R x + 2) ^ 6 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KCommodityPairInput)
  set h := kPairHighData d hv prep hspec hAll sf2 hsf2
  have hN_le : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hp_le : d.pExp ≤ R :=
    le_trans (le_max_right d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hkn_le : d.k * d.n ≤ R := by unfold KCommodityPairData.N at hN_le; omega
  have hkm_le : d.k * d.m ≤ R := by unfold KCommodityPairData.N at hN_le; omega
  have hk_le : d.k ≤ R := by
    have hn := kPair_n_ge_two hv
    have : d.k ≤ d.k * d.n := Nat.le_mul_of_pos_right _ (by omega); omega
  have hm_le : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hU_le : d.U ≤ R := by unfold KCommodityPairData.N at hN_le; omega
  have hUh_le : kPairUh d ≤ 24 * (R + 2) ^ 6 := by
    have h1 : d.k + 1 ≤ R + 2 := by omega
    have h2 : 3 * d.m + 2 ≤ 3 * (R + 2) := by omega
    have h3 : d.m ≤ R + 2 := by omega
    have h4 : d.U ≤ R + 2 := by omega
    calc kPairUh d = 8 * ((d.k + 1) * (3 * d.m + 2) * d.U ^ 2) * d.m * d.U := rfl
      _ = 8 * ((d.k + 1) * (3 * d.m + 2) * d.m * d.U ^ 3) := by ring
      _ ≤ 8 * ((R + 2) * (3 * (R + 2)) * (R + 2) * (R + 2) ^ 3) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
            (Nat.pow_le_pow_left h4 3))
      _ = 24 * (R + 2) ^ 6 := by ring
  have hR1 : R + 2 ≤ (R + 2) ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 6)
  have hNh_le : h.N ≤ 48 * (R + 2) ^ 6 := by
    unfold CircData.N
    rw [kPairHighData_size d hv prep hspec hAll sf2 hsf2]
    dsimp only [h, kPairHighData]
    have hM : prep.1.2.1 ≤ d.k * d.m := hspec.mKeep_le
    have hK : prep.1.2.2 ≤ d.m := hspec.kAct_le
    omega
  have hdeg_le : h.powerDegree ≤ 48 * (R + 2) ^ 6 := by
    unfold HighData.powerDegree
    rw [kPairHighData_degree d hv prep hspec hAll sf2 hsf2]
    dsimp only [h, kPairHighData]
    omega
  change 2 * max h.N h.powerDegree ≤ _
  have := max_le hNh_le hdeg_le
  omega

theorem kPairToHigh_size_le (x : KCommodityPairInput) {prep : MultiPrepResult}
    (hspec : MultiPrepSpec x.1.toMultiflow prep) (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2) :
    PublicInput.size (kPairToHigh x hspec hAll hsf2) ≤ 4 * PublicInput.size x := by
  rcases x with ⟨d, hv⟩
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  set h := kPairHighData d hv prep hspec hAll sf2 hsf2
  have hbar : blockArity h.block = 1 := by
    unfold blockArity
    have hsup : (Finset.univ.sup fun B : Fin h.K => (members h.block B).card) ≤ 1 := by
      refine Finset.sup_le fun B _ => ?_
      have hsub : members h.block B ⊆ ({⟨B.val, B.isLt⟩} : Finset (Fin h.J)) := by
        intro j hj
        simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_singleton.mpr (Fin.ext (congrArg Fin.val hj))
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  have hsz_h : h.size = 3 := kPairHighData_size d hv prep hspec hAll sf2 hsf2
  have hdeg_h : h.powerDegree = 2 * d.pExp := by
    unfold HighData.powerDegree
    rw [kPairHighData_degree d hv prep hspec hAll sf2 hsf2]
    dsimp only [h, kPairHighData]; ring
  have hdiv_eq : h.U / h.eps = 2 := by
    change (8 * kPairMult d * d.m * d.U) / (4 * kPairMult d * d.m * d.U) = 2
    have h1 : 8 * kPairMult d * d.m * d.U = 2 * (4 * kPairMult d * d.m * d.U) := by ring
    have hpos : 0 < 4 * kPairMult d * d.m * d.U :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (kPairMult_pos hv)) hm) (kPair_U_pos hv)
    rw [h1, Nat.mul_div_cancel _ hpos]
  have hsq_eq : Nat.sqrt (h.U / h.eps) + 1 = Nat.sqrt (1 / 1) + 1 := by
    rw [hdiv_eq]
    have h2_ge : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by decide)
    have h2_lt : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by decide)
    have h1_eq : Nat.sqrt (1 / 1) = 1 := by simp
    omega
  change solverSize h.n h.m h.K (blockArity h.block) (h.size + blockArity h.block + Nat.clog 2 h.p + 1)
      h.powerDegree h.U h.eps ≤
    4 * solverSize (d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1
  rw [hbar, hsz_h, hdeg_h]
  unfold solverSize
  rw [hsq_eq]
  dsimp only [h, kPairHighData]
  have hT_le : (d.k * d.n + prep.1.2.1 * 1 ^ 2 * (1 ^ 2 + (3 + 1 + Nat.clog 2 d.pExp + 1)) +
        prep.1.2.2 * (1 + (3 + 1 + Nat.clog 2 d.pExp + 1)) + 1) ≤
      2 * (d.k * d.n + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) := by
    have hM_le : prep.1.2.1 ≤ d.k * d.m := hspec.mKeep_le
    have hK_le : prep.1.2.2 ≤ d.m := hspec.kAct_le
    have h1 : 1 ^ 2 + (3 + 1 + Nat.clog 2 d.pExp + 1) ≤ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) := by omega
    have h2 : 1 + (3 + 1 + Nat.clog 2 d.pExp + 1) ≤ 2 * (1 + (Nat.clog 2 d.pExp + 4)) := by omega
    have hm1 := Nat.mul_le_mul hM_le h1
    have hm2 := Nat.mul_le_mul hK_le h2
    simp only [one_pow, Nat.mul_one] at hm1 ⊢
    have hdist : 2 * (d.k * d.n + d.k * d.m * (1 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) =
        2 * (d.k * d.n) + d.k * d.m * (2 * (1 + (Nat.clog 2 d.pExp + 4))) +
        d.m * (2 * (1 + (Nat.clog 2 d.pExp + 4))) + 2 := by ring
    omega
  calc _ ≤ (2 * (d.k * d.n + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1)) * (2 * d.pExp) *
        (Nat.sqrt (1 / 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT_le)
    _ = 4 * ((d.k * d.n + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) * d.pExp * (Nat.sqrt (1 / 1) + 1)) := by ring

end BlockFlow.Word.Applications.Multi
