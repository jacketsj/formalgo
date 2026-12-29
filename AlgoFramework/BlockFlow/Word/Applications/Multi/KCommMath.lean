import BlockFlow.Word.Applications.Multi.Pipeline
import BlockFlow.Word.Applications.High

/-!
# WP7c: Mathematical reduction for `T-k-commodity` (`Multi/KCommMath.lean`)

1. Trivial shortcut (`m = 0 ∨ ∀ i v, demand i v = 0`): zero output satisfies `KCommodityInput.accepts`.
2. Non-trivial reduction `kCommToHigh : HighInput` (`m ≥ 1` and some `demand i₀ v₀ ≠ 0`):
   - `k` disjoint copies of `G`, `J = K = m`, `block = id`, 3-gate linear circuits `z_e / (cap e / U)`,
   - exact scale `S = 8 * (k + 1) * (m + 1) * U^2`, `U_h = S * U`, `eps_h = 4 * M * U = U_h / 2` so
     `h.ε = 1 / 2` identically (constant `U_h / eps_h = 2`, giving genuine `Õ(k(n + m) / ε)` size),
   - `HighData.Valid`, `R x ≤ R h ≤ poly(R x)`, `HighInput.size h ≤ 4 * KCommodityInput.size x`,
   - `HighInput.accepts h y → KCommodityInput.accepts x y`.
3. `PublicInput KCommodityInput` size/scale/encoding bounds and exact flat-stream indexing lemmas
   for `KCommodityData.sections`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Word.Applications.Direct

/-! ## 1. Basic properties & trivial shortcut -/

theorem kComm_n_pos (d : KCommodityData) (hm : 1 ≤ d.m) : 1 ≤ d.n :=
  Nat.pos_of_ne_zero (fun h0 => by
    have ht := (d.tail ⟨0, hm⟩).isLt
    omega)

theorem kComm_U_pos {d : KCommodityData} (hv : d.Valid) : 1 ≤ d.U :=
  hv.eps_pos.trans hv.eps_le

theorem kComm_U_pos_real {d : KCommodityData} (hv : d.Valid) : (0 : ℝ) < (d.U : ℝ) := by
  exact_mod_cast kComm_U_pos hv

theorem kComm_cap_pos_real {d : KCommodityData} (hv : d.Valid) (e : Fin d.m) :
    (0 : ℝ) < (d.cap e : ℝ) / d.U :=
  div_pos (by exact_mod_cast hv.cap_pos e) (kComm_U_pos_real hv)

theorem kComm_congestion_nonneg {d : KCommodityData} (hv : d.Valid)
    {f : Fin d.k → Fin d.m → ℝ} (hf : ∀ i e, 0 ≤ f i e) :
    0 ≤ d.congestion f := by
  unfold KCommodityData.congestion
  split_ifs with hm
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun e : Fin d.m => (∑ i, f i e) / ((d.cap e : ℝ) / d.U))
      (Finset.mem_univ (⟨0, hm⟩ : Fin d.m)))
    exact div_nonneg (Finset.sum_nonneg fun i _ => hf i _) (kComm_cap_pos_real hv _).le
  · exact le_rfl

theorem kComm_edge_le_congestion {d : KCommodityData} (hv : d.Valid)
    (f : Fin d.k → Fin d.m → ℝ) (e : Fin d.m) :
    (∑ i, f i e) / ((d.cap e : ℝ) / d.U) ≤ d.congestion f := by
  have hm : 0 < d.m := Nat.pos_of_ne_zero (fun h0 => by have := e.isLt; omega)
  unfold KCommodityData.congestion
  rw [dif_pos hm]
  exact Finset.le_sup' (f := fun e' : Fin d.m => (∑ i, f i e') / ((d.cap e' : ℝ) / d.U))
    (Finset.mem_univ e)

theorem kComm_congestion_le_of_forall {d : KCommodityData} {f : Fin d.k → Fin d.m → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ e : Fin d.m, (∑ i, f i e) / ((d.cap e : ℝ) / d.U) ≤ B) :
    d.congestion f ≤ B := by
  unfold KCommodityData.congestion
  split_ifs with hm
  · exact Finset.sup'_le _ _ fun e _ => h e
  · exact hB

theorem kComm_trivial_accepts (x : KCommodityInput)
    (htriv : x.1.m = 0 ∨ ∀ i v, x.1.demand i v = 0) :
    KCommodityInput.accepts x (1, 1, List.replicate (x.1.k * x.1.m) (0, 0), []) := by
  have hflow : ∀ (i : Fin x.1.k) (e : Fin x.1.m),
      Output.commFlow (k := x.1.k) (m := x.1.m)
        (1, 1, List.replicate (x.1.k * x.1.m) (0, 0), []) i e = 0 := fun i e => by
    unfold Output.commFlow readNumber
    have hlt : i.val * x.1.m + e.val < (List.replicate (x.1.k * x.1.m) ((0, 0) : ℕ × ℕ)).length := by
      rw [List.length_replicate]
      have h1 : i.val * x.1.m + x.1.m ≤ x.1.k * x.1.m := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ i.isLt
      omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_replicate]
    simp
  have hdem0 : ∀ i v, x.1.demand i v = 0 := by
    rcases htriv with hm0 | h
    · intro i v
      rw [← x.2.balance i v]
      unfold Digraph.inflow
      have : IsEmpty (Fin x.1.m) := hm0 ▸ inferInstance
      simp
    · exact h
  refine ⟨Nat.zero_lt_one, List.length_replicate, ⟨fun i e => by rw [hflow], fun i v => ?_⟩, ?_⟩
  · have hfn : Output.commFlow (k := x.1.k) (m := x.1.m)
        (1, 1, List.replicate (x.1.k * x.1.m) (0, 0), []) i = fun _ => 0 :=
      funext (hflow i)
    rw [hfn, hdem0 i v]
    simp [Digraph.inflow, KCommodityData.val]
  · intro g hg
    have hcong0 : x.1.congestion (Output.commFlow (k := x.1.k) (m := x.1.m)
        (1, 1, List.replicate (x.1.k * x.1.m) (0, 0), [])) = 0 := by
      apply le_antisymm
      · refine kComm_congestion_le_of_forall le_rfl fun e => ?_
        simp [hflow]
      · exact kComm_congestion_nonneg x.2 (fun i e => by rw [hflow])
    rw [hcong0]
    have hε : 0 ≤ x.1.ε := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_nonneg (by linarith) (kComm_congestion_nonneg x.2 hg.1)

/-! ## 2. Congestion lower and upper bounds in the non-trivial case -/

theorem kComm_inflow_abs_le_sum {n m : ℕ} (G : Digraph n m) {f : Fin m → ℝ}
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

theorem kComm_congestion_lower {d : KCommodityData} (hv : d.Valid)
    (hm : 1 ≤ d.m) (hdem : ∃ i v, d.demand i v ≠ 0)
    {g : Fin d.k → Fin d.m → ℝ} (hg : d.Feasible g) :
    1 / ((d.m : ℝ) * (d.U : ℝ) ^ 2) ≤ d.congestion g := by
  obtain ⟨i₀, v₀, hne⟩ := hdem
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
  have habs_dem : (1 : ℝ) ≤ |(d.demand i₀ v₀ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |d.demand i₀ v₀| := Int.one_le_abs hne
    exact_mod_cast h1
  have hval_ge : 1 / (d.U : ℝ) ≤ |d.val (d.demand i₀ v₀)| := by
    unfold KCommodityData.val
    rw [abs_div, abs_of_pos hU_pos]
    exact div_le_div_of_nonneg_right habs_dem hU_pos.le
  have hsum_ge : 1 / (d.U : ℝ) ≤ ∑ e : Fin d.m, ∑ i : Fin d.k, g i e := by
    calc 1 / (d.U : ℝ)
        ≤ |d.val (d.demand i₀ v₀)| := hval_ge
      _ = |d.graph.inflow (g i₀) v₀| := by rw [hg.2 i₀ v₀]
      _ ≤ ∑ e : Fin d.m, g i₀ e := kComm_inflow_abs_le_sum d.graph (hg.1 i₀) v₀
      _ ≤ ∑ e : Fin d.m, ∑ i : Fin d.k, g i e :=
          Finset.sum_le_sum fun e _ =>
            Finset.single_le_sum (f := fun i => g i e) (fun i _ => hg.1 i e) (Finset.mem_univ i₀)
  have hsum_le : ∑ e : Fin d.m, ∑ i : Fin d.k, g i e ≤
      (d.m : ℝ) * (d.U : ℝ) * d.congestion g := by
    have hcong_nn : 0 ≤ d.congestion g := kComm_congestion_nonneg hv hg.1
    calc ∑ e : Fin d.m, ∑ i : Fin d.k, g i e
        ≤ ∑ e : Fin d.m, ((d.cap e : ℝ) / d.U) * d.congestion g := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h1 := kComm_edge_le_congestion hv g e
          rwa [div_le_iff₀ (kComm_cap_pos_real hv e), mul_comm] at h1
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

theorem kComm_start_edge_le {d : KCommodityData} (hv : d.Valid) (e : Fin d.m) :
    (∑ i : Fin d.k, d.val (d.start i e)) / ((d.cap e : ℝ) / d.U) ≤
      (d.k : ℝ) * (d.U : ℝ) ^ 2 := by
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  have hcap_ge : 1 / (d.U : ℝ) ≤ (d.cap e : ℝ) / d.U :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv.cap_pos e) hU_pos.le
  have hsum_le : ∑ i : Fin d.k, d.val (d.start i e) ≤ (d.k : ℝ) * (d.U : ℝ) := by
    calc ∑ i : Fin d.k, d.val (d.start i e)
        ≤ ∑ _i : Fin d.k, (d.U : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold KCommodityData.val
          rw [div_le_iff₀ hU_pos]
          have hs : (d.start i e : ℤ) ≤ (d.U ^ 2 : ℕ) := by
            have := hv.start_small i e; have := hv.start_pos i e; omega
          have hs' : (d.start i e : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast hs
          linarith [sq (d.U : ℝ)]
      _ = (d.k : ℝ) * (d.U : ℝ) := by simp
  rw [div_le_iff₀ (kComm_cap_pos_real hv e)]
  calc ∑ i : Fin d.k, d.val (d.start i e)
      ≤ (d.k : ℝ) * (d.U : ℝ) := hsum_le
    _ = ((d.k : ℝ) * (d.U : ℝ) ^ 2) * (1 / (d.U : ℝ)) := by field_simp
    _ ≤ ((d.k : ℝ) * (d.U : ℝ) ^ 2) * ((d.cap e : ℝ) / d.U) :=
        mul_le_mul_of_nonneg_left hcap_ge (by positivity)

theorem kComm_start_congestion_le {d : KCommodityData} (hv : d.Valid) :
    d.congestion (fun i e => d.val (d.start i e)) ≤ (d.k : ℝ) * (d.U : ℝ) ^ 2 :=
  kComm_congestion_le_of_forall (by positivity) (kComm_start_edge_le hv)

/-! ## 3. Non-trivial reduction `KCommodityData → HighData` -/

/-- Exact scale multiplier `M = (k + 1) * (m + 1) * U^2` (`S = 8 * M`, `U_h = S * U`). -/
def kCommMult (d : KCommodityData) : ℕ := (d.k + 1) * (d.m + 1) * d.U ^ 2
def kCommScale (d : KCommodityData) : ℕ := 8 * kCommMult d
def kCommUh (d : KCommodityData) : ℕ := kCommScale d * d.U

theorem kComm_div_lt {k m idx : ℕ} (hm : 0 < m) (hidx : idx < k * m) :
    idx / m < k :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

theorem kComm_flat_lt {k m i e : ℕ} (hi : i < k) (he : e < m) :
    i * m + e < k * m := by
  have h1 : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Construct the `HighData` instance for a non-trivial `KCommodityData` (`1 ≤ d.m`). -/
noncomputable def kCommHighData (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m) : HighData :=
  let hn : 1 ≤ d.n := kComm_n_pos d hm
  let M := kCommMult d
  let S := kCommScale d
  let U_h := kCommUh d
  have hM : 1 ≤ M := by
    dsimp only [M, kCommMult]
    have hU := kComm_U_pos hv
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hU)
  have hS : 1 ≤ S := by dsimp only [S, kCommScale]; omega
  have hUh : 1 ≤ U_h := Nat.mul_pos hS (kComm_U_pos hv)
  { n := d.k * d.n
    m := d.k * d.m
    U := U_h
    eps := 4 * M * d.U
    delta := 1
    tail := fun idx =>
      ⟨(idx.val / d.m) * d.n + (d.tail ⟨idx.val % d.m, Nat.mod_lt _ hm⟩).val,
        kComm_flat_lt (kComm_div_lt hm idx.isLt) (d.tail _).isLt⟩
    head := fun idx =>
      ⟨(idx.val / d.m) * d.n + (d.head ⟨idx.val % d.m, Nat.mod_lt _ hm⟩).val,
        kComm_flat_lt (kComm_div_lt hm idx.isLt) (d.head _).isLt⟩
    lower := fun _ => 0
    upper := fun _ => ((2 * d.k * d.U ^ 3 * U_h : ℕ) : ℤ)
    start := fun idx =>
      d.start ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩ ⟨idx.val % d.m, Nat.mod_lt _ hm⟩ * (S : ℤ)
    demand := fun v' =>
      d.demand ⟨v'.val / d.n, kComm_div_lt hn v'.isLt⟩ ⟨v'.val % d.n, Nat.mod_lt _ hn⟩ * (S : ℤ)
    J := d.m
    K := d.m
    group := fun idx => ⟨idx.val % d.m, Nat.mod_lt _ hm⟩
    coeff := fun _ => U_h
    block := id
    cost := fun e =>
      divBlockCost id e e rfl (((d.cap e * S : ℕ) : ℝ) / U_h)
        (div_pos (by exact_mod_cast Nat.mul_pos (hv.cap_pos e) hS) (by exact_mod_cast hUh))
    p := d.pExp
    lo := 1
    hi := 2 * d.k * d.U ^ 2 * U_h }

/-- Equivalence `Fin d.k × Fin d.m ≃ Fin (d.k * d.m)` matching `(i, e) ↦ i * m + e`. -/
def commEdgeEquiv {k m : ℕ} (hm : 1 ≤ m) : Fin k × Fin m ≃ Fin (k * m) where
  toFun p := ⟨p.1.val * m + p.2.val, kComm_flat_lt p.1.isLt p.2.isLt⟩
  invFun idx := (⟨idx.val / m, kComm_div_lt hm idx.isLt⟩, ⟨idx.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (idx.val / m) m]
    exact Nat.div_add_mod idx.val m

theorem kCommHighData_inflow {R : Type*} [AddCommGroup R]
    (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m)
    (f : Fin (d.k * d.m) → R) (i : Fin d.k) (v : Fin d.n) :
    let hn := kComm_n_pos d hm
    (kCommHighData d hv hm).toNetData.graph.inflow f
        ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ =
      d.graph.inflow (fun e => f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) v := by
  intro hn
  unfold Digraph.inflow
  change (∑ e : Fin (d.k * d.m),
      ((if (kCommHighData d hv hm).toNetData.graph.head e =
          ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ then f e else 0) -
       (if (kCommHighData d hv hm).toNetData.graph.tail e =
          ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ then f e else 0))) = _
  rw [← Equiv.sum_comp (commEdgeEquiv (k := d.k) hm), Fintype.sum_prod_type]
  have hzero : ∀ i' : Fin d.k, i' ≠ i →
      ∑ e : Fin d.m,
        ((if (kCommHighData d hv hm).toNetData.graph.head (commEdgeEquiv hm (i', e)) =
            ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩
          then f (commEdgeEquiv hm (i', e)) else 0) -
         (if (kCommHighData d hv hm).toNetData.graph.tail (commEdgeEquiv hm (i', e)) =
            ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩
          then f (commEdgeEquiv hm (i', e)) else 0)) = 0 := by
    intro i' hne
    refine Finset.sum_eq_zero fun e _ => ?_
    have hq : (commEdgeEquiv hm (i', e)).val / d.m = i'.val := by
      change (i'.val * d.m + e.val) / d.m = i'.val
      rw [Nat.mul_comm i'.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
    have hneq_head : (kCommHighData d hv hm).toNetData.graph.head (commEdgeEquiv hm (i', e)) ≠
        ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [kCommHighData, NetData.graph] at hval
      rw [hq] at hval
      have hd := congrArg (· / d.n) hval
      rw [Nat.mul_comm i'.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt (d.head _).isLt,
        Nat.add_zero, Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt,
        Nat.add_zero] at hd
      exact hne (Fin.ext hd)
    have hneq_tail : (kCommHighData d hv hm).toNetData.graph.tail (commEdgeEquiv hm (i', e)) ≠
        ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [kCommHighData, NetData.graph] at hval
      rw [hq] at hval
      have hd := congrArg (· / d.n) hval
      rw [Nat.mul_comm i'.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt (d.tail _).isLt,
        Nat.add_zero, Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt,
        Nat.add_zero] at hd
      exact hne (Fin.ext hd)
    rw [if_neg hneq_head, if_neg hneq_tail, sub_self]
  rw [Finset.sum_eq_single i (fun i' _ hne => hzero i' hne) (by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hq : (commEdgeEquiv hm (i, e)).val / d.m = i.val := by
    change (i.val * d.m + e.val) / d.m = i.val
    rw [Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
  have hr : (commEdgeEquiv hm (i, e)).val % d.m = e.val := by
    change (i.val * d.m + e.val) % d.m = e.val
    rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
  have hhead_iff :
      ((kCommHighData d hv hm).toNetData.graph.head (commEdgeEquiv hm (i, e)) =
        ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩) ↔ (d.graph.head e = v) := by
    constructor
    · intro heq
      have hval := congrArg Fin.val heq
      dsimp only [kCommHighData, NetData.graph] at hval
      have hfin : (⟨(commEdgeEquiv hm (i, e)).val % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
        Fin.ext hr
      rw [hq, hfin] at hval
      exact Fin.ext (by change (d.head e).val = v.val; omega)
    · intro heq
      apply Fin.ext
      dsimp only [kCommHighData, NetData.graph]
      have hfin : (⟨(commEdgeEquiv hm (i, e)).val % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
        Fin.ext hr
      have heq' : d.head e = v := heq
      rw [hq, hfin, heq']
  have htail_iff :
      ((kCommHighData d hv hm).toNetData.graph.tail (commEdgeEquiv hm (i, e)) =
        ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩) ↔ (d.graph.tail e = v) := by
    constructor
    · intro heq
      have hval := congrArg Fin.val heq
      dsimp only [kCommHighData, NetData.graph] at hval
      have hfin : (⟨(commEdgeEquiv hm (i, e)).val % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
        Fin.ext hr
      rw [hq, hfin] at hval
      exact Fin.ext (by change (d.tail e).val = v.val; omega)
    · intro heq
      apply Fin.ext
      dsimp only [kCommHighData, NetData.graph]
      have hfin : (⟨(commEdgeEquiv hm (i, e)).val % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
        Fin.ext hr
      have heq' : d.tail e = v := heq
      rw [hq, hfin, heq']
  simp only [hhead_iff, htail_iff]
  rfl

theorem kCommHighData_load (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m)
    (f : Fin (d.k * d.m) → ℝ) (e : Fin d.m) :
    (kCommHighData d hv hm).load f e =
      ∑ i : Fin d.k, f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩ := by
  have hUh_pos : (0 : ℝ) < (kCommUh d : ℝ) := by
    have hU := kComm_U_pos hv
    have : 0 < kCommUh d := by
      unfold kCommUh kCommScale kCommMult; positivity
    exact_mod_cast this
  unfold CircData.load
  rw [Finset.sum_filter]
  change (∑ a : Fin (d.k * d.m),
      if (kCommHighData d hv hm).group a = e then
        (((kCommHighData d hv hm).coeff a : ℝ) / (kCommHighData d hv hm).U) *
          (f a - (kCommHighData d hv hm).val ((kCommHighData d hv hm).lower a))
      else 0) = _
  rw [← Equiv.sum_comp (commEdgeEquiv (k := d.k) hm), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single e]
  · have hgrp : (kCommHighData d hv hm).group (commEdgeEquiv hm (i, e)) = e := by
      apply Fin.ext
      change (i.val * d.m + e.val) % d.m = e.val
      rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    rw [if_pos hgrp]
    dsimp only [kCommHighData, NetData.val, commEdgeEquiv, Equiv.coe_fn_mk]
    rw [div_self hUh_pos.ne', one_mul]
    simp
  · intro e' _ hne
    have hgrp : (kCommHighData d hv hm).group (commEdgeEquiv hm (i, e')) ≠ e := by
      intro heq
      have hval := congrArg Fin.val heq
      change (i.val * d.m + e'.val) % d.m = e.val at hval
      rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e'.isLt] at hval
      exact hne (Fin.ext hval)
    rw [if_neg hgrp]
  · simp

theorem kCommHighData_values (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m)
    (f : Fin (d.k * d.m) → ℝ) (e : Fin d.m) :
    (kCommHighData d hv hm).values f e =
      (∑ i : Fin d.k, f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) /
        ((d.cap e : ℝ) / d.U) := by
  have hS_pos : (0 : ℝ) < (kCommScale d : ℝ) := by
    have hU := kComm_U_pos hv
    have : 0 < kCommScale d := by unfold kCommScale kCommMult; positivity
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  unfold CircData.values
  change (divCircuit d.m e (((d.cap e * kCommScale d : ℕ) : ℝ) / (kCommUh d : ℝ)) _).cost
      ((kCommHighData d hv hm).load f) = _
  rw [divCircuit_cost, kCommHighData_load d hv hm f e]
  congr 1
  unfold kCommUh
  push_cast
  field_simp [hS_pos.ne', hU_pos.ne']

theorem kCommHighData_startFlow (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m)
    (i : Fin d.k) (e : Fin d.m) :
    (kCommHighData d hv hm).startFlow ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩ =
      d.val (d.start i e) := by
  have hS_pos : (0 : ℝ) < (kCommScale d : ℝ) := by
    have hU := kComm_U_pos hv
    have : 0 < kCommScale d := by unfold kCommScale kCommMult; positivity
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  have hq : (i.val * d.m + e.val) / d.m = i.val := by
    rw [Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
  have hr : (i.val * d.m + e.val) % d.m = e.val := by
    rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
  unfold NetData.startFlow NetData.val KCommodityData.val
  dsimp only [kCommHighData]
  have hi_eq : (⟨(i.val * d.m + e.val) / d.m, kComm_div_lt hm (kComm_flat_lt i.isLt e.isLt)⟩ : Fin d.k) = i :=
    Fin.ext hq
  have he_eq : (⟨(i.val * d.m + e.val) % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
    Fin.ext hr
  rw [hi_eq, he_eq]
  unfold kCommUh
  push_cast
  field_simp [hS_pos.ne', hU_pos.ne']

theorem kCommHighData_eps (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m) :
    (kCommHighData d hv hm).ε = 1 / 2 := by
  have hM_pos : (0 : ℝ) < (kCommMult d : ℝ) := by
    have hU := kComm_U_pos hv
    have : 0 < kCommMult d := by unfold kCommMult; positivity
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  unfold NetData.ε
  dsimp only [kCommHighData, kCommUh, kCommScale]
  push_cast
  field_simp [hM_pos.ne', hU_pos.ne']
  ring

theorem kCommHighData_degree (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m) :
    (kCommHighData d hv hm).degree = 2 := by
  unfold CircData.degree
  have hsup : (Finset.univ.sup fun B : Fin (kCommHighData d hv hm).K =>
      ((kCommHighData d hv hm).cost B).circuit.formalDegree) = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun B _ => ?_
      dsimp only [kCommHighData, divBlockCost]
      rw [divCircuit_formalDegree]
    · have hle := Finset.le_sup
        (f := fun B : Fin (kCommHighData d hv hm).K =>
          ((kCommHighData d hv hm).cost B).circuit.formalDegree)
        (Finset.mem_univ (⟨0, hm⟩ : Fin (kCommHighData d hv hm).K))
      dsimp only [kCommHighData, divBlockCost] at hle
      rwa [divCircuit_formalDegree] at hle
  rw [hsup]
  rfl

theorem kCommHighData_size (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m) :
    (kCommHighData d hv hm).size = 3 := by
  unfold CircData.size
  apply le_antisymm
  · exact Finset.sup_le fun B _ => le_rfl
  · exact Finset.le_sup
      (f := fun B : Fin (kCommHighData d hv hm).K => ((kCommHighData d hv hm).cost B).circuit.size)
      (Finset.mem_univ (⟨0, hm⟩ : Fin (kCommHighData d hv hm).K))

theorem kCommHighData_feasible_to_kComm (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m)
    {f : Fin (d.k * d.m) → ℝ} (hf : (kCommHighData d hv hm).toNetData.Feasible f) :
    d.Feasible (fun i e => f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) := by
  have hn := kComm_n_pos d hm
  have hS_pos : (0 : ℝ) < (kCommScale d : ℝ) := by
    have hU := kComm_U_pos hv
    have : 0 < kCommScale d := by unfold kCommScale kCommMult; positivity
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  refine ⟨fun i e => ?_, fun i v => ?_⟩
  · have hbox := (hf.1 ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩).1
    dsimp only [kCommHighData, NetData.val] at hbox
    simpa using hbox
  · rw [← kCommHighData_inflow d hv hm f i v, hf.2 ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩]
    have hq : (i.val * d.n + v.val) / d.n = i.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hr : (i.val * d.n + v.val) % d.n = v.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    unfold NetData.val KCommodityData.val
    dsimp only [kCommHighData]
    have hi_eq : (⟨(i.val * d.n + v.val) / d.n, kComm_div_lt hn (kComm_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i :=
      Fin.ext hq
    have hv_eq : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn⟩ : Fin d.n) = v :=
      Fin.ext hr
    rw [hi_eq, hv_eq]
    unfold kCommUh
    push_cast
    field_simp [hS_pos.ne', hU_pos.ne']

theorem kCommHighData_feasible_of_kComm (d : KCommodityData) (hv : d.Valid) (hm : 1 ≤ d.m)
    {g : Fin d.k → Fin d.m → ℝ} (hg : d.Feasible g)
    (hcong : d.congestion g ≤ (d.k : ℝ) * (d.U : ℝ) ^ 2) :
    (kCommHighData d hv hm).toNetData.Feasible
      (fun idx => g ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩ ⟨idx.val % d.m, Nat.mod_lt _ hm⟩) := by
  have hn := kComm_n_pos d hm
  have hS_pos : (0 : ℝ) < (kCommScale d : ℝ) := by
    have hU := kComm_U_pos hv
    have : 0 < kCommScale d := by unfold kCommScale kCommMult; positivity
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := kComm_U_pos_real hv
  have hUh_pos : (0 : ℝ) < (kCommUh d : ℝ) := by
    unfold kCommUh; push_cast; exact mul_pos hS_pos hU_pos
  refine ⟨fun idx => ?_, fun v' => ?_⟩
  · let i : Fin d.k := ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩
    let e : Fin d.m := ⟨idx.val % d.m, Nat.mod_lt _ hm⟩
    refine ⟨?_, ?_⟩
    · dsimp only [kCommHighData, NetData.val]; simpa using hg.1 i e
    · dsimp only [kCommHighData, NetData.val]
      have hup_eq : (((2 * d.k * d.U ^ 3 * kCommUh d : ℕ) : ℤ) : ℝ) / (kCommUh d : ℝ) =
          (2 : ℝ) * (d.k : ℝ) * (d.U : ℝ) ^ 3 := by
        push_cast; field_simp [hUh_pos.ne']
      rw [hup_eq]
      have h1 : g i e ≤ ∑ i' : Fin d.k, g i' e :=
        Finset.single_le_sum (f := fun i' => g i' e) (fun i' _ => hg.1 i' e) (Finset.mem_univ i)
      have h2 : ∑ i' : Fin d.k, g i' e ≤ ((d.cap e : ℝ) / d.U) * d.congestion g := by
        have := kComm_edge_le_congestion hv g e
        rwa [div_le_iff₀ (kComm_cap_pos_real hv e), mul_comm] at this
      have hcap : (d.cap e : ℝ) / d.U ≤ (d.U : ℝ) := by
        rw [div_le_iff₀ hU_pos]
        have hc : (d.cap e : ℝ) ≤ (d.U : ℝ) ^ 2 := by exact_mod_cast hv.cap_le e
        linarith [sq (d.U : ℝ)]
      have hcong_nn : 0 ≤ d.congestion g := kComm_congestion_nonneg hv hg.1
      have h3 : ((d.cap e : ℝ) / d.U) * d.congestion g ≤ (d.U : ℝ) * ((d.k : ℝ) * (d.U : ℝ) ^ 2) :=
        mul_le_mul hcap hcong hcong_nn hU_pos.le
      have h4 : (d.U : ℝ) * ((d.k : ℝ) * (d.U : ℝ) ^ 2) ≤ 2 * (d.k : ℝ) * (d.U : ℝ) ^ 3 := by
        have hk_nn : (0 : ℝ) ≤ (d.k : ℝ) := Nat.cast_nonneg _
        nlinarith [pow_nonneg hU_pos.le 3]
      linarith
  · let i : Fin d.k := ⟨v'.val / d.n, kComm_div_lt hn v'.isLt⟩
    let v : Fin d.n := ⟨v'.val % d.n, Nat.mod_lt _ hn⟩
    have hv'_eq : v' = ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ := by
      apply Fin.ext
      dsimp only [i, v]
      rw [Nat.mul_comm (v'.val / d.n) d.n]
      exact (Nat.div_add_mod v'.val d.n).symm
    rw [hv'_eq, kCommHighData_inflow d hv hm]
    have hfn : (fun e : Fin d.m =>
        g ⟨(i.val * d.m + e.val) / d.m, kComm_div_lt hm (kComm_flat_lt i.isLt e.isLt)⟩
          ⟨(i.val * d.m + e.val) % d.m, Nat.mod_lt _ hm⟩) = g i := by
      funext e
      have hq : (i.val * d.m + e.val) / d.m = i.val := by
        rw [Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
      have hr : (i.val * d.m + e.val) % d.m = e.val := by
        rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    rw [hfn, hg.2 i v]
    unfold NetData.val KCommodityData.val
    dsimp only [kCommHighData]
    have hq : (i.val * d.n + v.val) / d.n = i.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hr : (i.val * d.n + v.val) % d.n = v.val := by
      rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hi_eq : (⟨(i.val * d.n + v.val) / d.n, kComm_div_lt hn (kComm_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i :=
      Fin.ext hq
    have hv_eq : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn⟩ : Fin d.n) = v :=
      Fin.ext hr
    rw [hi_eq, hv_eq]
    unfold kCommUh
    push_cast
    field_simp [hS_pos.ne', hU_pos.ne']

theorem kCommHighData_valid (d : KCommodityData) (hv : d.Valid)
    (hm : 1 ≤ d.m) (hdem : ∃ i v, d.demand i v ≠ 0) :
    (kCommHighData d hv hm).Valid := by
  have hn := kComm_n_pos d hm
  have hk := hv.k_pos
  have hU := kComm_U_pos hv
  set M := kCommMult d
  set S := kCommScale d
  set U_h := kCommUh d
  have hM : 1 ≤ M := by
    dsimp only [M, kCommMult]
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hU)
  have hS : 8 ≤ S := by dsimp only [S, kCommScale]; omega
  have hUh_ge : 8 * (d.k + 1) * (d.m + 1) * d.U ^ 3 = U_h := by
    dsimp only [U_h, kCommUh, kCommScale, kCommMult]; ring
  have hUh1 : 1 ≤ U_h := by
    rw [← hUh_ge]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.pow_pos hU)
  have hU2_le_Uh : d.U ^ 2 ≤ U_h := by
    have h1 : 1 ≤ 8 * (d.k + 1) * (d.m + 1) * d.U :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) hU
    have : d.U ^ 2 * (8 * (d.k + 1) * (d.m + 1) * d.U) = U_h := by
      rw [← hUh_ge]; ring
    nlinarith
  have h2kU3_le_Uh : 2 * d.k * d.U ^ 3 ≤ U_h := by
    rw [← hUh_ge]
    have h1 : 2 * d.k ≤ 8 * (d.k + 1) * (d.m + 1) := by nlinarith
    exact Nat.mul_le_mul_right _ h1
  have h2kU2_le_Uh : 2 * d.k * d.U ^ 2 ≤ U_h := by
    have h1 : 2 * d.k * d.U ^ 2 ≤ 2 * d.k * d.U ^ 3 := by
      have : d.U ^ 2 ≤ d.U ^ 3 := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hU
      exact Nat.mul_le_mul_left _ this
    exact h1.trans h2kU3_le_Uh
  have hS_le_Uh : S ≤ U_h := by
    dsimp only [U_h, kCommUh]; exact Nat.le_mul_of_pos_right _ hU
  have hU2S_le : d.U ^ 2 * S ≤ U_h ^ 2 := by
    calc d.U ^ 2 * S ≤ U_h * U_h := Nat.mul_le_mul hU2_le_Uh hS_le_Uh
      _ = U_h ^ 2 := by ring
  have hnet : (kCommHighData d hv hm).toNetData.Valid :=
    { eps_pos := Nat.mul_pos (Nat.mul_pos (by decide) hM) hU
      eps_le := by
        change 4 * M * d.U ≤ U_h
        dsimp only [M, U_h, kCommUh, kCommScale]
        have : 8 * kCommMult d * d.U = 2 * (4 * kCommMult d * d.U) := by ring
        omega
      delta_pos := le_rfl
      delta_le := hUh1
      lower_small := fun _ => Nat.zero_le _
      upper_small := fun _ => by
        change (2 * d.k * d.U ^ 3 * U_h : ℕ) ≤ U_h ^ 2
        rw [sq]; exact Nat.mul_le_mul_right U_h h2kU3_le_Uh
      start_small := fun idx => by
        change (d.start _ _ * (S : ℤ)).natAbs ≤ U_h ^ 2
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul_right S (hv.start_small _ _)).trans hU2S_le
      demand_small := fun v' => by
        change (d.demand _ _ * (S : ℤ)).natAbs ≤ U_h ^ 2
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul_right S (hv.demand_small _ _)).trans hU2S_le
      interior := fun idx => by
        dsimp only [kCommHighData]
        have hs1 := hv.start_pos ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩
          ⟨idx.val % d.m, Nat.mod_lt _ hm⟩
        have hss := hv.start_small ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩
          ⟨idx.val % d.m, Nat.mod_lt _ hm⟩
        have hs_le : d.start ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩
            ⟨idx.val % d.m, Nat.mod_lt _ hm⟩ ≤ (d.U ^ 2 : ℕ) := by omega
        constructor
        · have : (0 : ℤ) < 1 * (S : ℤ) := by omega
          nlinarith
        · have h1 : d.U ^ 2 * S < 2 * d.k * d.U ^ 3 * U_h := by
            have hlt : d.U ^ 2 * S = d.U * U_h := by dsimp only [U_h, kCommUh]; ring
            rw [hlt]
            have hU_lt : d.U < 2 * d.k * d.U ^ 3 := by
              have hU1 : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
              have h2k : 2 ≤ 2 * d.k * d.U ^ 2 := by nlinarith
              have : 2 * d.k * d.U ^ 3 = (2 * d.k * d.U ^ 2) * d.U := by ring
              rw [this]
              nlinarith
            exact Nat.mul_lt_mul_of_pos_right hU_lt hUh1
          have h1z : ((d.U ^ 2 : ℕ) : ℤ) * (S : ℤ) < ((2 * d.k * d.U ^ 3 * U_h : ℕ) : ℤ) := by
            exact_mod_cast h1
          nlinarith
      balance := fun v' => by
        let i : Fin d.k := ⟨v'.val / d.n, kComm_div_lt hn v'.isLt⟩
        let v : Fin d.n := ⟨v'.val % d.n, Nat.mod_lt _ hn⟩
        have hv'_eq : v' = ⟨i.val * d.n + v.val, kComm_flat_lt i.isLt v.isLt⟩ := by
          apply Fin.ext
          dsimp only [i, v]
          rw [Nat.mul_comm (v'.val / d.n) d.n]
          exact (Nat.div_add_mod v'.val d.n).symm
        rw [hv'_eq, kCommHighData_inflow d hv hm]
        have hfn : (fun e : Fin d.m =>
            (kCommHighData d hv hm).start ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) =
            fun e => d.start i e * (S : ℤ) := by
          funext e
          dsimp only [kCommHighData]
          have hq : (i.val * d.m + e.val) / d.m = i.val := by
            rw [Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
          have hr : (i.val * d.m + e.val) % d.m = e.val := by
            rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
          have hi_eq : (⟨(i.val * d.m + e.val) / d.m,
              kComm_div_lt hm (kComm_flat_lt i.isLt e.isLt)⟩ : Fin d.k) = i := Fin.ext hq
          have he_eq : (⟨(i.val * d.m + e.val) % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
            Fin.ext hr
          rw [hi_eq, he_eq]
        change d.graph.inflow (fun e =>
            (kCommHighData d hv hm).start ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) v = _
        rw [hfn]
        have hin : d.graph.inflow (fun e => d.start i e * (S : ℤ)) v =
            d.graph.inflow (d.start i) v * (S : ℤ) := by
          unfold Digraph.inflow
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hin, hv.balance i v]
        dsimp only [kCommHighData]
        have hq : (i.val * d.n + v.val) / d.n = i.val := by
          rw [Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
        have hr : (i.val * d.n + v.val) % d.n = v.val := by
          rw [Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
        have hi_eq : (⟨(i.val * d.n + v.val) / d.n,
            kComm_div_lt hn (kComm_flat_lt i.isLt v.isLt)⟩ : Fin d.k) = i := Fin.ext hq
        have hv_eq : (⟨(i.val * d.n + v.val) % d.n, Nat.mod_lt _ hn⟩ : Fin d.n) = v := Fin.ext hr
        rw [hi_eq, hv_eq] }
  have hshape : (kCommHighData d hv hm).toCircData.Shape :=
    { net := hnet
      onto := fun e => by
        refine ⟨⟨e.val, ?_⟩, Fin.ext (Nat.mod_eq_of_lt e.isLt)⟩
        have hlt : e.val < d.m := e.isLt
        have hle : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left d.m hk
        exact lt_of_lt_of_le hlt hle
      coeff_pos := fun _ => hUh1
      coeff_le := fun _ => by change U_h ≤ U_h ^ 2; nlinarith
      constants := fun e => by
        dsimp only [kCommHighData, divBlockCost]
        exact divCircuit_gridConstants U_h d.m e (d.cap e * S)
          ((Nat.mul_le_mul_right S (hv.cap_le e)).trans hU2S_le)
      gates := fun e i => by
        rw [kCommHighData_degree d hv hm]
        exact divCircuit_degrees_le d.m e _ _ i }
  have hp1 : 1 ≤ d.pExp := by
    unfold KCommodityData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_ge_clog : Nat.clog 2 (d.m + 2) ≤ d.pExp := by
    unfold KCommodityData.pExp
    have h1 : 1 ≤ 4 * (d.U / d.eps + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have h2 : Nat.clog 2 (d.m + 2) ≤ Nat.clog 2 (d.m + 2) + 1 := Nat.le_succ _
    exact h2.trans (Nat.le_mul_of_pos_left _ h1)
  have hstart_val : ∀ B, (kCommHighData d hv hm).values (kCommHighData d hv hm).startFlow B ≤ U_h := by
    intro B
    let e : Fin d.m := B
    change (kCommHighData d hv hm).values (kCommHighData d hv hm).startFlow e ≤ U_h
    rw [kCommHighData_values d hv hm]
    have hst : (∑ i : Fin d.k, (kCommHighData d hv hm).startFlow
        ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) / ((d.cap e : ℝ) / d.U) =
        (∑ i : Fin d.k, d.val (d.start i e)) / ((d.cap e : ℝ) / d.U) := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => kCommHighData_startFlow d hv hm i e
    refine (le_of_eq hst).trans ((kComm_start_edge_le hv e).trans ?_)
    have : d.k * d.U ^ 2 ≤ U_h := by
      have : d.k * d.U ^ 2 ≤ 2 * d.k * d.U ^ 2 := by nlinarith
      exact this.trans h2kU2_le_Uh
    exact_mod_cast this
  refine
    { shape := hshape
      exponent := hp1
      start_value := hstart_val
      lo_pos := le_rfl
      hi_le := by
        change 2 * d.k * d.U ^ 2 * U_h ≤ U_h ^ 2
        rw [sq U_h]; exact Nat.mul_le_mul_right U_h h2kU2_le_Uh
      bracket := ?_ }
  -- Bracket proof
  set h := kCommHighData d hv hm
  have hUh_pos : (0 : ℝ) < (U_h : ℝ) := by exact_mod_cast hUh1
  have hp_pos : (0 : ℝ) < (d.pExp : ℝ) := by exact_mod_cast hp1
  have hstart_feas : h.toNetData.Feasible h.startFlow := by
    refine ⟨fun idx => ?_, fun v' => ?_⟩
    · have hi := hnet.interior idx
      constructor
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hi.1.le) hUh_pos.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hi.2.le) hUh_pos.le
    · unfold NetData.startFlow NetData.val Digraph.inflow
      have hsum : ∑ e : Fin h.m,
          ((if h.toNetData.graph.head e = v' then (h.start e : ℝ) / h.U else 0) -
           (if h.toNetData.graph.tail e = v' then (h.start e : ℝ) / h.U else 0)) =
          ((∑ e : Fin h.m,
            ((if h.toNetData.graph.head e = v' then h.start e else 0) -
             (if h.toNetData.graph.tail e = v' then h.start e else 0)) : ℤ) : ℝ) / h.U := by
        rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp [sub_div, neg_div]
      rw [hsum]
      congr 1
      exact_mod_cast hnet.balance v'
  have hne : (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp).Nonempty :=
    ⟨Scaling.energy d.pExp (h.values h.startFlow), h.startFlow, hstart_feas, rfl⟩
  have hbdd : BddBelow (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) := by
    refine ⟨0, ?_⟩
    rintro c ⟨f, hf, rfl⟩
    refine Finset.sum_nonneg fun e _ => pow_nonneg ?_ _
    rw [kCommHighData_values d hv hm]
    have hg := kCommHighData_feasible_to_kComm d hv hm hf
    exact div_nonneg (Finset.sum_nonneg fun i _ => hg.1 i e) (kComm_cap_pos_real hv e).le
  constructor
  · -- Lower bound: `1 / U_h ≤ (sInf costSet) ^ (1 / p)`
    have hinf_ge : (1 / (U_h : ℝ)) ^ d.pExp ≤
        sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) := by
      refine le_csInf hne ?_
      rintro c ⟨f, hf, rfl⟩
      have hg := kCommHighData_feasible_to_kComm d hv hm hf
      have hlow := kComm_congestion_lower hv hm hdem hg
      have hmU2_le : (d.m : ℝ) * (d.U : ℝ) ^ 2 ≤ (U_h : ℝ) := by
        have : d.m * d.U ^ 2 ≤ U_h := by
          rw [← hUh_ge]
          have h1 : d.m ≤ 8 * (d.k + 1) * (d.m + 1) * d.U := by
            have h2 : 1 ≤ 8 * (d.k + 1) * d.U :=
              Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hU
            have h3 : (d.m + 1) * 1 ≤ (d.m + 1) * (8 * (d.k + 1) * d.U) :=
              Nat.mul_le_mul_left _ h2
            have h4 : (d.m + 1) * (8 * (d.k + 1) * d.U) = 8 * (d.k + 1) * (d.m + 1) * d.U := by
              ring
            omega
          have : d.m * d.U ^ 2 ≤ (8 * (d.k + 1) * (d.m + 1) * d.U) * d.U ^ 2 :=
            Nat.mul_le_mul_right _ h1
          linarith [show (8 * (d.k + 1) * (d.m + 1) * d.U) * d.U ^ 2 =
            8 * (d.k + 1) * (d.m + 1) * d.U ^ 3 by ring]
        exact_mod_cast this
      have h1U : 1 / (U_h : ℝ) ≤ d.congestion (fun i e => f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) :=
        (one_div_le_one_div_of_le (by positivity) hmU2_le).trans hlow
      -- `congestion` is attained at some edge `e₀`
      have hex_e : ∃ e₀ : Fin d.m,
          d.congestion (fun i e => f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) =
            h.values f e₀ := by
        have hpos_m : 0 < d.m := hm
        obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hpos_m⟩, Finset.mem_univ _⟩ :
            (Finset.univ : Finset (Fin d.m)).Nonempty)
          (fun e : Fin d.m => (∑ i : Fin d.k, f ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) /
            ((d.cap e : ℝ) / d.U))
        refine ⟨e₀, ?_⟩
        unfold KCommodityData.congestion
        rw [dif_pos hpos_m, he₀, kCommHighData_values d hv hm]
        rfl
      obtain ⟨e₀, he₀⟩ := hex_e
      have hterm : (1 / (U_h : ℝ)) ^ d.pExp ≤ h.values f e₀ ^ d.pExp :=
        pow_le_pow_left₀ (by positivity) (he₀ ▸ h1U) d.pExp
      refine hterm.trans ?_
      exact Finset.single_le_sum (f := fun e : Fin d.m => h.values f e ^ d.pExp)
        (fun e _ => pow_nonneg (by
          rw [kCommHighData_values d hv hm]
          exact div_nonneg (Finset.sum_nonneg fun i _ => hg.1 i e)
            (kComm_cap_pos_real hv e).le) _)
        (Finset.mem_univ e₀)
    have hr := Real.rpow_le_rpow (by positivity) hinf_ge (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hr
    change ((1 : ℕ) : ℝ) / (U_h : ℝ) ≤ (sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp)) ^ (1 / (d.pExp : ℝ))
    simpa only [Nat.cast_one] using hr
  · -- Upper bound: `(sInf costSet) ^ (1 / p) ≤ 2 * k * U^2`
    have hinf_le : sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) ≤
        (d.m : ℝ) * ((d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp := by
      refine (csInf_le hbdd ⟨h.startFlow, hstart_feas, rfl⟩).trans ?_
      calc ∑ e : Fin d.m, h.values h.startFlow e ^ d.pExp
          ≤ ∑ _e : Fin d.m, ((d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp := by
            refine Finset.sum_le_sum fun e _ => ?_
            refine pow_le_pow_left₀ ?_ ?_ d.pExp
            · rw [kCommHighData_values d hv hm]
              refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (kComm_cap_pos_real hv e).le
              change 0 ≤ (kCommHighData d hv hm).startFlow ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩
              rw [kCommHighData_startFlow d hv hm]
              unfold KCommodityData.val
              exact div_nonneg (by have := hv.start_pos i e; exact_mod_cast (by omega : (0 : ℤ) ≤ d.start i e))
                (kComm_U_pos_real hv).le
            · rw [kCommHighData_values d hv hm]
              have hst : (∑ i : Fin d.k, h.startFlow
                  ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) =
                  ∑ i : Fin d.k, d.val (d.start i e) :=
                Finset.sum_congr rfl fun i _ => kCommHighData_startFlow d hv hm i e
              change (∑ i : Fin d.k, h.startFlow
                  ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) / _ ≤ _
              rw [hst]
              exact kComm_start_edge_le hv e
        _ = (d.m : ℝ) * ((d.k : ℝ) * (d.U : ℝ) ^ 2) ^ d.pExp := by simp
    have hr := Real.rpow_le_rpow (le_csInf hne (by
        rintro c ⟨f, hf, rfl⟩
        refine Finset.sum_nonneg fun e _ => pow_nonneg ?_ _
        rw [kCommHighData_values d hv hm]
        have hg := kCommHighData_feasible_to_kComm d hv hm hf
        exact div_nonneg (Finset.sum_nonneg fun i _ => hg.1 i e) (kComm_cap_pos_real hv e).le))
      hinf_le (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    have hm2 : (d.m : ℝ) ^ (1 / (d.pExp : ℝ)) ≤ 2 := rpow_inv_le_two hp1 hp_ge_clog
    have hhi_eq : ((2 * d.k * d.U ^ 2 * U_h : ℕ) : ℝ) / (U_h : ℝ) =
        2 * ((d.k : ℝ) * (d.U : ℝ) ^ 2) := by
      push_cast; field_simp [hUh_pos.ne']
    change (sInf _) ^ (1 / (d.pExp : ℝ)) ≤ ((2 * d.k * d.U ^ 2 * U_h : ℕ) : ℝ) / (U_h : ℝ)
    rw [hhi_eq]
    exact hr.trans (mul_le_mul_of_nonneg_right hm2 (by positivity))

/-- Non-trivial `KCommodityInput → HighInput`. -/
noncomputable def kCommToHigh (x : KCommodityInput) (hm : 1 ≤ x.1.m)
    (hdem : ∃ i v, x.1.demand i v ≠ 0) : HighInput :=
  ⟨kCommHighData x.1 x.2 hm, kCommHighData_valid x.1 x.2 hm hdem⟩

/-! ## 4. Soundness, scale domination, and size domination for `kCommToHigh` -/

/-- Bernoulli bound for constant-factor `ℓ_p` smoothing: with
`p = 4 * (U / eps + 1) * (clog 2 (m + 2) + 1)`, `((3 / 2) * m) ^ (1 / p) ≤ 1 + eps / U`. -/
private theorem kComm_lp_const_factor_le {m U eps : ℕ} (heps : 1 ≤ eps) (hle : eps ≤ U) :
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

theorem kCommToHigh_accepts (x : KCommodityInput) (hm : 1 ≤ x.1.m)
    (hdem : ∃ i v, x.1.demand i v ≠ 0) (y : Output)
    (hy : HighInput.accepts (kCommToHigh x hm hdem) y) :
    KCommodityInput.accepts x y := by
  rcases x with ⟨d, hv⟩
  set h := kCommHighData d hv hm
  obtain ⟨hden, hlen, hfeas, hopt⟩ := hy
  have hflow_eq : (fun i e => y.flow (m := d.k * d.m) ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) =
      y.commFlow (k := d.k) (m := d.m) := rfl
  have hfeas_d : d.Feasible (y.commFlow (k := d.k) (m := d.m)) := by
    rw [← hflow_eq]
    exact kCommHighData_feasible_to_kComm d hv hm hfeas
  refine ⟨hden, hlen, hfeas_d, fun g hg => ?_⟩
  have hp1 : 1 ≤ d.pExp := by
    unfold KCommodityData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_pos : (0 : ℝ) < (d.pExp : ℝ) := by exact_mod_cast hp1
  -- Core comparison for any `g'` with `congestion g' ≤ k * U^2`
  have hcomp_small : ∀ g', d.Feasible g' → d.congestion g' ≤ (d.k : ℝ) * (d.U : ℝ) ^ 2 →
      d.congestion (y.commFlow (k := d.k) (m := d.m)) ≤ (1 + d.ε) * d.congestion g' := by
    intro g' hg' hcg'
    let f' : Fin (d.k * d.m) → ℝ :=
      fun idx => g' ⟨idx.val / d.m, kComm_div_lt hm idx.isLt⟩ ⟨idx.val % d.m, Nat.mod_lt _ hm⟩
    have hf' : h.toNetData.Feasible f' := kCommHighData_feasible_of_kComm d hv hm hg' hcg'
    have hopt' := hopt f' hf'
    change (∑ B : Fin d.m, h.values y.flow B ^ d.pExp) ≤
      (1 + h.ε) * (∑ B : Fin d.m, h.values f' B ^ d.pExp) + 0 at hopt'
    rw [add_zero, kCommHighData_eps d hv hm] at hopt'
    have hcg'_nn : 0 ≤ d.congestion g' := kComm_congestion_nonneg hv hg'.1
    have hcy_nn : 0 ≤ d.congestion (y.commFlow (k := d.k) (m := d.m)) :=
      kComm_congestion_nonneg hv hfeas_d.1
    -- `congestion(y)^p ≤ ∑_e (h.values y.flow e)^p`
    have hlhs : d.congestion (y.commFlow (k := d.k) (m := d.m)) ^ d.pExp ≤
        ∑ e : Fin d.m, h.values y.flow e ^ d.pExp := by
      have hpos_m : 0 < d.m := hm
      obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hpos_m⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin d.m)).Nonempty)
        (fun e : Fin d.m => (∑ i : Fin d.k, y.commFlow (k := d.k) (m := d.m) i e) /
          ((d.cap e : ℝ) / d.U))
      have hcong_eq : d.congestion (y.commFlow (k := d.k) (m := d.m)) = h.values y.flow e₀ := by
        unfold KCommodityData.congestion
        rw [dif_pos hpos_m, he₀, kCommHighData_values d hv hm]
        rfl
      rw [hcong_eq]
      exact Finset.single_le_sum (f := fun e : Fin d.m => h.values y.flow e ^ d.pExp)
        (fun e _ => pow_nonneg (by
          rw [kCommHighData_values d hv hm]
          exact div_nonneg (Finset.sum_nonneg fun i _ => hfeas_d.1 i e)
            (kComm_cap_pos_real hv e).le) _)
        (Finset.mem_univ e₀)
    -- `∑_e (h.values f' e)^p ≤ m * congestion(g')^p`
    have hrhs : ∑ e : Fin d.m, h.values f' e ^ d.pExp ≤ (d.m : ℝ) * d.congestion g' ^ d.pExp := by
      calc ∑ e : Fin d.m, h.values f' e ^ d.pExp
          ≤ ∑ _e : Fin d.m, d.congestion g' ^ d.pExp := by
            refine Finset.sum_le_sum fun e _ => ?_
            rw [kCommHighData_values d hv hm]
            have hsum_eq : (∑ i : Fin d.k, f' ⟨i.val * d.m + e.val, kComm_flat_lt i.isLt e.isLt⟩) =
                ∑ i : Fin d.k, g' i e := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [f']
              have hq : (i.val * d.m + e.val) / d.m = i.val := by
                rw [Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
              have hr : (i.val * d.m + e.val) % d.m = e.val := by
                rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
              congr 1 <;> exact Fin.ext (by assumption)
            rw [hsum_eq]
            exact pow_le_pow_left₀
              (div_nonneg (Finset.sum_nonneg fun i _ => hg'.1 i e) (kComm_cap_pos_real hv e).le)
              (kComm_edge_le_congestion hv g' e) d.pExp
        _ = (d.m : ℝ) * d.congestion g' ^ d.pExp := by simp
    have hpow_le : d.congestion (y.commFlow (k := d.k) (m := d.m)) ^ d.pExp ≤
        ((3 / 2 : ℝ) * (d.m : ℝ)) * d.congestion g' ^ d.pExp := by
      calc _ ≤ (1 + 1 / 2 : ℝ) * ∑ e : Fin d.m, h.values f' e ^ d.pExp := hlhs.trans hopt'
        _ ≤ (1 + 1 / 2 : ℝ) * ((d.m : ℝ) * d.congestion g' ^ d.pExp) :=
            mul_le_mul_of_nonneg_left hrhs (by norm_num)
        _ = ((3 / 2 : ℝ) * (d.m : ℝ)) * d.congestion g' ^ d.pExp := by ring
    have hr := Real.rpow_le_rpow (pow_nonneg hcy_nn _) hpow_le
      (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcy_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (pow_nonneg hcg'_nn _),
      ← Real.rpow_natCast, ← Real.rpow_mul hcg'_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    have hfac : ((3 / 2 : ℝ) * (d.m : ℝ)) ^ (1 / (d.pExp : ℝ)) ≤ 1 + d.ε :=
      kComm_lp_const_factor_le hv.eps_pos hv.eps_le
    exact hr.trans (mul_le_mul_of_nonneg_right hfac hcg'_nn)
  by_cases hcg : d.congestion g ≤ (d.k : ℝ) * (d.U : ℝ) ^ 2
  · exact hcomp_small g hg hcg
  · push Not at hcg
    -- Compare via `startFlow`, which is feasible and has `congestion ≤ k * U^2 < congestion g`
    let g0 : Fin d.k → Fin d.m → ℝ := fun i e => d.val (d.start i e)
    have hg0 : d.Feasible g0 := by
      refine ⟨fun i e => ?_, fun i v => ?_⟩
      · unfold g0 KCommodityData.val
        exact div_nonneg (by have := hv.start_pos i e; exact_mod_cast (by omega : (0 : ℤ) ≤ d.start i e))
          (kComm_U_pos_real hv).le
      · unfold g0 KCommodityData.val Digraph.inflow
        have hsum : ∑ e : Fin d.m,
            ((if d.graph.head e = v then (d.start i e : ℝ) / d.U else 0) -
             (if d.graph.tail e = v then (d.start i e : ℝ) / d.U else 0)) =
            ((∑ e : Fin d.m,
              ((if d.graph.head e = v then d.start i e else 0) -
               (if d.graph.tail e = v then d.start i e else 0)) : ℤ) : ℝ) / d.U := by
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp [sub_div, neg_div]
        rw [hsum]
        congr 1
        exact_mod_cast hv.balance i v
    have hst := kComm_start_congestion_le hv
    have h1 := hcomp_small g0 hg0 hst
    have hε : 0 ≤ 1 + d.ε := by
      have : 0 ≤ d.ε := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hst.trans hcg.le) hε)

theorem kCommToHigh_R_ge (x : KCommodityInput) (hm : 1 ≤ x.1.m)
    (hdem : ∃ i v, x.1.demand i v ≠ 0) :
    PublicInput.R x ≤ PublicInput.R (kCommToHigh x hm hdem) := by
  rcases x with ⟨d, hv⟩
  change 2 * max d.N d.pExp ≤ 2 * max (kCommHighData d hv hm).N (kCommHighData d hv hm).powerDegree
  refine Nat.mul_le_mul_left 2 (max_le_max ?_ ?_)
  · unfold KCommodityData.N CircData.N
    have hU_le : d.k + d.U ≤ kCommUh d := by
      unfold kCommUh kCommScale kCommMult
      have hU := kComm_U_pos hv
      have hU2 : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
      have h1 : 1 ≤ (d.m + 1) * d.U ^ 2 := Nat.mul_pos (Nat.succ_pos _) hU2
      have h2 : (d.k + 1) * 1 ≤ (d.k + 1) * ((d.m + 1) * d.U ^ 2) := Nat.mul_le_mul_left _ h1
      have h3 : (d.k + 1) * d.U ≤ 8 * ((d.k + 1) * (d.m + 1) * d.U ^ 2) * d.U := by
        have h4 : (d.k + 1) ≤ 8 * ((d.k + 1) * (d.m + 1) * d.U ^ 2) := by
          have : (d.k + 1) * ((d.m + 1) * d.U ^ 2) = (d.k + 1) * (d.m + 1) * d.U ^ 2 := by ring
          omega
        exact Nat.mul_le_mul_right d.U h4
      have h5 : d.k + d.U ≤ (d.k + 1) * d.U := by nlinarith
      exact h5.trans h3
    dsimp only [kCommHighData]
    omega
  · unfold HighData.powerDegree
    rw [kCommHighData_degree d hv hm]
    dsimp only [kCommHighData]
    omega

theorem kCommToHigh_R_poly (x : KCommodityInput) (hm : 1 ≤ x.1.m)
    (hdem : ∃ i v, x.1.demand i v ≠ 0) :
    PublicInput.R (kCommToHigh x hm hdem) ≤ 32 * (PublicInput.R x + 2) ^ 5 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KCommodityInput)
  have hN_le : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hp_le : d.pExp ≤ R :=
    le_trans (le_max_right d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hk_le : d.k ≤ R := by unfold KCommodityData.N at hN_le; omega
  have hm_le : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos
    unfold KCommodityData.N at hN_le; omega
  have hU_le : d.U ≤ R := by unfold KCommodityData.N at hN_le; omega
  have hkn_le : d.k * d.n ≤ R := by unfold KCommodityData.N at hN_le; omega
  have hkm_le : d.k * d.m ≤ R := by unfold KCommodityData.N at hN_le; omega
  have hUh_le : kCommUh d ≤ 8 * (R + 2) ^ 5 := by
    have h1 : d.k + 1 ≤ R + 2 := by omega
    have h2 : d.m + 1 ≤ R + 2 := by omega
    have h3 : d.U ≤ R + 2 := by omega
    calc kCommUh d = 8 * ((d.k + 1) * (d.m + 1) * d.U ^ 2) * d.U := rfl
      _ = 8 * ((d.k + 1) * (d.m + 1) * d.U ^ 3) := by ring
      _ ≤ 8 * ((R + 2) * (R + 2) * (R + 2) ^ 3) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left h3 3))
      _ = 8 * (R + 2) ^ 5 := by ring
  have hNh_le : (kCommHighData d hv hm).N ≤ 16 * (R + 2) ^ 5 := by
    unfold CircData.N
    rw [kCommHighData_size d hv hm]
    dsimp only [kCommHighData]
    have hR1 : R + 2 ≤ (R + 2) ^ 5 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 5)
    omega
  have hdeg_le : (kCommHighData d hv hm).powerDegree ≤ 16 * (R + 2) ^ 5 := by
    unfold HighData.powerDegree
    rw [kCommHighData_degree d hv hm]
    dsimp only [kCommHighData]
    have hR1 : R + 2 ≤ (R + 2) ^ 5 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 5)
    omega
  change 2 * max (kCommHighData d hv hm).N (kCommHighData d hv hm).powerDegree ≤ _
  have := max_le hNh_le hdeg_le
  omega

theorem kCommToHigh_size_le (x : KCommodityInput) (hm : 1 ≤ x.1.m)
    (hdem : ∃ i v, x.1.demand i v ≠ 0) :
    PublicInput.size (kCommToHigh x hm hdem) ≤ 4 * PublicInput.size x := by
  rcases x with ⟨d, hv⟩
  set h := kCommHighData d hv hm
  have hU := kComm_U_pos hv
  have hM : 1 ≤ kCommMult d := by
    unfold kCommMult
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hU)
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
  have hsz_h : h.size = 3 := kCommHighData_size d hv hm
  have hdeg_h : h.powerDegree = 2 * d.pExp := by
    unfold HighData.powerDegree
    rw [kCommHighData_degree d hv hm]
    dsimp only [h, kCommHighData]; ring
  have hdiv_eq : h.U / h.eps = 2 := by
    change (8 * kCommMult d * d.U) / (4 * kCommMult d * d.U) = 2
    have hpos : 0 < 4 * kCommMult d * d.U :=
      Nat.mul_pos (Nat.mul_pos (by decide) hM) hU
    have hmul : 8 * kCommMult d * d.U = 2 * (4 * kCommMult d * d.U) := by ring
    rw [hmul, Nat.mul_div_cancel _ hpos]
  have hsq_eq : Nat.sqrt (h.U / h.eps) + 1 = Nat.sqrt (1 / 1) + 1 := by
    rw [hdiv_eq]
    have h1 : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by decide)
    have h2 : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by decide)
    have h3 : Nat.sqrt (1 / 1) = 1 := by simp
    omega
  change solverSize h.n h.m h.K (blockArity h.block) (h.size + blockArity h.block + Nat.clog 2 h.p + 1)
      h.powerDegree h.U h.eps ≤
    4 * solverSize (d.k + d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1
  rw [hbar, hsz_h, hdeg_h]
  unfold solverSize
  rw [hsq_eq]
  dsimp only [h, kCommHighData]
  have hT_le : (d.k * d.n + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (3 + 1 + Nat.clog 2 d.pExp + 1)) +
      d.m * (1 + (3 + 1 + Nat.clog 2 d.pExp + 1)) + 1) ≤
      2 * ((d.k + d.k * d.n) + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) := by
    have h1 : 1 ^ 2 + (3 + 1 + Nat.clog 2 d.pExp + 1) ≤ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) := by omega
    have h2 : 1 + (3 + 1 + Nat.clog 2 d.pExp + 1) ≤ 2 * (1 + (Nat.clog 2 d.pExp + 4)) := by omega
    have hm1 := Nat.mul_le_mul_left (d.k * d.m * 1 ^ 2) h1
    have hm2 := Nat.mul_le_mul_left d.m h2
    have hdist : 2 * ((d.k + d.k * d.n) + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) =
        2 * (d.k + d.k * d.n) + d.k * d.m * 1 ^ 2 * (2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4))) +
        d.m * (2 * (1 + (Nat.clog 2 d.pExp + 4))) + 2 := by ring
    omega
  calc _ ≤ (2 * ((d.k + d.k * d.n) + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1)) * (2 * d.pExp) * (Nat.sqrt (1 / 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT_le)
    _ = 4 * (((d.k + d.k * d.n) + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) * d.pExp * (Nat.sqrt (1 / 1) + 1)) := by ring

/-! ## 5. `PublicInput KCommodityInput` regularity & flat-stream indexing -/

theorem kComm_size_pos (x : KCommodityInput) : 1 ≤ PublicInput.size x := by
  change 1 ≤ solverSize _ _ _ _ _ _ _ _
  unfold solverSize
  have hp : 1 ≤ x.1.pExp := by
    unfold KCommodityData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hp) (Nat.succ_pos _)

theorem kComm_R_two (x : KCommodityInput) : 2 ≤ PublicInput.R x := by
  change 2 ≤ 2 * max x.1.N x.1.pExp
  have : 2 ≤ x.1.N := by unfold KCommodityData.N; omega
  have : 2 ≤ max x.1.N x.1.pExp := le_trans this (le_max_left _ _)
  omega

theorem kComm_dims_le_size (x : KCommodityInput) :
    x.1.k + x.1.k * x.1.n + x.1.k * x.1.m + x.1.m + 1 ≤ PublicInput.size x := by
  change _ ≤ solverSize _ _ _ _ _ _ _ _
  unfold solverSize
  have hp : 1 ≤ x.1.pExp := by
    unfold KCommodityData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hm1 : x.1.k * x.1.m ≤ x.1.k * x.1.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 x.1.pExp + 4)) := by
    have : 1 ≤ 1 ^ 2 + (Nat.clog 2 x.1.pExp + 4) := by omega
    simpa only [one_pow, Nat.mul_one] using Nat.le_mul_of_pos_right (x.1.k * x.1.m) this
  have hm2 : x.1.m ≤ x.1.m * (1 + (Nat.clog 2 x.1.pExp + 4)) :=
    Nat.le_mul_of_pos_right x.1.m (by omega)
  have h1 : x.1.k + x.1.k * x.1.n + x.1.k * x.1.m + x.1.m + 1 ≤
      (x.1.k + x.1.k * x.1.n) + x.1.k * x.1.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 x.1.pExp + 4)) +
        x.1.m * (1 + (Nat.clog 2 x.1.pExp + 4)) + 1 := by omega
  have h2 : 1 ≤ x.1.pExp * (Nat.sqrt (1 / 1) + 1) :=
    Nat.mul_pos hp (Nat.succ_pos _)
  rw [Nat.mul_assoc]
  exact h1.trans (Nat.le_mul_of_pos_right _ h2)

theorem kComm_size_le_R (x : KCommodityInput) :
    PublicInput.size x ≤ (PublicInput.R x + 2) ^ 5 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KCommodityInput)
  have hN : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hp : d.pExp ≤ R :=
    le_trans (le_max_right d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hk : d.k ≤ R := by unfold KCommodityData.N at hN; omega
  have hkn : d.k * d.n ≤ R := by unfold KCommodityData.N at hN; omega
  have hkm : d.k * d.m ≤ R := by unfold KCommodityData.N at hN; omega
  have hm : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hclog : Nat.clog 2 d.pExp ≤ d.pExp :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hA : (d.k + d.k * d.n) + d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
      d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1 ≤ (R + 2) ^ 3 := by
    have hR2 : 2 ≤ R := kComm_R_two ⟨d, hv⟩
    have hm1 : d.k * d.m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) ≤ R * (R + 5) := by
      simp only [one_pow, Nat.mul_one]
      exact Nat.mul_le_mul hkm (by omega)
    have hm2 : d.m * (1 + (Nat.clog 2 d.pExp + 4)) ≤ R * (R + 5) :=
      Nat.mul_le_mul hm (by omega)
    have hcube : (R + 2) ^ 3 = R * R * R + 6 * (R * R) + 12 * R + 8 := by ring
    have hR2m : R * (R + 5) = R * R + 5 * R := by ring
    omega
  change solverSize (d.k + d.k * d.n) (d.k * d.m) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1 ≤
    (R + 2) ^ 5
  unfold solverSize
  have hsq1 : Nat.sqrt (1 / 1) + 1 ≤ 2 := by
    have := Nat.sqrt_le_self (1 / 1)
    omega
  calc _ ≤ (R + 2) ^ 3 * (R + 2) * (R + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (by omega)) (hsq1.trans (by omega))
    _ = (R + 2) ^ 5 := by ring

/-- Exact flat encoding length of `KCommodityData.sections`. -/
theorem kComm_encode_length (d : KCommodityData) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).length =
      9 + 4 * d.m + d.k * (1 + 3 * d.n) + d.k * (1 + 3 * d.m) := by
  rw [code_encode_sections]
  unfold KCommodityData.sections
  simp only [List.length_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append]
  have hhdr : (encodeSec [[d.n, d.m, d.k, d.U, d.eps]]).length = 7 := rfl
  have hedg : (encodeSec (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cap e])).length =
      1 + 4 * d.m := by
    unfold encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 3) _ (fun _ => rfl)]
    omega
  have hdem : ((List.ofFn fun i : Fin d.k => List.ofFn fun v : Fin d.n =>
      NetData.signed (d.demand i v)).flatMap encodeSec).length = d.k * (1 + 3 * d.n) := by
    rw [List.length_flatMap]
    have hmap : (List.ofFn fun i : Fin d.k => List.ofFn fun v : Fin d.n =>
        NetData.signed (d.demand i v)).map (fun s => (encodeSec s).length) =
        List.replicate d.k (1 + 3 * d.n) := by
      apply List.ext_getElem
      · simp
      · intro i _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        unfold encodeSec
        rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
        omega
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hst : ((List.ofFn fun i : Fin d.k => List.ofFn fun e : Fin d.m =>
      NetData.signed (d.start i e)).flatMap encodeSec).length = d.k * (1 + 3 * d.m) := by
    rw [List.length_flatMap]
    have hmap : (List.ofFn fun i : Fin d.k => List.ofFn fun e : Fin d.m =>
        NetData.signed (d.start i e)).map (fun s => (encodeSec s).length) =
        List.replicate d.k (1 + 3 * d.m) := by
      apply List.ext_getElem
      · simp
      · intro i _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        unfold encodeSec
        rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
        omega
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hhdr, hedg, hdem, hst]
  omega

theorem kComm_encode_len_bound (x : KCommodityInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      20 * (PublicInput.size x + 1) * (logScale x) ^ 0 := by
  change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
  rw [kComm_encode_length, pow_zero, Nat.mul_one]
  have hdims := kComm_dims_le_size x
  have h1 : x.1.k * (1 + 3 * x.1.n) = x.1.k + 3 * (x.1.k * x.1.n) := by ring
  have h2 : x.1.k * (1 + 3 * x.1.m) = x.1.k + 3 * (x.1.k * x.1.m) := by ring
  omega

theorem kComm_encode_metric_bound (x : KCommodityInput) :
    inputMetric (PublicInput.encode x) ≤
      20 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KCommodityInput)
  set sz := PublicInput.size (⟨d, hv⟩ : KCommodityInput)
  set cap := 20 * (R + sz + 2) ^ 2
  have hN : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hk : d.k ≤ R := by unfold KCommodityData.N at hN; omega
  have hkn : d.k * d.n ≤ R := by unfold KCommodityData.N at hN; omega
  have hkm : d.k * d.m ≤ R := by unfold KCommodityData.N at hN; omega
  have hn : d.n ≤ R := by
    have : d.n ≤ d.k * d.n := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hm : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hU : d.U ≤ R := by unfold KCommodityData.N at hN; omega
  have heps : d.eps ≤ R := hv.eps_le.trans hU
  have hU2 : d.U ^ 2 ≤ cap := by
    have : d.U ^ 2 ≤ (R + sz + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    dsimp only [cap]; omega
  have hR_le : R + 10 ≤ cap := by
    have : (R + sz + 2) ≤ (R + sz + 2) ^ 2 := by nlinarith
    dsimp only [cap]; omega
  have hlen : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨d, hv⟩ : KCommodityInput))).length ≤ cap := by
    have h1 := kComm_encode_len_bound ⟨d, hv⟩
    rw [pow_zero, Nat.mul_one] at h1
    have h2 : sz + 1 ≤ (R + sz + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left 20 h2)
  refine WordMetric.metric_le ?_ hlen
  change WordMetric.Fits cap d.sections
  have hseclen : d.sections.length ≤ cap := by
    unfold KCommodityData.sections
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
    have : 2 + d.k + d.k ≤ cap := by
      have h1 : 2 + d.k + d.k ≤ 2 * (R + 2) := by omega
      have h2 : R + 2 ≤ R + sz + 2 := by omega
      have h3 : R + sz + 2 ≤ (R + sz + 2) ^ 2 := by nlinarith
      dsimp only [cap]; omega
    omega
  refine WordMetric.list hseclen fun sec hsec => ?_
  unfold KCommodityData.sections at hsec
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsec
  rcases hsec with ((rfl | rfl) | hdem) | hst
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
  · rw [List.mem_ofFn] at hdem; obtain ⟨i, rfl⟩ := hdem
    refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨v, rfl⟩ := hr
    refine WordMetric.list (by simp [NetData.signed]; omega) fun w hw => ?_
    simp only [NetData.signed, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hd := hv.demand_small i v
    rcases hw with rfl | rfl <;> exact WordMetric.nat (by omega)
  · rw [List.mem_ofFn] at hst; obtain ⟨i, rfl⟩ := hst
    refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
    refine WordMetric.list (by simp [NetData.signed]; omega) fun w hw => ?_
    simp only [NetData.signed, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hs := hv.start_small i e
    rcases hw with rfl | rfl <;> exact WordMetric.nat (by omega)

/-! ## 6. Exact flat-stream layout lemmas for `KCommodityData.sections` -/

theorem kCommHeader_getD (d : KCommodityData) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    s.getD 3 0 = d.n ∧ s.getD 4 0 = d.m ∧ s.getD 5 0 = d.k ∧
      s.getD 6 0 = d.U ∧ s.getD 7 0 = d.eps := by
  intro s
  have hs : s = d.sections.length ::
      (1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps ::
        (encodeSec (List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cap e]) ++
          ((List.ofFn fun i => List.ofFn fun v => NetData.signed (d.demand i v)).flatMap encodeSec ++
           (List.ofFn fun i => List.ofFn fun e => NetData.signed (d.start i e)).flatMap encodeSec))) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KCommodityData.sections, encodeSec, List.append_assoc]
  rw [hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem kCommEdge_getD (d : KCommodityData) (e : Fin d.m) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let o := 9 + 4 * e.val
    s.getD (o + 1) 0 = (d.tail e).val ∧
    s.getD (o + 2) 0 = (d.head e).val ∧
    s.getD (o + 3) 0 = d.cap e := by
  intro s o
  let edgeRows := (List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cap e']).flatMap
    (fun r => r.length :: r)
  have hs : s = d.sections.length :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps :: d.m ::
      (edgeRows ++
        ((List.ofFn fun i => List.ofFn fun v => NetData.signed (d.demand i v)).flatMap encodeSec ++
         (List.ofFn fun i => List.ofFn fun e' => NetData.signed (d.start i e')).flatMap encodeSec)) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KCommodityData.sections, encodeSec, edgeRows, List.append_assoc]
  have hlen : edgeRows.length = d.m * 4 :=
    flatMap_ofFn_uniform_length (w := 3) _ (fun _ => rfl)
  have hrow (j : ℕ) (hj : j < 3) :
      s.getD (9 + 4 * e.val + 1 + j) 0 = ([(d.tail e).val, (d.head e).val, d.cap e]).getD j 0 := by
    rw [hs]
    have hidx : 9 + 4 * e.val + 1 + j = (e.val * 4 + 1 + j) + 9 := by omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlt : e.val * 4 + 1 + j < edgeRows.length := by
      rw [hlen]; have := e.isLt
      have : e.val * 4 + 4 ≤ d.m * 4 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 4 (by omega)
      omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (w := 3) _ (fun _ => rfl) e j hj
  exact ⟨by simpa [o] using hrow 0 (by decide),
    by simpa [o] using hrow 1 (by decide),
    by simpa [o] using hrow 2 (by decide)⟩

theorem flatMap_ofFn_encodeSec_getD {k w : ℕ} (f : Fin k → List (List ℕ))
    (hw : ∀ i, (encodeSec (f i)).length = w) (i : Fin k) (off : ℕ) (hoff : off < w) :
    ((List.ofFn f).flatMap encodeSec).getD (i.val * w + off) 0 =
      (encodeSec (f i)).getD off 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hw 0]; exact hoff),
        ← List.getD_eq_getElem?_getD]
    | succ i' =>
      simp only [Fin.val_succ]
      have hge : (encodeSec (f 0)).length ≤ (i'.val + 1) * w + off := by
        rw [hw 0, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      have hsub : (i'.val + 1) * w + off - (encodeSec (f 0)).length = i'.val * w + off := by
        rw [hw 0, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun x => f x.succ) (fun x => hw x.succ) i'

theorem kCommDemand_getD (d : KCommodityData) (i : Fin d.k) (v : Fin d.n) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let o := 9 + 4 * d.m + i.val * (1 + 3 * d.n) + 1 + 3 * v.val
    s.getD (o + 1) 0 = (d.demand i v).toNat ∧
    s.getD (o + 2) 0 = (-d.demand i v).toNat := by
  intro s o
  let edgeRows := (List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cap e']).flatMap
    (fun r => r.length :: r)
  let demFlat := (List.ofFn fun i' : Fin d.k =>
    List.ofFn fun v' : Fin d.n => NetData.signed (d.demand i' v')).flatMap encodeSec
  let stFlat := (List.ofFn fun i' : Fin d.k =>
    List.ofFn fun e' : Fin d.m => NetData.signed (d.start i' e')).flatMap encodeSec
  have hs : s = d.sections.length :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps :: d.m ::
      (edgeRows ++ (demFlat ++ stFlat)) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KCommodityData.sections, encodeSec, edgeRows, demFlat, stFlat]
  have hlenE : edgeRows.length = d.m * 4 := flatMap_ofFn_uniform_length (w := 3) _ (fun _ => rfl)
  have hwD : ∀ i' : Fin d.k, (encodeSec (List.ofFn fun v' : Fin d.n =>
      NetData.signed (d.demand i' v'))).length = 1 + 3 * d.n := fun i' => by
    unfold encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    omega
  have hlenD : demFlat.length = d.k * (1 + 3 * d.n) := by
    dsimp only [demFlat]; rw [List.length_flatMap]
    have hmap : (List.ofFn fun i' : Fin d.k => List.ofFn fun v' : Fin d.n =>
        NetData.signed (d.demand i' v')).map (fun sec => (encodeSec sec).length) =
        List.replicate d.k (1 + 3 * d.n) := by
      apply List.ext_getElem; · simp
      · intro idx _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        exact hwD ⟨idx, by simpa using h2⟩
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hrow (j : ℕ) (hj : j < 2) :
      s.getD (9 + 4 * d.m + i.val * (1 + 3 * d.n) + 1 + 3 * v.val + 1 + j) 0 =
        (NetData.signed (d.demand i v)).getD j 0 := by
    rw [hs]
    set off := 1 + (v.val * 3 + 1 + j)
    have hoff_lt : off < 1 + 3 * d.n := by
      have := v.isLt
      have : v.val * 3 + 3 ≤ d.n * 3 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 3 (by omega)
      omega
    have hidx : 9 + 4 * d.m + i.val * (1 + 3 * d.n) + 1 + 3 * v.val + 1 + j =
        (d.m * 4 + (i.val * (1 + 3 * d.n) + off)) + 9 := by dsimp only [off]; omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hlenE, Nat.add_sub_cancel_left]
    have hltD : i.val * (1 + 3 * d.n) + off < demFlat.length := by
      rw [hlenD]; have := i.isLt
      have : (i.val + 1) * (1 + 3 * d.n) ≤ d.k * (1 + 3 * d.n) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [List.getElem?_append_left hltD, ← List.getD_eq_getElem?_getD]
    rw [flatMap_ofFn_encodeSec_getD _ hwD i off hoff_lt]
    dsimp only [encodeSec, off]
    rw [show 1 + (v.val * 3 + 1 + j) = (v.val * 3 + 1 + j) + 1 by omega,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) v j hj
  exact ⟨by simpa [o, NetData.signed] using hrow 0 (by decide),
    by simpa [o, NetData.signed] using hrow 1 (by decide)⟩

theorem kCommStart_getD (d : KCommodityData) (i : Fin d.k) (e : Fin d.m) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let o := 9 + 4 * d.m + d.k * (1 + 3 * d.n) + i.val * (1 + 3 * d.m) + 1 + 3 * e.val
    s.getD (o + 1) 0 = (d.start i e).toNat ∧
    s.getD (o + 2) 0 = (-d.start i e).toNat := by
  intro s o
  let edgeRows := (List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cap e']).flatMap
    (fun r => r.length :: r)
  let demFlat := (List.ofFn fun i' : Fin d.k =>
    List.ofFn fun v' : Fin d.n => NetData.signed (d.demand i' v')).flatMap encodeSec
  let stFlat := (List.ofFn fun i' : Fin d.k =>
    List.ofFn fun e' : Fin d.m => NetData.signed (d.start i' e')).flatMap encodeSec
  have hs : s = d.sections.length :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps :: d.m ::
      (edgeRows ++ (demFlat ++ stFlat)) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KCommodityData.sections, encodeSec, edgeRows, demFlat, stFlat]
  have hlenE : edgeRows.length = d.m * 4 := flatMap_ofFn_uniform_length (w := 3) _ (fun _ => rfl)
  have hwD : ∀ i' : Fin d.k, (encodeSec (List.ofFn fun v' : Fin d.n =>
      NetData.signed (d.demand i' v'))).length = 1 + 3 * d.n := fun i' => by
    unfold encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    omega
  have hlenD : demFlat.length = d.k * (1 + 3 * d.n) := by
    dsimp only [demFlat]; rw [List.length_flatMap]
    have hmap : (List.ofFn fun i' : Fin d.k => List.ofFn fun v' : Fin d.n =>
        NetData.signed (d.demand i' v')).map (fun sec => (encodeSec sec).length) =
        List.replicate d.k (1 + 3 * d.n) := by
      apply List.ext_getElem; · simp
      · intro idx _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        exact hwD ⟨idx, by simpa using h2⟩
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hwS : ∀ i' : Fin d.k, (encodeSec (List.ofFn fun e' : Fin d.m =>
      NetData.signed (d.start i' e'))).length = 1 + 3 * d.m := fun i' => by
    unfold encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    omega
  have hrow (j : ℕ) (hj : j < 2) :
      s.getD (9 + 4 * d.m + d.k * (1 + 3 * d.n) + i.val * (1 + 3 * d.m) + 1 + 3 * e.val + 1 + j) 0 =
        (NetData.signed (d.start i e)).getD j 0 := by
    rw [hs]
    set off := 1 + (e.val * 3 + 1 + j)
    have hoff_lt : off < 1 + 3 * d.m := by
      have := e.isLt
      have : e.val * 3 + 3 ≤ d.m * 3 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 3 (by omega)
      omega
    have hidx : 9 + 4 * d.m + d.k * (1 + 3 * d.n) + i.val * (1 + 3 * d.m) + 1 + 3 * e.val + 1 + j =
        (d.m * 4 + (d.k * (1 + 3 * d.n) + (i.val * (1 + 3 * d.m) + off))) + 9 := by
      dsimp only [off]; omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hlenE, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by omega), hlenD, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
    rw [flatMap_ofFn_encodeSec_getD _ hwS i off hoff_lt]
    dsimp only [encodeSec, off]
    rw [show 1 + (e.val * 3 + 1 + j) = (e.val * 3 + 1 + j) + 1 by omega,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) e j hj
  exact ⟨by simpa [o, NetData.signed] using hrow 0 (by decide),
    by simpa [o, NetData.signed] using hrow 1 (by decide)⟩

end BlockFlow.Word.Applications.Multi
