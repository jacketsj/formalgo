import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Applications.Power.Curvature

/-!
# WP7a: `T-lin` and `T-quad` via `CoreProvider (EdgeInput p) CircuitStore`

Instantiates `CoreProvider (EdgeInput p) CircuitStore` uniformly for `p ∈ {1, 2}`:
- `J = K = m`, `group = id`, `block = id`, `coeff e = U` (always `≥ 1`, even when `weight e = 0`,
  so `(coeff e : ℝ) / U = 1` and `load f e = f e - lower e`);
- 3-gate circuit (`p = 1`) or 4-gate circuit (`p = 2`) per edge computing `((w_e / U) * z_e)^p`,
  with `Q = p + 2 ≤ 4`, `W₀ = 2 * clog 2 U + 1`, and curvature `L = p` via `Power.curvature`;
- `O(n + m + 1)` direct-indexed front `VerifiedRegion` producing `(ParsedCore, CircuitStore)`;
- Derives `tLin : TLin a` and `tQuad : TQuad a` from `tCore` + `acceptsCompare_of_acceptsDual`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Per-edge 3-gate (`p = 1`) and 4-gate (`p = 2`) circuits -/

private noncomputable def linDAG (U w : ℕ) : Circuit.DAG 1 3 :=
  ((Circuit.DAG.empty.snoc (.input ⟨0, by decide⟩)).snoc
    (.constant ((w : ℝ) / U) (by positivity))).snoc
    (.mul ⟨1, by decide⟩ ⟨0, by decide⟩)

private noncomputable def quadDAG (U w : ℕ) : Circuit.DAG 1 4 :=
  (linDAG U w).snoc (.mul ⟨2, by decide⟩ ⟨2, by decide⟩)

/-- Local 1-input circuit computing `((w / U) * z 0) ^ p` for `p ∈ {1, 2}`. -/
noncomputable def edgeCircuit (p U w : ℕ) : Circuit 1 :=
  if p = 1 then
    ⟨3, linDAG U w, ⟨2, by decide⟩⟩
  else
    ⟨4, quadDAG U w, ⟨3, by decide⟩⟩

theorem edgeCircuit_size (p U w : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (edgeCircuit p U w).size = p + 2 := by
  unfold edgeCircuit
  split_ifs with h
  · subst h; rfl
  · have : p = 2 := by omega
    subst this; rfl

theorem edgeCircuit_out (p U w : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (edgeCircuit p U w).out.val = p + 1 := by
  unfold edgeCircuit
  split_ifs with h
  · subst h; rfl
  · have : p = 2 := by omega
    subst this; rfl

theorem edgeCircuit_cost (p U w : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (z : Fin 1 → ℝ) :
    (edgeCircuit p U w).cost z = ((w : ℝ) / U * z 0) ^ p := by
  unfold edgeCircuit Circuit.cost
  split_ifs with h
  · subst h
    simp [linDAG, Circuit.DAG.values, Circuit.Gate.eval, pow_one]
  · have hp : p = 2 := by omega
    subst hp
    simp [quadDAG, linDAG, Circuit.DAG.values, Circuit.Gate.eval, sq]

theorem edgeCircuit_safe (p U w : ℕ) : (edgeCircuit p U w).SafeAtZero := by
  by_cases h : p = 1
  · unfold Circuit.SafeAtZero edgeCircuit
    rw [if_pos h]
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
  · unfold Circuit.SafeAtZero edgeCircuit
    rw [if_neg h]
    exact ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem linDAG_degrees (U w : ℕ) (i : Fin 3) : (linDAG U w).degrees[i.val] ≤ 3 := by
  fin_cases i <;>
    simp [linDAG, Circuit.DAG.degrees, Circuit.Gate.degree]

private theorem quadDAG_degrees (U w : ℕ) (i : Fin 4) : (quadDAG U w).degrees[i.val] ≤ 4 := by
  fin_cases i <;>
    simp [quadDAG, linDAG, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem edgeCircuit_degrees (p U w : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (i : Fin (edgeCircuit p U w).size) :
    (edgeCircuit p U w).dag.degrees[i.val] ≤ p + 2 := by
  unfold edgeCircuit at i ⊢
  split_ifs with h
  · subst h
    exact linDAG_degrees U w i
  · have hp : p = 2 := by omega
    subst hp
    exact quadDAG_degrees U w i

/-- Explicit `RatRow` list for one edge circuit. -/
def edgeRatRows (p U w : ℕ) : List Rational.RatRow :=
  if p = 1 then
    [(0, 0, 0, ((0, 0), 0)),
     (1, 0, 0, ((w, 0), U)),
     (3, 1, 0, ((0, 0), 0))]
  else
    [(0, 0, 0, ((0, 0), 0)),
     (1, 0, 0, ((w, 0), U)),
     (3, 1, 0, ((0, 0), 0)),
     (3, 2, 2, ((0, 0), 0))]

theorem edgeRatRows_length (p U w : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (edgeRatRows p U w).length = p + 2 := by
  by_cases h : p = 1
  · subst h; rfl
  · have hp : p = 2 := by omega
    subst hp; rfl

theorem edgeRatRows_rep (p U w : ℕ) (hw : w ≤ U ^ 2) :
    Rational.RowsRep (2 * Nat.clog 2 U + 1) (edgeCircuit p U w).dag (edgeRatRows p U w) := by
  have hfit0 : SignedRatio.Fits ((0, 0), 0) (2 * Nat.clog 2 U + 1) := ratio_fits_zero _
  have hfitw : SignedRatio.Fits ((w, 0), U) (2 * Nat.clog 2 U + 1) := ratio_fits_grid w U hw
  have hlin : Rational.RowsRep (2 * Nat.clog 2 U + 1) (linDAG U w)
      [(0, 0, 0, ((0, 0), 0)), (1, 0, 0, ((w, 0), U)), (3, 1, 0, ((0, 0), 0))] := by
    have h1 := Rational.RowsRep.snoc Rational.RowsRep.nil
      (g := Circuit.Gate.input (J := 1) ⟨0, by decide⟩)
      (r := (0, 0, 0, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩
    have h2 := Rational.RowsRep.snoc h1
      (g := Circuit.Gate.constant (J := 1) ((w : ℝ) / U) (by positivity))
      (r := (1, 0, 0, ((w, 0), U))) ⟨hfitw, rfl, rfl, rfl, ratio_model_grid w U⟩
    exact Rational.RowsRep.snoc h2
      (g := Circuit.Gate.mul (J := 1) ⟨1, by decide⟩ ⟨0, by decide⟩)
      (r := (3, 1, 0, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩
  by_cases h : p = 1
  · unfold edgeCircuit edgeRatRows
    rw [if_pos h, if_pos h]
    exact hlin
  · unfold edgeCircuit edgeRatRows
    rw [if_neg h, if_neg h]
    exact Rational.RowsRep.snoc hlin
      (g := Circuit.Gate.mul (J := 1) ⟨2, by decide⟩ ⟨2, by decide⟩)
      (r := (3, 2, 2, ((0, 0), 0))) ⟨hfit0, rfl, rfl, rfl⟩

/-! ## 2. Singleton block helpers (`block = id`) -/

theorem members_id (m : ℕ) (e : Fin m) : members (id : Fin m → Fin m) e = {e} := by
  ext j
  simp [members]

theorem members_id_card (m : ℕ) (e : Fin m) : (members (id : Fin m → Fin m) e).card = 1 := by
  rw [members_id, Finset.card_singleton]

theorem member_id (m : ℕ) (e : Fin m) (t : Fin (members (id : Fin m → Fin m) e).card) :
    member (id : Fin m → Fin m) e t = e := by
  have hmem : member (id : Fin m → Fin m) e t ∈ members (id : Fin m → Fin m) e :=
    Finset.orderEmbOfFin_mem (members (id : Fin m → Fin m) e) rfl t
  rw [members_id, Finset.mem_singleton] at hmem
  exact hmem

theorem blockArity_id (m : ℕ) : blockArity (id : Fin m → Fin m) = 1 := by
  unfold blockArity
  apply le_antisymm
  · refine max_le le_rfl (Finset.sup_le fun e _ => ?_)
    rw [members_id_card]
  · exact le_max_left 1 _

/-! ## 3. `CircuitBlocks`, `CircuitStore`, and `CoreInstance` for `EdgeInput p` -/

noncomputable def edgeCircuitBlocks (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : EdgeInput p) :
    CircuitBlocks where
  K := x.1.m
  width := fun _ => 1
  circuit := fun e => edgeCircuit p x.1.U (x.1.weight e)
  safe := fun e => edgeCircuit_safe p x.1.U (x.1.weight e)
  Q := p + 2
  one_le := by omega
  size_le := fun e => le_of_eq (edgeCircuit_size p x.1.U (x.1.weight e) hp1 hp2)
  degree_le := fun e i => edgeCircuit_degrees p x.1.U (x.1.weight e) hp1 hp2 i

def edgeStore (p : ℕ) (x : EdgeInput p) : CircuitStore :=
  (p + 2,
   List.ofFn fun e : Fin x.1.m => (e.val * (p + 2), p + 2, p + 1),
   (List.ofFn fun e : Fin x.1.m => edgeRatRows p x.1.U (x.1.weight e)).flatten)

theorem edgeStore_encodes (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : EdgeInput p) :
    (edgeStore p x).Encodes (edgeCircuitBlocks p hp1 hp2 x) (2 * Nat.clog 2 x.1.U + 1) := by
  refine ⟨rfl, by simp [edgeStore, edgeCircuitBlocks], fun e => ?_⟩
  refine ⟨e.val * (p + 2), ?_, ?_⟩
  · simp [edgeStore, edgeCircuitBlocks, List.getD_eq_getElem?_getD,
      edgeCircuit_size p _ _ hp1 hp2, edgeCircuit_out p _ _ hp1 hp2]
  · have hlen (i : Fin x.1.m) : (edgeRatRows p x.1.U (x.1.weight i)).length = p + 2 :=
      edgeRatRows_length p _ _ hp1 hp2
    have hdrop_take : ∀ {k : ℕ} (f : Fin k → List Rational.RatRow) (stride : ℕ)
        (hf : ∀ i, (f i).length = stride) (i : Fin k),
        ((List.ofFn f).flatten.drop (i.val * stride)).take stride = f i := by
      intro k f stride hf i
      induction k with
      | zero => exact Fin.elim0 i
      | succ k ih =>
        rw [List.ofFn_succ, List.flatten_cons]
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
          rw [List.take_left' (hf 0)]
        | succ i' =>
          simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]
          have hle : (f 0).length ≤ i'.val * stride + stride := by rw [hf 0]; omega
          rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append, hf 0,
            show i'.val * stride + stride - stride = i'.val * stride by omega]
          exact ih (fun j => f j.succ) (fun j => hf j.succ) i'
    have hslice := hdrop_take
      (fun i : Fin x.1.m => edgeRatRows p x.1.U (x.1.weight i)) (p + 2) hlen e
    have hsz : (edgeCircuit p x.1.U (x.1.weight e)).size = p + 2 :=
      edgeCircuit_size p _ _ hp1 hp2
    change Rational.RowsRep _ (edgeCircuit p x.1.U (x.1.weight e)).dag
      (((List.ofFn fun i : Fin x.1.m =>
        edgeRatRows p x.1.U (x.1.weight i)).flatten.drop (e.val * (p + 2))).take
        (edgeCircuit p x.1.U (x.1.weight e)).size)
    have hslice' :
        (((List.ofFn fun i : Fin x.1.m =>
          edgeRatRows p x.1.U (x.1.weight i)).flatten.drop (e.val * (p + 2))).take
          (edgeCircuit p x.1.U (x.1.weight e)).size) =
        edgeRatRows p x.1.U (x.1.weight e) := by
      rw [hsz]; exact hslice
    rw [hslice']
    exact edgeRatRows_rep p x.1.U (x.1.weight e) (x.2.weight_le e)

private noncomputable def edgeRowWeight (d : EdgeData) (e : Fin d.m) : Fin d.m → ℝ :=
  fun j => if j = e then (d.weight e : ℝ) / d.U else 0

private theorem edgeRowWeight_nonneg (d : EdgeData) (e j : Fin d.m) :
    0 ≤ edgeRowWeight d e j := by
  unfold edgeRowWeight; split_ifs <;> positivity

private theorem edgeCost_eq_power (p : ℕ) (d : EdgeData) (e : Fin d.m) (u : Fin d.m → ℝ) :
    ((d.weight e : ℝ) / d.U * u e) ^ p = Power.cost (edgeRowWeight d e) p u := by
  unfold Power.cost edgeRowWeight
  simp [ite_mul]

/-- The `CoreInstance CircuitStore` for `x : EdgeInput p` (`p ∈ {1, 2}`). -/
noncomputable def edgeCoreInstance (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (A : ℕ) (x : EdgeInput p) :
    CoreInstance CircuitStore :=
  let d := x.1
  let hv := x.2
  have hU1 : 1 ≤ d.U := hv.net.eps_pos.trans hv.net.eps_le
  have hU_le : d.U ≤ d.U ^ 2 := by nlinarith
  have hU_ne : (d.U : ℝ) ≠ 0 := hv.net.U_pos.ne'
  let costFn : Fin d.m → (Fin d.m → ℝ) → ℝ :=
    fun e u => ((d.weight e : ℝ) / d.U * u e) ^ p
  have hlocal : ∀ B u v, (∀ j, (id : Fin d.m → Fin d.m) j = B → u j = v j) →
      costFn B u = costFn B v := fun B u v h => by
    dsimp only [costFn]; rw [h B rfl]
  have hnonneg : ∀ B u, u ∈ BlockFlow.Nonneg d.m → 0 ≤ costFn B u := fun B u hu => by
    change 0 ≤ ((d.weight B : ℝ) / d.U * u B) ^ p
    rw [edgeCost_eq_power]
    exact Power.nonneg _ p (edgeRowWeight_nonneg d B) hu
  have hconvex : ∀ B, ConvexOn ℝ (BlockFlow.Nonneg d.m) (costFn B) := fun B => by
    have heq : costFn B = Power.cost (edgeRowWeight d B) p :=
      funext fun u => edgeCost_eq_power p d B u
    rw [heq]
    exact Power.convex _ p (edgeRowWeight_nonneg d B)
  have hcont : ∀ B, ContinuousOn (costFn B) (BlockFlow.Nonneg d.m) := fun B => by
    have heq : costFn B = Power.cost (edgeRowWeight d B) p :=
      funext fun u => edgeCost_eq_power p d B u
    rw [heq]
    exact (Power.continuous_cost _ p).continuousOn
  { net := d.toNetData
    valid := hv.net
    J := d.m
    K := d.m
    group := id
    onto := Function.surjective_id
    coeff := fun _ => d.U
    coeff_pos := fun _ => hU1
    coeff_le := fun _ => hU_le
    block := id
    cost := costFn
    cost_local := hlocal
    cost_nonneg := hnonneg
    cost_convex := hconvex
    cost_continuous := hcont
    Lnum := p
    Lden := 1
    Lden_pos := Nat.one_pos
    Lden_le := by nlinarith
    L_one_le := hp1
    smooth := by
      refine ⟨by simp; exact_mod_cast hp1, fun B => ?_⟩
      simp only [Nat.cast_one, div_one]
      have heq : costFn B = Power.cost (edgeRowWeight d B) p :=
        funext fun u => edgeCost_eq_power p d B u
      change Gen.Curvature.CurvatureBound (p : ℝ) (costFn B)
      rw [heq]
      exact Power.curvature (edgeRowWeight d B) p (edgeRowWeight_nonneg d B) hp1
    start_cost := by
      have hobj : (d.toNetData.problem hv.net ⟨id, Function.surjective_id,
          fun _ => (d.U : ℝ) / d.U, fun _ => div_pos (by exact_mod_cast hU1) hv.net.U_pos, id⟩
          costFn hlocal hnonneg hconvex hcont).objective d.startFlow =
          d.shifted p d.startFlow := by
        unfold BlockInstance.objective BlockInstance.load EdgeData.shifted
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [costFn, NetData.problem]
        simp [Finset.filter_eq', div_self hU_ne]
      rw [hobj]
      exact hv.start_cost
    family := (edgeCircuitBlocks p hp1 hp2 x).family
    view :=
      { count := rfl
        member := fun B _ => B
        injective := fun _ a b _ => Fin.ext (by
          have ha : a.val < 1 := a.isLt
          have hb : b.val < 1 := b.isLt
          omega)
        covers := fun B j => ⟨fun h => ⟨⟨0, Nat.one_pos⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        cost := fun B z => (edgeCircuit_cost p d.U (d.weight B) hp1 hp2 (fun _ => z B)).symm }
    view_asc := fun B => by
      have hcard : (members (id : Fin d.m → Fin d.m) B).card = 1 := members_id_card d.m B
      apply List.ext_getElem
      · simp [hcard, edgeCircuitBlocks, CircuitBlocks.family]
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        have hi1 : i < 1 := by simpa [edgeCircuitBlocks, CircuitBlocks.family] using h1
        have hm := member_id d.m B ⟨i, by rw [hcard]; exact hi1⟩
        change B.val = (member (id : Fin d.m → Fin d.m) B ⟨i, _⟩).val
        rw [hm]
    store := edgeStore p x
    κ := 512 * ((p + 2 : ℕ) : ℝ) ^ 4
    W₀ := 2 * Nat.clog 2 d.U + 1
    Tbase := p + 4
    queryWork := circuitWorkTight A (p + 2) 1 (p + 2)
    queryExp := circuitExponent (p + 2) }

theorem edgeCoreInstance_objective (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (A : ℕ)
    (x : EdgeInput p) (f : Fin x.1.m → ℝ) :
    (edgeCoreInstance p hp1 hp2 A x).inst.objective f = x.1.shifted p f := by
  have hU_ne : (x.1.U : ℝ) ≠ 0 := x.2.net.U_pos.ne'
  unfold CoreInstance.inst CoreInstance.partition edgeCoreInstance BlockInstance.objective
    BlockInstance.load EdgeData.shifted
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [NetData.problem]
  simp [Finset.filter_eq', div_self hU_ne]

/-! ## 4. Compiled `O(n + m + 1)` front codec for `EdgeInput p` (single-owner stream) -/

/-- Entry `e` of the `EdgeInput p` block directory, taking `(p, m)` as input. -/
def edgeDirEntry (x : ℕ × ℕ) (e : ℕ) : ℕ × ℕ × ℕ :=
  (e * (x.1 + 2), x.1 + 2, x.1 + 1)

private def edgeDirKeepFn (z : (ℕ × ℕ) × ℕ) : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) :=
  (z, edgeDirEntry z.1 z.2)

private noncomputable def edgeDirKeepRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × ℕ => (z, edgeDirEntry z.1 z.2)) :=
  (verified_action(edgeDirKeepFn)).congr (fun _ => rfl)

private noncomputable def edgeDirKeepTree :
    InvariantProgram edgeDirKeepRegion.plan.kernel := .infer _

private noncomputable def edgeDirKeepBound :
    OutputBound (fun z : (ℕ × ℕ) × ℕ => (z, edgeDirEntry z.1 z.2)) :=
  Classical.choice
    (edgeDirKeepRegion.code.outputBound (ht := edgeDirKeepRegion.growth)
      edgeDirKeepRegion.plan.correct)

private noncomputable def edgeDirPlan :
    Algorithm (fun x : ℕ × ℕ => (x, (List.range x.2).map (edgeDirEntry x))) :=
  OwnedTabulate.plan edgeDirEntry edgeDirKeepRegion.plan (fun x => x.2)

private instance : Growth edgeDirPlan.cost := by
  letI := edgeDirKeepRegion.growth
  change Growth (fun x : ℕ × ℕ =>
    x.2 + 1 + OwnedTabulate.traverseWork edgeDirEntry edgeDirKeepRegion.plan (fun x => x.2) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def edgeDirTree : InvariantProgram edgeDirPlan.kernel :=
  OwnedTabulate.tree edgeDirEntry edgeDirKeepRegion.plan (fun x => x.2)
    edgeDirKeepRegion.code edgeDirKeepTree edgeDirKeepBound

private noncomputable def edgeDirRegion :
    VerifiedRegion (fun x : ℕ × ℕ => (x, (List.range x.2).map (edgeDirEntry x))) :=
  VerifiedRegion.ofPlan edgeDirPlan (compile_invariant_region(edgeDirTree))

/-- Entry `idx` of the flattened `EdgeInput p` gate-row table (`idx < (p + 2) * m`).
Input: `(stream, p, n, m, U)`. -/
def edgeRowEntry (x : List ℕ × ℕ × ℕ × ℕ × ℕ) (idx : ℕ) : Rational.RatRow :=
  let s := x.1
  let p := x.2.1
  let n := x.2.2.1
  let m := x.2.2.2.1
  let U := x.2.2.2.2
  let stride := p + 2
  let e := idx / stride
  let r := idx - e * stride
  let wBase := 10 + 9 * m + 3 * n
  let w := s.getD (wBase + 2 + 2 * e) 0
  if r = 0 then (0, 0, 0, ((0, 0), 0))
  else if r = 1 then (1, 0, 0, ((w, 0), U))
  else if r = 2 then (3, 1, 0, ((0, 0), 0))
  else (3, 2, 2, ((0, 0), 0))

private def edgeRowKeepFn (z : (List ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :
    ((List ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × Rational.RatRow :=
  (z, edgeRowEntry z.1 z.2)

private noncomputable def edgeRowKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => (z, edgeRowEntry z.1 z.2)) :=
  (verified_action(edgeRowKeepFn)).congr (fun _ => rfl)

private noncomputable def edgeRowKeepTree :
    InvariantProgram edgeRowKeepRegion.plan.kernel := .infer _

private noncomputable def edgeRowKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => (z, edgeRowEntry z.1 z.2)) :=
  Classical.choice
    (edgeRowKeepRegion.code.outputBound (ht := edgeRowKeepRegion.growth)
      edgeRowKeepRegion.plan.correct)

private noncomputable def edgeRowTablePlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      (x, (List.range ((x.2.1 + 2) * x.2.2.2.1)).map (edgeRowEntry x))) :=
  OwnedTabulate.plan edgeRowEntry edgeRowKeepRegion.plan (fun x => (x.2.1 + 2) * x.2.2.2.1)

private instance : Growth edgeRowTablePlan.cost := by
  letI := edgeRowKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (x.2.1 + 2) * x.2.2.2.1 + 1 +
      OwnedTabulate.traverseWork edgeRowEntry edgeRowKeepRegion.plan
        (fun x => (x.2.1 + 2) * x.2.2.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def edgeRowTableTree : InvariantProgram edgeRowTablePlan.kernel :=
  OwnedTabulate.tree edgeRowEntry edgeRowKeepRegion.plan (fun x => (x.2.1 + 2) * x.2.2.2.1)
    edgeRowKeepRegion.code edgeRowKeepTree edgeRowKeepBound

private noncomputable def edgeRowTableRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      (x, (List.range ((x.2.1 + 2) * x.2.2.2.1)).map (edgeRowEntry x))) :=
  VerifiedRegion.ofPlan edgeRowTablePlan (compile_invariant_region(edgeRowTableTree))

private def idBlockEntry (_ : ℕ) (i : ℕ) : ℕ := i
private def idBlockKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × ℕ := (z, z.2)
private noncomputable def idBlockKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, idBlockEntry z.1 z.2)) :=
  (verified_action(idBlockKeepFn)).congr (fun _ => rfl)
private noncomputable def idBlockKeepTree :
    InvariantProgram idBlockKeepRegion.plan.kernel := .infer _
private noncomputable def idBlockKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, idBlockEntry z.1 z.2)) :=
  Classical.choice
    (idBlockKeepRegion.code.outputBound (ht := idBlockKeepRegion.growth)
      idBlockKeepRegion.plan.correct)
private noncomputable def idBlockPlan :
    Algorithm (fun m : ℕ => (m, (List.range m).map (idBlockEntry m))) :=
  OwnedTabulate.plan idBlockEntry idBlockKeepRegion.plan (fun m => m)
private instance : Growth idBlockPlan.cost := by
  letI := idBlockKeepRegion.growth
  change Growth (fun m : ℕ =>
    m + 1 + OwnedTabulate.traverseWork idBlockEntry idBlockKeepRegion.plan (fun m => m) m)
  unfold OwnedTabulate.traverseWork
  infer_instance
private noncomputable def idBlockTree : InvariantProgram idBlockPlan.kernel :=
  OwnedTabulate.tree idBlockEntry idBlockKeepRegion.plan (fun m => m)
    idBlockKeepRegion.code idBlockKeepTree idBlockKeepBound
private noncomputable def idBlockRegion :
    VerifiedRegion (fun m : ℕ => (m, (List.range m).map (idBlockEntry m))) :=
  VerifiedRegion.ofPlan idBlockPlan (compile_invariant_region(idBlockTree))

/-- Front codec for `EdgeInput p`: parses `(p, (Code.encode d.sections, tapeLen))` into
`(ParsedCore, CircuitStore)`. -/
def edgeFrontWithP (z : ℕ × List ℕ × ℕ) : ParsedCore × CircuitStore :=
  let p := z.1
  let s := z.2.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  let Rpub := 2 * (2 + n + m + U)
  let edges := edgeListId (s, m, U)
  let demands := demandList (s, n, m)
  let rows := (List.range ((p + 2) * m)).map (edgeRowEntry (s, p, n, m, U))
  let blocks := (List.range m).map (idBlockEntry m)
  let dir := (List.range m).map (edgeDirEntry (p, m))
  ((((n, m, m, m), (U, eps, delta)), (p, 1), (Rpub, 1, p + 4), edges, demands, blocks),
   (p + 2, dir, rows))

def edgeFront (p : ℕ) (inp : List ℕ × ℕ) : ParsedCore × CircuitStore :=
  edgeFrontWithP (p, inp)

private abbrev EdgeHdr := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def edgeFrontOpen (z : ℕ × List ℕ × ℕ) : (List ℕ × ℕ × ℕ) × EdgeHdr :=
  let p := z.1
  let s := z.2.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  ((s, m, U), (p, n, m, U, eps, delta))

private def edgeFrontToDem (z : ((List ℕ × ℕ × ℕ) × List ParsedEdge) × EdgeHdr) :
    (List ℕ × ℕ × ℕ) × (List ParsedEdge × EdgeHdr) :=
  ((z.1.1.1, z.2.2.1, z.2.2.2.1), (z.1.2, z.2))

private def edgeFrontToRows
    (z : ((List ℕ × ℕ × ℕ) × List Parts) × (List ParsedEdge × EdgeHdr)) :
    (List ℕ × ℕ × ℕ × ℕ × ℕ) × (List Parts × List ParsedEdge × EdgeHdr) :=
  let h := z.2.2
  ((z.1.1.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1), (z.1.2, z.2.1, h))

private def edgeFrontToBlk
    (z : ((List ℕ × ℕ × ℕ × ℕ × ℕ) × List Rational.RatRow) ×
      (List Parts × List ParsedEdge × EdgeHdr)) :
    ℕ × (List Rational.RatRow × List Parts × List ParsedEdge × EdgeHdr) :=
  (z.2.2.2.2.2.1, (z.1.2, z.2))

private def edgeFrontToDir
    (z : (ℕ × List ℕ) × (List Rational.RatRow × List Parts × List ParsedEdge × EdgeHdr)) :
    (ℕ × ℕ) × (List ℕ × List Rational.RatRow × List Parts × List ParsedEdge × EdgeHdr) :=
  ((z.2.2.2.2.1, z.1.1), (z.1.2, z.2))

private def edgeFrontClose
    (z : ((ℕ × ℕ) × List (ℕ × ℕ × ℕ)) ×
      (List ℕ × List Rational.RatRow × List Parts × List ParsedEdge × EdgeHdr)) :
    ParsedCore × CircuitStore :=
  let h := z.2.2.2.2.2
  let p := h.1
  let n := h.2.1
  let m := h.2.2.1
  let U := h.2.2.2.1
  let eps := h.2.2.2.2.1
  let delta := h.2.2.2.2.2
  ((((n, m, m, m), (U, eps, delta)), (p, 1), (2 * (2 + n + m + U), 1, p + 4),
    z.2.2.2.2.1, z.2.2.2.1, z.2.1),
   (p + 2, z.1.2, z.2.2.1))

/-- Compiled `O(n + m + 1)` front `VerifiedRegion` parameterized by `p` in the input tuple. -/
noncomputable def edgeFrontWithPRegion : VerifiedRegion edgeFrontWithP :=
  ((((((((((verified_action(edgeFrontOpen)).thenDo
    (edgeListIdRegion.first _)).thenDo
    (verified_action(edgeFrontToDem))).thenDo
    (demandListRegion.first _)).thenDo
    (verified_action(edgeFrontToRows))).thenDo
    (edgeRowTableRegion.first _)).thenDo
    (verified_action(edgeFrontToBlk))).thenDo
    (idBlockRegion.first _)).thenDo
    (verified_action(edgeFrontToDir))).thenDo
    (edgeDirRegion.first _)).thenDo
    (verified_action(edgeFrontClose)) |>.congr (fun _ => rfl)

private def tagOne (inp : List ℕ × ℕ) : ℕ × List ℕ × ℕ := (1, inp)
private def tagTwo (inp : List ℕ × ℕ) : ℕ × List ℕ × ℕ := (2, inp)

noncomputable def edgeFront1Region : VerifiedRegion (edgeFront 1) :=
  ((verified_action(tagOne)).thenDo edgeFrontWithPRegion).congr (fun _ => rfl)

noncomputable def edgeFront2Region : VerifiedRegion (edgeFront 2) :=
  ((verified_action(tagTwo)).thenDo edgeFrontWithPRegion).congr (fun _ => rfl)

theorem edgeFrontWithPRegion_cost (p : ℕ) (inp : List ℕ × ℕ) :
    let n := inp.1.getD 3 0
    let m := inp.1.getD 4 0
    edgeFrontWithPRegion.plan.cost (p, inp) =
      6 * m + 4 + (6 * n + 4) + (6 * ((p + 2) * m) + 4) + (6 * m + 4) + (6 * m + 4) + 6 := by
  intro n m
  have h1 := edgeListIdRegion_cost (inp.1, m, inp.1.getD 5 0)
  have h2 := demandListRegion_cost (inp.1, n, m)
  have h3 : edgeRowTableRegion.plan.cost (inp.1, p, n, m, inp.1.getD 5 0) =
      6 * ((p + 2) * m) + 4 :=
    ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ × ℕ × ℕ => (x.2.1 + 2) * x.2.2.2.1)
      edgeRowEntry edgeRowKeepRegion.plan (fun _ => rfl) (inp.1, p, n, m, inp.1.getD 5 0)
  have h4 : idBlockRegion.plan.cost m = 6 * m + 4 :=
    ownedTabulate_action_cost (fun m : ℕ => m) idBlockEntry idBlockKeepRegion.plan (fun _ => rfl) m
  have h5 : edgeDirRegion.plan.cost (p, m) = 6 * m + 4 :=
    ownedTabulate_action_cost (fun x : ℕ × ℕ => x.2) edgeDirEntry edgeDirKeepRegion.plan
      (fun _ => rfl) (p, m)
  change ((((((((((1 + edgeListIdRegion.plan.cost (inp.1, m, inp.1.getD 5 0)) + 1) +
      demandListRegion.plan.cost (inp.1, n, m)) + 1) +
      edgeRowTableRegion.plan.cost (inp.1, p, n, m, inp.1.getD 5 0)) + 1) +
      idBlockRegion.plan.cost m) + 1) +
      edgeDirRegion.plan.cost (p, m)) + 1) = _
  rw [h1, h2, h3, h4, h5]
  dsimp only
  omega

theorem edgeWeight_getD (d : EdgeData) (e : Fin d.m) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).getD (10 + 9 * d.m + 3 * d.n + 2 + 2 * e.val) 0 =
      d.weight e := by
  have hidx : 10 + 9 * d.m + 3 * d.n + 2 + 2 * e.val =
      netEnd d.n d.m + (1 + (e.val * 2 + 1 + 0)) := by
    unfold netEnd; omega
  unfold EdgeData.sections
  rw [hidx, netSections_extra_getD]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec]
  rw [show 1 + (e.val * 2 + 1 + 0) = (e.val * 2 + 1 + 0) + 1 by omega,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
  have h := flatMap_ofFn_uniform_getD (fun i : Fin d.m => [d.weight i])
    (fun _ => rfl) e 0 (by decide)
  simpa using h

theorem edgeFront_eq (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (A : ℕ)
    (x : EdgeInput p) (tapeLen : ℕ) :
    edgeFront p (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) =
      ((edgeCoreInstance p hp1 hp2 A x).toParsed (PublicInput.R x),
        (edgeCoreInstance p hp1 hp2 A x).store) := by
  let d := x.1
  let s := Formalgo.Code.encode (Value := ℕ) d.sections
  have hhdr := netHeader_getD d.toNetData [List.ofFn fun e => [d.weight e]]
  change s.getD 3 0 = d.n ∧ s.getD 4 0 = d.m ∧ s.getD 5 0 = d.U ∧
    s.getD 6 0 = d.eps ∧ s.getD 7 0 = d.delta at hhdr
  obtain ⟨hn, hm, hU, heps, hdel⟩ := hhdr
  have hedges := edgeListId_eq d.toNetData [List.ofFn fun e => [d.weight e]]
  have hdem := demandList_eq d.toNetData [List.ofFn fun e => [d.weight e]]
  have hblks : (List.range d.m).map (idBlockEntry d.m) = List.ofFn fun e : Fin d.m => e.val := by
    apply List.ext_getElem <;> simp [idBlockEntry]
  have hdir : (List.range d.m).map (edgeDirEntry (p, d.m)) =
      List.ofFn fun e : Fin d.m => (e.val * (p + 2), p + 2, p + 1) := by
    apply List.ext_getElem <;> simp [edgeDirEntry]
  have hrows : (List.range ((p + 2) * d.m)).map (edgeRowEntry (s, p, d.n, d.m, d.U)) =
      (List.ofFn fun e : Fin d.m => edgeRatRows p d.U (d.weight e)).flatten := by
    have hflat_len :
        ((List.ofFn fun e : Fin d.m => edgeRatRows p d.U (d.weight e)).flatten).length =
        (p + 2) * d.m := by
      rw [List.length_flatten]
      have hmap : (List.ofFn fun e : Fin d.m => edgeRatRows p d.U (d.weight e)).map List.length =
          List.replicate d.m (p + 2) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
          exact edgeRatRows_length p d.U (d.weight ⟨i, by simpa using h2⟩) hp1 hp2
      rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    apply List.ext_getElem
    · simp [hflat_len]
    · intro idx h1 h2
      have hidx : idx < (p + 2) * d.m := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      have hstride : 0 < p + 2 := by omega
      let eVal := idx / (p + 2)
      let rVal := idx - eVal * (p + 2)
      have heLt : eVal < d.m :=
        (Nat.div_lt_iff_lt_mul hstride).mpr (by rw [Nat.mul_comm]; exact hidx)
      have hrLt : rVal < p + 2 := by
        have hdm := Nat.div_add_mod idx (p + 2)
        have hmod := Nat.mod_lt idx hstride
        have hcomm : eVal * (p + 2) = (p + 2) * eVal := Nat.mul_comm _ _
        dsimp only [eVal, rVal] at hcomm ⊢
        omega
      have heqIdx : eVal * (p + 2) + rVal = idx := by
        have hle : eVal * (p + 2) ≤ idx := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le idx (p + 2)
        omega
      have hgetFlat : ∀ {k : ℕ} (f : Fin k → List Rational.RatRow) (stride : ℕ)
          (hf : ∀ i, (f i).length = stride) (e : Fin k) (r : ℕ) (hr : r < stride)
          (hbound : e.val * stride + r < (List.ofFn f).flatten.length),
          (List.ofFn f).flatten[e.val * stride + r]'hbound = (f e)[r]'(by rw [hf e]; exact hr) := by
        intro k f stride hf e r hr hbound
        induction k with
        | zero => exact Fin.elim0 e
        | succ k ih =>
          simp only [List.ofFn_succ, List.flatten_cons] at hbound ⊢
          cases e using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] at hbound ⊢
            rw [List.getElem_append_left (by rw [hf 0]; exact hr)]
          | succ e' =>
            simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul] at hbound ⊢
            have hge : (f 0).length ≤ e'.val * stride + stride + r := by rw [hf 0]; omega
            rw [List.getElem_append_right hge]
            have hsub : e'.val * stride + stride + r - (f 0).length = e'.val * stride + r := by
              rw [hf 0]; omega
            simp only [hsub]
            exact ih (fun j => f j.succ) (fun j => hf j.succ) e' _
      have hflat : ((List.ofFn fun e : Fin d.m => edgeRatRows p d.U (d.weight e)).flatten)[idx]'h2 =
          (edgeRatRows p d.U (d.weight ⟨eVal, heLt⟩))[rVal]'(by
            rw [edgeRatRows_length p _ _ hp1 hp2]; exact hrLt) := by
        have h := hgetFlat (fun e : Fin d.m => edgeRatRows p d.U (d.weight e)) (p + 2)
          (fun e => edgeRatRows_length p _ _ hp1 hp2) ⟨eVal, heLt⟩ rVal hrLt
          (by simpa [heqIdx] using h2)
        simpa only [heqIdx] using h
      rw [hflat]
      unfold edgeRowEntry
      dsimp only
      have hw : s.getD (10 + 9 * d.m + 3 * d.n + 2 + 2 * eVal) 0 = d.weight ⟨eVal, heLt⟩ :=
        edgeWeight_getD d ⟨eVal, heLt⟩
      change (if rVal = 0 then (0, 0, 0, ((0, 0), 0))
        else if rVal = 1 then
          (1, 0, 0, ((s.getD (10 + 9 * d.m + 3 * d.n + 2 + 2 * eVal) 0, 0), d.U))
        else if rVal = 2 then (3, 1, 0, ((0, 0), 0))
        else (3, 2, 2, ((0, 0), 0))) = _
      rw [hw]
      by_cases hp : p = 1
      · subst hp
        simp only [edgeRatRows, if_true]
        have : rVal = 0 ∨ rVal = 1 ∨ rVal = 2 := by omega
        rcases this with h0 | h0 | h0 <;> simp [h0]
      · have hp2' : p = 2 := by omega
        subst hp2'
        simp only [edgeRatRows, show ¬ (2 = 1) by decide, if_false]
        have : rVal = 0 ∨ rVal = 1 ∨ rVal = 2 ∨ rVal = 3 := by omega
        rcases this with h0 | h0 | h0 | h0 <;> simp [h0]
  change edgeFrontWithP (p, s, tapeLen) = _
  unfold edgeFrontWithP CoreInstance.toParsed edgeCoreInstance edgeStore CoreInstance.arity
  simp only [hn, hm, hU, heps, hdel, blockArity_id]
  refine Prod.ext ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · rfl
    · exact hedges
    · exact hdem
    · exact hblks
  · exact Prod.ext rfl (Prod.ext hdir hrows)

/-! ## 5. `CoreProvider (EdgeInput p) CircuitStore` and `tLin` / `tQuad` -/

set_option maxHeartbeats 800000 in
-- Large `CoreProvider` structure assembly across all bounds.
/-- Build `CoreProvider (EdgeInput p) CircuitStore` from a concrete front region for `p ∈ {1, 2}`. -/
theorem edgeProvider_of_region (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (frontReg : VerifiedRegion (edgeFront p))
    (hfrontCost : ∀ inp, frontReg.plan.cost inp ≤ edgeFrontWithPRegion.plan.cost (p, inp) + 1) :
    ∃ (A : ℕ) (P : CoreProvider (EdgeInput p) CircuitStore),
      P.core = edgeCoreInstance p hp1 hp2 A := by
  obtain ⟨E, A, _, hE⟩ := circuit_implements_tight
  obtain ⟨copyS, measureS, C_ops, hcopy, hmeas⟩ := circuitStore_ops
  let C_front := max (60 * (C_ops + 1)) 200
  have hsz_basic (x : EdgeInput p) : x.1.n + x.1.m + 1 ≤ PublicInput.size x := by
    change x.1.n + x.1.m + 1 ≤ solverSize x.1.n x.1.m x.1.m 1 1 p x.1.U x.1.eps
    unfold solverSize
    have h1 : 1 ≤ p * (Nat.sqrt (x.1.U / x.1.eps) + 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : x.1.n + x.1.m + 1 ≤ x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1 := by
      omega
    calc x.1.n + x.1.m + 1
        ≤ (x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1) * 1 := by omega
      _ ≤ (x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1) *
            (p * (Nat.sqrt (x.1.U / x.1.eps) + 1)) := Nat.mul_le_mul_left _ h1
      _ = (x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1) * p *
            (Nat.sqrt (x.1.U / x.1.eps) + 1) := (Nat.mul_assoc _ _ _).symm
  refine ⟨A, {
    evaluator := E
    copyStore := copyS
    measureStore := measureS
    front := edgeFront p
    frontRegion := frontReg
    core := edgeCoreInstance p hp1 hp2 A
    C_front := C_front
    d_front := 2
    C_eval := 10 * A + 10
    d_eval := 1
    C_κ := 20
    C_W₀ := 4
    C_H := 200
    d_H := 1
    C_size := 10
    minTape := fun _ => 0
    minTape_le := fun _ => Nat.zero_le _
    front_eq := fun x tapeLen _ => edgeFront_eq p hp1 hp2 A x tapeLen
    front_cost := fun x tapeLen => by
      have hhdr := netHeader_getD x.1.toNetData [List.ofFn fun e => [x.1.weight e]]
      have hc0 := hfrontCost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)
      have hc := edgeFrontWithPRegion_cost p
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)
      dsimp only at hc
      have hn : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD 3 0 = x.1.n :=
        hhdr.1
      have hm : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).getD 4 0 = x.1.m :=
        hhdr.2.1
      rw [hn, hm] at hc
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 60 ≤ C_front := by unfold C_front; omega
      have hsz := hsz_basic x
      have h1 : 6 * x.1.m + 4 + (6 * x.1.n + 4) + (6 * ((p + 2) * x.1.m) + 4) + (6 * x.1.m + 4) +
          (6 * x.1.m + 4) + 6 + 1 ≤ 60 * (x.1.n + x.1.m + 1) := by
        have : p + 2 ≤ 4 := by omega
        nlinarith
      calc frontReg.plan.cost _
          ≤ edgeFrontWithPRegion.plan.cost _ + 1 := hc0
        _ ≤ 60 * (x.1.n + x.1.m + 1) := by rw [hc]; exact h1
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    implements := fun x =>
      hE (edgeCircuitBlocks p hp1 hp2 x) (edgeStore p x) (2 * Nat.clog 2 x.1.U + 1) 1 (p + 2)
        (edgeStore_encodes p hp1 hp2 x) (fun _ => le_rfl)
        (fun e => le_of_eq (edgeCircuit_size p x.1.U (x.1.weight e) hp1 hp2))
    copyStore_cost := fun x => by
      have hlen2 : (edgeStore p x).2.2.length = (p + 2) * x.1.m := by
        unfold edgeStore
        rw [List.length_flatten]
        have hm : (List.ofFn fun e : Fin x.1.m =>
            edgeRatRows p x.1.U (x.1.weight e)).map List.length =
            List.replicate x.1.m (p + 2) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
            exact edgeRatRows_length p x.1.U (x.1.weight ⟨i, by simpa using h2⟩) hp1 hp2
        rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hlen1 : (edgeStore p x).2.1.length = x.1.m := by simp [edgeStore]
      have hsz := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      refine (hcopy (edgeStore p x)).trans ?_
      rw [hlen1, hlen2]
      have hCf : 5 * C_ops ≤ C_front := by unfold C_front; omega
      have h1 : x.1.m + (p + 2) * x.1.m + 1 ≤ 5 * (x.1.m + 1) := by nlinarith
      calc C_ops * (x.1.m + (p + 2) * x.1.m + 1)
          ≤ C_ops * (5 * (x.1.m + 1)) := Nat.mul_le_mul_left _ h1
        _ = (5 * C_ops) * (x.1.m + 1) := by ring
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    measureStore_cost := fun x => by
      have hlen2 : (edgeStore p x).2.2.length = (p + 2) * x.1.m := by
        unfold edgeStore
        rw [List.length_flatten]
        have hm : (List.ofFn fun e : Fin x.1.m =>
            edgeRatRows p x.1.U (x.1.weight e)).map List.length =
            List.replicate x.1.m (p + 2) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
            exact edgeRatRows_length p x.1.U (x.1.weight ⟨i, by simpa using h2⟩) hp1 hp2
        rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hlen1 : (edgeStore p x).2.1.length = x.1.m := by simp [edgeStore]
      have hsz := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      refine (hmeas (edgeStore p x)).trans ?_
      rw [hlen1, hlen2]
      have hCf : 5 * C_ops ≤ C_front := by unfold C_front; omega
      have h1 : x.1.m + (p + 2) * x.1.m + 1 ≤ 5 * (x.1.m + 1) := by nlinarith
      calc C_ops * (x.1.m + (p + 2) * x.1.m + 1)
          ≤ C_ops * (5 * (x.1.m + 1)) := Nat.mul_le_mul_left _ h1
        _ = (5 * C_ops) * (x.1.m + 1) := by ring
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    store_metric := fun x => by
      let R := PublicInput.R x
      have hR : R = 2 * (2 + x.1.n + x.1.m + x.1.U) := rfl
      have hlen1 : (edgeStore p x).2.1.length = x.1.m := by simp [edgeStore]
      have hlen2 : (edgeStore p x).2.2.length = (p + 2) * x.1.m := by
        unfold edgeStore
        rw [List.length_flatten]
        have hm : (List.ofFn fun e : Fin x.1.m =>
            edgeRatRows p x.1.U (x.1.weight e)).map List.length =
            List.replicate x.1.m (p + 2) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
            exact edgeRatRows_length p x.1.U (x.1.weight ⟨i, by simpa using h2⟩) hp1 hp2
        rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      let V := (R + 2) ^ 2
      have hV1 : p + 2 ≤ V := by unfold V; nlinarith
      have hV2 : (p + 2) * x.1.m ≤ V := by unfold V; nlinarith
      have hmet := circuitStore_inputMetric_le (edgeStore p x) V hV1 (by rw [hlen1]; nlinarith)
        (fun d hd => by
          simp only [edgeStore, List.mem_ofFn] at hd
          obtain ⟨e, rfl⟩ := hd
          have he : e.val ≤ x.1.m := e.isLt.le
          exact ⟨by unfold V; nlinarith, hV1, by unfold V; nlinarith⟩)
        (by rw [hlen2]; exact hV2)
        (fun r hr => by
          simp only [edgeStore, List.mem_flatten, List.mem_ofFn] at hr
          obtain ⟨l, ⟨e, rfl⟩, hrl⟩ := hr
          have hw : x.1.weight e ≤ x.1.U ^ 2 := x.2.weight_le e
          have hU2 : x.1.U ^ 2 ≤ V := by unfold V; nlinarith
          have hU : x.1.U ≤ V := by unfold V; nlinarith
          unfold edgeRatRows at hrl
          split_ifs at hrl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl <;>
            rcases hrl with rfl | rfl | rfl | rfl <;>
            dsimp only <;>
            refine ⟨by unfold V; nlinarith, by unfold V; nlinarith, by unfold V; nlinarith,
              by omega, by omega, by omega⟩)
      refine hmet.trans ?_
      have h3 : 3 + 3 * (edgeStore p x).2.1.length + 6 * (edgeStore p x).2.2.length ≤
          (R + 2) ^ 3 := by
        rw [hlen1, hlen2]
        have hp4 : p + 2 ≤ 4 := by omega
        have h1 : 3 + 3 * x.1.m + 6 * ((p + 2) * x.1.m) ≤ 3 + 27 * x.1.m := by nlinarith
        have h2 : 3 + 27 * x.1.m ≤ 14 * (R + 2) := by omega
        have h3' : 14 ≤ (R + 2) ^ 2 := by
          have : 6 ≤ R + 2 := by omega
          nlinarith
        calc 3 + 3 * x.1.m + 6 * ((p + 2) * x.1.m)
            ≤ 14 * (R + 2) := h1.trans h2
          _ ≤ (R + 2) ^ 2 * (R + 2) := Nat.mul_le_mul_right _ h3'
          _ = (R + 2) ^ 3 := by ring
      have hmax : max V (3 + 3 * (edgeStore p x).2.1.length + 6 * (edgeStore p x).2.2.length) ≤
          (R + 2) ^ 3 := max_le (Nat.pow_le_pow_right (by omega) (by decide)) h3
      have hCf : 3 ≤ C_front := by unfold C_front; omega
      exact hmax.trans ((Nat.pow_le_pow_right (by omega) hCf).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    queryWork_le := fun x W b => by
      change circuitWorkTight A (p + 2) 1 (p + 2) W b ≤ _
      unfold circuitWorkTight
      have hclog : Nat.clog 2 (p + 2) ≤ 2 :=
        (Nat.clog_mono_right 2 (by omega : p + 2 ≤ 4)).trans (by decide)
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      have h1 : b + W + Nat.clog 2 (p + 2) + 1 ≤ 4 * (b + W + logScale x) := by omega
      rw [pow_one]
      have ha : A * (p + 2 + 1 + 1) * (b + W + Nat.clog 2 (p + 2) + 1) ≤
          A * (p + 4 + 1) * (4 * (b + W + logScale x)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega)) h1
      have hb : A * (p + 4 + 1) * (4 * (b + W + logScale x)) =
          (4 * A) * (p + 4 + 1) * (b + W + logScale x) := by ring
      rw [hb] at ha
      exact ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    kappa_le := fun x => by
      change 512 * ((p + 2 : ℕ) : ℝ) ^ 4 ≤ (PublicInput.R x + 2 : ℝ) ^ 20
      have hR : (6 : ℝ) ≤ PublicInput.R x + 2 := by
        have : 4 ≤ PublicInput.R x := by change 4 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
        exact_mod_cast (show 6 ≤ PublicInput.R x + 2 by omega)
      have hp4 : ((p + 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show p + 2 ≤ 4 by omega)
      have h1 : 512 * ((p + 2 : ℕ) : ℝ) ^ 4 ≤ 512 * 4 ^ 4 := by gcongr
      have h2 : (512 * 4 ^ 4 : ℝ) ≤ 6 ^ 20 := by norm_num
      have h3 : (6 : ℝ) ^ 20 ≤ (PublicInput.R x + 2 : ℝ) ^ 20 := by gcongr
      linarith
    W₀_le := fun x => by
      change 2 * Nat.clog 2 x.1.U + 1 ≤ 4 * logScale x
      have hU : x.1.U ≤ PublicInput.R x := by
        change x.1.U ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
      have hclog := clog_le_logScale x x.1.U hU
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      omega
    H_le := fun x W b => by
      change circuitExponent (p + 2) W b ≤
        200 * (PublicInput.R x + 2) ^ 1 * (W + b + logScale x) ^ 1
      unfold circuitExponent
      have hclog : Nat.clog 2 (p + 2) ≤ 2 :=
        (Nat.clog_mono_right 2 (by omega : p + 2 ≤ 4)).trans (by decide)
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      have hR : 1 ≤ PublicInput.R x + 2 := by omega
      rw [pow_one, pow_one]
      have h1 : (2 * W + 1 + (p + 2)) * (p + 2) + 2 * b + 2 * Nat.clog 2 (p + 2) + 2 * W + 6 ≤
          200 * (W + b + logScale x) := by
        have : p + 2 ≤ 4 := by omega
        nlinarith
      exact h1.trans (by have := Nat.mul_le_mul_left 200 hR; nlinarith)
    R_two := fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
    R_dims := fun x => by
      change x.1.n + x.1.m + x.1.m + 2 * x.1.U ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
    R_curv := fun x => by
      change ((p : ℝ) / (1 : ℕ)) ≤ PublicInput.R x
      rw [Nat.cast_one, div_one]
      have : p ≤ 2 * (2 + x.1.n + x.1.m + x.1.U) := by omega
      exact_mod_cast this
    size_dom := fun x => by
      dsimp only [edgeCoreInstance, CoreInstance.arity]
      rw [blockArity_id, show (p + 1 - 1) / 1 = p by omega]
      change solverSize x.1.n x.1.m x.1.m 1 (p + 4) p x.1.U x.1.eps ≤
        10 * solverSize x.1.n x.1.m x.1.m 1 1 p x.1.U x.1.eps
      unfold solverSize
      have h1 : x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + (p + 4)) + x.1.m * (1 + (p + 4)) + 1 ≤
          10 * (x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1) := by
        have : p ≤ 2 := hp2; nlinarith
      have h2 := Nat.mul_le_mul_right (p * (Nat.sqrt (x.1.U / x.1.eps) + 1)) h1
      simpa only [Nat.mul_assoc] using h2
    size_le_R := fun x => by
      change solverSize x.1.n x.1.m x.1.m 1 1 p x.1.U x.1.eps ≤ (PublicInput.R x + 2) ^ 10
      unfold solverSize
      let R := PublicInput.R x
      have hR : R = 2 * (2 + x.1.n + x.1.m + x.1.U) := rfl
      have hsq : Nat.sqrt (x.1.U / x.1.eps) ≤ x.1.U :=
        (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      have h1 : x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1 ≤ 2 * R := by
        have h1' : x.1.m * 1 ^ 2 * (1 ^ 2 + 1) = 2 * x.1.m := by ring
        rw [h1']; omega
      have h2 : p * (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ 2 * R := by
        have : Nat.sqrt (x.1.U / x.1.eps) + 1 ≤ R := by omega
        have : p ≤ 2 := hp2
        nlinarith
      have h3 : (x.1.n + x.1.m * 1 ^ 2 * (1 ^ 2 + 1) + x.1.m * (1 + 1) + 1) * p *
          (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ (R + 2) ^ 4 := by
        rw [Nat.mul_assoc]
        have hm := Nat.mul_le_mul h1 h2
        have hR4 : 4 ≤ R := by omega
        have hsq' : 4 ≤ (R + 2) ^ 2 := by nlinarith
        have : 2 * R * (2 * R) ≤ (R + 2) ^ 4 := by
          calc 2 * R * (2 * R) = 4 * R ^ 2 := by ring
            _ ≤ (R + 2) ^ 2 * (R + 2) ^ 2 := Nat.mul_le_mul hsq' (Nat.pow_le_pow_left (by omega) 2)
            _ = (R + 2) ^ 4 := by ring
        exact hm.trans this
      exact h3.trans (Nat.pow_le_pow_right (by omega) (by decide))
    encode_len := fun x => by
      have hlen : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length =
          11 + 11 * x.1.m + 3 * x.1.n := by
        change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length = _
        unfold EdgeData.sections
        rw [netSections_prefix_length]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec,
          List.length_cons]
        have hwlen := flatMap_ofFn_uniform_length (w := 1) (fun e : Fin x.1.m => [x.1.weight e])
          (fun _ => rfl)
        rw [hwlen]; unfold netEnd; omega
      rw [hlen]
      have hsz := hsz_basic x
      have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hCf : 11 ≤ C_front := by unfold C_front; omega
      have h1 : 11 + 11 * x.1.m + 3 * x.1.n ≤ 11 * (x.1.n + x.1.m + 1) := by omega
      calc 11 + 11 * x.1.m + 3 * x.1.n
          ≤ 11 * (x.1.n + x.1.m + 1) := h1
        _ ≤ C_front * (PublicInput.size x + 1) := Nat.mul_le_mul hCf (by omega)
        _ ≤ C_front * (PublicInput.size x + 1) * (logScale x) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
    encode_metric := fun x => by
      let R := PublicInput.R x
      have hR : R = 2 * (2 + x.1.n + x.1.m + x.1.U) := rfl
      let S := R + PublicInput.size x + 2
      have hS_ge : 6 ≤ S := by dsimp only [S]; omega
      have hS_le_sq : S ≤ S ^ 2 := by nlinarith
      let cap := 20 * S ^ 2
      have h8 : 8 ≤ cap := by dsimp only [cap]; nlinarith
      have hn : x.1.n ≤ cap := by
        have : x.1.n ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hm : x.1.m ≤ cap := by
        have : x.1.m ≤ S := by dsimp only [S]; omega
        dsimp only [cap]; nlinarith
      have hU2 : x.1.U ^ 2 ≤ cap := by
        have hUS : x.1.U ≤ S := by dsimp only [S]; omega
        have hsq : x.1.U ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hUS 2
        dsimp only [cap]; omega
      have hnet := netSections_fits x.1.toNetData x.2.net cap h8 hn hm hU2
      have hlen : (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ cap := by
        unfold EdgeData.sections
        rw [netSections_prefix_length]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec,
          List.length_cons]
        have hwlen := flatMap_ofFn_uniform_length (w := 1) (fun e : Fin x.1.m => [x.1.weight e])
          (fun _ => rfl)
        rw [hwlen]
        unfold netEnd
        have hsum : 10 + 9 * x.1.m + 3 * x.1.n + (x.1.m * (1 + 1) + 1) ≤ 12 * S := by
          dsimp only [S]; omega
        dsimp only [cap]
        nlinarith
      have hfits : WordMetric.Fits cap x.1.sections := by
        refine WordMetric.list (by unfold EdgeData.sections NetData.sections; simp; omega) ?_
        intro sec hsec
        unfold EdgeData.sections at hsec
        rw [List.mem_append, List.mem_singleton] at hsec
        rcases hsec with hsec | rfl
        · exact hnet sec hsec
        · refine WordMetric.list (by simpa using hm) fun r hr => ?_
          rw [List.mem_ofFn] at hr
          obtain ⟨e, rfl⟩ := hr
          refine WordMetric.list (by simp; omega) fun w hw => ?_
          rw [List.mem_singleton] at hw; subst hw
          exact WordMetric.nat ((x.2.weight_le e).trans hU2)
      have hmet := WordMetric.metric_le hfits hlen
      have hCf : 20 ≤ C_front := by unfold C_front; omega
      exact hmet.trans (Nat.mul_le_mul_right _ hCf)
  }, rfl⟩

/-- **T-lin:** separable linear edge costs above lower bounds, `(1 + ε)OPT + δ`. -/
theorem tLin (a : ℕ) : TLin a := by
  obtain ⟨A, P, hcore⟩ := edgeProvider_of_region 1 le_rfl (by decide) edgeFront1Region
    (fun inp => by change 1 + edgeFrontWithPRegion.plan.cost (1, inp) ≤ _; omega)
  refine tCore P (fun x y hy => ?_) a
  have hcomp := acceptsCompare_of_acceptsDual (P.core x) y hy
  rw [hcore] at hcomp
  obtain ⟨hden, hfl, hfeas, hopt⟩ := hcomp
  refine ⟨hden, hfl, hfeas, fun g hg => ?_⟩
  have h1 := hopt g hg
  dsimp only at h1
  rwa [edgeCoreInstance_objective 1 le_rfl (by decide) A x,
    edgeCoreInstance_objective 1 le_rfl (by decide) A x] at h1

/-- **T-quad:** separable quadratic edge costs above lower bounds, `(1 + ε)OPT + δ`. -/
theorem tQuad (a : ℕ) : TQuad a := by
  obtain ⟨A, P, hcore⟩ := edgeProvider_of_region 2 (by decide) le_rfl edgeFront2Region
    (fun inp => by change 1 + edgeFrontWithPRegion.plan.cost (2, inp) ≤ _; omega)
  refine tCore P (fun x y hy => ?_) a
  have hcomp := acceptsCompare_of_acceptsDual (P.core x) y hy
  rw [hcore] at hcomp
  obtain ⟨hden, hfl, hfeas, hopt⟩ := hcomp
  refine ⟨hden, hfl, hfeas, fun g hg => ?_⟩
  have h1 := hopt g hg
  dsimp only at h1
  rwa [edgeCoreInstance_objective 2 (by decide) le_rfl A x,
    edgeCoreInstance_objective 2 (by decide) le_rfl A x] at h1

end BlockFlow.Word.Applications.Direct
