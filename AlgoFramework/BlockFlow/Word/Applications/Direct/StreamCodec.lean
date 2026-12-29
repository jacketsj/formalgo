import BlockFlow.Word.Program.CircuitCodec
import MachineKit.OwnedTabulateRegion
import MachineKit.VerifiedCountdown
import Engine.WordMetric

/-!
# Shared stream-codec, block-ranking, and metric helpers for WP7 direct applications

Provides reusable `VerifiedRegion` combinators and mathematical lemmas shared across
`T-lin`, `T-quad`, `T-pow`, `T-sq-over-lin`, and `T-mincost`:

1. `OwnedTabulate` cost lemma (`ownedTabulate_action_cost`);
2. Direct-indexed stream decoding for `Code.encode (Value := ℕ) (NetData.sections ++ extra)`
   (`netEnd`, header/edge/demand extraction regions and exactness lemmas);
3. Ascending local block-rank & arity scan (`blockScan`, `blockScanRegion`), proving exact
   agreement with `WordSpec.members`, `WordSpec.member`, and `WordSpec.blockArity`;
4. `SignedRatio.Fits` for `j / U` constants, `CircuitStore` `inputMetric` bounds, and
   `Code.encode` length / `inputMetric` bounds for nested natural tables.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. `OwnedTabulate` cost helper -/

theorem ownedTabulate_action_cost {X R : Type} [Inhabited R]
    (len : X → ℕ) (entry : X → ℕ → R)
    (keep : Algorithm (fun z : X × ℕ => (z, entry z.1 z.2)))
    (hkeep : ∀ z, keep.cost z = 1) (x : X) :
    (OwnedTabulate.plan entry keep len).cost x = 6 * len x + 4 := by
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp only [hkeep, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

/-! ## 2. Flat `Code.encode (Value := ℕ)` lemmas for `List` and `NetData.sections` -/

theorem code_encode_nat (n : ℕ) : Formalgo.Code.encode (Value := ℕ) n = [n] := rfl

theorem code_encode_list {α : Type*} [Formalgo.Code α ℕ] (xs : List α) :
    Formalgo.Code.encode (Value := ℕ) xs =
      xs.length :: xs.flatMap (Formalgo.Code.encode (Value := ℕ)) := rfl

theorem code_encode_list_nat (xs : List ℕ) :
    Formalgo.Code.encode (Value := ℕ) xs = xs.length :: xs := by
  rw [code_encode_list]
  congr 1
  induction xs with
  | nil => rfl
  | cons a t ih => simp [code_encode_nat, ih]

theorem code_encode_list_list_nat (xss : List (List ℕ)) :
    Formalgo.Code.encode (Value := ℕ) xss =
      xss.length :: xss.flatMap (fun r => r.length :: r) := by
  rw [code_encode_list]
  congr 1
  congr 1
  funext r
  exact code_encode_list_nat r

/-- Flat encoding of one section `s : List (List ℕ)`. -/
def encodeSec (s : List (List ℕ)) : List ℕ :=
  s.length :: s.flatMap (fun r => r.length :: r)

theorem encodeSec_eq (s : List (List ℕ)) :
    Formalgo.Code.encode (Value := ℕ) s = encodeSec s :=
  code_encode_list_list_nat s

theorem code_encode_sections (secs : List (List (List ℕ))) :
    Formalgo.Code.encode (Value := ℕ) secs =
      secs.length :: secs.flatMap encodeSec := by
  rw [code_encode_list]
  congr 1
  congr 1
  funext s
  exact encodeSec_eq s

theorem code_encode_sections_append (a b : List (List (List ℕ))) :
    Formalgo.Code.encode (Value := ℕ) (a ++ b) =
      (a.length + b.length) :: (a.flatMap encodeSec ++ b.flatMap encodeSec) := by
  rw [code_encode_sections, List.length_append, List.flatMap_append]

/-- Helper for uniform-width `List.ofFn` tables: if every row has length `w`,
the flat encoding of `List.ofFn f` has length `1 + k * (w + 1)` and each entry
`(i, j)` sits at index `1 + i * (w + 1) + 1 + j`. -/
theorem flatMap_ofFn_uniform_length {k w : ℕ} (f : Fin k → List ℕ)
    (hw : ∀ i, (f i).length = w) :
    ((List.ofFn f).flatMap (fun r => r.length :: r)).length = k * (w + 1) := by
  rw [List.length_flatMap]
  have hmap : (List.ofFn f).map (fun r => (r.length :: r).length) = List.replicate k (w + 1) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, List.length_cons, List.getElem_replicate]
      rw [hw ⟨i, by simpa using h2⟩]
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem flatMap_ofFn_uniform_getD {k w : ℕ} (f : Fin k → List ℕ)
    (hw : ∀ i, (f i).length = w) (i : Fin k) (j : ℕ) (hj : j < w) :
    ((List.ofFn f).flatMap (fun r => r.length :: r)).getD (i.val * (w + 1) + 1 + j) 0 =
      (f i).getD j 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      have hlen : ((f 0).length :: f 0).length = w + 1 := by simp [hw 0]
      have hlt : 1 + j < ((f 0).length :: f 0).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [show 1 + j = j + 1 by omega, List.getElem?_cons_succ, List.getD_eq_getElem?_getD]
    | succ i' =>
      simp only [Fin.val_succ]
      have hlen : ((f 0).length :: f 0).length = w + 1 := by simp [hw 0]
      have hge : ((f 0).length :: f 0).length ≤ (i'.val + 1) * (w + 1) + 1 + j := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      have hsub : (i'.val + 1) * (w + 1) + 1 + j - ((f 0).length :: f 0).length =
          i'.val * (w + 1) + 1 + j := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun x => f x.succ) (fun x => hw x.succ) i'

/-- End offset of `NetData.sections` inside `Code.encode (Value := ℕ) (d.sections ++ extra)`. -/
def netEnd (n m : ℕ) : ℕ := 10 + 9 * m + 3 * n

theorem netSections_flatMap_length (d : NetData) :
    (d.sections.flatMap encodeSec).length = 9 + 9 * d.m + 3 * d.n := by
  unfold NetData.sections encodeSec
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil]
  have h1 : ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).length = d.m * 9 :=
    flatMap_ofFn_uniform_length d.edgeRow (fun e => by simp [NetData.edgeRow, NetData.signed])
  have h2 : ((List.ofFn fun v => NetData.signed (d.demand v)).flatMap
      (fun r => r.length :: r)).length = d.n * 3 :=
    flatMap_ofFn_uniform_length _ (fun v => by simp [NetData.signed])
  rw [h1, h2]
  omega

theorem netSections_prefix_length (d : NetData) (extra : List (List (List ℕ))) :
    (Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra)).length =
      netEnd d.n d.m + (extra.flatMap encodeSec).length := by
  rw [code_encode_sections_append, List.length_cons, List.length_append,
    netSections_flatMap_length]
  unfold netEnd
  omega

/-- Helper: reading past the `NetData.sections` prefix accesses `extra.flatMap encodeSec`. -/
theorem netSections_extra_getD (d : NetData) (extra : List (List (List ℕ))) (k : ℕ) :
    (Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra)).getD (netEnd d.n d.m + k) 0 =
      (extra.flatMap encodeSec).getD k 0 := by
  rw [code_encode_sections_append]
  have hidx : netEnd d.n d.m + k = (9 + 9 * d.m + 3 * d.n + k) + 1 := by
    unfold netEnd; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  have hlen : (d.sections.flatMap encodeSec).length = 9 + 9 * d.m + 3 * d.n :=
    netSections_flatMap_length d
  have hge : (d.sections.flatMap encodeSec).length ≤ 9 + 9 * d.m + 3 * d.n + k := by omega
  rw [List.getElem?_append_right hge, hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Exact header reads from `Code.encode (Value := ℕ) (d.sections ++ extra)`. -/
theorem netHeader_getD (d : NetData) (extra : List (List (List ℕ))) :
    let s := Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra)
    s.getD 3 0 = d.n ∧ s.getD 4 0 = d.m ∧ s.getD 5 0 = d.U ∧
      s.getD 6 0 = d.eps ∧ s.getD 7 0 = d.delta := by
  intro s
  have hs : s = (3 + extra.length) :: (1 :: 5 :: d.n :: d.m :: d.U :: d.eps :: d.delta ::
      (encodeSec (List.ofFn d.edgeRow) ++
        encodeSec (List.ofFn fun v => NetData.signed (d.demand v)) ++
        extra.flatMap encodeSec)) := by
    change Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra) = _
    rw [code_encode_sections_append]
    simp [NetData.sections, encodeSec, List.append_assoc]
  rw [hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact edge-row reads from `Code.encode (Value := ℕ) (d.sections ++ extra)`. -/
theorem netEdge_getD (d : NetData) (extra : List (List (List ℕ))) (e : Fin d.m) :
    let s := Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra)
    let o := 9 + 9 * e.val
    s.getD (o + 1) 0 = (d.tail e).val ∧
    s.getD (o + 2) 0 = (d.head e).val ∧
    s.getD (o + 3) 0 = (d.lower e).toNat ∧
    s.getD (o + 4) 0 = (-d.lower e).toNat ∧
    s.getD (o + 5) 0 = (d.upper e).toNat ∧
    s.getD (o + 6) 0 = (-d.upper e).toNat ∧
    s.getD (o + 7) 0 = (d.start e).toNat ∧
    s.getD (o + 8) 0 = (-d.start e).toNat := by
  intro s o
  have hs : s = (3 + extra.length) :: 1 :: 5 :: d.n :: d.m :: d.U :: d.eps :: d.delta :: d.m ::
      (((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)) ++
        (encodeSec (List.ofFn fun v => NetData.signed (d.demand v)) ++
          extra.flatMap encodeSec)) := by
    change Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra) = _
    rw [code_encode_sections_append]
    simp [NetData.sections, encodeSec, List.append_assoc]
  have hrow (j : ℕ) (hj : j < 8) :
      s.getD (9 + 9 * e.val + 1 + j) 0 = (d.edgeRow e).getD j 0 := by
    rw [hs]
    have hidx : 9 + 9 * e.val + 1 + j = (e.val * 9 + 1 + j) + 9 := by omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlen : ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).length = d.m * 9 :=
      flatMap_ofFn_uniform_length d.edgeRow (fun i => by simp [NetData.edgeRow, NetData.signed])
    have hlt : e.val * 9 + 1 + j <
        ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).length := by
      rw [hlen]; have := e.isLt
      have : e.val * 9 + 9 ≤ d.m * 9 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 9 (by omega)
      omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD d.edgeRow
      (fun i => by simp [NetData.edgeRow, NetData.signed]) e j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 0 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 1 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 2 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 3 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 4 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 5 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 6 (by decide)
  · simpa [o, NetData.edgeRow, NetData.signed] using hrow 7 (by decide)

/-- Exact demand-row reads from `Code.encode (Value := ℕ) (d.sections ++ extra)`. -/
theorem netDemand_getD (d : NetData) (extra : List (List (List ℕ))) (v : Fin d.n) :
    let s := Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra)
    let o := 10 + 9 * d.m + 3 * v.val
    s.getD (o + 1) 0 = (d.demand v).toNat ∧
    s.getD (o + 2) 0 = (-d.demand v).toNat := by
  intro s o
  have hs : s = (3 + extra.length) :: 1 :: 5 :: d.n :: d.m :: d.U :: d.eps :: d.delta :: d.m ::
      (((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)) ++
        (d.n :: (((List.ofFn fun u => NetData.signed (d.demand u)).flatMap
            (fun r => r.length :: r)) ++ extra.flatMap encodeSec))) := by
    change Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra) = _
    rw [code_encode_sections_append]
    simp [NetData.sections, encodeSec, List.append_assoc]
  have hlenE : ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).length = d.m * 9 :=
    flatMap_ofFn_uniform_length d.edgeRow (fun i => by simp [NetData.edgeRow, NetData.signed])
  have hlenD : ((List.ofFn fun u => NetData.signed (d.demand u)).flatMap
      (fun r => r.length :: r)).length = d.n * 3 :=
    flatMap_ofFn_uniform_length _ (fun u => by simp [NetData.signed])
  have hrow (j : ℕ) (hj : j < 2) :
      s.getD (10 + 9 * d.m + 3 * v.val + 1 + j) 0 = (NetData.signed (d.demand v)).getD j 0 := by
    rw [hs]
    have hidx : 10 + 9 * d.m + 3 * v.val + 1 + j =
        (d.m * 9 + ((v.val * 3 + 1 + j) + 1)) + 9 := by omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hlenE, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ]
    have hlt : v.val * 3 + 1 + j <
        ((List.ofFn fun u => NetData.signed (d.demand u)).flatMap
          (fun r => r.length :: r)).length := by
      rw [hlenD]; have := v.isLt
      have : v.val * 3 + 3 ≤ d.n * 3 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 3 (by omega)
      omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (fun u => NetData.signed (d.demand u))
      (fun u => by simp [NetData.signed]) v j hj
  refine ⟨?_, ?_⟩
  · simpa [o, NetData.signed] using hrow 0 (by decide)
  · simpa [o, NetData.signed] using hrow 1 (by decide)

/-! ## 3. Shared compiled regions for extracting `demands` and `ParsedEdge`s -/

/-- Extract the `v`-th vertex demand `Parts` from a flat `NetData` stream. -/
def demandEntry (x : List ℕ × ℕ × ℕ) (v : ℕ) : Parts :=
  let o := 10 + 9 * x.2.2 + 3 * v
  (x.1.getD (o + 1) 0, x.1.getD (o + 2) 0)

def demandList (x : List ℕ × ℕ × ℕ) : List Parts :=
  (List.range x.2.1).map (demandEntry x)

private def demandKeepFn (z : (List ℕ × ℕ × ℕ) × ℕ) : ((List ℕ × ℕ × ℕ) × ℕ) × Parts :=
  (z, demandEntry z.1 z.2)

private noncomputable def demandKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, demandEntry z.1 z.2)) :=
  (verified_action(demandKeepFn)).congr (fun _ => rfl)

private noncomputable def demandKeepTree : InvariantProgram demandKeepRegion.plan.kernel := .infer _

private noncomputable def demandKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, demandEntry z.1 z.2)) :=
  Classical.choice
    (demandKeepRegion.code.outputBound (ht := demandKeepRegion.growth)
      demandKeepRegion.plan.correct)

private noncomputable def demandListPlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ => (x, demandList x)) :=
  OwnedTabulate.plan demandEntry demandKeepRegion.plan (fun x => x.2.1)

private instance : Growth demandListPlan.cost := by
  letI := demandKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ =>
    x.2.1 + 1 + OwnedTabulate.traverseWork demandEntry demandKeepRegion.plan (fun x => x.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def demandListTree : InvariantProgram demandListPlan.kernel :=
  OwnedTabulate.tree demandEntry demandKeepRegion.plan (fun x => x.2.1)
    demandKeepRegion.code demandKeepTree demandKeepBound

/-- Compiled `O(n + 1)` region reading `n` vertex demands from `(stream, n, m)`. -/
noncomputable def demandListRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ => (x, demandList x)) :=
  VerifiedRegion.ofPlan demandListPlan (compile_invariant_region(demandListTree))

theorem demandListRegion_cost (x : List ℕ × ℕ × ℕ) :
    demandListRegion.plan.cost x = 6 * x.2.1 + 4 :=
  ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ => x.2.1) demandEntry demandKeepRegion.plan
    (fun _ => rfl) x

theorem demandList_eq (d : NetData) (extra : List (List (List ℕ))) :
    demandList (Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra), d.n, d.m) =
      List.ofFn fun v : Fin d.n => ((d.demand v).toNat, (-d.demand v).toNat) := by
  apply List.ext_getElem
  · simp [demandList]
  · intro i h1 h2
    simp only [demandList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < d.n := by simpa using h2
    have hd := netDemand_getD d extra ⟨i, hi⟩
    exact Prod.ext hd.1 hd.2

/-- Extract the `e`-th `ParsedEdge` using fixed identity group `e` and coefficient `U`. -/
def edgeEntryId (x : List ℕ × ℕ × ℕ) (e : ℕ) : ParsedEdge :=
  let o := 9 + 9 * e
  ((x.1.getD (o + 1) 0, x.1.getD (o + 2) 0),
   ((x.1.getD (o + 3) 0, x.1.getD (o + 4) 0),
    (x.1.getD (o + 5) 0, x.1.getD (o + 6) 0),
    (x.1.getD (o + 7) 0, x.1.getD (o + 8) 0)),
   (e, x.2.2))

def edgeListId (x : List ℕ × ℕ × ℕ) : List ParsedEdge :=
  (List.range x.2.1).map (edgeEntryId x)

private def edgeIdKeepFn (z : (List ℕ × ℕ × ℕ) × ℕ) : ((List ℕ × ℕ × ℕ) × ℕ) × ParsedEdge :=
  (z, edgeEntryId z.1 z.2)

private noncomputable def edgeIdKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, edgeEntryId z.1 z.2)) :=
  (verified_action(edgeIdKeepFn)).congr (fun _ => rfl)

private noncomputable def edgeIdKeepTree : InvariantProgram edgeIdKeepRegion.plan.kernel := .infer _

private noncomputable def edgeIdKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, edgeEntryId z.1 z.2)) :=
  Classical.choice
    (edgeIdKeepRegion.code.outputBound (ht := edgeIdKeepRegion.growth)
      edgeIdKeepRegion.plan.correct)

private noncomputable def edgeListIdPlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ => (x, edgeListId x)) :=
  OwnedTabulate.plan edgeEntryId edgeIdKeepRegion.plan (fun x => x.2.1)

private instance : Growth edgeListIdPlan.cost := by
  letI := edgeIdKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ =>
    x.2.1 + 1 + OwnedTabulate.traverseWork edgeEntryId edgeIdKeepRegion.plan (fun x => x.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def edgeListIdTree : InvariantProgram edgeListIdPlan.kernel :=
  OwnedTabulate.tree edgeEntryId edgeIdKeepRegion.plan (fun x => x.2.1)
    edgeIdKeepRegion.code edgeIdKeepTree edgeIdKeepBound

/-- Compiled `O(m + 1)` region reading `m` `ParsedEdge`s with `group = id`, `coeff = U`
from `(stream, m, U)`. -/
noncomputable def edgeListIdRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ => (x, edgeListId x)) :=
  VerifiedRegion.ofPlan edgeListIdPlan (compile_invariant_region(edgeListIdTree))

theorem edgeListIdRegion_cost (x : List ℕ × ℕ × ℕ) :
    edgeListIdRegion.plan.cost x = 6 * x.2.1 + 4 :=
  ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ => x.2.1) edgeEntryId edgeIdKeepRegion.plan
    (fun _ => rfl) x

theorem edgeListId_eq (d : NetData) (extra : List (List (List ℕ))) :
    edgeListId (Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra), d.m, d.U) =
      List.ofFn fun e : Fin d.m =>
        (((d.tail e).val, (d.head e).val),
         (((d.lower e).toNat, (-d.lower e).toNat),
          ((d.upper e).toNat, (-d.upper e).toNat),
          ((d.start e).toNat, (-d.start e).toNat)),
         (e.val, d.U)) := by
  apply List.ext_getElem
  · simp [edgeListId]
  · intro i h1 h2
    simp only [edgeListId, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < d.m := by simpa using h2
    have he := netEdge_getD d extra ⟨i, hi⟩
    unfold edgeEntryId
    simp only [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2]

/-- Extract the `e`-th `ParsedEdge` where `(group e, coeff e)` sits at `gcBase + 3 * e + {1, 2}`
in `stream`. Input: `(stream, m, gcBase)`. -/
def edgeEntryGC (x : List ℕ × ℕ × ℕ) (e : ℕ) : ParsedEdge :=
  let o := 9 + 9 * e
  let g := x.2.2 + 3 * e
  ((x.1.getD (o + 1) 0, x.1.getD (o + 2) 0),
   ((x.1.getD (o + 3) 0, x.1.getD (o + 4) 0),
    (x.1.getD (o + 5) 0, x.1.getD (o + 6) 0),
    (x.1.getD (o + 7) 0, x.1.getD (o + 8) 0)),
   (x.1.getD (g + 1) 0, x.1.getD (g + 2) 0))

def edgeListGC (x : List ℕ × ℕ × ℕ) : List ParsedEdge :=
  (List.range x.2.1).map (edgeEntryGC x)

private def edgeGCKeepFn (z : (List ℕ × ℕ × ℕ) × ℕ) : ((List ℕ × ℕ × ℕ) × ℕ) × ParsedEdge :=
  (z, edgeEntryGC z.1 z.2)

private noncomputable def edgeGCKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, edgeEntryGC z.1 z.2)) :=
  (verified_action(edgeGCKeepFn)).congr (fun _ => rfl)

private noncomputable def edgeGCKeepTree : InvariantProgram edgeGCKeepRegion.plan.kernel := .infer _

private noncomputable def edgeGCKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, edgeEntryGC z.1 z.2)) :=
  Classical.choice
    (edgeGCKeepRegion.code.outputBound (ht := edgeGCKeepRegion.growth)
      edgeGCKeepRegion.plan.correct)

private noncomputable def edgeListGCPlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ => (x, edgeListGC x)) :=
  OwnedTabulate.plan edgeEntryGC edgeGCKeepRegion.plan (fun x => x.2.1)

private instance : Growth edgeListGCPlan.cost := by
  letI := edgeGCKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ =>
    x.2.1 + 1 + OwnedTabulate.traverseWork edgeEntryGC edgeGCKeepRegion.plan (fun x => x.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def edgeListGCTree : InvariantProgram edgeListGCPlan.kernel :=
  OwnedTabulate.tree edgeEntryGC edgeGCKeepRegion.plan (fun x => x.2.1)
    edgeGCKeepRegion.code edgeGCKeepTree edgeGCKeepBound

/-- Compiled `O(m + 1)` region reading `m` `ParsedEdge`s with `(group, coeff)` from `gcBase`. -/
noncomputable def edgeListGCRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ => (x, edgeListGC x)) :=
  VerifiedRegion.ofPlan edgeListGCPlan (compile_invariant_region(edgeListGCTree))

theorem edgeListGCRegion_cost (x : List ℕ × ℕ × ℕ) :
    edgeListGCRegion.plan.cost x = 6 * x.2.1 + 4 :=
  ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ => x.2.1) edgeEntryGC edgeGCKeepRegion.plan
    (fun _ => rfl) x

/-! ## 4. Ascending block counts, local ranks, and arity scan -/

/-- State of the ascending block-rank scan:
`(rem, idx, maxCount, blocks, counts, ranks)`. -/
abbrev ScanState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

def scanRem (s : ScanState) : ℕ := s.1.1
def scanFlag (_ : ScanState) : ℕ := 0

def scanStep (s : ScanState) : ScanState :=
  let rem := s.1.1
  let idx := s.1.2.1
  let mx := s.1.2.2
  let blks := s.2.1
  let cnts := s.2.2.1
  let rnks := s.2.2.2
  let b := blks.getD idx 0
  let c := cnts.getD b 0
  let c' := c + 1
  let mx' := if mx < c' then c' else mx
  ((rem - 1, idx + 1, mx'), blks, cnts.set b c', rnks.set idx c)

/-- Run the ascending scan on `K` blocks and `blocks : List ℕ` (length `J`), returning
`(blocks, counts, ranks, maxCount)` where `counts[B]` is the number of `j` with `blocks[j] = B`,
`ranks[j]` is the ascending local rank of `j` inside block `blocks[j]`, and
`maxCount = max 1 (max_B counts[B])`. -/
def blockScan (x : ℕ × List ℕ) : List ℕ × List ℕ × List ℕ × ℕ :=
  let K := x.1
  let blks := x.2
  let J := blks.length
  let init : ScanState := ((J, 0, 1), blks, List.replicate K 0, List.replicate J 0)
  let fin := Countdown.output scanRem scanFlag scanStep init
  (fin.2.1, fin.2.2.1, fin.2.2.2, fin.1.2.2)

private theorem scanStep_rem (s : ScanState) (_h : Countdown.more scanRem scanFlag s) :
    scanRem (scanStep s) = scanRem s - 1 := rfl

private noncomputable def scanStepRegion : VerifiedRegion scanStep :=
  verified_action(scanStep)

private noncomputable def scanProbe : CheckedProbe (Countdown.more scanRem scanFlag) :=
  compile_checked_probe(Countdown.more scanRem scanFlag)

private def scanBound : IterationBound (Kernel.call scanStep scanStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h122,
      h21, by simpa using h221, by simpa using h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hi, hm, hbl, hcnt, hrnk⟩ := hst
    have hrv : s.1.1 < m + k := SizeOK.nat_iff.mp hr
    have hiv : s.1.2.1 < m + k := SizeOK.nat_iff.mp hi
    have hmv : s.1.2.2 < m + k := SizeOK.nat_iff.mp hm
    have hpos : 0 < m + k := by omega
    have hcv : s.2.2.1.getD (s.2.1.getD s.1.2.1 0) 0 < m + k := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hcnt (SizeOK.nat_iff.mpr hpos))
    have hmx' : (if s.1.2.2 < s.2.2.1.getD (s.2.1.getD s.1.2.1 0) 0 + 1
        then s.2.2.1.getD (s.2.1.getD s.1.2.1 0) 0 + 1 else s.1.2.2) < m + (k + 1) := by
      split_ifs <;> omega
    refine ⟨SizeOK.nat_iff.mpr (by unfold scanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold scanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold scanStep; exact hmx'),
      hbl,
      SizeOK.rowSet (hcnt.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
      SizeOK.rowSet (hrnk.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hi, hm, hbl, hcnt, hrnk⟩ := hst
    change SizeOK (m + 2 * k) s
    refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hi.widen (by omega), hm.widen (by omega)⟩⟩,
      SizeOK.pair_iff.mpr ⟨hbl.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcnt.widen (by omega), hrnk.widen (by omega)⟩⟩⟩

private instance : Growth scanRem := by unfold scanRem; infer_instance

private noncomputable def scanLoopRegion :
    VerifiedRegion (Countdown.output scanRem scanFlag scanStep) :=
  VerifiedRegion.countdown scanRem scanFlag scanStep scanStepRegion scanProbe scanStep_rem scanBound

private def zeroEntry {X : Type} (_ : X) (_ : ℕ) : ℕ := 0

private def zeroKeep1Fn (z : (ℕ × List ℕ) × ℕ) : ((ℕ × List ℕ) × ℕ) × ℕ := (z, 0)
private noncomputable def zeroKeep1 :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z, zeroEntry z.1 z.2)) :=
  (verified_action(zeroKeep1Fn)).congr (fun _ => rfl)
private noncomputable def zeroKeep1Tree : InvariantProgram zeroKeep1.plan.kernel := .infer _
private noncomputable def zeroKeep1Bound :
    OutputBound (fun z : (ℕ × List ℕ) × ℕ => (z, zeroEntry z.1 z.2)) :=
  Classical.choice (zeroKeep1.code.outputBound (ht := zeroKeep1.growth) zeroKeep1.plan.correct)
private noncomputable def zeroTab1Plan :
    Algorithm (fun x : ℕ × List ℕ => (x, (List.range x.1).map (zeroEntry x))) :=
  OwnedTabulate.plan zeroEntry zeroKeep1.plan (fun x => x.1)
private instance : Growth zeroTab1Plan.cost := by
  letI := zeroKeep1.growth
  change Growth (fun x : ℕ × List ℕ =>
    x.1 + 1 + OwnedTabulate.traverseWork zeroEntry zeroKeep1.plan (fun x => x.1) x)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zeroTab1Tree : InvariantProgram zeroTab1Plan.kernel :=
  OwnedTabulate.tree zeroEntry zeroKeep1.plan (fun x => x.1)
    zeroKeep1.code zeroKeep1Tree zeroKeep1Bound
private noncomputable def zeroTab1Region :
    VerifiedRegion (fun x : ℕ × List ℕ => (x, (List.range x.1).map (zeroEntry x))) :=
  VerifiedRegion.ofPlan zeroTab1Plan (compile_invariant_region(zeroTab1Tree))

private def zeroKeep2Fn (z : ((ℕ × List ℕ) × List ℕ) × ℕ) :
    (((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ := (z, 0)
private noncomputable def zeroKeep2 :
    VerifiedRegion (fun z : ((ℕ × List ℕ) × List ℕ) × ℕ => (z, zeroEntry z.1 z.2)) :=
  (verified_action(zeroKeep2Fn)).congr (fun _ => rfl)
private noncomputable def zeroKeep2Tree : InvariantProgram zeroKeep2.plan.kernel := .infer _
private noncomputable def zeroKeep2Bound :
    OutputBound (fun z : ((ℕ × List ℕ) × List ℕ) × ℕ => (z, zeroEntry z.1 z.2)) :=
  Classical.choice (zeroKeep2.code.outputBound (ht := zeroKeep2.growth) zeroKeep2.plan.correct)
private noncomputable def zeroTab2Plan :
    Algorithm (fun x : (ℕ × List ℕ) × List ℕ =>
      (x, (List.range x.1.2.length).map (zeroEntry x))) :=
  OwnedTabulate.plan zeroEntry zeroKeep2.plan (fun x => x.1.2.length)
private instance : Growth zeroTab2Plan.cost := by
  letI := zeroKeep2.growth
  change Growth (fun x : (ℕ × List ℕ) × List ℕ =>
    x.1.2.length + 1 +
      OwnedTabulate.traverseWork zeroEntry zeroKeep2.plan (fun x => x.1.2.length) x)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zeroTab2Tree : InvariantProgram zeroTab2Plan.kernel :=
  OwnedTabulate.tree zeroEntry zeroKeep2.plan (fun x => x.1.2.length)
    zeroKeep2.code zeroKeep2Tree zeroKeep2Bound
private noncomputable def zeroTab2Region :
    VerifiedRegion (fun x : (ℕ × List ℕ) × List ℕ =>
      (x, (List.range x.1.2.length).map (zeroEntry x))) :=
  VerifiedRegion.ofPlan zeroTab2Plan (compile_invariant_region(zeroTab2Tree))

private def packScanInit (z : ((ℕ × List ℕ) × List ℕ) × List ℕ) : ScanState :=
  ((z.1.1.2.length, 0, 1), z.1.1.2, z.1.2, z.2)

private def unpackScanFin (s : ScanState) : List ℕ × List ℕ × List ℕ × ℕ :=
  (s.2.1, s.2.2.1, s.2.2.2, s.1.2.2)

private theorem range_map_zero (n : ℕ) :
    (List.range n).map (fun _ => (0 : ℕ)) = List.replicate n 0 := by
  rw [List.map_const', List.length_range]

/-- Compiled `O(K + blocks.length + 1)` region computing `blockScan`. -/
noncomputable def blockScanRegion : VerifiedRegion blockScan :=
  ((((zeroTab1Region.thenDo zeroTab2Region).thenDo
    (verified_action(packScanInit))).thenDo
    scanLoopRegion).thenDo
    (verified_action(unpackScanFin))).congr (fun x => by
      change unpackScanFin (Countdown.output scanRem scanFlag scanStep
        (packScanInit ((x, (List.range x.1).map (zeroEntry x)),
          (List.range x.2.length).map (zeroEntry (x, (List.range x.1).map (zeroEntry x)))))) = _
      unfold blockScan packScanInit unpackScanFin zeroEntry
      simp only [range_map_zero])

theorem blockScanRegion_cost (x : ℕ × List ℕ) :
    blockScanRegion.plan.cost x ≤ 10 * (x.1 + x.2.length + 1) + 20 := by
  have hcharge (k : ℕ) (s : ScanState) :
      Countdown.charge scanFlag scanStep scanStepRegion.plan.cost k s = 3 * k + 1 := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      simp only [Countdown.charge, scanFlag, if_true]
      rw [ih]
      have h1 : scanStepRegion.plan.cost s = 1 := rfl
      omega
  have hc1 : zeroTab1Region.plan.cost x = 6 * x.1 + 4 :=
    ownedTabulate_action_cost (fun x : ℕ × List ℕ => x.1) zeroEntry zeroKeep1.plan (fun _ => rfl) x
  have hc2 : zeroTab2Region.plan.cost (x, (List.range x.1).map (zeroEntry x)) =
      6 * x.2.length + 4 :=
    ownedTabulate_action_cost (fun x : (ℕ × List ℕ) × List ℕ => x.1.2.length) zeroEntry
      zeroKeep2.plan (fun _ => rfl) (x, (List.range x.1).map (zeroEntry x))
  have hsplit : blockScanRegion.plan.cost x =
      zeroTab1Region.plan.cost x +
      zeroTab2Region.plan.cost (x, (List.range x.1).map (zeroEntry x)) +
      1 +
      scanLoopRegion.plan.cost
        (packScanInit ((x, (List.range x.1).map (zeroEntry x)),
          (List.range x.2.length).map (zeroEntry (x, (List.range x.1).map (zeroEntry x))))) + 1 :=
    rfl
  rw [hsplit, hc1, hc2]
  have h3 : scanLoopRegion.plan.cost
      (packScanInit ((x, (List.range x.1).map (zeroEntry x)),
        (List.range x.2.length).map (zeroEntry (x, (List.range x.1).map (zeroEntry x))))) =
      3 * x.2.length + 1 := hcharge x.2.length _
  rw [h3]
  omega

/-- Local ascending rank of `j : Fin J` inside its block `block j`. -/
def localRank {J K : ℕ} (block : Fin J → Fin K) (j : Fin J) :
    Fin (members block (block j)).card :=
  ((members block (block j)).orderIsoOfFin rfl).symm ⟨j, by simp [members]⟩

theorem member_localRank {J K : ℕ} (block : Fin J → Fin K) (j : Fin J) :
    member block (block j) (localRank block j) = j := by
  unfold member localRank
  have h := ((members block (block j)).orderIsoOfFin rfl).apply_symm_apply
    ⟨j, by simp [members]⟩
  exact congrArg Subtype.val h

theorem localRank_val {J K : ℕ} (block : Fin J → Fin K) (j : Fin J) :
    (localRank block j).val =
      (Finset.univ.filter fun j' : Fin J => block j' = block j ∧ j'.val < j.val).card := by
  let S := members block (block j)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let r : Fin S.card := localRank block j
  have her : (e r).val = j := member_localRank block j
  have hmem : ∀ x : Fin J,
      x ∈ Finset.univ.filter (fun j' : Fin J => block j' = block j ∧ j'.val < j.val) ↔
      ∃ t : Fin S.card, t.val < r.val ∧ (e t).val = x := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb, hlt⟩
      let t : Fin S.card := e.symm ⟨x, by simp [S, members, hb]⟩
      have het : (e t).val = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, by simp [S, members, hb]⟩)
      refine ⟨t, ?_, het⟩
      have h1 : e t < e r := by
        change (e t).val < (e r).val
        rw [het, her]; exact hlt
      exact e.lt_iff_lt.mp h1
    · rintro ⟨t, ht, rfl⟩
      have h1 : e t < e r := e.lt_iff_lt.mpr ht
      have hlt : (e t).val < (e r).val := h1
      rw [her] at hlt
      have hb : block (e t).val = block j := (Finset.mem_filter.mp (e t).property).2
      exact ⟨hb, hlt⟩
  have hbij : Finset.univ.filter (fun j' : Fin J => block j' = block j ∧ j'.val < j.val) =
      (Finset.univ.filter fun t : Fin S.card => t.val < r.val).image (fun t => (e t).val) := by
    ext x
    rw [Finset.mem_image]
    simpa [Finset.mem_filter] using hmem x
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
  have hfin : (Finset.univ.filter fun t : Fin S.card => t.val < r.val).card = r.val := by
    have hbij2 : Finset.univ.filter (fun t : Fin S.card => t.val < r.val) =
        (Finset.range r.val).attach.image
          (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) r.isLt⟩) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · intro ht
        exact ⟨⟨t.val, Finset.mem_range.mpr ht⟩, Fin.ext rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact Finset.mem_range.mp hx
    rw [hbij2, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  exact hfin.symm

/-- Exact specification of `blockScan` on `(K, List.ofFn fun j => (block j).val)`. -/
theorem blockScan_spec {J K : ℕ} (block : Fin J → Fin K) :
    let res := blockScan (K, List.ofFn fun j : Fin J => (block j).val)
    res.1 = (List.ofFn fun j : Fin J => (block j).val) ∧
    res.2.1.length = K ∧
    res.2.2.1.length = J ∧
    (∀ B : Fin K, res.2.1.getD B.val 0 = (members block B).card) ∧
    (∀ j : Fin J, res.2.2.1.getD j.val 0 = (localRank block j).val) ∧
    res.2.2.2 = blockArity block := by
  let blks := List.ofFn fun j : Fin J => (block j).val
  have hlenB : blks.length = J := by simp [blks]
  let cntPrefix (k : ℕ) (B : Fin K) : ℕ :=
    (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = B).card
  let maxPrefix (k : ℕ) : ℕ :=
    max 1 (Finset.univ.sup fun B : Fin K => cntPrefix k B)
  have hinv : ∀ (rem idx mx : ℕ) (cnts rnks : List ℕ),
      idx + rem = J →
      cnts.length = K →
      rnks.length = J →
      (∀ B : Fin K, cnts.getD B.val 0 = cntPrefix idx B) →
      (∀ j : Fin J, j.val < idx → rnks.getD j.val 0 = (localRank block j).val) →
      mx = maxPrefix idx →
      let fin := Countdown.run scanFlag scanStep rem ((rem, idx, mx), blks, cnts, rnks)
      fin.2.1 = blks ∧
        fin.2.2.1.length = K ∧ fin.2.2.2.length = J ∧
        (∀ B : Fin K, fin.2.2.1.getD B.val 0 = cntPrefix J B) ∧
        (∀ j : Fin J, j.val < J → fin.2.2.2.getD j.val 0 = (localRank block j).val) ∧
        fin.1.2.2 = maxPrefix J := by
    intro rem
    induction rem with
    | zero =>
      intro idx mx cnts rnks hsum hc hr hcv hrv hmx
      have hidx : idx = J := by omega
      subst hidx
      exact ⟨rfl, hc, hr, hcv, hrv, hmx⟩
    | succ rem ih =>
      intro idx mx cnts rnks hsum hc hr hcv hrv hmx
      simp only [Countdown.run, scanFlag, if_true]
      have hidxLt : idx < J := by omega
      let j0 : Fin J := ⟨idx, hidxLt⟩
      have hblk0 : blks.getD idx 0 = (block j0).val := by
        simp [blks, List.getD_eq_getElem?_getD, hidxLt, j0]
      let B0 : Fin K := block j0
      have hcB0 : cnts.getD B0.val 0 = cntPrefix idx B0 := hcv B0
      have hcntStep (B : Fin K) :
          (cnts.set (blks.getD idx 0) (cnts.getD (blks.getD idx 0) 0 + 1)).getD B.val 0 =
            cntPrefix (idx + 1) B := by
        rw [hblk0]
        by_cases hB : B = B0
        · subst hB
          have hltK : B0.val < cnts.length := hc.symm ▸ B0.isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hltK, Option.getD_some, hcB0]
          have hset : Finset.univ.filter (fun j : Fin J => j.val < idx + 1 ∧ block j = B0) =
              insert j0 (Finset.univ.filter fun j : Fin J => j.val < idx ∧ block j = B0) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hj : j.val = idx
              · left; exact Fin.ext hj
              · right; exact ⟨by omega, h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨by simp [j0], rfl⟩
              · exact ⟨by omega, h2⟩
          have hnot : j0 ∉ Finset.univ.filter (fun j : Fin J => j.val < idx ∧ block j = B0) := by
            simp [j0]
          dsimp only [cntPrefix]
          rw [hset, Finset.card_insert_of_notMem hnot]
        · have hne : B0.val ≠ B.val := fun h => hB (Fin.ext h.symm)
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
            hcv B]
          dsimp only [cntPrefix]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_cases hj : j.val = idx
            · exfalso; apply hB; rw [← h2]; exact congrArg block (Fin.ext hj)
            · omega
      have hrnkStep (j : Fin J) (hj : j.val < idx + 1) :
          (rnks.set idx (cnts.getD (blks.getD idx 0) 0)).getD j.val 0 = (localRank block j).val := by
        by_cases heq : j.val = idx
        · have hj0 : j = j0 := Fin.ext heq
          subst hj0
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hr.symm ▸ hidxLt),
            Option.getD_some, hblk0, hcB0, localRank_val]
          dsimp only [cntPrefix, B0, j0]
          congr 1; ext x; simp [and_comm]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
            ← List.getD_eq_getElem?_getD]
          exact hrv j (by omega)
      have hmxStep :
          (if mx < cnts.getD (blks.getD idx 0) 0 + 1
            then cnts.getD (blks.getD idx 0) 0 + 1 else mx) = maxPrefix (idx + 1) := by
        rw [hblk0, hcB0, hmx]
        have h1 : (if maxPrefix idx < cntPrefix idx B0 + 1
            then cntPrefix idx B0 + 1 else maxPrefix idx) =
            max (maxPrefix idx) (cntPrefix idx B0 + 1) := by
          split_ifs <;> omega
        rw [h1]
        have hstepB (B : Fin K) :
            cntPrefix (idx + 1) B = if B = B0 then cntPrefix idx B0 + 1 else cntPrefix idx B := by
          rw [← hcntStep B, hblk0]
          by_cases hB : B = B0
          · subst hB
            rw [if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self (hc.symm ▸ B0.isLt),
              Option.getD_some, hcB0]
          · rw [if_neg hB, List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (fun h => hB (Fin.ext h.symm)), ← List.getD_eq_getElem?_getD,
              hcv B]
        apply le_antisymm
        · refine max_le ?_ ?_
          · refine max_le (le_max_left _ _) ?_
            refine le_trans ?_ (le_max_right _ _)
            refine Finset.sup_mono_fun fun B _ => ?_
            rw [hstepB B]; split_ifs with hB
            · subst hB; omega
            · omega
          · refine le_trans ?_ (le_max_right _ _)
            have hle := Finset.le_sup (f := fun B : Fin K => cntPrefix (idx + 1) B)
              (Finset.mem_univ B0)
            simpa [hstepB B0] using hle
        · refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_
          refine Finset.sup_le fun B _ => ?_
          rw [hstepB B]
          split_ifs with hB
          · exact le_max_right _ _
          · exact le_trans (Finset.le_sup (f := fun B => cntPrefix idx B) (Finset.mem_univ B))
              (le_trans (le_max_right _ _) (le_max_left _ _))
      have hfin := ih (idx + 1) _ _ _ (by omega) (by simp [hc]) (by simp [hr])
        hcntStep hrnkStep hmxStep
      exact hfin
  have h0 := hinv J 0 1 (List.replicate K 0) (List.replicate J 0) (by omega) (by simp) (by simp)
    (fun B => by simp [cntPrefix]) (fun j hj => by omega) (by
      unfold maxPrefix cntPrefix
      simp)
  have hcntJ (B : Fin K) : cntPrefix J B = (members block B).card := by
    dsimp only [cntPrefix, members]
    congr 1; ext j; simp
  have hmxJ : maxPrefix J = blockArity block := by
    unfold maxPrefix blockArity
    congr 1
    exact Finset.sup_congr rfl fun B _ => hcntJ B
  obtain ⟨h0b, h1, h2, h3, h4, h5⟩ := h0
  dsimp only [blockScan, Countdown.output, scanRem]
  have hfinEq : Countdown.run scanFlag scanStep blks.length
      ((blks.length, 0, 1), blks, List.replicate K 0, List.replicate blks.length 0) =
      Countdown.run scanFlag scanStep J
      ((J, 0, 1), blks, List.replicate K 0, List.replicate J 0) := by
    rw [hlenB]
  rw [hfinEq]
  exact ⟨h0b, h1, h2, fun B => (h3 B).trans (hcntJ B), fun j => h4 j j.isLt, h5.trans hmxJ⟩

/-! ## 5. `SignedRatio.Fits`, `CircuitStore` metric, and `logScale` helpers -/

theorem ratio_fits_grid (num U : ℕ) (hnum : num ≤ U ^ 2) :
    SignedRatio.Fits ((num, 0), U) (2 * Nat.clog 2 U + 1) := by
  have hU : U ≤ 2 ^ Nat.clog 2 U := Nat.le_pow_clog (by decide) U
  have hsq : U ^ 2 ≤ 2 ^ (2 * Nat.clog 2 U) := by
    calc U ^ 2 ≤ (2 ^ Nat.clog 2 U) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = 2 ^ (2 * Nat.clog 2 U) := by rw [← pow_mul, Nat.mul_comm]
  have hpow : 2 ^ (2 * Nat.clog 2 U) ≤ 2 ^ (2 * Nat.clog 2 U + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow1 : 2 ^ Nat.clog 2 U ≤ 2 ^ (2 * Nat.clog 2 U + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, hU.trans hpow1⟩
  change num + 0 ≤ 2 ^ (2 * Nat.clog 2 U + 1)
  omega

theorem ratio_fits_zero (W : ℕ) : SignedRatio.Fits ((0, 0), 0) W :=
  ⟨by change 0 + 0 ≤ 2 ^ W; exact Nat.zero_le _, by change 0 ≤ 2 ^ W; exact Nat.zero_le _⟩

theorem ratio_model_grid (num U : ℕ) :
    SignedRatio.model ((num, 0), U) = (num : ℝ) / U := by
  unfold SignedRatio.model FixedGrid.raw
  simp

theorem clog_le_logScale {α : Type} [PublicInput α] (x : α) (m : ℕ)
    (hm : m ≤ PublicInput.R x) : Nat.clog 2 m ≤ logScale x := by
  unfold logScale
  exact (Nat.clog_mono_right 2 hm).trans (Nat.le_succ _)

/-- General `inputMetric` bound for `CircuitStore` from its length and value caps. -/
theorem circuitStore_inputMetric_le (s : CircuitStore) (V : ℕ)
    (h1 : s.1 ≤ V)
    (h2len : s.2.1.length ≤ V)
    (h2val : ∀ d ∈ s.2.1, d.1 ≤ V ∧ d.2.1 ≤ V ∧ d.2.2 ≤ V)
    (h3len : s.2.2.length ≤ V)
    (h3val : ∀ r ∈ s.2.2, r.1 ≤ V ∧ r.2.1 ≤ V ∧ r.2.2.1 ≤ V ∧
      r.2.2.2.1.1 ≤ V ∧ r.2.2.2.1.2 ≤ V ∧ r.2.2.2.2 ≤ V) :
    inputMetric s ≤ max V (3 + 3 * s.2.1.length + 6 * s.2.2.length) := by
  set cap := max V (3 + 3 * s.2.1.length + 6 * s.2.2.length)
  have hV : V ≤ cap := le_max_left _ _
  have hlen : (Formalgo.Code.encode (Value := ℕ) s).length ≤ cap := by
    have henc : (Formalgo.Code.encode (Value := ℕ) s).length =
        3 + 3 * s.2.1.length + 6 * s.2.2.length := by
      have hlen1 : (Formalgo.Code.encode (Value := ℕ) s.2.1).length = 1 + 3 * s.2.1.length := by
        rw [code_encode_list, List.length_cons, List.length_flatMap]
        have hm : s.2.1.map (fun d : ℕ × ℕ × ℕ => (Formalgo.Code.encode (Value := ℕ) d).length) =
            List.replicate s.2.1.length 3 := by
          apply List.ext_getElem <;> simp [Formalgo.Code.encode]
        rw [hm, List.sum_replicate, smul_eq_mul]; omega
      have hlen2 : (Formalgo.Code.encode (Value := ℕ) s.2.2).length = 1 + 6 * s.2.2.length := by
        rw [code_encode_list, List.length_cons, List.length_flatMap]
        have hm : s.2.2.map
            (fun r : Rational.RatRow => (Formalgo.Code.encode (Value := ℕ) r).length) =
            List.replicate s.2.2.length 6 := by
          apply List.ext_getElem <;> simp [Formalgo.Code.encode]
        rw [hm, List.sum_replicate, smul_eq_mul]; omega
      change (Formalgo.Code.encode (Value := ℕ) s.1 ++
        (Formalgo.Code.encode (Value := ℕ) s.2.1 ++
          Formalgo.Code.encode (Value := ℕ) s.2.2)).length = _
      simp only [List.length_append, hlen1, hlen2, code_encode_nat, List.length_singleton]
      omega
    rw [henc]
    exact le_max_right _ _
  refine WordMetric.metric_le ?_ hlen
  refine WordMetric.prod (WordMetric.nat (h1.trans hV)) ?_
  refine WordMetric.prod ?_ ?_
  · refine WordMetric.list (h2len.trans hV) fun d hd => ?_
    obtain ⟨a, b, c⟩ := h2val d hd
    exact WordMetric.prod (WordMetric.nat (a.trans hV))
      (WordMetric.prod (WordMetric.nat (b.trans hV)) (WordMetric.nat (c.trans hV)))
  · refine WordMetric.list (h3len.trans hV) fun r hr => ?_
    obtain ⟨a, b, c, d1, d2, e⟩ := h3val r hr
    exact WordMetric.prod (WordMetric.nat (a.trans hV))
      (WordMetric.prod (WordMetric.nat (b.trans hV))
        (WordMetric.prod (WordMetric.nat (c.trans hV))
          (WordMetric.prod
            (WordMetric.prod (WordMetric.nat (d1.trans hV)) (WordMetric.nat (d2.trans hV)))
            (WordMetric.nat (e.trans hV)))))

/-- Bound `Fits cap` on `NetData.sections` when `cap ≥ max (max 8 (d.n + d.m + 1)) (d.U ^ 2)`. -/
theorem netSections_fits (d : NetData) (hv : d.Valid) (cap : ℕ)
    (h8 : 8 ≤ cap) (hn : d.n ≤ cap) (hm : d.m ≤ cap) (hU2 : d.U ^ 2 ≤ cap) :
    ∀ sec ∈ d.sections, WordMetric.Fits cap sec := by
  have hU1 : 1 ≤ d.U := hv.eps_pos.trans hv.eps_le
  have hU : d.U ≤ cap := (show d.U ≤ d.U ^ 2 by nlinarith).trans hU2
  have heps : d.eps ≤ cap := hv.eps_le.trans hU
  have hdel : d.delta ≤ cap := hv.delta_le.trans hU
  have hsm (z : ℤ) (hz : d.Small z) : z.toNat ≤ cap ∧ (-z).toNat ≤ cap := by
    have : z.natAbs ≤ d.U ^ 2 := hz
    constructor <;> omega
  intro sec hsec
  simp only [NetData.sections, List.mem_cons, List.not_mem_nil, or_false] at hsec
  rcases hsec with rfl | rfl | rfl
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simpa using hm) fun r hr => ?_
    rw [List.mem_ofFn] at hr
    obtain ⟨e, rfl⟩ := hr
    have hlen : (d.edgeRow e).length = 8 := by simp [NetData.edgeRow, NetData.signed]
    refine WordMetric.list (by omega) fun w hw => ?_
    simp only [NetData.edgeRow, NetData.signed, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    have hl := hsm _ (hv.lower_small e)
    have hu := hsm _ (hv.upper_small e)
    have hs := hsm _ (hv.start_small e)
    have ht : (d.tail e).val ≤ cap := (d.tail e).isLt.le.trans hn
    have hh : (d.head e).val ≤ cap := (d.head e).isLt.le.trans hn
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simpa using hn) fun r hr => ?_
    rw [List.mem_ofFn] at hr
    obtain ⟨v, rfl⟩ := hr
    have hd := hsm _ (hv.demand_small v)
    refine WordMetric.list (by simp [NetData.signed]; omega) fun w hw => ?_
    simp only [NetData.signed, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact WordMetric.nat (by omega)

end BlockFlow.Word.Applications.Direct
