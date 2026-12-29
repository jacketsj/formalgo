import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentScatterBound
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceTransactionWords

/-! # Unconditional size bounds for compact finite block emission

The immutable input caps the number and magnitudes of sparse rows.
The response supplies bounded primal words. Every signed cache
increment is a sum of bounded local differences, every price is
bounded by the static dyadic cap, and leaf growth is affine in the
incoming cache bound. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentSize
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open MachineKit.Control

private theorem read_bound {B : Type} [Inhabited B] {xs : List B} {p : B→Prop}
    (h0 : p default) (h : ∀ u∈xs,p u) (i : Nat) : p (Storage.read xs i) := by
  unfold Storage.read Coordinates.read
  by_cases hi : i<xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : xs.length ≤ i)]
    exact h0

theorem response_read {P : Nat} {xs : List Parts}
    (h : ∀ u∈xs,magnitude u ≤ P) (i : Nat) : magnitude (Storage.read xs i) ≤ P :=
  read_bound (by change 0 ≤ P; omega) h i

private theorem sum_bound {B : Type} (xs : List B) (f : B→Nat) (K : Nat)
    (h : ∀ u∈xs,f u ≤ K) : (xs.map f).sum ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons u us ih =>
    have he := h u (by simp)
    have ht := ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

structure PriceWithin (C P : Nat) (pt : PriceTable) (n : Nat) : Prop where
  grid : n ≤ C
  cap : 2*n*pt.1 ≤ P
  column : ∀ z∈pt.2.2,magnitude z.1 ≤ C ∧ z.2 ≤ C

def PriceWithin.read {C P : Nat} {pt : PriceTable} {n : Nat}
    (h : PriceWithin C P pt n) (j : Nat) :
    magnitude (Storage.read pt.2.2 j).1 ≤ C ∧ (Storage.read pt.2.2 j).2 ≤ C :=
  read_bound (by change 0 ≤ C ∧ 0 ≤ C; omega) h.column j

theorem price_live {C P A L H : Nat} {pt : PriceTable} {n : Nat}
    (hp : PriceWithin C P pt n) {s : Mutable} (h : LiveWithin P A L H s)
    (a : Shape) (j : Nat) :
    LiveWithin P A (L+P) (H+2*leafAllowance C P A)
      (PriceTransactionWords.output ((pt,n,s,j),a)).1 := by
  let u := pt.update n s j
  have hv : magnitude u.2.1 ≤ P :=
    (Price.cachedPredict_magnitude_le (pt.call n s j).2.1).trans
      (max_le (h.coordinates.readPrice j) hp.cap)
  have hc := h.readCache j
  have hz := hp.read j
  have hl := Updates.columnUpdate_leaf_bound (j:=j) hp.grid hv hz.1 hz.2 hc.2
  exact h.applyPrice a hv hc hl

/-- Immutable bounds for a compact block, including malformed local
prefix ends: each row traversal is clamped to its payload length. -/
structure LocalWithin (C : Nat) (ms : List Members.Member) (cs : IncidentWords.Table) : Prop where
  members : ms.length ≤ C
  headers : cs.1.length ≤ C
  rows : cs.2.2.length ≤ C
  offset : ∀ u∈ms,magnitude u.2.2 ≤ C
  mass : ∀ u∈cs.1,u.2 ≤ C
  coeff : ∀ u∈cs.2.2,magnitude u.2.2 ≤ C

def cacheIncrement (C P : Nat) := C*(2*C*P)+C*(C*(C+P))
def blockLeafCap (C P A : Nat) := (C+1)*leafAllowance C P A

private theorem incident_dot {C P A L H : Nat} {x : IncidentWords.Input}
    (hs : LiveWithin P A L H x.2.1)
    (ha : ∀ v∈x.2.2.1,magnitude v ≤ P)
    (hr : (IncidentWords.segment x).2.length ≤ C)
    (hc : ∀ u∈(IncidentWords.segment x).2,magnitude u.2.2 ≤ C) (j : Nat) :
    magnitude (IncidentWords.rawDot (x,j)) ≤ C*(2*C*P) := by
  have hterm (l : Nat) : magnitude (IncidentWords.term (x,j) l) ≤ 2*C*P := by
    let r := IncidentWords.row (x,j) l
    have hm : magnitude r.2.2 ≤ C := read_bound (by change 0 ≤ C; omega) hc _
    have hnew := response_read ha r.2.1
    have hold := hs.coordinates.readPrimal r.1
    unfold IncidentWords.term
    dsimp only
    calc
      _  ≤  magnitude r.2.2 * magnitude (sub (Storage.read x.2.2.1 r.2.1)
          (Storage.read x.2.1.1.1 r.1)) := rawMul_magnitude _ _
      _  ≤  C*(P+P) := Nat.mul_le_mul hm ((sub_magnitude _ _).trans (Nat.add_le_add hnew hold))
      _ = 2*C*P := by ring
  have hf (ls : List Nat) (s : Parts) :
      magnitude (ls.foldl (IncidentWords.step (x,j)) s) ≤ magnitude s+ls.length*(2*C*P) := by
    induction ls generalizing s with
    | nil => simp
    | cons l ls ih =>
      rw [List.foldl_cons]
      have he : magnitude (IncidentWords.step (x,j) s l) ≤ magnitude s+2*C*P := by
        have ht := hterm l
        unfold IncidentWords.step IncidentWords.accum magnitude at *
        omega
      have ht := ih (IncidentWords.step (x,j) s l)
      rw [List.length_cons,Nat.succ_mul]
      omega
  have hl : IncidentWords.rowLength (x,j) ≤ C := (Nat.min_le_right _ _).trans ((Nat.sub_le _ _).trans hr)
  unfold IncidentWords.rawDot
  simpa [magnitude] using (hf (List.range (IncidentWords.rowLength (x,j))) (0,0)).trans
    (by simpa [magnitude] using Nat.mul_le_mul_right (2*C*P) hl)

theorem incident_items {C P A L H : Nat} {n : Nat} {s : Mutable} {ans : List Parts}
    {ms : List Members.Member} {cs : IncidentWords.Table}
    (h : LiveWithin P A L H s) (ha : ∀ v∈ans,magnitude v ≤ P)
    (hs : LocalWithin C ms cs) :
    ∀ u∈IncidentWords.output (n,s,ans,cs),
      u.2.1 ≤ C ∧ magnitude u.2.2.1 ≤ C*(2*C*P) ∧ magnitude u.2.2.2 ≤ P := by
  intro u hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  have hm : (Storage.read cs.1 j).2 ≤ C := read_bound (by change 0 ≤ C; omega) hs.mass j
  have hp := h.coordinates.readPrice (Storage.read cs.1 j).1
  have hd := incident_dot (x:=(n,s,ans,cs)) h ha hs.rows hs.coeff j
  exact ⟨hm,(normalize_magnitude _).trans hd,hp⟩

private theorem member_norm {C P n : Nat} {ms : List Members.Member} {f : Members.Member→Parts}
    (hn : n ≤ C) (hl : ms.length ≤ C) (hf : ∀ u∈ms,magnitude (f u) ≤ P) :
    Members.norm n f ms ≤ C*(C+P) := by
  unfold Members.norm PatchBatch.coefficient
  rw [List.map_map]
  exact (sum_bound ms _ _ (fun u hu=>Nat.add_le_add hn ((normalize_magnitude _).trans (hf u hu)))).trans
    (Nat.mul_le_mul_right _ hl)

private theorem member_base {C P n : Nat} {ms : List Members.Member} {f : Members.Member→Parts}
    (hn : n ≤ C) (hl : ms.length ≤ C) (hf : ∀ u∈ms,magnitude (f u) ≤ P)
    (ho : ∀ u∈ms,magnitude u.2.2 ≤ C) (A : Nat) :
    Members.base n f ms ≤ C*leafAllowance C P A := by
  unfold Members.base
  rw [BlockMass.mass_sum,List.map_map]
  exact (sum_bound ms _ _ (fun u hu=>Price.blockLeaf_bound hn (hf u hu) (ho u hu) A)).trans
    (Nat.mul_le_mul_right _ hl)

theorem column_patch_bound {C P A L H : Nat} {pt : PriceTable} {n before after : Nat}
    {s : Mutable} {u : PatchBatch.Item} {R : Nat}
    (hp : PriceWithin C P pt n) (h : LiveWithin P A L H s)
    (hm : u.2.1 ≤ C) (hd : magnitude u.2.2.1 ≤ C*(2*C*P)) (hv : magnitude u.2.2.2 ≤ P)
    (hb : after ≤ C*(C+P)) :
    ColumnWithin P (A+cacheIncrement C P) (leafAllowance C P (A+cacheIncrement C P))
      (columnPatch pt n before after s (PatchBatch.patch n pt.1 R u)) := by
  let v := aggregateCorrection n pt.1 u.2.2.2 u.2.2.1 R
  have hv' : magnitude v ≤ P :=
    (Price.correctPrice_magnitude_le (aggregateCorrectionInput n pt.1 u.2.2.2 u.2.2.1 R)).trans
      (max_le hv hp.cap)
  have hold := h.readCache u.1
  let z := changeBlockCache (Storage.read s.1.2.1 u.1).2 u.2.2.1 u.2.1 before after
  have hd' : magnitude z.1 ≤ A+cacheIncrement C P := by
    unfold z changeBlockCache cacheIncrement
    have hh := (add_magnitude _ _).trans (Nat.add_le_add hold.1 hd)
    exact hh.trans (by omega)
  have hw : z.2 ≤ A+cacheIncrement C P := by
    unfold z changeBlockCache cacheIncrement
    have hh := Nat.mul_le_mul hm hb
    dsimp only
    omega
  have hc := hp.read u.1
  have hl := Updates.columnUpdate_leaf_bound (j:=u.1) hp.grid hv' hc.1 hc.2 hw
  exact ⟨hv',hd',hw,hl⟩

theorem emitted_live {C P A L H : Nat} {x : TransactionWords.Input}
    (hp : PriceWithin C P x.1.1 x.1.2.1)
    (h : LiveWithin P A L H x.1.2.2.1)
    (ha : ∀ v∈x.1.2.2.2.1,magnitude v ≤ P)
    (hs : LocalWithin C x.1.2.2.2.2.1 x.1.2.2.2.2.2) :
    LiveWithin P (A+cacheIncrement C P) (L+2*C*P)
      (H+(2*C+1)*blockLeafCap C P (A+cacheIncrement C P)) (TransactionWords.output x).1 := by
  let s := x.1.2.2.1
  let ans := x.1.2.2.2.1
  let ms := x.1.2.2.2.2.1
  let cs := x.1.2.2.2.2.2
  let pt := x.1.1
  let n := x.1.2.1
  let items := IncidentWords.output (n,s,ans,cs)
  let before := Members.norm n (Members.current s) ms
  let after := Members.norm n (Members.nextWord ans) ms
  let oldBase := Members.base n (Members.current s) ms
  let newBase := Members.base n (Members.nextWord ans) ms
  let u := TransactionWords.updateInput x
  have he : u=(x.2.1,x.2.2,Members.writes ans ms,
      blockBatchOutput pt n pt.1 before after oldBase newBase s items,s) := rfl
  have hwrite : ∀ v∈u.2.2.1,magnitude v.2 ≤ P := by
    rw [he]
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact response_read ha _
  have hafter := member_norm hp.grid hs.members
    (f:=Members.nextWord ans) (fun w _=>response_read ha w.2.1)
  have hbase := member_base hp.grid hs.members (f:=Members.nextWord ans)
    (fun w _=>response_read ha w.2.1) hs.offset (A+cacheIncrement C P)
  have hW : u.2.2.2.1.2 ≤ blockLeafCap C P (A+cacheIncrement C P) := by
    rw [he]
    change newBase ≤ _
    unfold newBase blockLeafCap
    exact hbase.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  have hcols : ∀ v∈u.2.2.2.1.1,ColumnWithin P (A+cacheIncrement C P)
      (blockLeafCap C P (A+cacheIncrement C P)) v := by
    rw [he]
    intro v hv
    change v∈columnPatches pt n before after s (PatchBatch.output (n,pt.1,oldBase,items)) at hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hm,hd,hv⟩ := incident_items (ms:=ms) h ha hs b hb
    have hc := column_patch_bound hp h hm hd hv hafter
      (before:=before) (R:=PatchBatch.rate n oldBase items)
    have hle : leafAllowance C P (A+cacheIncrement C P) ≤
        blockLeafCap C P (A+cacheIncrement C P) := by unfold blockLeafCap; nlinarith
    exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1.trans hle,hc.2.2.2.2.trans hle⟩
  have hy := apply_live u (h.widen le_rfl (Nat.le_add_right _ _) le_rfl le_rfl) hwrite hW hcols
  have hlen := TransactionWords.emitted_lengths x.1
  have hm : u.2.2.1.length ≤ C := hlen.1.trans_le hs.members
  have hc : u.2.2.2.1.1.length ≤ C := hlen.2.trans_le hs.headers
  exact hy.widen le_rfl le_rfl
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentSize
