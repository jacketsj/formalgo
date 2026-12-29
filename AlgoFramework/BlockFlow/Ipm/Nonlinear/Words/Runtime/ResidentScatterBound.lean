import BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionWords
import Engine.FixedGridLayoutBounds

/-! # Raw live-size bounds for sparse block scatter

All writes are indexed replacements. They preserve array lengths
and have additive norm and heap growth, including repeated or
out-of-range keys. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control

namespace ResidentSize

def ColumnWithin (P A W : ℕ) (u : Updates.ColumnUpdate) : Prop :=
  magnitude u.2.1 ≤ P ∧ magnitude u.2.2.1.1 ≤ A ∧ u.2.2.1.2 ≤ A ∧
    u.2.2.2.1 ≤ W ∧ u.2.2.2.2 ≤ W

private theorem put_live {P A L H : ℕ} {s : Mutable}
    (h : LiveWithin P A L H s) (u : Update.Entry) (hu : magnitude u.2≤P) :
    LiveWithin P A (L+P) H (Update.put s.1 u,s.2) := by
  refine ⟨h.coordinates.setPrimal _ hu,?_,?_,h.heap⟩
  · simp only [Update.put,setPrimal_columns]
    exact h.cache
  · change (setPrimal s.1 u.1 u.2).2.2≤_
    unfold setPrimal
    split
    · dsimp only
      have hn := h.norm
      have hnew := (normalize_magnitude u.2).trans hu
      change absNumerator u.2≤P at hnew
      omega
    · exact h.norm.trans (Nat.le_add_right _ _)

private theorem primals_live {P A L H : ℕ} {s : Mutable}
    (h : LiveWithin P A L H s) (us : List Update.Entry)
    (hu : ∀ u∈us,magnitude u.2≤P) :
    LiveWithin P A (L+us.length*P) H (Update.primals us s.1,s.2) := by
  induction us generalizing s L with
  | nil => simpa [Update.primals] using h
  | cons u us ih =>
    have he := put_live h u (hu u (by simp))
    have ht := ih he (fun u hu' => hu u (List.mem_cons_of_mem _ hu'))
    change LiveWithin P A (L+(us.length+1)*P) H
      (Update.primals us (Update.put s.1 u),s.2)
    convert ht using 1 <;> ring

private theorem columnWrites_live {P A L H W : ℕ} {s : Mutable}
    (h : LiveWithin P A L H s) (a : Shape) (us : List Updates.ColumnUpdate)
    (hu : ∀ u∈us,ColumnWithin P A W u) :
    LiveWithin P A (L+us.length*P) (H+us.length*(2*W)) (us.foldl (applyPrice a) s) := by
  induction us generalizing s L H with
  | nil => simpa using h
  | cons u us ih =>
    have he := hu u (by simp)
    have hstep := h.applyPrice a he.1 ⟨he.2.1,he.2.2.1⟩ he.2.2.2
    have ht := ih hstep (fun v hv=>hu v (List.mem_cons_of_mem _ hv))
    simpa only [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using ht

theorem apply_live {P A L H W : ℕ} (x : Update.Input)
    (h : LiveWithin P A L H x.2.2.2.2)
    (hp : ∀ u∈x.2.2.1,magnitude u.2≤P)
    (hw : x.2.2.2.1.2≤W)
    (hu : ∀ u∈x.2.2.2.1.1,ColumnWithin P A W u) :
    LiveWithin P A (L+(x.2.2.1.length+x.2.2.2.1.1.length)*P)
      (H+(2*x.2.2.2.1.1.length+1)*W) (Update.apply x) := by
  have hpre := primals_live h x.2.2.1 hp
  have hheap := Engine.NaturalMassTree.replace_word_le
    (x.1.2.2.1,x.1.2.2.2,x.2.2.2.2.2,x.1.1+x.2.1,x.2.2.2.1.2) h.heap
  have hstart : LiveWithin P A (L+x.2.2.1.length*P) (H+W) (Update.start x) :=
    ⟨hpre.coordinates,hpre.cache,hpre.norm,fun v hv=>(hheap v hv).trans (Nat.add_le_add_left hw _)⟩
  have ht := columnWrites_live hstart x.1 x.2.2.2.1.1 hu
  unfold Update.apply
  convert ht using 1 <;> ring

private theorem put_lengths (u : Update.Entry) (s : Mutable) :
    mutableLengths (Update.put s.1 u,s.2) = mutableLengths s := by
  simp [mutableLengths,Update.put]

private theorem primals_lengths (us : List Update.Entry) (s : Mutable) :
    mutableLengths (Update.primals us s.1,s.2) = mutableLengths s := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    change mutableLengths (Update.primals us (Update.put s.1 u),s.2)=_
    rw [ih (Update.put s.1 u,s.2),put_lengths]

theorem price_lengths (a : Shape) (s : Mutable) (u : Updates.ColumnUpdate) :
    mutableLengths (applyPrice a s u)=mutableLengths s := by
  unfold mutableLengths applyPrice setColumn writeLeaf
  simp only [setColumnState_primal,setColumnState_columns,List.length_set]
  rw [Engine.NaturalMassTree.replace_length,Engine.NaturalMassTree.replace_length]

theorem apply_lengths (x : Update.Input) :
    mutableLengths (Update.apply x)=mutableLengths x.2.2.2.2 := by
  have hfold (us : List Updates.ColumnUpdate) (s : Mutable) :
      mutableLengths (us.foldl (applyPrice x.1) s)=mutableLengths s := by
    induction us generalizing s with
    | nil => rfl
    | cons u us ih => rw [List.foldl_cons,ih,price_lengths]
  rw [Update.apply,hfold]
  have he : mutableLengths (Update.start x)=
      mutableLengths (Update.primals x.2.2.1 x.2.2.2.2.1,x.2.2.2.2.2) := by
    unfold Update.start mutableLengths writeLeaf
    rw [Engine.NaturalMassTree.replace_length]
  rw [he,primals_lengths]

end ResidentSize
end BlockFlow.Ipm.Nonlinear.Words.Runtime
