import BlockFlow.Ipm.Nonlinear.Words.Runtime.SparseSums
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockBatch

/-! # Sparse gathering by block-column incidence
An incidence record contains exactly the original nonzero rows of a
column in the selected block. Each row refers to its global primal
coordinate and the corresponding local response slot, and carries the
signed truncated matrix coefficient. Only those recorded rows and the
one old price are read to build the correction batch item. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Incident
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

abbrev Row := Nat × Nat × Parts
abbrev Column := Nat × Nat × List Row

def item (n : ℕ) (z : Mutable) (answer : List Parts) (col : Column) : PatchBatch.Item :=
  let d := PatchBatch.change n (col.2.2.map fun u =>
    (u.2.2,Storage.read z.1.1 u.1,Storage.read answer u.2.1))
  (col.1,col.2.1,d,(Storage.read z.1.2.1 col.1).1)

def items (n : ℕ) (z : Mutable) (answer : List Parts) (cols : List Column) :
    List PatchBatch.Item :=
  cols.map (item n z answer)

/-- Reference original true block-column support. The actual gather
traverses the supplied compact columns in this order. -/
noncomputable def support (S : SaddleSystem) (i : Fin S.q) : List (Fin S.p) :=
  (List.finRange S.p).filter fun j=>decide (S.mBlock i j≠0)

/-- Only original nonzero matrix entries in the selected block. -/
noncomputable def rowSupport (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    List (Fin S.N) :=
  (List.finRange S.N).filter fun c=>decide (S.blk c=i ∧ S.M c j≠0)

noncomputable def column (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (j : Fin S.p) : Column :=
  (j.val,Sampler.blockGridMass S n i j,
    (rowSupport S i j).map fun c => (c.val,slot c,truncateReal n (S.M c j)))

noncomputable def columns (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) : List Column :=
  (support S i).map (column S n i slot)

theorem support_nodup (S : SaddleSystem) (i : Fin S.q) : (support S i).Nodup :=
  (List.nodup_finRange S.p).filter _

theorem support_mem (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    j∈support S i ↔ S.mBlock i j≠0 := by
  simp [support]

theorem rowSupport_nodup (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    (rowSupport S i j).Nodup :=
  (List.nodup_finRange S.N).filter _

theorem rowSupport_mem (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) (c : Fin S.N) :
    c∈rowSupport S i j ↔ S.blk c=i ∧ S.M c j≠0 := by
  simp [rowSupport]

-- Sketch: the supplied local slot points to the new decoded response.
-- The old primal and old price are the actual retained records. The
-- sparse row list is exactly the incidence's original nonzero entries,
-- so the existing local signed-change lemma and static mass lemma
-- give both exact integer numerator interpretations.
theorem item_spec (S : SaddleSystem) {n : ℕ} (hn : 0<n) (z : Mutable)
    (i : Fin S.q) (slot : Fin S.N → ℕ) (answer : List Parts)
    (w : Fin S.N → Parts)
    (hw : ∀ c, S.blk c=i → value n (Storage.read answer (slot c))=value n (w c))
    (j : Fin S.p) :
    let u := item n z answer (column S n i slot j)
    u.1=j.val ∧ u.2.2.2=(readState S z).2 j ∧
    (u.2.1:ℝ)/(n:ℝ)=(SamplingMagnitudes.ofGrid S n hn).system.mBlock i j ∧
    raw u.2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (fun c=>value n (w c)) i j := by
  dsimp only [item,column]
  refine ⟨rfl,rfl,Sampler.blockGridMass_scaled S hn i j,?_⟩
  simp only [List.map_map,Function.comp_def]
  have h := PatchBatch.change_value (i:=i) hn j (rowSupport S i j)
    (rowSupport_nodup S i j) (fun c hc=>(rowSupport_mem S i j c).mp hc |>.1)
    (fun c hi hj=>(rowSupport_mem S i j c).mpr ⟨hi,hj⟩)
    (readState S z).1 (fun c=>Storage.read answer (slot c))
  refine h.trans ?_
  unfold gridDelta
  apply sum_congr rfl
  intro c hc
  dsimp only
  rw [hw c (mem_filter.mp hc).2]
  rfl

-- Sketch: specialize the integer mass representation to the actual
-- trial grid; its sampling system is definitionally the same rounded
-- magnitude system. No singleton condition is present.
theorem item_grid {S : SaddleSystem} {D K : ℕ} (t : Trial S D K)
    {n : ℕ} (hs : 2^t.sampleBits≤n) (z : Mutable)
    (i : Fin S.q) (slot : Fin S.N → ℕ) (answer : List Parts)
    (w : Fin S.N → Parts)
    (hw : ∀ c,S.blk c=i → value n (Storage.read answer (slot c))=value n (w c))
    (j : Fin S.p) :
    let u := item n z answer (column S n i slot j)
    u.1=j.val ∧ u.2.2.2=(readState S z).2 j ∧
    (u.2.1:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.mBlock i j ∧
    raw u.2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (fun c=>value n (w c)) i j :=
  item_spec S (Nat.one_le_two_pow.trans hs) z i slot answer w hw j

theorem items_columns (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    items n z answer (columns S n i slot)=
      (support S i).map (fun j=>item n z answer (column S n i slot j)) := by
  simp [items,columns,List.map_map,Function.comp_def]

-- Sketch: the reference support has one occurrence per nonzero
-- block-column incidence. Thus the actual emitted column list has
-- at most the trial's local support cap many items.
theorem support_count (S : SaddleSystem) (i : Fin S.q) :
    (support S i).length=(univ.filter fun j=>S.mBlock i j≠0).card := by
  have he : (support S i).toFinset=univ.filter fun j=>S.mBlock i j≠0 := by
    ext j
    simp [support_mem]
  rw [← he,List.toFinset_card_of_nodup (support_nodup S i)]

theorem columns_count {S : SaddleSystem} {D K : ℕ} (t : Trial S D K)
    (n : ℕ) (i : Fin S.q) (slot : Fin S.N → ℕ) :
    (columns S n i slot).length≤t.Lc := by
  rw [columns,List.length_map,support_count]
  exact t.support i

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Incident
