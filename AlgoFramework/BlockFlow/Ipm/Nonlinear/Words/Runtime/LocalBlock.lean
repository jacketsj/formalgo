import BlockFlow.Ipm.Nonlinear.Words.Runtime.Members
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Incident
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockBatch

/-! # Sparse block handler from local response words
Only a local response must be provided at a live call. The handler
reads the old state, gathers signed changes, corrects all incident
prices and returns the sparse primal, cache and sampler writes.
The static table and the response use the same member slots.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalBlock
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Rbcd.Budget Finset

abbrev Data := List Members.Member × List Incident.Column
abbrev Oracle := Mutable → Nat → List Parts

def emit (pt : PriceTable) (n : ℕ) (d : Data) (z : Mutable) (answer : List Parts) :
    List Update.Entry × Updates.BlockOutput :=
  let old := Members.current z
  let new := Members.nextWord answer
  (Members.writes answer d.1,
    blockBatchOutput pt n pt.1 (Members.norm n old d.1) (Members.norm n new d.1)
      (Members.base n old d.1) (Members.base n new d.1) z (Incident.items n z answer d.2))

def handler (pt : PriceTable) (n : ℕ) (rows : List Data) (f : Oracle) : BlockHandler :=
  fun z b => emit pt n (Storage.read rows b) z (f z b)

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K} {n : ℕ}

abbrev Slots (S : SaddleSystem) := Fin S.q → Fin S.N → ℕ

noncomputable def rows (S : SaddleSystem) (n : ℕ) (slot : Slots S) :=
  List.ofFn fun i : Fin S.q =>
    (Members.table S n i (slot i),Incident.columns S n i (slot i))

def Accurate (q : Precision t) (n : ℕ) (a : Layout) (slot : Slots S) (f : Oracle) : Prop :=
  ∀ z, Retained q n a (CacheRep q n) z → Live S n a z → ∀ i : Fin S.q,
    ∀ c, S.blk c=i → value n (Storage.read (f z i.val) (slot i c)) =
      t.approx (observe S n z).1 (observe S n z).2 i c

theorem ready (t : Trial S D K) (hs : 2^t.sampleBits ≤ n)
    (hc : 2^Correction.bits t ≤ n) {a : Layout} (ha : Config (t.grid n hs) n a)
    {pt : PriceTable} (hp : pt.Rep t n)
    {slot : Slots S} {f : Oracle} (hf : Accurate (t.grid n hs) n a slot f) :
    BlockReady (t.grid n hs) n a (handler pt n (rows S n slot) f) := by
  intro z hz hl i
  let ans := f z i.val
  let w := Members.updated S i (slot i) z ans
  have live : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j| < cutoff t.U :=
    lt_of_not_ge (fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h))
  have resp : (fun c => value n (w c)) =
      t.approx (observe S n z).1 (observe S n z).2 i := by
    funext c
    by_cases h : S.blk c=i
    · rw [show w c = _ from Members.updated_on i (slot i) z ans c h]
      exact hf z hz hl i c h
    · rw [show w c = _ from Members.updated_off i (slot i) z ans c h,
        t.region.off _ _ hl.1 live i c h]
      rfl
  have hr : Storage.read (rows S n slot) i.val =
      (Members.table S n i (slot i),Incident.columns S n i (slot i)) := by
    simp [rows,Storage.read,Coordinates.read,i.isLt]
  have old := Members.current_grid t hs i (slot i) z
  have new := Members.next_grid t hs i (slot i) z ans
  have hw := Members.writes_match S n i (slot i) z ans
  dsimp only [handler,emit]
  rw [hr]
  simp only [Incident.items_columns]
  exact blockBatch_ready t hs hc hz.2 hp i w _ _ _ _ _ _ _ hl.1 live hp.cap
    (Incident.support_nodup S i) (Incident.support_mem S i)
    (fun j _ => Incident.item_grid t hs z i (slot i) ans w
      (fun c h => congrArg (value n) (Members.updated_on i (slot i) z ans c h).symm) j)
    old.1 new.1 old.2 new.2 resp (Members.updated_off i (slot i) z ans) hw.1 hw.2

end BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalBlock
