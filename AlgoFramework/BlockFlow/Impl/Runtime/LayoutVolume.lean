import BlockFlow.Impl.Build.DataWork
import BlockFlow.Impl.Point.Volume
import BlockFlow.Impl.Hierarchy.WeightedVolume
import BlockFlow.Impl.Runtime.Ticket

/-!
# Uniform volume allowance of a represented runtime frame

The static layout's actual incidence and group lists determine the
only vertex weights used in the cut scans. Their sum is linear in
the original graph dimensions. This connects the hierarchy's
all-path weighted-family bound to the measured sparse builder and
point updater, independently of opaque scalar replies.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec
open BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level

variable {V : Type} {n m J K L : ℕ}

/-- The actual cost weight of a listed split vertex. -/
def Context.cutWeight (b : Context V n m J K) (u : Fin (n + m)) : ℕ :=
  let es : List (Fin m) := Fin.addCases (fun v => Buckets.row b.index.inc v) (fun e => [e]) u
  es.length + 2

/-- The static input incidence list count is independent of the frame
and scalar parameters, while the weighted row volume is exactly
the supplied hierarchy family volume. -/
-- Sketch: Unfold the indexed frame view and its static lists.
theorem fill_volumes (b : Context V n m J K) (f : Stage.Frame V n m J)
    (rows : Vector (List (Fin (n + m))) L) (a h mu : V) :
    let x := Layout.fill b.base b.index f.params f.point rows a h mu
    Build.incidenceVolume x = Buckets.size b.index.inc ∧
    Build.memberVolume x = Buckets.size b.index.members ∧
    Point.volume x = familyWeight b.cutWeight ⟨L,rows⟩ := by
  exact ⟨rfl,rfl,rfl⟩

/-- The degree-weight sum over the whole split graph is bounded
by the actual static incidence list count and range sizes. -/
-- Sketch: Original vertices contribute their supplied incidences
-- plus two each; each midpoint contributes three.
theorem Context.cutWeight_sum (b : Context V n m J K) :
    ∑ u, b.cutWeight u = Buckets.size b.index.inc+2*n+3*m := by
  rw [Fin.sum_univ_add]
  simp only [Context.cutWeight, Fin.addCases_left, Fin.addCases_right, List.length_singleton,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change Buckets.size b.index.inc + n*2 + (m*1+m*2) = _
  omega

/-- Static index layout has the desired length property. -/
def Context.Sparse (b : Context V n m J K) : Prop :=
  Buckets.size b.index.inc ≤ 2*m ∧ Buckets.size b.index.members ≤ m

/-- Building the physical layout establishes both static size bounds
independently of the numerical scalar fields. -/
-- Sketch: Apply the two sparse-scatter payload bounds.
theorem context_sparse (base : Layout.Base V n m J K) (hb : Function.Surjective base.block) :
    (⟨base,Layout.build base.tail base.head base.group base.block hb⟩ :
      Context V n m J K).Sparse := by
  obtain ⟨hi,hm,_⟩ := Layout.payload base.tail base.head base.group base.block hb
  exact ⟨hi,hm⟩

/-- Public local allowance of the sparse builder for a family of L
rows whose weighted volume is bounded by depth times the graph mass. -/
def buildReserve (n m J K L depth : ℕ) : ℕ :=
  500*(n+4*m+J+L+K+1+depth*(2*n+5*m))

/-- Public local allowance of the complete sparse point update. -/
def pointReserve (n m J L depth : ℕ) : ℕ :=
  200*(n+m+J+L+depth*(2*n+5*m)+1)

/-- Static and family volume bounds suffice for a uniform builder
reserve on every input frame. -/
-- Sketch: Substitute the actual indexed lists and weighted family
-- volume into the complete measured data-construction estimate.
theorem buildReserve_valid (b : Context V n m J K) (f : Stage.Frame V n m J)
    (rows : Vector (List (Fin (n + m))) L) (a h mu : V)
    (depth : ℕ) (hs : b.Sparse)
    (hv : familyWeight b.cutWeight ⟨L,rows⟩ ≤ depth*(2*n+5*m)) :
    Build.dataWorkFee (Layout.fill b.base b.index f.params f.point rows a h mu) ≤
      buildReserve n m J K L depth := by
  let x := Layout.fill b.base b.index f.params f.point rows a h mu
  obtain ⟨hi,hm,hvol⟩ := fill_volumes b f rows a h mu
  change Build.incidenceVolume x = Buckets.size b.index.inc at hi
  change Build.memberVolume x = Buckets.size b.index.members at hm
  change Point.volume x = familyWeight b.cutWeight ⟨L,rows⟩ at hvol
  have h := Build.dataWorkFee_le x
  unfold buildReserve
  change Build.dataWorkFee x ≤ _
  obtain ⟨hinc,hmem⟩ := hs
  omega

/-- With the same weighted family-volume bound, every actual point
update fits the corresponding structural reserve. -/
-- Sketch: Apply the measured point allowance to the supplied
-- weighted cut scan volume.
theorem pointReserve_valid (b : Context V n m J K) (f : Stage.Frame V n m J)
    (rows : Vector (List (Fin (n + m))) L) (a h mu : V) (depth : ℕ)
    (hv : familyWeight b.cutWeight ⟨L,rows⟩ ≤ depth*(2*n+5*m)) :
    200*(n+m+J+L+Point.volume (Layout.fill b.base b.index f.params f.point rows a h mu)+1)
      ≤ pointReserve n m J L depth := by
  have hh := (fill_volumes b f rows a h mu).2.2
  unfold pointReserve
  rw [hh]
  omega

/-- All hierarchy outcomes satisfy the degree-weighted bound
using the public retained level count. -/
-- Sketch: Apply the unconditional family-weight theorem to the
-- whole static split-vertex weight sum.
theorem family_cutWeight_bound [Inhabited V] (b : Context V n m J K) (hs : b.Sparse)
    {M : ℕ} (G : Digraph (n+m) M) (c : Fin M → V) (B a : ℕ)
    (hn : n+m ≤ B) (hm : M ≤ B) :
    (builderM G c B a).Ensures (fun y => ∀ f, y = some f →
      familyWeight b.cutWeight f ≤ levelCountBound B*(2*n+5*m)) := by
  have hsum := b.cutWeight_sum
  have hweight : ∑ u, b.cutWeight u ≤ 2*n+5*m := by
    have := hs.1
    omega
  exact (builderM_weight G c B a hn hm b.cutWeight).weaken fun _ h f hf =>
    (h f hf).trans (Nat.mul_le_mul_left _ hweight)

end BlockFlow.Impl.Runtime
