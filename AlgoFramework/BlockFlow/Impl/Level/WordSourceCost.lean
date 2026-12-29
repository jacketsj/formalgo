import BlockFlow.Impl.Level.WordTaskCost
import BlockFlow.Impl.Level.WordSourceVisit
import BlockFlow.Impl.Level.Structural
import Engine.NaturalPackedParentBudget

/-! Physical cost of an actual represented compact source parent.
The optional dummy adds at most one local vertex, selected edges
are bounded by incidence visits, and the previous family overlap
bounds the actual membership expansion. The node price is required
only for these prepared parents and their actual retained tape. -/
namespace BlockFlow.Impl.Level.WordController

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.PackedCuts

variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable {raw : WordVisit.NodeInput → WordVisit.NodeOutput}

def NodePriced (p : Algorithm raw) (x : Level.Input ℚ G cuts L) (c : WordVisit.Control) (A : Nat) : Prop :=
  ∀ (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n) (xs : List Nat) (i : Nat),
    let d := (x.prepare vs hv s).1.2
    p.cost ((c,ParentWords.materializedWords d.geometry,Segments.encode (d.rows.toList.map (List.map Fin.val))),xs,i) ≤
      A*(1+packedSize vs+(x.prepare vs hv s).1.1)

def sourceUnitPrice (n u L A : Nat) : Nat := NaturalPackedParent.localCoefficient n u L+2*A+28

theorem sourceUnitPrice_ge (n u L A : Nat) : 10 ≤ sourceUnitPrice n u L A := by
  unfold sourceUnitPrice
  omega

theorem pack_work_le (x : Level.Input ℚ G cuts L) (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n) :
    NaturalPackedParent.work (ParentWords.sourceWords G vs s x.top x.capacity x.members) ≤
      NaturalPackedParent.localCoefficient n cuts.length L*(1+Level.mass G vs) := by
  let r := RankedParent.prepare vs hv s.marks s.clear s.ranks
  let u := ParentWords.sourceWords G vs s x.top x.capacity x.members
  have hmark : NaturalPackedParent.marked u =
      (ParentWords.staticWords G x.top x.capacity x.members,vs.map Fin.val,scratchWords r.marks r.ranks) := by
    change (ParentWords.staticWords G x.top x.capacity x.members,
      NaturalParentRanks.mark (vs.map Fin.val,scratchWords s.marks s.ranks)) = _
    exact Prod.ext rfl (Prod.ext rfl (rankPrepare_words vs hv s))
  have he : NaturalParentEdges.volume (NaturalPackedParent.edgeInput u) =
      (Incidence.make G).visits (vs:=vs) := by
    rw [← NaturalPackedParent.marked_volume u,hmark]
    exact ParentWords.volume_eq G r
  have hc : NaturalPackedParent.cutInput u = ParentWords.cutInput r x.members := by
    simp [NaturalPackedParent.cutInput,NaturalPackedParent.u,NaturalPackedParent.size,NaturalPackedParent.n,
      NaturalPackedParent.active,NaturalPackedParent.vertices,NaturalPackedParent.memberships,u,
      ParentWords.sourceWords,ParentWords.staticWords,ParentWords.cutInput,packedSize]
  have hcut : NaturalParentCuts.volume (NaturalPackedParent.cutInput u) ≤ L*NaturalPackedParent.active u := by
    rw [hc]
    have hr := ready (Incidence.make G) r hv x.indexed x.overlap x.cover
    have hk := ParentWords.cutVolume_le r hv hr
    change _ ≤ L*(vs.map Fin.val).length
    rw [List.length_map]
    exact hk
  have h := NaturalPackedParent.work_le_selected u L hcut
  change NaturalPackedParent.work u ≤ NaturalPackedParent.localCoefficient n cuts.length L*
    (1+(vs.map Fin.val).length+NaturalParentEdges.volume (NaturalPackedParent.edgeInput u)) at h
  rw [List.length_map,he,Nat.add_assoc,incidence_mass (Incidence.make G) hv] at h
  exact h

/-- The exact node input is the source local materialization,
with the original tape and its actual current cursor. -/
theorem nodeInput_source (x : Level.Input ℚ G cuts L) (hx : x.inc=Incidence.make G)
    (c : WordVisit.Control) (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n)
    (xs : List Nat) (i : Nat) (labels : List Nat) :
    let d := (x.prepare vs hv s).1.2
    let u := dataWords x c xs i s labels
    (WordVisit.localPrepare (WordVisit.packed (u.1,u.2.1,vs.map Fin.val))).1=
      ((c,ParentWords.materializedWords d.geometry,Segments.encode (d.rows.toList.map (List.map Fin.val))),xs,i) := by
  intro d u
  have hp := ParentWords.parent_output (G:=G) s hv x.top x.capacity x.indexed x.overlap x.cover
  unfold WordVisit.packed
  change (WordVisit.localPrepare
    (NaturalPackedParent.output (ParentWords.sourceWords G vs s x.top x.capacity x.members),c,xs,i)).1=_
  rw [hp]
  have hprep : x.prepare vs hv s=PackedGraph.prepare (Incidence.make G) s vs hv x.top x.capacity x.members := by
    unfold Level.Input.prepare
    rw [hx]
  rw [← hprep]
  rfl

private theorem visitCharge_bound {p : Algorithm raw} (d : Data) (vs : List Nat) (K X : Nat)
    (hLen : vs.length ≤ X) (hWork : WordVisit.work p (d.1,d.2.1,vs) ≤ K*(1+X)) :
    visitCharge p d vs ≤ (K+25)*(1+X) := by
  unfold visitCharge
  rw [Nat.add_mul]
  split <;> omega

theorem visitCharge_source_le (p : Algorithm raw) (x : Level.Input ℚ G cuts L)
    (hx : x.inc=Incidence.make G) (c : WordVisit.Control) {A : Nat}
    (hp : NodePriced p x c A) (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n)
    (xs : List Nat) (i : Nat) (labels : List Nat) :
    visitCharge p (dataWords x c xs i s labels) (vs.map Fin.val) ≤
      sourceUnitPrice n cuts.length L A*(1+Level.mass G vs) := by
  let d := dataWords x c xs i s labels
  let w := Level.mass G vs
  let K := NaturalPackedParent.localCoefficient n cuts.length L
  apply (visitCharge_bound d (vs.map Fin.val) (K+2*A+3) w ?_ ?_).trans (le_of_eq (by
    change (K+2*A+3+25)*(1+w)=(K+2*A+28)*(1+w)
    congr 1))
  · rw [List.length_map]
    exact Level.length_le_mass x vs hv
  · have hpack := pack_work_le x vs hv s
    change NaturalPackedParent.work (ParentWords.sourceWords G vs s x.top x.capacity x.members) ≤ K*(1+w) at hpack
    have hnode := hp vs hv s xs i
    have hlocal : packedSize vs+(x.prepare vs hv s).1.1 ≤ 1+w :=
      local_size x.inc (RankedParent.prepare vs hv s.marks s.clear s.ranks) hv
    have hm := Nat.mul_le_mul_left A (show 1+packedSize vs+(x.prepare vs hv s).1.1 ≤ 2*(1+w) by omega)
    unfold WordVisit.work
    rw [nodeInput_source x hx c vs hv s xs i labels]
    change NaturalPackedParent.work (ParentWords.sourceWords G vs s x.top x.capacity x.members)+
      p.cost ((c,ParentWords.materializedWords (x.prepare vs hv s).1.2.geometry,
        Segments.encode ((x.prepare vs hv s).1.2.rows.toList.map (List.map Fin.val))),xs,i)+3 ≤ _
    dsimp only at hnode
    have hcost := hnode.trans hm
    change _ ≤ (K+2*A+3)*(1+w)
    rw [Nat.add_mul,Nat.add_mul]
    have hconst := Nat.mul_le_mul_left 3 (show 1 ≤ 1+w by omega)
    rw [Nat.mul_one] at hconst
    rw [← Nat.mul_assoc,Nat.mul_comm A 2] at hcost
    omega

end BlockFlow.Impl.Level.WordController
