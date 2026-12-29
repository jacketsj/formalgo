import BlockFlow.Impl.PackedGraph.Correct
import BlockFlow.Approx.Level.Work

/-!
# Local incidence and membership work bounds

The preparation scans local vertices, incident edge entries, membership
records, and output arrays. The only sorting step is the indexed radix
order, whose verified plan cost depends on the bit length of the global
cut ID. These are structural visit and plan counts; no field operation
is needed to prepare the graph or restrict its rows.
-/

namespace BlockFlow.Impl.PackedGraph

open BlockFlow.Gen.IncidentPack BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Approx.PackedCuts Engine Engine.Library Finset

variable {n m L : ℕ} {G : Digraph n m} {vs : List (Fin n)}
variable (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup)

-- Sketch: Each active vertex contributes one record and both endpoint
-- buckets. Duplicate-free enumeration lets us sum over the parent set.
include hn in
theorem incidence_mass :
    vs.length + x.visits (vs := vs) = ∑ v ∈ vs.toFinset, BlockFlow.Approx.Level.vertexFee G v := by
  rw [List.sum_toFinset _ hn]
  unfold Incidence.visits BlockFlow.Approx.Level.vertexFee
  simp_rw [x.outgoing_length, x.incoming_length]
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at *
    have h := ih (List.nodup_cons.mp hn).2
    omega

-- Sketch: The vertex dimension adds at most one dummy and the retained
-- edge count is bounded by the incidence visits.
include hn in
theorem local_size :
    packedSize vs + (x.retained r).length ≤
      1 + ∑ v ∈ vs.toFinset, BlockFlow.Approx.Level.vertexFee G v := by
  have hv : packedSize vs ≤ vs.length + 1 := min_le_right _ _
  have he := x.retained_length_le r
  rw [← incidence_mass x hn]
  omega

variable {u : ℕ} {α : Type}

/-- Verified radix ordering cost for the encountered membership records.
An empty stream does not instantiate a radix plan. -/
def radixWork (ys : List (Fin u × α)) : ℕ :=
  match ys with
  | [] => 0
  | d :: ds => (Radix.plan Array.size (fun _ => u) (GroupRuns.key d)).cost ys.toArray

-- Sketch: Nonempty streams use the exact radix plan count; the empty
-- case has zero cost under the same upper envelope.
theorem radixWork_le (ys : List (Fin u × α)) :
    radixWork ys ≤ (u.log2 + 1) * (5 * ys.length + 18) + 3 * ys.length + 11 := by
  cases ys with
  | nil => simp [radixWork]
  | cons d ds => exact le_of_eq (GroupRuns.order_cost d (d :: ds))

variable {cuts : List (Finset (Fin n))} {members : Fin n → List (Fin cuts.length)}

/-- Structural preparation allowance grouping linear passes by their
actual data lengths. The incidence term covers list enumeration even
when replayed for dependent array dimensions. The remaining terms cover
marking, rank writes, endpoint and label gathers, membership emission,
run grouping and output copying, plus the verified radix-plan count. -/
def preparationWork : ℕ :=
  let y := localFamily r hn members
  16 * vs.length + 16 * x.visits (vs := vs) +
    8 * (x.retained r).length + 8 * packedSize vs +
    8 * y.entries.length + 4 * (y.rows.map List.length).sum +
    4 * y.rows.length + radixWork y.entries + 32

-- Sketch: The row storage bound is proportional to the touched
-- parent memberships, even if the global family has many other rows.
include x in
theorem local_storage (hi : Indexed cuts members) (ho : Overlap cuts L)
    (hc : ∀ v, {v} ∈ cuts) :
    let y := localFamily r hn members
    y.entries.length ≤ L * vs.length ∧
      (y.rows.map List.length).sum ≤ L * vs.length + 4 ∧
      y.rows.length ≤ L * vs.length + 4 := by
  have hr := ready x r hn hi ho hc
  have he := hr.entries_length
  have hs := hr.storage
  have hlen := hr.valid.length
  rw [List.toFinset_card_of_nodup hn] at he hs hlen
  exact ⟨he, hs, by simpa [Input.out] using hlen⟩

-- Sketch: Bound every local scan length by the incidence mass or
-- its product with the overlap. The radix cost enlarges that bound
-- by only the bit length of a cut ID.
theorem preparationWork_le (hi : Indexed cuts members) (ho : Overlap cuts L)
    (hc : ∀ v, {v} ∈ cuts) :
    preparationWork x r hn (members := members) ≤
      128 * (cuts.length.log2 + 1) * (L + 1) *
        (1 + ∑ v ∈ vs.toFinset, BlockFlow.Approx.Level.vertexFee G v) := by
  let a := vs.length
  let w := vs.length + x.visits (vs := vs)
  let z := cuts.length.log2 + 1
  let y := localFamily r hn members
  have ha : a ≤ w := Nat.le_add_right _ _
  have hvisit : x.visits (vs := vs) ≤ w := Nat.le_add_left _ _
  have hlocal : packedSize vs ≤ w + 1 := (min_le_right _ _).trans (by omega)
  have he : (x.retained r).length ≤ w := (x.retained_length_le r).trans hvisit
  obtain ⟨hent, hstor, hrows⟩ := local_storage x r hn hi ho hc
  have hE : y.entries.length ≤ L * w := hent.trans (Nat.mul_le_mul_left _ ha)
  have hS : (y.rows.map List.length).sum ≤ L * w + 4 := hstor.trans (by gcongr)
  have hR : y.rows.length ≤ L * w + 4 := hrows.trans (by gcongr)
  have hs := radixWork_le y.entries
  have hsort : radixWork y.entries ≤ z * (5 * (L * w) + 18) + 3 * (L * w) + 11 := by
    exact hs.trans (by dsimp [z]; gcongr)
  rw [← incidence_mass x hn]
  change 16 * a + 16 * x.visits (vs := vs) + 8 * (x.retained r).length +
    8 * packedSize vs + 8 * y.entries.length + 4 * (y.rows.map List.length).sum +
    4 * y.rows.length + radixWork y.entries + 32 ≤ 128 * z * (L + 1) * (1 + w)
  calc
    _ ≤ 16 * a + 16 * x.visits (vs := vs) + 8 * w + 8 * (w + 1) +
        8 * (L * w) + 4 * (L * w + 4) + 4 * (L * w + 4) +
        (z * (5 * (L * w) + 18) + 3 * (L * w) + 11) + 32 := by gcongr
    _ ≤ 128 * z * (L + 1) * (1 + w) := by
      have hzw : w ≤ z * w := Nat.le_mul_of_pos_left _ (by dsimp [z]; omega)
      have hzlw : L * w ≤ z * (L * w) := Nat.le_mul_of_pos_left _ (by dsimp [z]; omega)
      have hz1 : 1 ≤ z := by dsimp [z]; omega
      have hw : 16 * a + 16 * x.visits (vs := vs) = 16 * w := by dsimp [a, w]; ring
      rw [hw]
      nlinarith

end BlockFlow.Impl.PackedGraph
