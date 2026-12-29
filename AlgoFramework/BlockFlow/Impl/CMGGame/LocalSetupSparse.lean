import BlockFlow.Impl.CMGGame.LocalSetupPrice

/-! The actual compact setup price becomes linear in local geometry
under the represented family's overlap bound. Both radix dimensions
are bounded independently by the public logarithmic key allowance. -/

namespace BlockFlow.Impl.CMGGame.LocalSetupWords
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Approx
open BlockFlow.Gen.CutCoords BlockFlow.Impl.Fair BlockFlow.Approx.Level

variable {n₀ m₀ a k l L R b : Nat} (c : Control)
    (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n₀ m₀ a k l) (rs : Vector (List (Fin (k+3))) L)

def setupUnit (b R : Nat) := 5000*(b+1)*(R+1)

-- Sketch: The sparse row and incidence volumes cost at most
-- R memberships per vertex and 2R per edge, with no dense join.
theorem setup_sparse (cuts : List (Finset (Fin (k+3)))) (hL : cuts.length=L)
    (h : (RowData.make (auxGraph d.graph) (Incidence.make (auxGraph d.graph)) rs).Rep (auxGraph d.graph) cuts hL)
    (ho : Overlap cuts R) (hne : ∀ C∈cuts,C.Nonempty)
    (hb : ((k+3)*(2*(l+(k+(k+k)))+1)+2*(l+(k+(k+k)))).log2≤b)
    (hb' : (L*(k+3+1)).log2≤b) :
    work (sourceInput c d rs)≤ setupUnit b R*(k+l+1) := by
  let G := auxGraph d.graph
  let N := k+3
  let M := l+(k+(k+k))
  have hc := ho.length_le hne
  rw [hL] at hc
  change L≤R*N at hc
  have hv := h.vertexSize_le ho
  have hi := h.incidenceVisits_le ho (Incidence.make G)
  have hv' : rs.toList.flatten.length≤R*N := by rw [member_volume d rs]; exact hv
  have hi' : OrderedCrossings.visits G.tail G.head rs.toList≤2*R*M := by rw [incidence_volume d rs]; exact hi
  have hw := incidence_price G.tail G.head hb
  change OrderedIncidence.work (OrderedIncidence.finiteInput G.tail G.head)≤100*(b+1)*(N+M+1) at hw
  rw [setup_price]
  change 16*l+33*k+26+(OrderedIncidence.work (OrderedIncidence.finiteInput G.tail G.head)+2+
    ((L*(N+1)).log2+1)*(5*(rs.toList.flatten.length+OrderedCrossings.visits G.tail G.head rs.toList)+18)+
    40*(rs.toList.flatten.length+OrderedCrossings.visits G.tail G.head rs.toList)+20*L+120)+6*L+11≤_
  have hz := Nat.add_le_add hv' hi'
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hz) 18)
  change ((L*(N+1)).log2+1)*(5*(rs.toList.flatten.length+OrderedCrossings.visits G.tail G.head rs.toList)+18)≤_ at hmul
  calc
    _ ≤ 16*l+33*k+26+(100*(b+1)*(N+M+1)+2+
      (b+1)*(5*(R*N+2*R*M)+18)+40*(R*N+2*R*M)+20*(R*N)+120)+6*(R*N)+11 := by omega
    _ ≤ _ := by
      unfold N M setupUnit
      nlinarith [Nat.zero_le (b*k),Nat.zero_le (b*l),Nat.zero_le (R*k),Nat.zero_le (R*l),
        Nat.zero_le (b*R),Nat.zero_le (b*R*k),Nat.zero_le (b*R*l)]

end BlockFlow.Impl.CMGGame.LocalSetupWords
