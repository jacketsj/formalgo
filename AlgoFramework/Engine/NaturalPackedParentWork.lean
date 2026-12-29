import Engine.NaturalPackedParent

/-! The packed-parent structural charge is the sum of its
actual visited edge and membership volumes, the logarithmic
key ordering passes, and linear local gathering and marking.
The global retained layout is not charged per parent.
-/

namespace Engine.NaturalPackedParent

open Engine Engine.Library MachineKit.Control

-- Sketch: The selected edge cursor is the filtered active
-- prefix of the expanded incidence array, so it is bounded
-- by the actual visited volume.
theorem edgeCount_le (x : Input) :
    (NaturalParentEdges.output (edgeInput x)).2.1 ≤ NaturalParentEdges.volume (edgeInput x) := by
  unfold NaturalParentEdges.output
  rw [NaturalParentEdges.filter_exact]
  change ((NaturalParentEdges.expanded (edgeInput x)).2.filter _).length ≤ _
  have h := List.length_filter_le (p := NaturalParentEdges.keep (edgeInput x)) (NaturalParentEdges.expanded (edgeInput x)).2
  have he : (NaturalParentEdges.expanded (edgeInput x)).2.length = NaturalParentEdges.volume (edgeInput x) := by
    unfold NaturalParentEdges.expanded NaturalParentEdges.volume
    rw [FlatRuns.Expand.output_eq,FlatRuns.Expand.expansion_length]
    rfl
  exact h.trans_eq he

-- Sketch: Marking modifies only scratch; both membership
-- and incidence query costs are independent of that state.
theorem marked_volume (x : Input) : NaturalParentEdges.volume (edgeInput (marked x)) =
    NaturalParentEdges.volume (edgeInput x) := rfl

theorem marked_cutInput (x : Input) : cutInput (marked x) = cutInput x := rfl

def work (x : Input) : Nat := 9*NaturalParentEdges.volume (edgeInput x)+
  NaturalParentCuts.fullWork (cutInput x)+33*active x+50

-- Sketch: Apply each checked local pass with its own work
-- envelope. The geometry gather is bounded by the incidence
-- volume and the parent size. Marking and clearing have
-- the same active list, and no global arrays are rescanned.
set_option maxHeartbeats 12000000 in
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  intro x
  let y := marked x
  let z := edged y
  let g := geometry z
  let h := restricted g
  have hm : markPlan.kernel.Meets x (fun a => a = y) (active x+4) := by
    apply (markPlan.correct x).weaken (fun _ ha => ha)
    change 1+NaturalParentRanks.markPlan.cost (markInput x) ≤ _
    rw [NaturalParentRanks.markPlan_cost]
    change 1+(active x+3) ≤ _
    omega
  have he : edgePlan.kernel.Meets y (fun a => a = z)
      (6*NaturalParentEdges.volume (edgeInput x)+28*active x+27) := by
    apply (edgePlan.correct y).weaken (fun _ ha => ha)
    change 1+NaturalParentEdges.plan.cost (edgeInput y)+1 ≤ _
    have hh := NaturalParentEdges.plan_cost (edgeInput y)
    change NaturalParentEdges.plan.cost (edgeInput y) ≤
      6*NaturalParentEdges.volume (edgeInput x)+14*(2*active x)+25 at hh
    omega
  have hg : geoPlan.kernel.Meets z (fun a => a = g)
      (3*NaturalParentEdges.volume (edgeInput x)+3*active x+14) := by
    have hcount : NaturalParentGeometry.edgeCount (geoInput z) ≤ NaturalParentEdges.volume (edgeInput x) := by
      change (NaturalParentEdges.output (edgeInput y)).2.1 ≤ _
      rw [← marked_volume x]
      exact edgeCount_le y
    have hs : NaturalParentGeometry.size (geoInput z) ≤ active x+1 := by
      change min (n x) (active x+1) ≤ _
      exact min_le_right _ _
    apply (geoPlan.correct z).weaken (fun _ ha => ha)
    change 1+NaturalParentGeometry.plan.cost (geoInput z)+1 ≤ _
    have hgeo := NaturalParentGeometry.plan_cost (geoInput z)
    omega
  have hcut : cutPlan.kernel.Meets g (fun a => a = h) (NaturalParentCuts.fullWork (cutInput x)+2) := by
    have hbase : cutInput g.1 = cutInput x := rfl
    have hs := NaturalParentCuts.full_solves (cutInput g.1)
    obtain ⟨out,k,hr,ho,hk⟩ := hs
    subst out
    change NaturalParentCuts.fullPlan.kernel.run (cutInput g.1) (NaturalParentCuts.output (cutInput g.1)) k at hr
    change (Kernel.act cutPrepare |>.thenDo (NaturalParentCuts.fullPlan.kernel.first CutSaved) |>.thenDo
      (Kernel.act cutFinish)).Meets g _ _
    refine ⟨h,1+k+1,?_,rfl,?_⟩
    · refine ⟨(NaturalParentCuts.output (cutInput g.1),(cutPrepare g).2),1+k,1,?_,?_,rfl⟩
      · exact ⟨cutPrepare g,1,k,⟨rfl,rfl⟩,⟨hr,rfl⟩,rfl⟩
      · exact ⟨rfl,rfl⟩
    · rw [hbase] at hk
      omega
  have hc : clearPlan.kernel.Meets h (fun a => a = output x) (active x+2) := by
    apply (clearPlan.correct h).weaken (fun _ ha => ha)
    change 1+NaturalParentRanks.clearPlan.cost (markInput h.1) ≤ _
    rw [NaturalParentRanks.clearPlan_cost]
    change 1+(active x+1) ≤ _
    omega
  have hme := hm.thenDo (by rintro _ rfl; exact he)
  have hmeg := hme.thenDo (by rintro _ rfl; exact hg)
  have hmegcut := hmeg.thenDo (by rintro _ rfl; exact hcut)
  have hall := hmegcut.thenDo (by rintro _ rfl; exact hc)
  exact hall.weaken (fun _ ha => ha) (by unfold work; omega)

end Engine.NaturalPackedParent
