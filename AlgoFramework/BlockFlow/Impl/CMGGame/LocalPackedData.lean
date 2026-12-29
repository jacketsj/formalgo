import BlockFlow.Impl.CMGGame.LocalPublicData
import BlockFlow.Impl.CMGGame.LocalPackedShared

/-! Recover original common-grid capacities and the initialized compact state. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Fair BlockFlow.Impl.PackedGraph WeightLoop
open BlockFlow.Impl.CMGPrep NaturalDegree LocalSetupWords

variable {n m a k l : Nat} (x : PackedGraph.Data ℚ n m a k l)
    (D B r q T depth L : Nat)

set_option maxHeartbeats 1000000 in
-- Sketch: Materialize nonnegative common-grid numerators and the
-- exact initial prepared state. The public arithmetic bounds apply
-- uniformly to this compact parent's actual dimensions.
theorem prepare_data (hD : 0<D) (hDb : D≤2^q) (hk : k≤B) (hl : l≤B)
    (hT : T≤roundBound B r) (hd : depth≤depthBound B r) (hL : L≤levelCountBound B)
    (hc : ∀ e, GridBound D (2^q) (x.geometry.cap e))
    (hpos : ∀ e, 0≤x.geometry.cap e) :
    ∃ u : Fin l → Nat, ∃ p : Prepared ℚ k,
      let z := publicData x.geometry.graph D B r q T depth L u x.geometry.labels
        (fun v=>decide (v.val<a)) (sharedData x) p
      z.c=x.geometry.cap ∧ z.Valid ∧
      evalRat (prepareWeights z.G z.c z.P z.on T)=some p ∧
      LocalSeedWords.output (LocalSetupWords.output (sourceInput z.ctl x.geometry x.rows))=
        ((z.static,LocalSeedWords.sourceHistory (m₀ := l) z.ctl z.prepared,
          LocalSeedWords.sourceFlags z.G z.ctl z.u z.P z.on,1),z.total,z.ctl) := by
  classical
  let c := publicControl D B r q T depth L
  have hex (e : Fin l) := numerator_exists hD (hc e).1 (hpos e)
  choose u hu using hex
  let on (v : Fin k) := decide (v.val<a)
  let sh := sharedData x
  obtain ⟨p,hp,ha,ht,hzero,hthreshold,hpositive,hseed⟩ :=
    LocalSeedWords.output_source x.geometry.graph c u x.geometry.labels on sh (show 0<LocalSetupWords.D c from hD)
  let z := publicData x.geometry.graph D B r q T depth L u x.geometry.labels on sh p
  have hcu : z.c=x.geometry.cap := funext (fun e => (hu e).symm)
  have hcu' : ∀ e, GridBound D (2^q) (numValue D (u e)) := by
    intro e
    rw [← hu]
    exact hc e
  have hz := public_valid x.geometry.graph D B r q T depth L u x.geometry.labels on sh p hD hDb hk hl hT hd hL hcu' hp ha ht hthreshold hpositive
  have hsetup := LocalSetupWords.output_source c x.geometry x.rows u hD hu
  have hs : LocalSetupWords.output (sourceInput c x.geometry x.rows)=LocalSeedWords.sourceInput x.geometry.graph c u x.geometry.labels on sh := by
    have hs' := shared_eq x D B r q T depth L
    unfold LocalSeedWords.sourceInput
    rw [show LocalSetupWords.output (sourceInput c x.geometry x.rows)=(c,LocalSetupWords.graph (sourceInput c x.geometry x.rows),LocalSetupWords.shared (sourceInput c x.geometry x.rows)) from rfl]
    rw [LocalSetupWords.graph_source c x.geometry x.rows u hD hu,hs']
    rfl
  refine ⟨u,p,hcu,hz,hp,?_⟩
  change LocalSeedWords.output (LocalSetupWords.output (sourceInput c x.geometry x.rows))=_
  rw [hs]
  exact hseed

end BlockFlow.Impl.CMGGame.LocalReplayData
