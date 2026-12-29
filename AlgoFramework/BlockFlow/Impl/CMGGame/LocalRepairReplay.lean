import BlockFlow.Impl.CMGGame.LocalRoundReplay
import BlockFlow.Impl.CMGGame.LocalRepairWords
import BlockFlow.Impl.CMGGame.LocalCutExact
import BlockFlow.Impl.Repair.NaturalOuterExact
import BlockFlow.Impl.Repair.RationalCapsBound
import BlockFlow.Impl.Level.WordSourceVisit

/-! The final unbalanced branch computes the actual surviving
boundary degrees on the same original grid, replaces the terminal
capacity arms, and unions the fair repair cut into the old mask. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.CMGPrep NaturalDegree
open BlockFlow.Impl.Fair.PairWords BlockFlow.Impl.Fair BlockFlow.Impl.Repair
open BlockFlow.Impl.Level
open LocalSetupWords

variable {n m : Nat} (d : LocalReplayData n m)

set_option maxHeartbeats 2000000 in
-- Sketch: All repair capacities use the exact common-grid boundary
-- scan and the already prepared actual degrees. The shared fair
-- contract observes the same repair response and final Boolean mask.
theorem repair_replay (h : d.Valid) (call : FairCall ℚ n m) (hf : d.FairReplay call 1)
    {s : State ℚ n m} {x : LocalRoundWords.State} (hx : d.Rep s x) :
    ∃ out : Option (SplitData n),
      evalRat (do
        let caps ← repairCaps d.G d.c d.on s.removedBit d.φ d.ε d.prepared.weights.actual
        let f ← call caps
        pure (f.map (fun q=>repaired s q d.on)))=some out ∧
      WordController.MaskRep (LocalRepairWords.output (x,d.ctl)) out := by
  let D := LocalSetupWords.D d.ctl
  let z := LocalRepairWords.outerStage (x,d.ctl)
  let outer := NaturalOuterWords.source d.G D d.u d.P d.on s.removedBit
  have hz : z=(NaturalOuterWords.output outer,List.ofFn d.actual,LocalFlagsWords.boolWords d.on,d.sh,d.ctl) := by
    change (NaturalOuterWords.output (LocalRoundWords.graph x,LocalFlagsWords.removed (LocalRoundWords.flags x)),
      LocalFlagsWords.weight (LocalRoundWords.flags x),LocalFlagsWords.parent (LocalRoundWords.flags x),
      LocalRoundWords.shared x,d.ctl)=_
    rw [show LocalRoundWords.graph x=(d.static).1 from congrArg Prod.fst hx.1,
      show LocalRoundWords.flags x=LocalFlagsWords.source d.actual d.on s.removedBit from hx.2.2.1,
      show LocalRoundWords.shared x=d.sh from by unfold LocalRoundWords.shared; rw [hx.1]; rfl]
    rfl
  obtain ⟨o,ho,horows⟩ := NaturalOuterWords.outer_exact d.G D d.u d.P d.on s.removedBit
  let oNum (v : Fin n) := Coordinates.read (NaturalOuterWords.output outer).2 v.val
  have hol : (NaturalOuterWords.output outer).2=List.ofFn oNum := by
    symm; exact MatchingWords.read_list (by simpa using congrArg List.length horows)
  have ho' : evalRat (outerM d.G d.c d.on s.removedBit)=some (numValue D ∘ oNum) := by
    change evalRat (outerM d.G (numValue D ∘ d.u) d.on s.removedBit)=_
    rw [ho]
    congr 1
    exact funext (fun v => (MatchingWords.read_eq horows v).symm)
  let req := NaturalCapsWords.source d.G D d.u d.P d.on d.on s.removedBit d.actual oNum (LocalSetupWords.params d.ctl) 1
  have hreq : LocalRepairWords.fairPrepare z=(req,d.sh,fairControls d.ctl n 1) := by
    rw [hz]
    unfold LocalRepairWords.fairPrepare
    dsimp only
    rw [hol]
    rfl
  obtain ⟨hφ,hε,hφD,hεD⟩ := LocalSetupWords.params_exact d.ctl d.φ d.ε h.phi h.eps h.phi_nonneg h.eps_nonneg
  obtain ⟨caps,hcaps,hrows⟩ := NaturalCapsWords.repair_exact d.G D d.u d.P d.on d.on s.removedBit d.actual oNum
    (LocalSetupWords.params d.ctl) h.grid_pos hφD hεD ho'
  have hactual : numValue D ∘ d.actual=d.prepared.weights.actual := (funext h.actual_eq).symm
  rw [hφ,hε,hactual] at hcaps
  change evalRat (repairCaps d.G d.c d.on s.removedBit d.φ d.ε d.prepared.weights.actual)=some caps at hcaps
  have hgrid : NaturalCapsWords.grid req=auxGrid D d.φ d.ε :=
    NaturalCapsWords.grid_source d.G D d.u d.P d.on d.on s.removedBit d.actual oNum d.ctl d.φ d.ε h.phi h.eps 1
  change (NaturalCapsWords.output req).2.map (numValue (NaturalCapsWords.grid req))=List.ofFn caps at hrows
  rw [hgrid] at hrows
  have hcap := (repairCaps_bound d.G d.c d.on s.removedBit d.prepared.weights.actual h.caps h.prep.weights.actual h.phi_width h.eps_width (by rw [h.capGrid]; exact h.grid_pos)).2 caps hcaps
  obtain ⟨f,hf',hd,hg,hpost⟩ := hf req caps hgrid hrows hcap
  refine ⟨f.map (fun q=>repaired s q d.on),?_,?_⟩
  · rw [evalRat_bind,hcaps]
    simp only [Option.bind_some,evalRat_bind]
    change ((evalRat (call caps)).bind _)=_
    rw [hf']; rfl
  · unfold LocalRepairWords.output LocalRepairWords.fairStage
    change WordController.MaskRep (LocalRepairWords.finish (LocalFairWords.output (LocalRepairWords.fairPrepare z),_)) _
    rw [hreq]
    let y := LocalFairWords.output (req,d.sh,fairControls d.ctl n 1)
    cases f with
    | none =>
      change (if y.2.1.1=1 then 1 else 0)≠1
      change y.2.1.1=0 at hd
      simp [hd]
    | some f =>
      change y.2.1=(1,SweepWords.marks f.cut,List.ofFn (encode ∘ f.f)) at hd
      have hc : LocalRepairWords.commitInput y=(LocalFlagsWords.source d.actual d.on s.removedBit,SweepWords.marks f.cut) := by
        unfold LocalRepairWords.commitInput y
        rw [LocalFairWords.output_eq]
        change (_, (LocalFairWords.output (req,d.sh,fairControls d.ctl n 1)).2.1.2.1)=_
        rw [hd]
        rfl
      change (if y.2.1.1=1 then 1 else 0,0,LocalFlagsWords.removedTable (LocalRepairWords.commitInput y))=(1,0,LocalFlagsWords.boolWords (Method.readVector (repaired s f d.on).mask))
      rw [hc,LocalFlagsWords.removed_fair,LocalFlagsWords.repair_mask]
      have hstatus : y.2.1.1=1 := congrArg Prod.fst hd
      simp [hstatus]

end BlockFlow.Impl.CMGGame.LocalReplayData
