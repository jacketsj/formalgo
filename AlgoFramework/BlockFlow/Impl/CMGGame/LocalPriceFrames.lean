import BlockFlow.Impl.CMGGame.LocalRoundReplay
import BlockFlow.Impl.CMGGame.LocalRepairReplay

/-! Expose the actual common-grid fair requests independently of
their returned cut, for uniform local pricing. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep NaturalDegree BlockFlow.Impl.Repair BlockFlow.Impl.Projection
open LocalSetupWords LocalRoundWords

variable {n m : Nat} (d : LocalReplayData n m)

/-- Exact sparse fair request shape for pricing the physical provider. -/
structure FairFrame (mode : Nat) (x : LocalFairWords.Input) : Prop where
  shared : x.2.1=d.sh
  controls : x.2.2=fairControls d.ctl n mode
  vertices : NaturalCapsWords.n x.1=n
  edges : NaturalCapsWords.m x.1=m
  grid : NaturalCapsWords.grid x.1=auxGrid (LocalSetupWords.D d.ctl) d.φ d.ε
  column : ∃ caps : Fin (m+(n+(n+n))) → ℚ,
    (NaturalCapsWords.output x.1).2.map (numValue (auxGrid (LocalSetupWords.D d.ctl) d.φ d.ε))=List.ofFn caps ∧
    ∀ e, AuxBound d.width.capGrid d.width.capMass (d.width.weights m) d.width.parameterBits d.φ d.ε (caps e)

set_option maxHeartbeats 1200000 in
-- Sketch: Observe the actual selected lists and exact capacity
-- construction for the selected masks.
theorem round_fair_frame (h : d.Valid) {s : CMGGame.State ℚ n m} {x : LocalRoundWords.State} (hx : d.Rep s x)
    (σ : Fin n → Bool) (hc : s.count≤T d.ctl) :
    d.FairFrame 0 (fairPrepare (selectStage (x,LocalFlagsWords.boolWords σ))).1 := by
  let I : LocalRoundWords.Input := (x,LocalFlagsWords.boolWords σ)
  let a := activeBit d.prepared d.on s.removedBit
  let z := LocalRoundWords.selectStage I
  have hD : 0<d.width.capGrid := by rw [h.capGrid]; exact h.grid_pos
  have hF : 0<d.width.projectionGrid := by rw [h.floor]; exact h.floor_pos
  have hct : s.count≤d.width.rounds := by rw [h.rounds]; omega
  have hactual : ∀ v, d.prepared.weights.actual v=numValue d.width.capGrid (d.actual v) := by rw [h.capGrid]; exact h.actual_eq
  obtain ⟨cut,hcut,hselect⟩ := LocalSelectWords.select_source d.prepared s (hist x) d.width d.φ d.actual d.on σ d.bits
    hx.2.1.rows hx.2.1.cap hx.2.1.grid h.prep hactual h.positive hx.2.2.2.2 hct hD hF h.fair_pos h.select h.replay
  let b := listBits cut.right
  have hf₀ : flags x=LocalFlagsWords.source d.actual d.on s.removedBit := hx.2.2.1
  have hg₀ : selectorCap x=2^d.bits := by
    unfold selectorCap
    rw [hx.1]
    exact h.guard
  have hsel : z=((hist x,LocalFlagsWords.source d.actual d.on s.removedBit,LocalFlagsWords.boolWords a,LocalFlagsWords.boolWords b,1),d.static) := by
    have hreq₀ : (selectPrepare I).1=(hist x,LocalFlagsWords.source d.actual d.on s.removedBit,LocalFlagsWords.boolWords σ,2^d.bits) := by
      change (hist x,flags x,LocalFlagsWords.boolWords σ,selectorCap x)=_
      rw [hf₀,hg₀]
    change (LocalSelectWords.output (selectPrepare I).1,x.1)=_
    rw [hreq₀,hselect,hx.1]
  let req := NaturalCapsWords.roundInput d.G (LocalSetupWords.D d.ctl) d.u d.P d.on a b d.actual (LocalSetupWords.params d.ctl)
  have hreq : (fairPrepare z).1=(req,d.sh,fairControls d.ctl n 0) := by
    rw [hsel]
    rfl
  obtain ⟨caps,hcaps,hgrid,hrows⟩ := NaturalCapsWords.round_source d.G (LocalSetupWords.D d.ctl) d.u d.P d.on a b d.actual d.ctl d.φ d.ε h.phi h.eps h.grid_pos h.phi_nonneg h.eps_nonneg
  have hc' : evalRat (roundCaps d.G d.c d.on a b d.φ d.ε d.prepared.weights.actual)=some caps := by
    rw [funext h.actual_eq]
    exact hcaps
  have hcBound := (roundCaps_bound d.G d.c d.on a b d.prepared.weights.actual h.caps h.prep.weights.actual h.phi_width h.eps_width hD).2 caps hc'
  change d.FairFrame 0 (fairPrepare z).1
  rw [hreq]
  exact ⟨rfl,rfl,rfl,rfl,hgrid,caps,hrows,hcBound⟩

set_option maxHeartbeats 1200000 in
-- Sketch: The surviving boundary scan and actual prepared degrees
-- give the same checked four-block repair capacity column.
theorem repair_fair_frame (h : d.Valid) {s : CMGGame.State ℚ n m} {x : LocalRoundWords.State} (hx : d.Rep s x) :
    d.FairFrame 1 (LocalRepairWords.fairPrepare (LocalRepairWords.outerStage (x,d.ctl))) := by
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
  change d.FairFrame 1 (LocalRepairWords.fairPrepare z)
  rw [hreq]
  exact ⟨rfl,rfl,rfl,rfl,hgrid,caps,hrows,hcap⟩

end BlockFlow.Impl.CMGGame.LocalReplayData
