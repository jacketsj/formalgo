import BlockFlow.Impl.CMGGame.LocalPublicGuard

/-! Assemble an abstract local frame with its checked preparation
and three common guard facts. All inputs to this constructor are
abstract, so its proof never evaluates a public power expression. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep NaturalDegree LocalSetupWords

variable {n m : Nat}

-- Sketch: Every numerical invariant is carried by the abstract
-- supplied width or the exact prepared scalar/natural columns.
theorem valid_abstract (d : LocalReplayData n m)
    (hD : 0<LocalSetupWords.D d.ctl)
    (hgrid : d.width.capGrid=LocalSetupWords.D d.ctl)
    (hT : d.width.rounds=T d.ctl)
    (hF : d.width.projectionGrid=F d.ctl)
    (hFpos : 0<F d.ctl) (hb : cap d.ctl=2^d.bits)
    (hφ : LocalSetupWords.φ d.ctl=encode d.φ) (hε : LocalSetupWords.ε d.ctl=encode d.ε)
    (hφ0 : 0≤d.φ) (hφp : 0<T d.ctl → 0<d.φ) (hε0 : 0≤d.ε)
    (hf : RatWidth d.width.parameterBits d.φ) (he : RatWidth d.width.parameterBits d.ε)
    (hg : 0<d.width.fair.grid) (hm : d.width.fair.mass=fairMass d.ctl)
    (hc : ∀ e, GridBound d.width.capGrid d.width.capMass (d.c e))
    (hp : d.prepared.Bound d.width.capGrid d.width.capMass m d.width.rounds)
    (ha : ∀ v, d.prepared.weights.actual v=numValue (LocalSetupWords.D d.ctl) (d.actual v))
    (ht : d.prepared.weights.total=numValue (LocalSetupWords.D d.ctl) d.total)
    (hth : d.prepared.threshold=d.prepared.weights.total/(6*T d.ctl:ℚ))
    (hpos : ∀ v, d.prepared.positive v=decide (0<d.prepared.weights.actual v))
    (hGuard : Guards d.width d.φ n m d.bits) (hn : n≤2^d.bits) :
    d.Valid :=
  ⟨hD,hgrid,hT,hF,hFpos,hb,hφ,hε,hφ0,hφp,hε0,hf,he,hg,hm,hc,hp,ha,ht,hth,hpos,
    hGuard.select,hGuard.replay,hGuard.matching,hn⟩

end BlockFlow.Impl.CMGGame.LocalReplayData
