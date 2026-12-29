import BlockFlow.Impl.Level.RationalDriver
import BlockFlow.Impl.Level.RoundedPublicLevel

/-!
# Rational public level linkage

The four public rational constants are injected exactly, and the
fixed grid denominator depends on the same public count. Each
compact node receives the same auxiliary endpoint and sparse-row
arrays. A rational fair service link then couples the actual rounded
clustering level to its exact analysis.
-/

namespace BlockFlow.Impl.Level

open Engine Engine.Library BlockFlow.Spec BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame
open BlockFlow.Impl.Fair BlockFlow.Gen.IncidentPack

variable {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

/-- The actual public numerical injections are related pointwise. -/
structure Constants.RatRep (a : Constants ℚ) (b : Constants ℝ) : Prop where
  phi : ScalarRep a.φ b.φ
  eps : ScalarRep a.ε b.ε
  roundQ : ScalarRep a.roundQ b.roundQ
  repairQ : ScalarRep a.repairQ b.repairQ

-- Sketch: Each of the four requests injects the same public rational.
theorem constantsM_rat (T D L : ℕ) : RatLink Constants.RatRep
    (constantsM (V := ℚ) T D L) (constantsM (V := ℝ) T D L) := by
  unfold constantsM
  refine (ratLink_const _).bind fun a b ha => ?_
  refine (ratLink_const _).bind fun c d hc => ?_
  refine (ratLink_const _).bind fun e f he => ?_
  exact (ratLink_const _).bind fun g h hg => RatLink.pure ⟨ha, hc, he, hg⟩

-- Sketch: The packed auxiliary endpoint and row tables read no
-- capacities. Their graph and row data are definitionally equal after
-- casting the capacity vector; invoke the supplied D26 link.
theorem hierarchyProviders_rat (B r : ℕ) {ε ε' q q' t t' : _}
    (hε : ScalarRep ε ε') (hq : ScalarRep q q') (ht : ScalarRep t t')
    (hfair : ∀ {k l u : ℕ} (x : Euler.Input (k + 3) (l + (k+(k+k))))
      (rows : RowData (k + 3) (l + (k+(k+k))) u)
      {a b : ℚ} {a' b' : ℝ}, ScalarRep a a' → ScalarRep b b' →
      FairCall.RatRep (hierarchyFairCall x rows B r a b) (hierarchyFairCall x rows B r a' b')) :
    Providers.RatRep (n := n) (m := m) (hierarchyProviders B r ε q t)
      (hierarchyProviders B r ε' q' t') := by
  intro a k l d
  exact ⟨hfair _ _ hε hq, hfair _ _ hε ht⟩

-- Sketch: Relate the public constant injection, then apply the
-- concrete-node and recursive-level links with the same pure counts.
theorem roundedPublicLevel_rat (round : ℕ → ℚ → Method (OpRet ℚ) ℚ)
    (round' : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (hround : ∀ D a b, ScalarRep a b → RatLink ScalarRep (round D a) (round' D b))
    (x : Input ℚ G cuts L) (B r : ℕ)
    (hprov : ∀ {a b : _}, Constants.RatRep a b →
      Providers.RatRep (n := n) (m := m) (hierarchyProviders B r a.ε a.roundQ a.repairQ)
        (hierarchyProviders B r b.ε b.roundQ b.repairQ)) :
    LevelLink Eq (roundedPublicLevelM round x B r) (roundedPublicLevelM round' x.toReal B r) := by
  unfold roundedPublicLevelM
  refine (LevelLink.lift (constantsM_rat _ _ L)).bind fun a b hab => ?_
  rw [hierarchyProviderPlan_value, hierarchyProviderPlan_value]
  exact levelM_rat x _ _ (roundedConcreteNode_rat hab.phi hab.eps _ _ _ (hround _) (hprov hab)) _

end BlockFlow.Impl.Level
