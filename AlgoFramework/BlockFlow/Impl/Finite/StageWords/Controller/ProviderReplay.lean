import BlockFlow.Impl.Finite.StageWords.Controller.FamilyObservation
import Engine.MethodPostprocess

/-! The actual source provider's indexed replay, decomposed into
its two deterministic input checks, one graph response and
at most one family-local prepared numerical call. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library BlockFlow.Gen BinaryReplay BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input
attribute [local irreducible] BlockFlow.MaxFlow.Input.familyCheckedM BlockFlow.MaxFlow.Input.finiteGraphCall
attribute [local irreducible] BlockFlow.MaxFlow.Input.weightsPlan pointGuardPlan splitGuardPlan

private theorem link_map {A B : Type} (p : Method FiniteRandomRet A) (f : A → B) :
    (f <$> p).link drawRandom=f <$> p.link drawRandom := by
  simp only [← bind_pure_comp,Method.link_bind]
  rfl

@[local simp] private theorem run_link_pure {A : Type} (xs : List ℕ) (v : A) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i=(v,i) := rfl

variable (P : BlockFlow.MaxFlow.Input) (F : ℕ) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ)

/-- Indexed source observation expressed in the exact order of
its original two input guards and adaptive graph reply. -/
def providerObserved : Option (PointData P.n P.redEdges P.redEdges) × ℕ :=
  if (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value then
    if (splitGuardPlan q S b.ell).value then
      let y := run xs ((graphMethod P b q S cfg.1).link drawRandom) i
      match y.1.value with
      | none => (none,y.2)
      | some f => familyObserved P b S c q cfg xs y.2 f
    else (none,i)
  else (none,i)

set_option maxHeartbeats 4000000 in
/-- The installed width and split guards, graph and complete
family-local source method have exactly this indexed observation. -/
-- Sketch: Expand only the guard wrappers and the graph bind.
-- Pure prepaid fees vanish under the observed point projection.
-- For a present graph family use the actual family method's
-- independently defined indexed observation.
theorem providerObserved_eq :
    run xs ((fun z : FiniteMeter _=>z.value) <$> ((P.physicalProvider cfg.1 cfg.2.1 F b S c q).link drawRandom)) i=
    providerObserved P b S c q cfg xs i := by
  unfold physicalProvider widthProvider providerObserved
  dsimp only
  by_cases hp : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true
  · rw [if_pos hp,if_pos hp]
    unfold checkedProvider
    dsimp only
    by_cases hs : (splitGuardPlan q S b.ell).value=true
    · rw [if_pos hs,if_pos hs]
      unfold checkedProviderCore
      simp only [link_map,Method.link_bind,run_map,run_bind,guarded_value,FiniteMeter.prepend]
      unfold graphMethod
      generalize hr : run xs ((P.finiteGraphCall (P.graphInput b)
        (Method.readVector (P.weightsPlan q S).value) b.ell cfg.1).link drawRandom) i=z
      rcases z with ⟨z,j⟩
      cases hz : z.value with
      | none => simp only [hz,run_link_pure,pointFilter,Option.filter]
      | some f =>
        simp only [hz,Method.link_bind,link_map,run_map,run_bind,FiniteMeter.prepend,run_link_pure,
          familyObserved,familyMethod]
    · rw [if_neg hs,if_neg hs]
      rfl
  · rw [if_neg hp,if_neg hp]
    rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
