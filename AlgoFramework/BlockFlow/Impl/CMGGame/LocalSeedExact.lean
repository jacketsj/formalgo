import BlockFlow.Impl.CMGGame.LocalSeedWords
import BlockFlow.Impl.CMGGame.LocalFlagsExact
import BlockFlow.Impl.CMGPrep.NaturalPreparedExact
import BlockFlow.Impl.Projection.HistoryReplayExact

/-! The initial local state retains exact degree numerators,
the original parent flags, all-clear removal flags, and the
canonical padded replay column. The history has no occupied rounds. -/
namespace BlockFlow.Impl.CMGGame.LocalSeedWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords

variable {n₀ m₀ : Nat} (G : Digraph n₀ m₀)
variable (c : Control) (u : Fin m₀ → Nat) (P : Fin n₀ → Nat) (on : Fin n₀ → Bool)
variable (sh : Shared)

def sourceInput : Input := (c,NaturalWeightsWords.source G (LocalSetupWords.D c) u P on,sh)
def sourceStatic : SeedStatic :=
  (NaturalWeightsWords.source G (LocalSetupWords.D c) u P on,params c,sh,fairControls c n₀ 0,
    cap c,fairMass c*(φ c).2,cap c)
def sourceFlags : LocalFlagsWords.Input :=
  LocalFlagsWords.source (NaturalWeightsWords.actualNum G (LocalSetupWords.D c) u P on) on (fun _ => false)
def sourceHistory (p : Prepared ℚ n₀) : HistoryReplay.Env :=
  HistoryReplay.seed (cap c,F c,n₀,m₀+2*n₀,T c,List.ofFn (encode ∘ p.weights.padded))

local notation "I" => sourceInput G c u P on sh

theorem parentCopy_source :
    parentCopy (seeded (reduced (weighted I)))=LocalFlagsWords.boolWords on := by
  change (List.range n₀).map (Coordinates.read (LocalFlagsWords.boolWords on))=_
  have h : (LocalFlagsWords.boolWords on).length=n₀ := List.length_ofFn
  exact (show (List.range n₀).map (Coordinates.read (LocalFlagsWords.boolWords on))=
    (List.range (LocalFlagsWords.boolWords on).length).map
      (Coordinates.read (LocalFlagsWords.boolWords on)) by rw [h]).trans
      (FlatRuns.read_range _)

theorem padded_source (p : Prepared ℚ n₀)
    (hp : (NaturalWeightsWords.output (NaturalWeightsWords.source G (LocalSetupWords.D c) u P on)).2.2.1.map
      (numValue (LocalSetupWords.D c))=List.ofFn p.weights.padded) :
    (reduced (weighted I)).1=List.ofFn (encode ∘ p.weights.padded) := by
  change NaturalCapsWords.capWords (LocalSetupWords.D c,
    (NaturalWeightsWords.output (NaturalWeightsWords.source G (LocalSetupWords.D c) u P on)).2.2.1)=_
  unfold NaturalCapsWords.capWords
  rw [ScaleBatch.values_encode]
  simp only [Nat.cast_one,one_mul]
  change (NaturalWeightsWords.output (NaturalWeightsWords.source G (LocalSetupWords.D c) u P on)).2.2.1.map
    (encode ∘ numValue (LocalSetupWords.D c))=_
  rw [← List.map_map (f := numValue (LocalSetupWords.D c)) (g := encode),hp,List.map_ofFn]

theorem state_source (p : Prepared ℚ n₀)
    (hp : (NaturalWeightsWords.output (NaturalWeightsWords.source G (LocalSetupWords.D c) u P on)).2.2.1.map
      (numValue (LocalSetupWords.D c))=List.ofFn p.weights.padded) :
    output I=((sourceStatic G c u P on sh,sourceHistory (m₀ := m₀) c p,sourceFlags G c u P on,1),
      NaturalWeightsWords.totalNum G (LocalSetupWords.D c) u P on,c) := by
  have hpad := padded_source G c u P on sh p hp
  have hparent := parentCopy_source G c u P on sh
  have ha := NaturalWeightsWords.actual_column G (LocalSetupWords.D c) u P on
  unfold output finish
  dsimp only
  rw [hparent]
  change ((sourceStatic G c u P on sh,
    HistoryReplay.seed (cap c,F c,n₀,m₀+2*n₀,T c,(reduced (weighted I)).1),
    (n₀,(NaturalWeightsWords.output (NaturalWeightsWords.source G (LocalSetupWords.D c) u P on)).2.1,
      LocalFlagsWords.boolWords on,List.replicate n₀ 0),1),
      NaturalWeightsWords.totalNum G (LocalSetupWords.D c) u P on,c)=_
  rw [hpad,← ha]
  simp [sourceHistory,sourceFlags,LocalFlagsWords.source,LocalFlagsWords.boolWords]

/-- The exact initialized game agrees on common-grid weights
and all subsequent natural tests. -/
theorem output_source (hD : 0<LocalSetupWords.D c) :
    ∃ p : Prepared ℚ n₀,
      evalRat (prepareWeights G (numValue (LocalSetupWords.D c) ∘ u) P on (T c))=some p ∧
      (∀ v, numValue (LocalSetupWords.D c) (NaturalWeightsWords.actualNum G (LocalSetupWords.D c) u P on v)=p.weights.actual v) ∧
      numValue (LocalSetupWords.D c) (NaturalWeightsWords.totalNum G (LocalSetupWords.D c) u P on)=p.weights.total ∧
      p.zero=0 ∧ p.threshold=p.weights.total/(6*T c:ℚ) ∧
      (∀ v, p.positive v=decide (0<p.weights.actual v)) ∧
      output I=((sourceStatic G c u P on sh,sourceHistory (m₀ := m₀) c p,sourceFlags G c u P on,1),
        NaturalWeightsWords.totalNum G (LocalSetupWords.D c) u P on,c) := by
  obtain ⟨p,hp,ha,hpad,ht,hz,hth,hpos⟩ :=
    NaturalWeightsWords.prepared_exact G (LocalSetupWords.D c) (T c) hD u P on
  exact ⟨p,hp,ha,ht,hz,hth,hpos,state_source G c u P on sh p hpad⟩

theorem history_rep (p : Prepared ℚ n₀) :
    BlockFlow.Impl.Projection.HistoryWords.Rep (sourceHistory (m₀ := m₀) c p)
      p.weights.padded ([] : List (List (BlockFlow.Impl.Projection.Edge ℚ n₀))) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j hj
  simp at hj

end BlockFlow.Impl.CMGGame.LocalSeedWords
