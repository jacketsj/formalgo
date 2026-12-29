import BlockFlow.Impl.CMGGame.LocalRunLive
import BlockFlow.Impl.CMGGame.LocalSeedGrowth
import Engine.WordMetricPairs

/-! The live round-state bound excludes the retained external tape.
Each new sign row has only one low bit per local vertex. The guarded
round grows the local layout cap by one, irrespective of the
actual tape words, cursor, cuts and fair reply. -/
namespace BlockFlow.Impl.CMGGame.LocalRunWords
open Engine Engine.RationalWords MachineKit.Control Formalgo.Lib.IR
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: Only the local vertex count and low-bit range matter.
theorem local_signs_live {M : Nat} (hm : 1<M) {x : State} (hx : SizeOK M (state x)) :
    SizeOK M (signs (massStage x)) := by
  have hf := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).2
  have hn : n x<M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hf).1).1
  apply SizeOK.list_iff.mpr
  refine ⟨?_,?_⟩
  · simp only [signs,List.length_map,List.length_range]
    change n x<M
    exact hn
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    change Coordinates.read (tape x) (base x+HistoryReplay.rounds (LocalRoundWords.hist (state x))*n x+i)%2<M
    exact (Nat.mod_lt _ (by decide : 0<2)).trans_le (by omega)

-- Sketch: On stopping, the local state is unchanged. Otherwise
-- only the guarded history/removed-column region changes it.
theorem local_state_live {M : Nat} (hm : 1<M) {x : State} (hx : SizeOK M (state x)) :
    SizeOK (M+1) (state (step x)) := by
  unfold step afterMass
  split
  · exact hx.widen (Nat.le_succ _)
  · exact LocalGuardRound.live hm (SizeOK.pair_iff.mpr ⟨hx,local_signs_live hm hx⟩)

-- Sketch: A prospective round fits the local layout cap, converting
-- the field/list bound into its exact encoded-word metric.
theorem round_metric {M : Nat} (hm : 1<M) {x : State} (hx : SizeOK M (state x)) :
    inputMetric (state x,signs (massStage x))≤Layout.width (A := LocalGuardRound.Input)*M :=
  Layout.MetricBound.bound (SizeOK.pair_iff.mpr ⟨hx,local_signs_live hm hx⟩)

end BlockFlow.Impl.CMGGame.LocalRunWords

namespace BlockFlow.Impl.CMGGame.LocalSeedWords
open Engine Engine.RationalWords MachineKit.Control Formalgo.Lib.IR
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: Setup and seeding are fixed-depth verified regions.
-- Their metric grows polynomially in the compact input, before
-- any retained tape or iterative state is attached.
theorem seed_state_metric : ∃ A d : Nat, ∀ x : LocalSetupWords.Input,
    inputMetric (output (LocalSetupWords.output x)).1≤A*(inputMetric x+2)^d := by
  letI : Growth (fun x : LocalSetupWords.Input => inputMetric (LocalSetupWords.output x)) :=
    LocalSetupWords.code.metricGrowth LocalSetupWords.solves
  letI : Growth (fun z : Input => inputMetric (output z)) := code.metricGrowth solves
  obtain ⟨A,d,h⟩ := (Growth.afterMetric (fun z : Input => inputMetric (output z)) LocalSetupWords.output).bound
  exact ⟨A,d,fun x => (WordMetric.metric_fst_le ..).trans (h x)⟩

-- Sketch: Apply the loader's size theorem to the prepared local
-- state alone; the inputMetric estimate supplies a common
-- exponential cap with affine exponent in the original bit bound.
theorem seed_state_live : ∃ A d : Nat, ∀ (x : LocalSetupWords.Input) (b : Nat),
    inputMetric x≤2^b → SizeOK (2^(A+d*(b+2))) (output (LocalSetupWords.output x)).1 := by
  obtain ⟨C,d,h⟩ := seed_state_metric
  let K := (inferInstance : Loader SeedState).reserve+Layout.count (A := SeedState)+2
  refine ⟨Nat.clog 2 (C+K)+1,d,?_⟩
  intro x b hx
  let z := (output (LocalSetupWords.output x)).1
  have hi : inputMetric x+2≤2^(b+2) := by rw [pow_add]; have h1 : 1≤2^b := Nat.one_le_two_pow; omega
  have hm := (h x).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hi d))
  change inputMetric z≤C*(2^(b+2))^d at hm
  have hs := Loader.sizeOK z
  apply hs.widen
  change inputMetric z+K≤_
  have hK : K≤K*(2^(b+2))^d := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ (C+K)*(2^(b+2))^d := by rw [Nat.add_mul]; exact Nat.add_le_add hm hK
    _ ≤ 2^(Nat.clog 2 (C+K)+1)*(2^(b+2))^d := Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm d]

end BlockFlow.Impl.CMGGame.LocalSeedWords
