import BlockFlow.Impl.CMGGame.LocalGuardGrowth
import BlockFlow.Impl.CMGGame.LocalMatchPrice

/-! A matching request passes through a fixed number of verified
regions from the start of a local round. Consequently its metric is
polynomial in the actual round input, independently of whether the
fair return indicates success. The structural matching charge uses
the original local dimensions. -/
namespace BlockFlow.Impl.CMGGame.LocalGuardRound

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open Formalgo.Lib.IR BlockFlow.Impl.CMGPrep LocalCommitWords

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 1000000

def matchingRequest (x : Input) : MatchingWords.Input :=
  (LocalCommitWords.assemble (columns (LocalRoundWords.commitPrepare (before x)).1)).1

-- Sketch: Compose the checked layout growth at each fixed prefix.
-- The bound uses only one round, never an iterated growth estimate.
theorem matchingGrowth : Growth (fun x : Input => inputMetric (matchingRequest x)) := by
  letI : Growth (fun z : MatchingWords.Input × Held => inputMetric z.1) := Growth.fst inputMetric
  have ha : (Kernel.act LocalCommitWords.assemble).Solves
      (fun x y => y=LocalCommitWords.assemble x) (fun _=>1) := (Algorithm.act LocalCommitWords.assemble).correct
  letI : Growth (fun z : Columns => inputMetric (LocalCommitWords.assemble z).1) :=
    assembleCode.nextGrowth ha (fun z => inputMetric z.1)
  letI : Growth (fun x : LocalCommitWords.Input => inputMetric (LocalCommitWords.assemble (columns x)).1) :=
    columnsCode.nextGrowth cols (fun z : Columns => inputMetric (LocalCommitWords.assemble z).1)
  letI : Growth (fun z : LocalCommitWords.Input × LocalRoundWords.CommitSaved =>
      inputMetric (LocalCommitWords.assemble (columns z.1)).1) :=
    Growth.fst (fun x : LocalCommitWords.Input => inputMetric (LocalCommitWords.assemble (columns x)).1)
  have hc : (Kernel.act LocalRoundWords.commitPrepare).Solves
      (fun x y => y=LocalRoundWords.commitPrepare x) (fun _=>1) :=
    (Algorithm.act LocalRoundWords.commitPrepare).correct
  letI : Growth (fun z : Faired => inputMetric
      (LocalCommitWords.assemble (columns (LocalRoundWords.commitPrepare z).1)).1) :=
    commitPrepCode.nextGrowth hc (fun z => inputMetric (LocalCommitWords.assemble (columns z.1)).1)
  letI : Growth (fun z : Selected => inputMetric
      (LocalCommitWords.assemble (columns (LocalRoundWords.commitPrepare (LocalRoundWords.fairStage z)).1)).1) :=
    fairCode.nextGrowth fairs (fun z : Faired => inputMetric
      (LocalCommitWords.assemble (columns (LocalRoundWords.commitPrepare z).1)).1)
  exact selectCode.nextGrowth selects (fun z : Selected => inputMetric
    (LocalCommitWords.assemble (columns (LocalRoundWords.commitPrepare (LocalRoundWords.fairStage z)).1)).1)

-- The word count and all words in the request have a uniform
-- linear bit bound in the round's current metric exponent.
theorem matching_bits : ∃ C d : Nat, ∀ (x : Input) b,
    inputMetric x≤2^b → inputMetric (matchingRequest x)≤2^(C+d*(b+2)) := by
  obtain ⟨A,d,hA⟩ := matchingGrowth.bound
  refine ⟨Nat.clog 2 A,d,?_⟩
  intro x b hx
  have h2 : inputMetric x+2≤2^(b+2) := by
    rw [pow_add]
    have h1 : 1≤2^b := Nat.one_le_two_pow
    omega
  calc
    _ ≤ A*(inputMetric x+2)^d := hA x
    _ ≤ 2^(Nat.clog 2 A)*(2^(b+2))^d :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm d]

/-- Match dimensions are retained from the original local graph. -/
theorem match_dimensions (x : Input) :
    ShortcutPipeline.n (MatchingWords.dim (matchingRequest x))=NaturalCapsWords.n (LocalRoundWords.fairPrepare (LocalRoundWords.selectStage x)).1.1 ∧
    ShortcutPipeline.m (MatchingWords.dim (matchingRequest x))=NaturalCapsWords.m (LocalRoundWords.fairPrepare (LocalRoundWords.selectStage x)).1.1 := by
  constructor <;> rfl

end BlockFlow.Impl.CMGGame.LocalGuardRound
