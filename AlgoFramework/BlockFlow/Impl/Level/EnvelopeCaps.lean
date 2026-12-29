import BlockFlow.Impl.Level.EnvelopeWords
import BlockFlow.Impl.Level.EnvelopeArithmetic
import Engine.Library.CappedPowerBatch
import Engine.Coordinates
import MachineKit.Retain
import MachineKit.VerifiedMoving

/-! Materialize the four public magnitude caps actually used by
the physical local graph computation. The common input cap is
external; the checked doubling kernels clip all powers to it
on every raw input. Only the three fair counts survive the table. -/
namespace BlockFlow.Impl.Level.EnvelopeCaps

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Fair BlockFlow.Impl.CMGPrep

abbrev Input := EnvelopeWords.Output × Nat
abbrev Output := BlockFlow.Impl.Fair.PairWords.Counts.Output × Nat × Nat × Nat × Nat

def rawBits (z : EnvelopeWords.Output) :=
  rawScaleBits (EnvelopeWords.before z)+EnvelopeWords.fairMass z
def mass (x : Input) := cappedPower (EnvelopeWords.fairMass x.1) x.2
def fair (x : Input) := cappedPower (EnvelopeWords.fairGuard x.1) x.2
def raw (x : Input) := cappedPower (rawBits x.1) x.2
def shared (x : Input) := cappedPower (EnvelopeWords.hierarchy x.1) x.2
def output (x : Input) : Output := (EnvelopeWords.counts x.1,mass x,fair x,raw x,shared x)

def queries (x : Input) : CappedPowerBatch.Input :=
  ([EnvelopeWords.fairMass x.1,EnvelopeWords.fairGuard x.1,
    rawBits x.1,EnvelopeWords.hierarchy x.1],x.2)

abbrev Saved := BlockFlow.Impl.Fair.PairWords.Counts.Output
abbrev Four := Nat × Nat × Nat × Nat
abbrev Frame := Four × Nat × Saved

def requestFrame (x : Input) : Frame :=
  ((EnvelopeWords.fairMass x.1,EnvelopeWords.fairGuard x.1,rawBits x.1,
    EnvelopeWords.hierarchy x.1),x.2,EnvelopeWords.counts x.1)
def queryAt (x : Four) (i : Nat) :=
  if i=0 then x.1 else if i=1 then x.2.1 else if i=2 then x.2.2.1 else x.2.2.2
def queryList (x : Four) := (List.range 4).map (queryAt x)

/-- Allocate exactly four power requests in their public order.
Only four scalar exponent words enter the allocation loop. -/
def fillPlan : Algorithm queryList :=
  (Algorithm.fillRows (fun _ : Four => 4) queryAt).map Prod.snd

def fillWork (_ : Four) := 17
theorem fill_cost (x : Four) : fillPlan.cost x ≤ fillWork x := by
  change 17 ≤ 17
  exact le_rfl
instance : Growth fillWork := by unfold fillWork; infer_instance
noncomputable def fillTree : InvariantProgram fillPlan.kernel := .infer _
noncomputable def fillCode := compile_invariant_region(fillTree)

noncomputable def fillRegion : VerifiedRegion queryList :=
  VerifiedRegion.ofBound fillPlan fillCode fillWork fill_cost
noncomputable def batchRegion : VerifiedRegion CappedPowerBatch.output :=
  VerifiedRegion.ofBound CappedPowerBatch.plan CappedPowerBatch.code CappedPowerBatch.work
    CappedPowerBatch.plan_cost

def pack (z : List Nat × Nat × Saved) : CappedPowerBatch.Input × Saved :=
  ((z.1,z.2.1),z.2.2)
def publish (z : List Nat × Saved) : Output :=
  (z.2,Coordinates.read z.1 0,Coordinates.read z.1 1,
    Coordinates.read z.1 2,Coordinates.read z.1 3)

def prepare : Algorithm (fun x : Input => (queries x,EnvelopeWords.counts x.1)) :=
  ((Algorithm.act requestFrame).thenDo (fillPlan.first (Nat × Saved))).map pack |>.congr
    (fun _ => rfl)

def plan : Algorithm output :=
  ((prepare.thenDo (CappedPowerBatch.plan.first Saved)).map publish).congr (fun _ => rfl)

def work (x : Input) := 8*x.2.log2+58

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := CappedPowerBatch.plan_cost (queries x)
  change 19+CappedPowerBatch.plan.cost (queries x)+1 ≤ _
  change CappedPowerBatch.plan.cost (queries x) ≤ 4*(2*x.2.log2+9)+2 at h
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work; infer_instance

-- Lift each compiled region before composing its scalar moves.
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

noncomputable def prepareRegion : VerifiedRegion (fun x : Input => (queries x,EnvelopeWords.counts x.1)) :=
  (((verified_moving_action(requestFrame)).thenDo (fillRegion.first (Nat × Saved))).thenDo
    (verified_moving_action(pack))).congr (fun _ => rfl)

noncomputable def physicalRegion : VerifiedRegion output :=
  ((prepareRegion.thenDo (batchRegion.first Saved)).thenDo
    (verified_moving_action(publish))).congr (fun _ => rfl)
noncomputable def code : Mobile plan.kernel physicalRegion.limit := physicalRegion.code
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (.retain fillCode fillTree (Nat × Saved)))
    (.infer _)) (.retain CappedPowerBatch.code CappedPowerBatch.tree Saved)) (.infer _)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree
noncomputable def region : VerifiedRegion output := VerifiedRegion.ofBound plan code work plan_cost

build_word compiled from (Mobile.certificate code solves)

theorem source_total (z : EnvelopeWords.Output) (W : Nat) :
    total work (z,2^W) = 8*W+75 := by
  change 8*(2^W:Nat).log2+58+16+1=_
  rw [Nat.log2_two_pow]

end BlockFlow.Impl.Level.EnvelopeCaps
