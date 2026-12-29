import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.ReadoutCorrect

/-! Exact retry-result and digit-slice correspondence at the
accepted numerical boundary. Every source failure and post-readout
width rejection returns the old point and the consumed offset. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Finite
open BlockFlow.Gen BinaryReplay BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

/-- Erase work counters from the original post-readout width
check while retaining its exact acceptance predicate. -/
def pointFilter {n m J : ℕ} (W : ℕ) (x : Option (PointData n m J)) : Option (PointData n m J) :=
  x.filter (fun p => (pointGuardPlan p W).value)

theorem guarded_value {n m J : ℕ} (W : ℕ) (x : FiniteMeter (Option (PointData n m J))) :
    (guardPointOutput W x).value=pointFilter W x.value := by
  cases hx : x.value <;> simp [guardPointOutput,hx,pointFilter,Option.filter]

-- Sketch: The singleton input's actual transpose provides all
-- original incident edges, including self loops coalesced once.
theorem familyInput_inc (v : Fin P.n) (e : Fin P.redEdges) :
    e∈(P.familyInput b S cfg.1 c q f.rows).inc v ↔
      (P.familyInput b S cfg.1 c q f.rows).tail e=v ∨ (P.familyInput b S cfg.1 c q f.rows).head e=v := by
  unfold BlockFlow.MaxFlow.Input.familyInput BlockFlow.MaxFlow.Input.rationalInput
    BlockFlow.MaxFlow.Input.rationalIndexPlan
  rw [Layout.indexPlan_value]
  exact Layout.incidence _ _ _ _ _ _ _

def preparedRetry (u : SettingsData) (hdr : Retry.Header) : RetryFrame := (preparedSF P b S c q cfg xs i f u,hdr)
def sourceRetry (hdr : Retry.Header) : RetryFrame := preparedRetry P b S c q cfg xs i f (sourceSettings P b c cfg f) hdr

-- Sketch: The retry's actual public bit allocation has the
-- exact repeat count times the independently drawn slice width.
theorem tapeSize_prepared (u : SettingsData) : tapeSize (preparedSF P b S c q cfg xs i f u)=
    Serialization.tapeSize b.ell cfg.1 u := by
  change (cfg.1+15)*b.ell*(u.trial.K*2*u.trial.bits)=(cfg.1+15)*b.ell*(u.trial.K*(u.trial.bits+u.trial.bits))
  ring

theorem tapeSize_source : tapeSize (sourceSF P b S c q cfg xs i f)=
    Serialization.tapeSize b.ell cfg.1 (sourceSettings P b c cfg f) := tapeSize_prepared P b S c q cfg xs i f _

-- Sketch: The independently allocated interval is exactly the
-- corresponding indexed source repeatDraw, with modulo-two words.
theorem retryInput_prepared (u : SettingsData) (hdr : Retry.Header) :
    retryInput (preparedRetry P b S c q cfg xs i f u hdr)=
    let n := Serialization.tapeSize b.ell cfg.1 u
    (hdr,(cfg.1+15)*b.ell,u.trial.K*2*u.trial.bits,
      (run xs (repeatDraw drawDigit n) i).1.map Fin.val) := by
  unfold retryInput draw
  rw [TapeWords.source_output]
  dsimp only
  rw [show tapeSize (preparedRetry P b S c q cfg xs i f u hdr).1=Serialization.tapeSize b.ell cfg.1 u from
    tapeSize_prepared P b S c q cfg xs i f u]
  rfl

theorem retryInput_source (hdr : Retry.Header) :
    retryInput (sourceRetry P b S c q cfg xs i f hdr)=
    let u := sourceSettings P b c cfg f
    let n := Serialization.tapeSize b.ell cfg.1 u
    (hdr,(cfg.1+15)*b.ell,u.trial.K*2*u.trial.bits,
      (run xs (repeatDraw drawDigit n) i).1.map Fin.val) := retryInput_prepared P b S c q cfg xs i f _ hdr

theorem readoutInput_source (hdr : Retry.Header) (z : Engine.FixedGrid.Storage.Dynamic) :
    readoutInput (sourceRetry P b S c q cfg xs i f hdr) z=
      Readout.sourceInput P b S cfg.1 c q f.rows hdr.1.2.1.1 z := rfl

-- Sketch: Follow the retry flag. A successful response uses the
-- exact sparse readout arrays, then checks the same point-width
-- predicate at the covered public power.
theorem afterRetry_prepared (u : SettingsData) (hdr : Retry.Header) (z : Engine.FixedGrid.Storage.Dynamic × ℕ)
    (he : 1≤b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2) :
    afterRetry (preparedRetry P b S c q cfg xs i f u hdr) z =
      sourceRefined P b S c q xs
      (pointFilter (pointBits cfg.1 b.ell cfg.2.1)
        (readout q (P.familyInput b S cfg.1 c q f.rows) S hdr.1.2.1.1 u.param z).value,
        i+Serialization.tapeSize b.ell cfg.1 u) := by
  rw [readout_value]
  unfold afterRetry Finite.AttemptSpec.readFlag
  dsimp only
  rw [show tapeSize (preparedRetry P b S c q cfg xs i f u hdr).1=
    Serialization.tapeSize b.ell cfg.1 u from tapeSize_prepared P b S c q cfg xs i f u]
  by_cases hz : z.2=1
  · rw [if_pos hz,if_pos hz]
    let p := (unpack q (P.familyInput b S cfg.1 c q f.rows) S hdr.1.2.1.1
      u.param z.1).value
    have hp : Readout.output (readoutInput (preparedRetry P b S c q cfg xs i f u hdr) z.1)=encodePoint p := by
      change Readout.output (Readout.preparedInput P b S c q f.rows u.param hdr.1.2.1.1 z.1)=_
      unfold Readout.output
      rw [Readout.prepare_prepared P b S cfg.1 c q f.rows]
      exact readout_encode _ _ (familyInput_inc P b S c q cfg f) _ _ _ _ _ _
    rw [hp]
    change (if pointFlag (encodePoint p) (pointCap (sourceConfig P b S c q cfg xs i)) then _ else _)=_
    rw [source_pointCap P b S c q cfg xs i he hC,pointFlag_source]
    unfold pointFilter
    change (if (pointGuardPlan p (pointBits cfg.1 b.ell cfg.2.1)).value then _ else _)=
      sourceRefined P b S c q xs ((some p).filter (fun p => (pointGuardPlan p (pointBits cfg.1 b.ell cfg.2.1)).value),_)
    simp only [Option.filter]
    split_ifs <;> rfl
  · rw [if_neg hz,if_neg hz]
    rfl

theorem afterRetry_source (hdr : Retry.Header) (z : Engine.FixedGrid.Storage.Dynamic × ℕ)
    (he : 1≤b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2) :
    afterRetry (sourceRetry P b S c q cfg xs i f hdr) z =
      sourceRefined P b S c q xs
      (pointFilter (pointBits cfg.1 b.ell cfg.2.1)
        (readout q (P.familyInput b S cfg.1 c q f.rows) S hdr.1.2.1.1 (sourceSettings P b c cfg f).param z).value,
        i+Serialization.tapeSize b.ell cfg.1 (sourceSettings P b c cfg f)) :=
  afterRetry_prepared P b S c q cfg xs i f _ hdr z he hC

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
