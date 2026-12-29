import BlockFlow.Impl.Finite.StageWords.Controller.RefineReplyCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.GraphContract

/-! Exact adaptive replay of the actual guarded numerical call.
The graph service supplies the represented family and an exact
cursor. Every subsequent arithmetic, guard and digit copy is a
verified deterministic primitive computation. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage BlockFlow.Gen BinaryReplay
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Finite
open BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

/-- The original numerical bit service links into exactly the
same primitive bit draw used by the raw tape slice. -/
-- Sketch: Induct over the source repeated draw, replacing its
-- single numerical-channel query by the primitive digit request.
theorem repeatDraw_link (k : ℕ) :
    (repeatDraw finiteBit k).link drawRandom=repeatDraw drawDigit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatDraw,Method.link_bind]
    rw [show finiteBit.link drawRandom=drawDigit by rfl]
    congr 1
    funext bit
    rw [ih]
    rfl

-- The pure source value following a successful prepared header.
def preparedAnswer (hdr : Retry.Header) : Option (PointData P.n P.redEdges P.redEdges) × ℕ :=
  let u := sourceSettings P b c cfg f
  let z := run xs (repeatDraw drawDigit (Serialization.tapeSize b.ell cfg.1 u)) i
  (pointFilter (pointBits cfg.1 b.ell cfg.2.1)
    (preparedRun q (P.familyInput b S cfg.1 c q f.rows) S b.ell cfg.1 u hdr z.1).value,z.2)

def checkAnswer (hdr : Retry.Header) : Option (PointData P.n P.redEdges P.redEdges) × ℕ :=
  let u := sourceSettings P b c cfg f
  if (retryCheck hdr ((cfg.1+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
    (localCoeff cfg.1*b.ell) (retryCap cfg.1 b.ell (P.n+P.redEdges))).value then
      preparedAnswer P b S c q cfg xs i f hdr
  else (none,i)

-- Sketch: The integer guard matches before any bit request, then
-- the complete allocated segment and both observed coordinate
-- arrays have their exact indexed replay correspondence.
theorem runRetry_source (hdr : Retry.Header) (he : 1≤b.ell)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2) :
    runRetry (sourceRetry P b S c q cfg xs i f hdr)=
      sourceRefined P b S c q xs (checkAnswer P b S c q cfg xs i f hdr) := by
  unfold runRetry checkAnswer
  have hg := RetryGuard.ok_eq hdr ((cfg.1+15)*b.ell)
    ((sourceSettings P b c cfg f).trial.K*2*(sourceSettings P b c cfg f).trial.bits)
    (sourceSettings P b c cfg f).geom.mass (localCoeff cfg.1*b.ell)
    (retryCap cfg.1 b.ell (P.n+P.redEdges))
  rw [show retryGuardInput (sourceRetry P b S c q cfg xs i f hdr)=_ from
    retryGuard_source P b S c q cfg xs i f hdr he hC]
  by_cases h : (retryCheck hdr ((cfg.1+15)*b.ell)
    ((sourceSettings P b c cfg f).trial.K*2*(sourceSettings P b c cfg f).trial.bits)
    (sourceSettings P b c cfg f).geom.mass (localCoeff cfg.1*b.ell)
    (retryCap cfg.1 b.ell (P.n+P.redEdges))).value=true
  · rw [if_pos (hg.mpr h),if_pos h,afterRetry_source P b S c q cfg xs i f _ _ he hC]
    rw [retryInput_source P b S c q cfg xs i f]
    unfold preparedAnswer preparedRun execute
    simp only [Charged.thenDo_value,Charged.pay_value,TapeWords.source_offset]
  · rw [if_neg (fun e => h (hg.mp e)),if_neg h]
    rfl

/-- A failed serializer ends before any retry or random draw. -/
def headerAnswer (hdr : Option Retry.Header) : Option (PointData P.n P.redEdges P.redEdges) × ℕ :=
  match hdr with
  | none => (none,i)
  | some h => checkAnswer P b S c q cfg xs i f h

-- Sketch: Substituting the exact width-tested raw header yields
-- the same prepared header as the source serializer on acceptance.
theorem runHeader_source {NN pp qq : ℕ} (d : SysData ℚ NN pp qq) (co : FCoefs ℚ NN)
    (he : 1≤b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2)
    (hN : 2^((106*BlockFlow.Ipm.Driver.cutDegree cfg.1+3286)*b.ell)≤cfg.2.2)
    (hD : 2^(sourceSettings P b c cfg f).trial.bits≤cfg.2.2) :
    runHeader (sourceSF P b S c q cfg xs i f,PayloadWords.pack d co)=
      sourceRefined P b S c q xs (headerAnswer P b S c q cfg xs i f
        (headerChecked d co b.ell cfg.1 (serializerWidth cfg.1 b.ell cfg.2.1) (sourceSettings P b c cfg f)).value) := by
  unfold runHeader headerChecked
  dsimp only
  rw [rawHeader_source P b S c q cfg xs i f d co hN hD,headerCap_source P b S c q cfg xs i f he hC]
  let raw := (rawHeaderPlan d co b.ell cfg.1 (sourceSettings P b c cfg f)).value
  have hg := HeaderGuard.ok_eq raw (serializerWidth cfg.1 b.ell cfg.2.1)
  by_cases h : (checkMetricPlan raw (serializerWidth cfg.1 b.ell cfg.2.1)).value=true
  · rw [if_pos (hg.mpr h),if_pos h]
    exact runRetry_source P b S c q cfg xs i f _ he hC
  · rw [if_neg (fun e => h (hg.mp e)),if_neg h]
    rfl

variable (F : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e)
    (hb : Setup.Rep P F b) (hc : P.PhysicalStage b.ell c)
    (hf : P.FamilyWithin b f) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2)
    (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell)) (hq : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true)

include hF hcap hb hc hf hC hS hgrid hq in
-- Sketch: The compiler's complete actual sparse builder returns
-- exactly the original measured rational payload before header work.
set_option maxHeartbeats 4000000 in
-- Preserve the named measured builder output before exact header replay.
theorem runBuilder_source : runBuilder (sourceSF P b S c q cfg xs i f)=
    sourceRefined P b S c q xs (headerAnswer P b S c q cfg xs i f
      (prepareChecked (P.familyInput b S cfg.1 c q f.rows) b.ell cfg.1
        (serializerWidth cfg.1 b.ell cfg.2.1) (sourceSettings P b c cfg f)).value) := by
  have he : 1≤b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  obtain ⟨_,hN,hD⟩ := settings_bounds P b S c q cfg xs i f F hF hcap hb hc hf hC
  obtain ⟨z,hz,hout⟩ := builder_output_source P b S c q cfg xs i f F hF hcap hb hc hf hC hS hgrid hq
  unfold runBuilder prepareChecked
  dsimp only
  rw [BuildRat.counted_value,hz,hout,if_pos rfl]
  exact runHeader_source P b S c q cfg xs i f _ _ he hC hN hD

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
