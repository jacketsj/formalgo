import BlockFlow.Impl.Finite.StageWords.Controller.RefineGuardsCorrect
import BlockFlow.Impl.Settings.Words.Law

/-! Exact public settings, sparse-builder and header boundaries
of the guarded refinement callback on a represented family.
The numerical arithmetic and scale hypotheses are derived
from the physical stage and the public global cap. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.BuildWords BlockFlow.Impl.Finite.Serialization
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Gen BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

def sourceFamily : FamilyFrame :=
  (sourceConfig P b S c q cfg xs i,Segments.encode (Frame.familyRows P f.rows))
def sourceSettings := (settingsPlan cfg.1 (P.familyShape b c f.count)).value
def preparedSF (z : SettingsData) : SettingsFrame := (sourceFamily P b S c q cfg xs i f,Words.encode z)
def sourceSF : SettingsFrame := preparedSF P b S c q cfg xs i f (sourceSettings P b c cfg f)



-- Sketch: The packed CSR contains one end offset per actual
-- family row, so its shape is exactly the original settings shape.
theorem settingInput_source : settingInput (sourceFamily P b S c q cfg xs i f)=
    ((cfg.1,cfg.2.2),P.redEdges,b.ell,c.left,f.count) := by
  change ((cfg.1,cfg.2.2),P.redEdges,b.ell,c.left,
    (Segments.encode (Frame.familyRows P f.rows)).1.length)=_
  rw [Segments.encode_count]
  simp [Frame.familyRows]

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0<P.cap e)
    (hb : Setup.Rep P F b) (hc : P.PhysicalStage b.ell c)
    (hf : P.FamilyWithin b f) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2)

include hF hcap hb hc hf hC in
-- Sketch: The size bound of the actual hierarchy reply supplies
-- all three shape premises of the public power adequacy theorem.
theorem settings_bounds :
    Words.Adequate (settingInput (sourceFamily P b S c q cfg xs i f)) ∧
      let u := sourceSettings P b c cfg f
      let N := 2^((106*cutDegree cfg.1+3286)*b.ell)
      N ≤ cfg.2.2 ∧ 2^u.trial.bits ≤ cfg.2.2 := by
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hs := P.reduced_sizePow F hF hcap b hb
  have hB : 2^b.ell≤Online.bound b.ell := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := (Nat.le_add_left P.redEdges P.n).trans (hs.trans hB)
  have hL := hf.1.trans (Nat.mul_le_mul_left _ (hs.trans hB))
  have ha := outerCapBits_settings cfg.1 cfg.2.1 cfg.2.2 (P.familyShape b c f.count) he hm hc.1 hL hC
  have hp := outerCapBits_headerPowers cfg.1 cfg.2.1 cfg.2.2 (P.familyShape b c f.count) he hm hc.1 hL hC
  rw [settingInput_source]
  exact ⟨ha,hp.1,hp.2.1⟩

-- Sketch: The bounded physical settings planner returns the
-- exact source representation on the current public shape.
theorem settings_source_eq (h : Words.Adequate (settingInput (sourceFamily P b S c q cfg xs i f))) :
    (sourceFamily P b S c q cfg xs i f,u (sourceFamily P b S c q cfg xs i f))=
      sourceSF P b S c q cfg xs i f := by
  unfold u sourceSF
  rw [Words.settings_source _ h,settingInput_source]
  unfold sourceSettings
  rfl

-- Sketch: Both count tests inspect the retained public trial fields.
theorem count_prepared (p : SettingsData) : countOK (preparedSF P b S c q cfg xs i f p) ↔
    p.trial.K ≤ iterationCap cfg.1 b.ell (P.n+P.redEdges) ∧
    p.trial.bits ≤ digitCap cfg.1 b.ell := Iff.rfl

theorem count_source : countOK (sourceSF P b S c q cfg xs i f) ↔
    (sourceSettings P b c cfg f).trial.K ≤ iterationCap cfg.1 b.ell (P.n+P.redEdges) ∧
    (sourceSettings P b c cfg f).trial.bits ≤ digitCap cfg.1 b.ell :=
  count_prepared P b S c q cfg xs i f _

-- Sketch: The actual builder receives the already prepared
-- rational fields and exactly the returned ordered cut list.
theorem builder_prepared (p : SettingsData) : frameInput (preparedSF P b S c q cfg xs i f p)=
    (BuilderRows.sourceInput P b S c q,(cfg.2.2,p.param.alpha,encodeFraction p.param.h),
      Segments.encode (Frame.familyRows P f.rows)) := rfl

theorem builder_source : frameInput (sourceSF P b S c q cfg xs i f)=
    Frame.sourceInput P b S cfg.1 c q f.rows cfg.2.2 := by
  exact builder_prepared P b S c q cfg xs i f (sourceSettings P b c cfg f)

include hF hcap hb hc hf hC in
-- Sketch: The physical builder's checked width, sparse geometry
-- and row-order prerequisites are the existing family theorem.
theorem builder_output_source (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell))
    (hq : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true) :
    ∃ z, BuildRat.build (P.familyInput b S cfg.1 c q f.rows)=some z ∧
      builderOutput (sourceSF P b S c q cfg xs i f)=(1,PayloadWords.pack z.value.1 z.value.2) := by
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hC' := (Nat.pow_le_pow_right (by decide) (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).builder).trans hC
  obtain ⟨z,hz,ho⟩ := P.guardedFamily_builderOutput F hF hcap b hb S cfg.1 cfg.2.1 c q f hc hS hgrid hq hf hC'
  unfold builderOutput
  rw [builder_source,Frame.source_output,ho]
  exact ⟨z,hz,rfl⟩

-- Sketch: Replacing the two capped powers by their exact
-- values yields the original raw scalar header record.
theorem headerScalars_prepared (p : SettingsData)
    (hN : 2^((106*cutDegree cfg.1+3286)*b.ell)≤cfg.2.2)
    (hD : 2^p.trial.bits≤cfg.2.2) :
    headerScalars (preparedSF P b S c q cfg xs i f p)=
    let N := 2^((106*cutDegree cfg.1+3286)*b.ell)
    let D := 2^p.trial.bits
    HeaderWords.pack (max (N*N) D) b.ell (cutDegree cfg.1) (106*cutDegree cfg.1+3286) N
      p := by
  let x := preparedSF P b S c q cfg xs i f p
  have hn : solverGrid x=2^((106*cutDegree cfg.1+3286)*b.ell) := min_eq_right hN
  have hd : alphabet x=2^p.trial.bits := min_eq_right hD
  change headerScalars x=_
  unfold headerScalars
  dsimp only
  rw [hn,hd]
  rfl

theorem headerScalars_source
    (hN : 2^((106*cutDegree cfg.1+3286)*b.ell)≤cfg.2.2)
    (hD : 2^(sourceSettings P b c cfg f).trial.bits≤cfg.2.2) :
    headerScalars (sourceSF P b S c q cfg xs i f)=
      let N := 2^((106*cutDegree cfg.1+3286)*b.ell)
      let D := 2^(sourceSettings P b c cfg f).trial.bits
      HeaderWords.pack (max (N*N) D) b.ell (cutDegree cfg.1) (106*cutDegree cfg.1+3286) N
        (sourceSettings P b c cfg f) := headerScalars_prepared P b S c q cfg xs i f _ hN hD

theorem headerCap_source (he : 1≤b.ell) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2) :
    headerCap (sourceSF P b S c q cfg xs i f)=2^(serializerWidth cfg.1 b.ell cfg.2.1) :=
  min_eq_right ((Nat.pow_le_pow_right (by decide) (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).serializer).trans hC)

-- Sketch: The settings and actual payload arrays reconstruct
-- the same source packed header, before serialization.
theorem rawHeader_source {NN pp qq : ℕ} (d : SysData ℚ NN pp qq) (co : FCoefs ℚ NN)
    (hN : 2^((106*cutDegree cfg.1+3286)*b.ell)≤cfg.2.2)
    (hD : 2^(sourceSettings P b c cfg f).trial.bits≤cfg.2.2) :
    headerInput (sourceSF P b S c q cfg xs i f,PayloadWords.pack d co)=
      (rawHeaderPlan d co b.ell cfg.1 (sourceSettings P b c cfg f)).value := by
  unfold headerInput
  rw [headerScalars_source P b S c q cfg xs i f hN hD]
  simp only [rawHeaderPlan,powerTwoPlan_value]

theorem retryGuard_prepared (p : SettingsData) (hdr : Retry.Header) (he : 1≤b.ell)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2) :
    retryGuardInput (preparedSF P b S c q cfg xs i f p,hdr)=
      (hdr,(cfg.1+15)*b.ell,p.trial.K*2*p.trial.bits,
        p.geom.mass,localCoeff cfg.1*b.ell,2^(localCoeff cfg.1*b.ell),
        retryCap cfg.1 b.ell (P.n+P.redEdges)) := by
  have hp : power (sourceConfig P b S c q cfg xs i) (localCoeff cfg.1*b.ell)=2^(localCoeff cfg.1*b.ell) :=
    source_power P b S c q cfg xs i _ ((Nat.pow_le_pow_right (by decide)
      (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).retry).trans hC)
  unfold retryGuardInput
  dsimp only
  rw [show (preparedSF P b S c q cfg xs i f p).1.1=sourceConfig P b S c q cfg xs i by rfl]
  exact congrArg (fun B => (hdr,(cfg.1+15)*b.ell,p.trial.K*2*p.trial.bits,
    p.geom.mass,localCoeff cfg.1*b.ell,B,retryCap cfg.1 b.ell (P.n+P.redEdges))) hp

theorem retryGuard_source (hdr : Retry.Header) (he : 1≤b.ell)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2) :
    retryGuardInput (sourceSF P b S c q cfg xs i f,hdr)=
      (hdr,(cfg.1+15)*b.ell,(sourceSettings P b c cfg f).trial.K*2*(sourceSettings P b c cfg f).trial.bits,
        (sourceSettings P b c cfg f).geom.mass,localCoeff cfg.1*b.ell,2^(localCoeff cfg.1*b.ell),
        retryCap cfg.1 b.ell (P.n+P.redEdges)) :=
  retryGuard_prepared P b S c q cfg xs i f _ hdr he hC

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
