import BlockFlow.Impl.Finite.StageWords.Controller.PhysicalReplay
import BlockFlow.Impl.Finite.StageWords.Controller.StageLoop
import BlockFlow.Impl.Finite.StageWords.BoundaryPublicWidth
import BlockFlow.Impl.Finite.OuterPowerCap
import Engine.WordMetricPairs

/-! Checked live-cap transparency along every actual ranked
physical trajectory. A compiled step's polynomial output metric
also bounds terminal replies whose discarded point is immaterial.
The public tape length bounds each reachable read offset. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library Formalgo Formalgo.Lib.IR BlockFlow.Gen BinaryReplay
open BlockFlow.MaxFlow.Input BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.Driver
open BlockFlow.Impl.Finite BlockFlow.Impl.Settings

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Static cursor geometry and the shared measured tape dominate
all represented inputs, independently of failed numerical replies. -/
def metricBase (cfg : Config) (sharedMetric : ℕ) := 8*(cfg.2.2+sharedMetric+1)
def stageCap (D d base : ℕ) := D*(base+2)^d+base
/-- The search state includes a stored stage reserve, so its
second live cap includes that extra scalar and cached witness. -/
def searchCap (stage base : ℕ) := 8*(stage+base+1)

def StepMetric (call : ConfiguredRefine) (D d : ℕ) : Prop :=
  ∀ x, inputMetric (configuredStep call x) ≤ D*(inputMetric x+2)^d

-- Sketch: Apply the larger conservative builder exponent to
-- the boundary's fixed framing margin and physical-point width.
theorem boundaryBits_le (a ell g : ℕ) (he : 1 ≤ ell) :
    Boundary.boundaryBits a ell g+12 ≤ outerCapBits a ell g := by
  apply le_trans _ (builderCapBits_linear a ell g he)
  unfold Boundary.boundaryBits pointBits builderCapBits builderWordWidth
  omega

variable (P : BlockFlow.MaxFlow.Input)

/-- Actual reached configured input, including the original tape
and its offset, fits the public measured base. -/
-- Sketch: The static/cursor part fits the independent numerical
-- reserve. The other three components are bounded by the shared
-- input metric and the original tape length.
theorem sourceMetric_le (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (cfg : Config)
    (c : P.FiniteCursor) (hc : P.PhysicalCursor cfg.1 b.ell cfg.2.1 c)
    (hgrid : NatFits S (cfg.2.1*b.ell)) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2)
    (xs : List ℕ) (i M : ℕ) (hi : i ≤ xs.length)
    (hcfg : inputMetric cfg ≤ M) (hxs : inputMetric xs ≤ M) :
    inputMetric (cfg,sourceState P b S c xs i) ≤ metricBase cfg M := by
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hboundary := Boundary.source_metric_public P F cfg.1 cfg.2.1 S hF hcap b hb c hc hgrid
  have hcap' := (Nat.pow_le_pow_right (by decide : 0<2) (boundaryBits_le cfg.1 b.ell cfg.2.1 he)).trans hC
  have hlength : xs.length ≤ inputMetric xs := le_inputMetric xs (by change xs.length ∈ xs.length :: _; simp)
  have hindex : inputMetric i ≤ M+1 := by rw [WordMetric.metric_nat]; omega
  have hps := WordMetric.metric_pair_le xs i
  have hs := WordMetric.metric_pair_le (Boundary.sourceInput P b S c) (xs,i)
  have h := WordMetric.metric_pair_le cfg (sourceState P b S c xs i)
  unfold metricBase sourceState at h ⊢
  omega

-- Sketch: The actual linked callback consumes at most its
-- public request allowance of individual binary words.
theorem stepOffset (orig : Euler.Input P.n P.m) (b : P.Setup) (S F a g : ℕ)
    (c : P.FiniteCursor) (xs : List ℕ) (i : ℕ) :
    (run xs ((P.finiteStep orig b S (P.physicalProvider a g F b S) c).link drawRandom) i).2 ≤ i+P.checkedProviderBitBill b.ell a := by
  have h := P.finiteStep_within orig b S (P.physicalProvider a g F b S) randomPrice _
    (P.physicalProvider_within a g F b S) c
  exact (run_count xs _ _ _ (h.link drawRandom drawRandom_within)).2

/-- The actual stage loop's live-cap guard never rejects a
physically reached cursor when its digit budget fits the tape.
This includes terminal replies and their retained arrays. -/
-- Sketch: Induct on fuel, use the compiled output metric on the
-- current represented input, and the source physical-cursor and
-- digit postconditions for any continuing result.
theorem stageFits (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (cfg : Config)
    (call : ConfiguredRefine) (hcall : RefineCall.RealizesPhysical P (fun y=>call (cfg,y)) F b S cfg.1 cfg.2.1)
    (hgrid : NatFits S (cfg.2.1*b.ell)) (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ) (M : ℕ)
    (hcfg : inputMetric cfg ≤ M) (hxs : inputMetric xs ≤ M)
    (k : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalCursor cfg.1 b.ell cfg.2.1 c) (i : ℕ)
    (htape : i+k*P.checkedProviderBitBill b.ell cfg.1 ≤ xs.length) :
    StageLoop.Fits call (stageCap D d (metricBase cfg M)) k (cfg,sourceState P b S c xs i) := by
  induction k generalizing c i with
  | zero => trivial
  | succ k ih =>
    have hi : i ≤ xs.length := by omega
    have hs := sourceMetric_le P F hF hcap b hb S cfg c hc hgrid hC xs i M hi hcfg hxs
    have hpow := Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.add_le_add_right hs 2) d)
    refine ⟨(hmetric _).trans (hpow.trans (Nat.le_add_right _ _)),?_⟩
    intro hflag
    have hstep := step_physicalSource P F orig ho b hb S (fun y=>call (cfg,y)) cfg.1 cfg.2.1 hcall c hc xs i
    rw [run_map] at hstep
    have hcount := stepOffset P orig b S F cfg.1 cfg.2.1 c xs i
    have hphysical := P.physicalCursor_step orig b S cfg.1 cfg.2.1 F (P.checkedProvider cfg.1 cfg.2.1) c hc
    have hnext := BinaryReplay.sound (hphysical.link drawRandom) ((xs.drop i).map digit)
    rw [←run_value,show (P.widthProvider cfg.1 cfg.2.1 (P.checkedProvider cfg.1 cfg.2.1))=P.physicalProvider cfg.1 cfg.2.1 from rfl] at hnext
    generalize hrun : run xs ((P.finiteStep orig b S (P.physicalProvider cfg.1 cfg.2.1 F b S) c).link drawRandom) i=z at hstep hcount hnext
    rcases z with ⟨z,j⟩
    let y := step (fun y=>call (cfg,y)) (sourceState P b S c xs i)
    have htag : y.2.1=0 := hflag
    change StageLoop.Fits call _ k (cfg,y.1)
    have hmove := hstep.2
    change (match z.value with
      | .inl d=>y.1=sourceState P b S d xs j ∧ y.2.1=0
      | .inr none=>y.2.1=1
      | .inr (some none)=>y.2.1=2
      | .inr (some (some f))=>y.2.1=3 ∧ y.2.2=List.ofFn (fun e : Fin P.m=>f[e.val])) at hmove
    cases hm : z.value with
    | inl t =>
      rw [hm] at hmove
      have ht : P.PhysicalCursor cfg.1 b.ell cfg.2.1 t := by simpa [hm,continues] using hnext
      rw [hmove.1]
      apply ih t ht j
      rw [Nat.succ_mul] at htape
      omega
    | inr r =>
      rcases r with (_|(_|f)) <;> rw [hm] at hmove <;> omega

/-- A terminal witness is a component of one of the actually
accepted stage replies. At fuel exhaustion the witness is empty. -/
-- Sketch: Follow the same recursion as runStages; a continuing
-- action applies the hypothesis to its exact next configured state.
theorem stageWitness_le (call : ConfiguredRefine) (C k : ℕ) (cfg : Config) (x : State)
    (hf : StageLoop.Fits call C k (cfg,x)) :
    inputMetric (decision (runStages (fun y=>call (cfg,y)) k x)).2.1 ≤ max C 1 := by
  induction k generalizing x with
  | zero => exact le_max_right _ _
  | succ k ih =>
    let y := configuredStep call (cfg,x)
    have hy : inputMetric y ≤ C := hf.1
    rw [runStages]
    change inputMetric (decision (if y.2.2.1=0 then runStages (fun y=>call (cfg,y)) k y.2.1 else y.2)).2.1 ≤ _
    by_cases h : y.2.2.1=0
    · rw [if_pos h]
      exact ih y.2.1 (hf.2 h)
    · rw [if_neg h]
      change inputMetric (if y.2.2.1=3 then y.2.2.2 else []) ≤ _
      by_cases hw : y.2.2.1=3
      · rw [if_pos hw]
        exact ((WordMetric.metric_snd_le _ _).trans ((WordMetric.metric_snd_le _ _).trans
          ((WordMetric.metric_snd_le _ _).trans hy))).trans (le_max_left _ _)
      · rw [if_neg hw]
        exact le_max_right _ _

end BlockFlow.Impl.Finite.Outer.StageWords.Controller
