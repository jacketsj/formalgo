import BlockFlow.Impl.Finite.Serialization.GuardRows
import BlockFlow.Impl.Finite.Serialization.CheckedPrepare
import Engine.FixedGridFlagAttemptCost

/-! Public pre-execution work guard for an owned finite retry.
The upper estimate uses only raw header length metadata and fixed
parameter fields. It does not initialize a trial, access any
selected row, inspect tape digits, or execute any retry. When it
passes, the existing uniform Attempt.Limits proof bounds the
actual complete owned run on every tape. -/

namespace Engine.FixedGrid.Storage
open Engine Engine.FixedGrid.Residual Formalgo Formalgo.Lib.IR

/-- Local iteration fee read directly from the immutable arithmetic
and sampler controls, without initializing their table data. -/
def rawTrialFee (h : Retry.Header) (s b : ℕ) : ℕ :=
  let H := h.1.2.2.1.2.2.1
  let C := h.1.2.2.2.1.2.2
  let bis := h.1.2.1.2.2.2.2.2.2.2.2
  s*(12*b+93+4*(H+1))+(bis+1)*(12*b+31)+14*b+152+6*(H+1)+2*H+2*C

-- Sketch: Launch retains the same fixed controls in the trial environment.
theorem rawTrialFee_eq (h : Retry.Header) (s b : ℕ) :
    rawTrialFee h s b=trialFee (Begin.build h.1).1 s b := rfl

/-- Final scan bound using the actual number of row and column
headers and the checked uniform support cap. -/
def rawScanFee (h : Retry.Header) (s b : ℕ) :=
  2*(h.1.1.2.1.1.length*s)+h.1.1.1.2.length*(4*b+24)+
    h.1.1.2.1.1.length*(4*b+40)+9

-- Sketch: The raw layout theorem gives the actual header lengths,
-- and each visited row has at most the checked support cap.
theorem scanBound_le_raw (h : Retry.Header) (s b : ℕ)
    (hs : ∀ i, rowCount (Begin.build h.1).1.1 i ≤ s) :
    scanBound (Begin.build h.1).1.1 b≤rawScanFee h s b := by
  let t := (Begin.build h.1).1.1
  have hv (xs : List ℕ) : ((xs.map (rowCount t)).sum)≤xs.length*s := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (hs i) ih).trans_eq (Nat.add_comm ..)
  have ha : storedSupport t≤t.1.length*s := by
    simpa [storedSupport] using hv (List.range t.1.length)
  obtain ⟨hr,_,hc⟩ := Attempt.table_lengths h.1
  unfold rawScanFee scanBound
  change storedSupport (Begin.build h.1).1.1 ≤ (Begin.build h.1).1.1.1.length*s at ha
  rw [hr] at ha
  rw [hr,hc]
  omega

/-- Uniform pre-execution arithmetic estimate for one attempt. -/
def rawAttemptFee (h : Retry.Header) (words s b : ℕ) :=
  Begin.work h.1+(words/2*(rawTrialFee h s b+4)+5)+rawScanFee h s b+3

/-- Retry estimate including slices, fixed-width decoding and header copies. -/
def rawRetryFee (h : Retry.Header) (r width s b : ℕ) :=
  r*(Retry.headerCloneWork h + 2*(3*width+8+
    (1+(h.2.1*(1+(2*h.2.2.1+4)+5)+h.2.1+5+rawAttemptFee h h.2.1 s b))+3))+3

-- Sketch: Replace the trial and scan terms in the owned-plan
-- bound by their raw pre-execution estimates.
theorem controllerWork_le_raw (x : Retry.Input) (s b : ℕ)
    (h : Attempt.Limits x.1.1 s b) :
    Retry.controllerWork x≤rawRetryFee x.1 x.2.1 x.2.2.1 s b := by
  apply (Retry.owned_cost x h).trans
  unfold Retry.ownedBudget Retry.unitWork rawRetryFee Attempt.budget rawAttemptFee
  rw [rawTrialFee_eq]
  dsimp only
  gcongr
  exact scanBound_le_raw x.1 s b h.support

/-- Test the complete fixed-size numerical parameter record and
both coordinate numerator bounds against the public power. -/
def parameterOK (h : Retry.Header) (C : ℕ) : Bool :=
  decide (inputMetric h.1.2.1 ≤ C ∧ priceNumeratorBound h.1.2.1 ≤ C ∧
    responseNumeratorBound h.1.2.1 ≤ C)

/-- The support check, parameter check and pre-execution estimate
are all evaluated before any numerical retry. -/
def retryCheck (h : Retry.Header) (r width s b budget : ℕ) : Charged Bool :=
  let power := BlockFlow.MaxFlow.Input.powerTwoPlan b
  ⟨rowLengthsOK h s && parameterOK h power.value &&
    decide (rawRetryFee h r width s b≤budget),
    20*(1+h.1.1.1.1.2.1.length+h.1.1.1.1.2.2.1.length+
      h.1.1.1.1.2.2.2.length+h.1.1.1.2.length+h.1.1.2.1.1.length+
      h.1.1.2.1.2.length+h.1.1.2.2.length)+power.cost+100⟩

/-- Exact observation of the three pre-execution guard tests. -/
-- Sketch: Read the Boolean conjunction and substitute the charged power.
theorem retryCheck_ok (h : Retry.Header) (r width s b budget : ℕ) :
    (retryCheck h r width s b budget).value=true ↔
      rowLengthsOK h s=true ∧ parameterOK h (2^b)=true ∧ rawRetryFee h r width s b≤budget := by
  unfold retryCheck
  dsimp only
  rw [BlockFlow.MaxFlow.Input.powerTwoPlan_value,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact and_assoc

/-- The constant-size parameter test supplies the three numerical bounds. -/
-- Sketch: Interpret the single decidable conjunction.
theorem parameterOK_ok (h : Retry.Header) (C : ℕ) : parameterOK h C=true ↔
    inputMetric h.1.2.1≤C ∧ priceNumeratorBound h.1.2.1≤C ∧ responseNumeratorBound h.1.2.1≤C := by
  unfold parameterOK
  exact decide_eq_true_iff

/-- A passing check certifies the complete actual numerical retry
allowance for every choice of its tape. -/
-- Sketch: The checked raw support and fixed parameter bounds give
-- Attempt.Limits, then the pre-execution estimate bounds its cost.
theorem retryCheck_work (h : Retry.Header) (r width s b budget : ℕ) (xs : List ℕ)
    (hc : (retryCheck h r width s b budget).value=true) :
    Retry.controllerWork (h,r,width,xs)≤budget := by
  obtain ⟨hs,hpar,hw⟩ := (retryCheck_ok h r width s b budget).mp hc
  obtain ⟨hm,hp,hr⟩ := (parameterOK_ok h (2^b)).mp hpar
  have hlim : Attempt.Limits h.1 s b := ⟨fun a ha => (WordMetric.fits_metric _ a ha).trans hm,
    hp,hr,rowLengthsOK_support h s hs⟩
  exact (controllerWork_le_raw (h,r,width,xs) s b hlim).trans hw

end Engine.FixedGrid.Storage
