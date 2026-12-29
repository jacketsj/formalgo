import BlockFlow.Impl.Finite.Serialization.Prepared
import BlockFlow.Impl.Finite.Serialization.PayloadWordsSize

/-! The guarded sparse preparation computes its width check
before the variable-width integer serializer. Raw rational data
are already constructed by counted sparse scans. The check
visits each encoded raw word once, tracking the length and the
maximum magnitude. A rejected input returns its actual incurred
preparation work and performs no serialization. -/

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.MaxFlow.Input Formalgo Formalgo.Lib.IR

/-- A single pass counts the words and finds their maximum. -/
def wordScan : List ℕ → Charged (ℕ × ℕ)
  | [] => Charged.pay 1 (0,0)
  | w::ws => (wordScan ws).thenDo fun z => Charged.pay 3 (z.1+1,max w z.2)

-- Sketch: Each cons contributes one to the length and updates max.
theorem wordScan_value (ws : List ℕ) :
    (wordScan ws).value=(ws.length,ws.foldr max 0) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordScan,ih]

-- Sketch: One constant-size action per visited word.
theorem wordScan_cost (ws : List ℕ) : (wordScan ws).cost=3*ws.length+1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordScan,ih,Nat.mul_succ]

/-- The raw input check is an actual counted linear scan, followed
by comparison with the explicit public power-of-two cap. -/
def checkMetricPlan (x : PayloadHeader.Input) (W : ℕ) : Charged Bool :=
  let ws := Code.encode (Value:=ℕ) x
  let v := wordScan ws
  let cap := powerTwoPlan W
  ⟨decide (max v.value.1 v.value.2 ≤ cap.value),2*ws.length+v.cost+cap.cost+3⟩

-- Sketch: A fold with arbitrary initial maximum equals the maximum
-- of that initial value and the zero-initialized fold.
private theorem max_fold (ws : List ℕ) (n : ℕ) :
    max n (ws.foldr max 0)=ws.foldr max n := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp only [List.foldr_cons,←ih]; ac_rfl

-- Sketch: Substitute the observed word maximum and length; the
-- power plan computes exactly the supplied width envelope.
theorem checkMetricPlan_ok (x : PayloadHeader.Input) (W : ℕ) :
    (checkMetricPlan x W).value=true ↔ inputMetric x ≤ 2^W := by
  unfold checkMetricPlan
  dsimp only
  rw [wordScan_value,powerTwoPlan_value,max_fold]
  exact decide_eq_true_iff

-- Sketch: Sum the raw encoding, word scan and actual cap construction.
theorem checkMetricPlan_cost (x : PayloadHeader.Input) (W : ℕ) :
    (checkMetricPlan x W).cost=5*(Code.encode (Value:=ℕ) x).length+2*W+5 := by
  simp only [checkMetricPlan,wordScan_cost,powerTwoPlan_cost]
  omega

variable {N p q : ℕ}

/-- Construct the actual raw header data and shared two public
powers once, retaining their structural and integer charges. -/
def rawHeaderPlan (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a : ℕ) (u : SettingsData) :
    FiniteMeter PayloadHeader.Input :=
  let k := cutDegree a
  let g := 106*k+3286
  let n := powerTwoPlan (g*ell)
  let D := powerTwoPlan u.trial.bits
  ⟨(HeaderWords.pack (max (n.value*n.value) D.value) ell k g n.value u,PayloadWords.pack d f),
    ⟨rawPackBill d+6,0,n.cost+D.cost+6⟩⟩

/-- Guarded header preparation. The expensive serializer executes
only after its actual complete input fits the public width. -/
def headerChecked (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a W : ℕ) (u : SettingsData) :
    FiniteMeter (Option Retry.Header) :=
  let z := rawHeaderPlan d f ell a u
  let chk := checkMetricPlan z.value W
  let work := z.work+⟨chk.cost,0,0⟩
  if chk.value then
    ⟨some (PayloadHeader.build z.value),work+⟨0,0,PayloadHeader.plan.cost z.value⟩⟩
  else ⟨none,work⟩

-- Sketch: Passing the checked width preserves the same header as
-- the ordinary preparation, with only work counters changed.
theorem headerChecked_value (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a W : ℕ) (u : SettingsData)
    (h : inputMetric (rawHeaderPlan d f ell a u).value ≤ 2^W) :
    (headerChecked d f ell a W u).value=some (headerPlan d f ell a u).value := by
  unfold headerChecked
  rw [if_pos ((checkMetricPlan_ok _ _).mpr h)]
  rfl

/-- Independent structural allowance for raw packing and its
width check, and the pre-execution-capped serializer work. -/
def checkedHeaderBill (d : SysData ℚ N p q) (ell a W : ℕ) (u : SettingsData) : FiniteWork :=
  let cells := PayloadWords.columnCells d + p + PayloadWords.rowCells d + q
  ⟨rawPackBill d+6+(5*(32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d)+2*W+5),
    0,2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6+
      cells*(64*(W+2)+3)+2*W+512*(W+1)+19⟩

-- Sketch: Every encoded raw list has the public linear word-count
-- formula. If the check passes, use the width-bounded serializer.
-- If it fails, its serializer charge is zero.
theorem headerChecked_work (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a W : ℕ) (u : SettingsData) :
    (headerChecked d f ell a W u).work ≤ checkedHeaderBill d ell a W u := by
  let z := rawHeaderPlan d f ell a u
  let x := z.value
  have hlen : (Code.encode (Value:=ℕ) x).length =
      32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d := by
    have h := PayloadWords.pack_words_length d f (HeaderWords.grid x.1)
    change ([HeaderWords.grid x.1]++Code.encode (Value:=ℕ) (PayloadWords.pack d f)).length = _ at h
    rw [List.length_append,List.length_singleton] at h
    change (Code.encode (Value:=ℕ) x.1++Code.encode (Value:=ℕ) (PayloadWords.pack d f)).length = _
    have hh : (Code.encode (Value:=ℕ) x.1).length=24 := rfl
    rw [List.length_append,hh]
    omega
  have hcost := checkMetricPlan_cost x W
  rw [hlen] at hcost
  have hraw : z.work=⟨rawPackBill d+6,0,2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6⟩ := by
    simp [z,rawHeaderPlan,powerTwoPlan_cost]
    omega
  have hc : PayloadWords.count (PayloadHeader.request x)=PayloadWords.columnCells d+p+PayloadWords.rowCells d+q :=
    PayloadWords.pack_count d f _
  unfold checkedHeaderBill headerChecked
  change (if (checkMetricPlan x W).value then
    (⟨some (PayloadHeader.build x),(z.work+⟨(checkMetricPlan x W).cost,0,0⟩)+
      ⟨0,0,PayloadHeader.plan.cost x⟩⟩ : FiniteMeter (Option Retry.Header))
    else ⟨none,z.work+⟨(checkMetricPlan x W).cost,0,0⟩⟩).work ≤ _
  rw [hraw,hcost]
  by_cases h : (checkMetricPlan x W).value
  · rw [if_pos h]
    have hf : WordMetric.Fits (2^W) x := fun i hi =>
      (WordMetric.fits_metric x i hi).trans ((checkMetricPlan_ok x W).mp h)
    have hw := PayloadHeader.cost_le_bits hf
    rw [hc] at hw
    refine ⟨?_,le_rfl,?_⟩
    · change (rawPackBill d+6+(5*(32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d)+2*W+5))+0 ≤ _
      rw [Nat.add_zero]
    · change (2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6)+0+PayloadHeader.plan.cost x ≤
        2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6+
          (PayloadWords.columnCells d+p+PayloadWords.rowCells d+q)*(64*(W+2)+3)+2*W+512*(W+1)+19
      omega
  · rw [if_neg h]
    refine ⟨le_rfl,le_rfl,?_⟩
    change (2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6)+0 ≤
        2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6+
          (PayloadWords.columnCells d+p+PayloadWords.rowCells d+q)*(64*(W+2)+3)+2*W+512*(W+1)+19
    omega

end BlockFlow.Impl.Finite.Serialization
