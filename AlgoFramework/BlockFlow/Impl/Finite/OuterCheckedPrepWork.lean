import BlockFlow.Impl.Finite.OuterCheckedNumerical
import BlockFlow.Impl.Finite.OuterBuilderRecords

/-! All-path preparation work of the checked finite numerical
call. Every guarded phase uses only already available input
dimensions, the actual rational builder's sparse output and
the explicit public serializer/solver caps. -/

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid.Storage BlockFlow.Gen.NaturalSampler BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer

variable {N p q : ℕ}

/-- Total length of the seven raw retry header arrays. -/
def headerCells (h : Retry.Header) : ℕ :=
  h.1.1.1.1.2.1.length+h.1.1.1.1.2.2.1.length+h.1.1.1.1.2.2.2.length+
    h.1.1.1.2.length+h.1.1.2.1.1.length+h.1.1.2.1.2.length+h.1.1.2.2.length

/-- Actual serialized header keeps the column and row arrays,
offsets, keys and the block metadata at their represented lengths. -/
-- Sketch: Expand the seven length projections; the row/column
-- entry counts are the actual sparse table cell sums.
theorem headerCells_payload (d : SysData ℚ N p q) (f : FCoefs ℚ N)
    (ell a n : ℕ) (u : SettingsData) :
    headerCells (header ell (BlockFlow.Ipm.Driver.cutDegree a)
      (106*BlockFlow.Ipm.Driver.cutDegree a+3286) n u (payload d f n)) =
        2*p+2*PayloadWords.columnCells d+2*q+PayloadWords.rowCells d := by
  unfold headerCells header payload
  simp only [Columns.words,Columns.keys,Columns.rows,columns,Segments.countEncode,
    List.length_map,List.length_ofFn,List.length_flatten,List.map_ofFn,Function.comp_def,row,
    PayloadWords.columnCells,PayloadWords.rowCells]
  change p+(List.ofFn d.colLen).sum+(List.ofFn d.colLen).sum+p+q+
    (List.ofFn fun i => d.rowLen (d.coord i)).sum+q = _
  omega

/-- A passing pre-execution header check incurs only one linear
raw length scan and the public-width power construction. -/
def checkBill (p q records W : ℕ) : ℕ :=
  20*(1+2*p+2*q+2*records)+2*W+101

-- Sketch: The guard's raw array observations are precisely the
-- seven retained lengths. Bound their sum by the sparse capacity.
theorem retryCheck_cost_le (h : Retry.Header) (r width s W budget p q records : ℕ)
    (hc : headerCells h ≤ 2*p+2*q+2*records) :
    (retryCheck h r width s W budget).cost ≤ checkBill p q records W := by
  simp only [retryCheck,BlockFlow.MaxFlow.Input.powerTwoPlan_cost]
  unfold headerCells at hc
  unfold checkBill
  omega

end BlockFlow.Impl.Finite.Serialization

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization

variable (P : Input)

/-- Uniform numerical preparation allowance at an already computed
settings record and raw frame. Its final check consumes only the
represented sparse payload size. -/
def checkedNumericalBill {L : ℕ} (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges)
    (ell a g records bits : ℕ) : FiniteWork :=
  prepareBill x ell a (serializerWidth a ell g) records bits+
    ⟨checkBill (L+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges)) records (localCoeff a*ell),0,0⟩

/-- The actual guarded numerical preparation fits its sparse work
bound on every measured builder outcome, even one that fails. -/
-- Sketch: The width-capped builder has its uniform charge. A
-- present serialized header has the same original builder arrays,
-- whose record count bounds all seven length-table checks.
theorem checkedNumericalPrepare_work {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (records : ℕ)
    (hr : ∀ z, BuildRat.build x=some z →
      PayloadWords.columnCells z.value.1+PayloadWords.rowCells z.value.1≤records) :
    (P.checkedNumericalPrepare b a g x u).work≤P.checkedNumericalBill x b.ell a g records u.trial.bits := by
  let z := prepareChecked x b.ell a (serializerWidth a b.ell g) u
  have hw := prepareChecked_work x b.ell a (serializerWidth a b.ell g) records u hr
  unfold checkedNumericalPrepare checkedNumericalBill
  dsimp only
  cases hz : z.value with
  | none =>
    let bill := prepareBill x b.ell a (serializerWidth a b.ell g) records u.trial.bits
    let tail : FiniteWork := ⟨checkBill (L+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges)) records (localCoeff a*b.ell),0,0⟩
    have hbill : bill ≤ bill+tail := by
      have h := FiniteWork.add_le_add (FiniteWork.le_refl bill) (FiniteWork.zero_le tail)
      rw [FiniteWork.add_zero] at h
      exact h
    exact FiniteWork.le_trans hw hbill
  | some h =>
    have hh := prepareChecked_present x b.ell a (serializerWidth a b.ell g) u hz
    obtain ⟨v,hv,_,_,_,_⟩ := BuildRat.build_spec x
    rw [prepare_value,hv] at hh
    have he : header b.ell (cutDegree a) (106*cutDegree a+3286) (grid b.ell (cutDegree a)) u
      (payload v.value.1 v.value.2 (grid b.ell (cutDegree a)))=h := Option.some.inj hh
    have hcell := headerCells_payload v.value.1 v.value.2 b.ell a (grid b.ell (cutDegree a)) u
    rw [he] at hcell
    have hh' := hr v hv
    have hc : headerCells h ≤ 2*(L+P.redEdges)+2*(P.redEdges+(P.redEdges+P.redEdges))+2*records := by omega
    exact FiniteWork.add_le_add hw ⟨retryCheck_cost_le h ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
      (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges)) _ _ _ hc,le_rfl,le_rfl⟩

end BlockFlow.MaxFlow.Input
