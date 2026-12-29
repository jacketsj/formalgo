import BlockFlow.Impl.Finite.Serialization.CheckedPrepare

/-! Fuse counted sparse rational construction with pre-execution
width-capped header serialization. The same actual builder arrays
feed both the guard and the serializer. Any failed width check
retains the incurred sparse construction and guard charges. -/

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid Engine.FixedGrid.Storage BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite.Outer BlockFlow.Spec Formalgo.Lib.IR

variable {n m J L K : ℕ}

/-- Actual measured sparse preparation with a public raw word cap. -/
def prepareChecked (x : IpmIn ℚ n m J L K) (ell a W : ℕ) (u : SettingsData) :
    FiniteMeter (Option Retry.Header) :=
  let b := BuildRat.counted x
  match b.value with
  | none => ⟨none,⟨Build.dataWorkFee x,b.cost,0⟩⟩
  | some z => (headerChecked z.value.1 z.value.2 ell a W u).prepend ⟨z.cost,b.cost,0⟩

/-- If the actual raw width is sufficient, guarded preparation
has exactly the same header value as ordinary finite preparation. -/
-- Sketch: Both read the actual measured builder output; apply the
-- guarded serializer equivalence to that output.
theorem prepareChecked_value (x : IpmIn ℚ n m J L K) (ell a W : ℕ) (u : SettingsData)
    {z} (hz : BuildRat.build x=some z)
    (hc : inputMetric (rawHeaderPlan z.value.1 z.value.2 ell a u).value≤2^W) :
    (prepareChecked x ell a W u).value=(prepare x ell a u).value := by
  unfold prepareChecked prepare
  dsimp only
  rw [BuildRat.counted_value,hz]
  exact headerChecked_value _ _ _ _ _ _ hc

/-- Actual guarded preparation returns a header only from the
same ordinary preparation, for every input. -/
-- Sketch: Inspect the pre-execution guard, which cannot modify a
-- passing header. A failing guard has no present result.
theorem prepareChecked_present (x : IpmIn ℚ n m J L K) (ell a W : ℕ) (u : SettingsData)
    {h} (hh : (prepareChecked x ell a W u).value=some h) :
    (prepare x ell a u).value=some h := by
  obtain ⟨z,hz,_,_,_,_⟩ := BuildRat.build_spec x
  unfold prepareChecked at hh
  dsimp only at hh
  rw [BuildRat.counted_value,hz] at hh
  change (headerChecked z.value.1 z.value.2 ell a W u).value=some h at hh
  unfold headerChecked at hh
  dsimp only at hh
  split at hh
  · unfold prepare
    dsimp only
    rw [BuildRat.counted_value,hz]
    exact hh
  · contradiction

/-- Separate uniform preparation budget from the actual sparse
input and a public record-volume bound; no cut validity premise. -/
def prepareBill (x : IpmIn ℚ n m J L K) (ell a W records : ℕ) (bits : ℕ) : FiniteWork :=
  let p := L+J
  let q := m+(m+K)
  ⟨Build.dataWorkFee x+20*(1+p+q+records)+6+5*(32+4*p+11*q+7*records)+2*W+5,
    BuildRat.arithmeticFee x,
    2*((106*BlockFlow.Ipm.Driver.cutDegree a+3286)*ell)+1+2*bits+1+6+
      (records+p+q)*(64*(W+2)+3)+2*W+512*(W+1)+19⟩

/-- Actual guarded preparation satisfies the sparse-volume and
public-width allowance on every input. -/
-- Sketch: The counted builder always succeeds over rationals; use
-- its actual recorded arithmetic and structural costs. The checked
-- serializer charges only inputs which fit the public width.
theorem prepareChecked_work (x : IpmIn ℚ n m J L K) (ell a W records : ℕ)
    (u : SettingsData)
    (hr : ∀ z, BuildRat.build x=some z →
      PayloadWords.columnCells z.value.1+PayloadWords.rowCells z.value.1≤records) :
    (prepareChecked x ell a W u).work≤prepareBill x ell a W records u.trial.bits := by
  obtain ⟨z,hz,_,_,hc,_⟩ := BuildRat.build_spec x
  have hrc := hr z hz
  have hq := BuildRat.counted_cost x
  unfold prepareChecked
  dsimp only
  rw [BuildRat.counted_value,hz]
  have hw := headerChecked_work z.value.1 z.value.2 ell a W u
  apply FiniteWork.le_trans (FiniteWork.add_le_add
    (show (⟨z.cost,(BuildRat.counted x).cost,0⟩ : FiniteWork)≤⟨Build.dataWorkFee x,BuildRat.arithmeticFee x,0⟩
      from ⟨hc,hq,le_rfl⟩) hw)
  unfold prepareBill checkedHeaderBill rawPackBill
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change Build.dataWorkFee x+(
      20*(1+(L+J)+(m+(m+K))+PayloadWords.columnCells z.value.1+PayloadWords.rowCells z.value.1)+6+
      (5*(32+4*(L+J)+11*(m+(m+K))+7*PayloadWords.columnCells z.value.1+4*PayloadWords.rowCells z.value.1)+2*W+5))≤
        Build.dataWorkFee x+20*(1+(L+J)+(m+(m+K))+records)+6+5*(32+4*(L+J)+11*(m+(m+K))+7*records)+2*W+5
    omega
  · change BuildRat.arithmeticFee x+0≤_
    rw [Nat.add_zero]
  · have h := Nat.mul_le_mul_right (64*(W+2)+3)
        (show PayloadWords.columnCells z.value.1+(L+J)+PayloadWords.rowCells z.value.1+(m+(m+K)) ≤ records+(L+J)+(m+(m+K)) by omega)
    change 0+(2*((106*BlockFlow.Ipm.Driver.cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6+
      (PayloadWords.columnCells z.value.1+(L+J)+PayloadWords.rowCells z.value.1+(m+(m+K)))*(64*(W+2)+3)+
      2*W+512*(W+1)+19)≤2*((106*BlockFlow.Ipm.Driver.cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6+
      (records+(L+J)+(m+(m+K)))*(64*(W+2)+3)+2*W+512*(W+1)+19
    omega

end BlockFlow.Impl.Finite.Serialization
