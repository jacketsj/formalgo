import BlockFlow.Impl.Finite.Serialization.BuiltKernel
import BlockFlow.Impl.Finite.Serialization.PayloadHeaderPublic
import BlockFlow.Impl.BuildRat.Counted
import BlockFlow.Impl.Finite.OuterRefineService

/-! Actual sparse rational preparation for the finite kernel.
Retain the counted builder's structural and arithmetic work, then
pack its actual sparse arrays and use the certified combined header
serializer. The two grid allocations have explicit doubling plans.
The resulting header can be shared by all the trials. -/

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid Engine.FixedGrid.Storage BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite.Outer BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.MaxFlow.Input

variable {N p q : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The power requests are bounded by the larger of the grid square
and the actual sampling alphabet. This needs no geometric premise. -/
-- Sketch: Every fixed parameter exponent is at most twice the
-- grid exponent; the sampling alphabet is included explicitly.
theorem header_adequate (ell k : ℕ) (u : SettingsData) :
    let n := grid ell k
    HeaderWords.adequacy (HeaderWords.pack (max (n*n) (2^u.trial.bits)) ell k (106*k+3286) n u) := by
  intro n
  have hp (j : ℕ) (hj : j ≤ 2*(106*k+3286)) : 2^(j*ell) ≤ n*n := by
    have hj' : j ≤ (106*k+3286)+(106*k+3286) := by simpa [two_mul] using hj
    have hmul : j*ell ≤ ((106*k+3286)+(106*k+3286))*ell := Nat.mul_le_mul_right ell hj'
    have he : 2^(j*ell) ≤ 2^(((106*k+3286)+(106*k+3286))*ell) :=
      Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hmul
    rw [Nat.add_mul,Nat.pow_add] at he
    exact he
  refine ⟨(hp (4*k+102) (by omega)).trans (le_max_left ..),
    (hp ((106*k+3286)+4*k+101) (by omega)).trans (le_max_left ..),
    (hp (4*k+99) (by omega)).trans (le_max_left ..),le_max_right ..⟩

/-- Raw packing visits exactly the listed column and row indices.
Each visited prefix or entry copies a fixed number of words. The
allowance also covers length tables, list materialization, and framing. -/
def rawPackBill (d : SysData ℚ N p q) : ℕ :=
  20*(1+p+q+PayloadWords.columnCells d+PayloadWords.rowCells d)

/-- Public numerical controls and actual sparse input to the shared
serializer, with the cost of the two power computations retained. -/
def headerPlan (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a : ℕ) (u : SettingsData) :
    FiniteMeter Retry.Header :=
  let k := cutDegree a
  let g := 106*k+3286
  let n := powerTwoPlan (g*ell)
  let D := powerTwoPlan u.trial.bits
  let x : PayloadHeader.Input :=
    (HeaderWords.pack (max (n.value*n.value) D.value) ell k g n.value u,PayloadWords.pack d f)
  ⟨PayloadHeader.build x,⟨rawPackBill d+6,0,n.cost+D.cost+PayloadHeader.plan.cost x+6⟩⟩

/-- The charged combined serializer obtains exactly the original
header on the same actual sparse records and settings. -/
-- Sketch: Substitute the two powers and invoke the verified serializer's
-- adequacy theorem, using the explicit grid-square/alphabet cap.
theorem headerPlan_value (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a : ℕ) (u : SettingsData) :
    (headerPlan d f ell a u).value = header ell (cutDegree a) (106*cutDegree a+3286)
      (grid ell (cutDegree a)) u (payload d f (grid ell (cutDegree a))) := by
  unfold headerPlan
  dsimp only
  rw [powerTwoPlan_value,powerTwoPlan_value]
  exact PayloadHeader.build_pack d f _ _ _ _ _ _ (header_adequate ell (cutDegree a) u)

variable {n m J L K : ℕ}

/-- A concrete prepared numerical call, retaining its immutable
header and the independent preparation counters. -/
def prepare (x : IpmIn ℚ n m J L K) (ell a : ℕ) (u : SettingsData) :
    FiniteMeter (Option Retry.Header) :=
  let b := BuildRat.counted x
  match b.value with
  | none => ⟨none,⟨Build.dataWorkFee x,b.cost,0⟩⟩
  | some z => ((headerPlan z.value.1 z.value.2 ell a u).map some).prepend ⟨z.cost,b.cost,0⟩

/-- The executed prepared header is the concrete header of the
rational sparse builder output, with no dependence on tape values. -/
-- Sketch: The counted builder erases to the existing actual builder;
-- its successful result supplies both exact arrays to headerPlan.
theorem prepare_value (x : IpmIn ℚ n m J L K) (ell a : ℕ) (u : SettingsData) :
    (prepare x ell a u).value = (BuildRat.build x).map (fun z =>
      header ell (cutDegree a) (106*cutDegree a+3286) (grid ell (cutDegree a)) u
        (payload z.value.1 z.value.2 (grid ell (cutDegree a)))) := by
  unfold prepare
  dsimp only
  rw [BuildRat.counted_value]
  cases BuildRat.build x with
  | none => rfl
  | some z => exact congrArg some (headerPlan_value z.value.1 z.value.2 ell a u)

/-- Run the actual prepared retry header and apply its accepted
readout. The list is copied to natural words in a single pass. -/
def preparedRun (p : PointData n m J) (x : IpmIn ℚ n m J L K) (S ell a : ℕ)
    (u : SettingsData) (h : Retry.Header) (xs : List (Fin 2)) :=
  execute p x S h.1.2.1.1 u.param
    (h,(a+15)*ell,u.trial.K*2*u.trial.bits,xs.map Fin.val)

/-- For every tape, executing the prepared header is exactly the
original concrete kernel, including its charged solver and update. -/
-- Sketch: Follow the actual builder success and identify the header;
-- input merely pairs that header with fixed counts and the tape.
theorem preparedRun_eq (p : PointData n m J) (x : IpmIn ℚ n m J L K) (S ell a : ℕ)
    (u : SettingsData) (xs : List (Fin 2)) (h : Retry.Header)
    (hh : (prepare x ell a u).value=some h) :
    preparedRun p x S ell a u h xs = builtKernel p x S ell a u xs := by
  rw [prepare_value] at hh
  obtain ⟨z,hz,hz'⟩ := Option.map_eq_some_iff.mp hh
  rw [builtKernel,hz,←hz']
  rfl

end BlockFlow.Impl.Finite.Serialization
