import Engine.FixedGridLaunch
import BlockFlow.Impl.Finite.TrialRep
import BlockFlow.Impl.Finite.PrepareRep

/-!
# Launching the finite process without supplied state

The serialized input describes primitive terms, sparse coefficients,
loaded column heaps and public numerical controls. The word setup
computes the offsets, reads shared root totals, constructs mutable
storage and initializes the top sampler. Its represented trajectory
is the finite reference trajectory on every tape.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Gen.NaturalSampler
open Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

/-- Mathematical specification of the public setup words. -/
noncomputable def launchInput (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n D : ℕ) (U s Bmin Bmax : ℝ) : Launch.Input :=
  let t := S.p + S.q + S.p
  (prepareInput a d n, parameters a R k g n U s Bmin Bmax,
    shapeFor S (height t) (paddedCount t), samplerParameters n U s D (height S.q),
    ceilReal n (cutoff U), S.N)

/-- Run a serialized trial and extract its final primal and price vectors. -/
def runPacked (S : SaddleSystem) (x : Launch.Input) {D : ℕ} (xs : List (Fin D × Fin D)) :=
  let y := Launch.build x
  readState S (runTrial ((xs.map fun z => (z.1.val, z.2.val), y.1), y.2))

-- Sketch: The published squared-grid rate is strictly positive for
-- a positive initial budget and nonnegative row bound.
theorem samplingRate_pos {n : ℕ} (hn : 0 < n) {U s : ℝ}
    (hu : 0 < U) (hs : 0 ≤ s) (D H : ℕ) :
    0 < (samplerParameters n U s D H).1 := by
  change 0 < ⌈((n * n : ℕ) : ℝ) * rate U s⌉₊
  apply Nat.ceil_pos.mpr
  unfold rate
  positivity

-- Sketch: The shared preparation discharges both immutable storage
-- predicates. The minimal heights bound each compact support and
-- the top option count. Apply the tape coupling at exactly these sizes.
theorem runPacked_eq (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g : ℕ) {n D : ℕ} [NeZero D] (hn : 0 < n) {U s : ℝ}
    (hu : 0 < U) (hs : 0 ≤ s) (Bmin Bmax : ℝ) (xs : List (Fin D × Fin D)) :
    runPacked S (launchInput a d R k g n D U s Bmin Bmax) xs =
      (finiteProcess a d R k g n D U s Bmin Bmax hn).run xs (zeroState S) := by
  obtain ⟨hstat, htab⟩ := prepared_rep a hd n
  let t := S.p + S.q + S.p
  exact initializedTrial_eq a hd hn hstat htab R k g U s Bmin Bmax
    (samplingRate_pos hn hu hs _ _) (h := height t) (N := paddedCount t) rfl (fits t) xs

end BlockFlow.Impl.Finite
