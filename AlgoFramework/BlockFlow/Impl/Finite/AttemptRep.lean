import Engine.FixedGridAttempt
import BlockFlow.Impl.Finite.BeginRep
import BlockFlow.Impl.Finite.ResidualAcceptance

/-!
# Reading an integer verdict on the final trial arrays

State, checks and returned coordinates all use the same final buffers.
The representation theorem holds for every realized tape.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Gen.NaturalSampler
open BlockFlow.Algo Finset Engine.FixedGrid.Residual

variable {S : SaddleSystem}

noncomputable def attemptInput (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : ℕ) {D : ℕ} (U s Bmin Bmax θ η τ : ℝ)
    (xs : List (Fin D × Fin D)) : Attempt.Input :=
  ((primitiveInput a d R k g n D U s Bmin Bmax, drawWords xs),
    acceptanceControls n U θ η τ)

def coordinates (S : SaddleSystem) (z : Storage.Dynamic) : FiniteState S :=
  (fun c => Storage.read z.1 c.val, fun j => (Storage.read z.2.1 j.val).1)

-- Sketch: Recover the stronger cache invariant before extracting
-- coordinates. This is what allows the check to use stored dots.
theorem attempt_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g : ℕ) {n D : ℕ} [NeZero D] (hn : 0 < n) {U s : ℝ}
    (hu : 0 < U) (hs : 0 ≤ s) (Bmin Bmax θ η τ : ℝ) (xs : List (Fin D × Fin D)) :
    let y := Attempt.result (attemptInput a d R k g n U s Bmin Bmax θ η τ xs)
    let st := (finiteProcess a d R k g n D U s Bmin Bmax hn).run xs (zeroState S)
    DynamicRep n y.1 st ∧ coordinates S y.1 = st ∧
      y.2 = check ((Prepare.build (prepareInput a d n)).1,
        parameters a R k g n U s Bmin Bmax, y.1, acceptanceControls n U θ η τ) := by
  obtain ⟨hst, htab⟩ := prepared_rep a hd n
  let t := S.p + S.q + S.p
  have h := runTrial_rep a hd hn hst htab R k g U s Bmin Bmax
    (samplingRate_pos hn hu hs _ _) xs
    (initialize_rep hst R k g U s Bmin Bmax (height t) (paddedCount t) rfl (fits t))
  dsimp only [Attempt.result, Attempt.ready, Attempt.tape, attemptInput, Begin.build, drawWords]
  rw [setup_eq a hd, flatTrial_eq]
  exact ⟨h.dynamic, h.read_eq, rfl⟩

-- Sketch: Use the actual verdict to obtain the decoded residual
-- guarantee without assuming that the sampled trajectory was good.
theorem attempt_sound (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g : ℕ) {n D : ℕ} [NeZero D] {U s θ η τ M : ℝ}
    (hu : 0 < U) (hs : 0 ≤ s) (Bmin Bmax : ℝ) (b : ResidualBudget a n U θ η τ M)
    (xs : List (Fin D × Fin D)) :
    let y := Attempt.result (attemptInput a d R k g n U s Bmin Bmax θ η τ xs)
    y.2 = true → Passes S η (decoded n (coordinates S y.1)) := by
  intro y ha
  obtain ⟨ht, he, hc⟩ := attempt_rep a hd R k g b.grid_pos hu hs Bmin Bmax θ η τ xs
  unfold y at ha ⊢
  rw [hc] at ha
  rw [he]
  exact residualCheck_sound a hd (prepared_rep a hd n).1 ht b R k g s Bmin Bmax ha

end BlockFlow.Impl.Finite
