import Engine.FixedGridTrial
import BlockFlow.Impl.Finite.InitRep
import BlockFlow.Ipm.Driver.GridFiniteAcceptance

/-!
# Coupling the shared-storage trial to the finite numerical process

The integer norm test is exactly the mathematical stopping condition.
Every supplied draw pair selects the same option and the selected
arithmetic changes the same finite state. Induction over the tape
preserves the shared representation, including after an early stop.
Thus the existing finite trial's failure bound transfers to the
materialized result without an oracle for intermediate responses.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.Independent Engine.Stochastic Finset

variable {S : SaddleSystem}

noncomputable def trialEnvironment (a : ScalarData S) (s : Static) (t : SamplerTables)
    (R : ℝ) (k g n h N D H : Nat) (U ss Bmin Bmax : ℝ) : TrialEnv :=
  (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,t,samplerParameters n U ss D H,
    ceilReal n (cutoff U))

/-- The public ceiling threshold makes the finite integer test exact. -/
theorem stopped_iff {a : ScalarData S} {d : SysData ℝ S.N S.p S.q} {n h N : Nat}
    (hn : 0 < n) {t : Mutable} {st : FiniteState S} (ht : StateRep d n h N t st)
    (s : Static) (tab : SamplerTables) (R : ℝ) (k g D H : Nat) (U ss Bmin Bmax : ℝ) :
    stopped (trialEnvironment a s tab R k g n h N D H U ss Bmin Bmax) t ↔
      cutoff U ≤ (∑ c, |(decoded n st).1 c|) + ∑ j, |(decoded n st).2 j| := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  change ceilReal n (cutoff U) ≤ t.1.2.2 ↔ _
  rw [← ht.dynamic.norm_value,ceilReal,Nat.ceil_le,le_div_iff₀ hnR,mul_comm]

/-- One actual stored tick simulates the finite process transition,
including the absorbing branch after the norm reaches the cutoff. -/
theorem tick_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n h N D H : Nat} [NeZero D] (hn : 0 < n)
    {s : Static} (hs : StaticRep a d n s)
    {tab : SamplerTables} (htab : SamplerTablesRep d n H tab)
    {t : Mutable} {st : FiniteState S} (ht : StateRep d n h N t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (hcap : 0 < (samplerParameters n U ss D H).1)
    (x : Fin D × Fin D) :
    StateRep d n h N (tick (trialEnvironment a s tab R k g n h N D H U ss Bmin Bmax) t
      (x.1.val,x.2.val)) ((finiteProcess a d R k g n D U ss Bmin Bmax hn).transition st x) := by
  let env := trialEnvironment a s tab R k g n h N D H U ss Bmin Bmax
  let P := finiteProcess a d R k g n D U ss Bmin Bmax hn
  have he := stopped_iff (a := a) hn ht s tab R k g D H U ss Bmin Bmax
  change StateRep d n h N (tick env t (x.1.val,x.2.val)) (P.transition st x)
  have hstop : stopped env t ↔ P.stop st = true := by
    rw [he]
    simp [P,finiteProcess]
  by_cases halted : stopped env t
  · rw [tick,if_pos halted,Process.transition,if_pos (hstop.mp halted)]
    exact ht
  · rw [tick,if_neg halted,Process.transition,if_neg (fun e => halted (hstop.mpr e))]
    let sel := (SamplingMagnitudes.ofGrid S n hn).system.sel2 (gridRateCap n U ss) D
      (decoded n st).1 (decoded n st).2 x
    have hsel : trialSelection env t (x.1.val,x.2.val) = optionCode sel :=
      sample_eq hd hn htab ht.top U ss hcap x
    have hstep : P.step st x = (sel.map (finiteStep a d R k g n U ss Bmin Bmax st)).getD st := by
      unfold P finiteProcess
      dsimp only
      change (match sel with | none => st | some l => finiteStep a d R k g n U ss Bmin Bmax st l) = _
      cases sel <;> rfl
    rw [hstep]
    unfold advance selectedInput
    rw [hsel]
    cases sel with
    | none =>
      unfold optionCode selectedStep env trialEnvironment shapeFor
      dsimp only
      rw [if_neg (by omega),if_neg (lt_irrefl _)]
      exact ht
    | some l =>
      exact selectedStep_rep a hd hs ht R k g U ss Bmin Bmax l

/-- The tape-wise stored execution simulates the complete finite
process on every sequence of valid draw pairs. -/
theorem runTrial_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n h N D H : Nat} [NeZero D] (hn : 0 < n)
    {s : Static} (hs : StaticRep a d n s)
    {tab : SamplerTables} (htab : SamplerTablesRep d n H tab)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (hcap : 0 < (samplerParameters n U ss D H).1)
    (xs : List (Fin D × Fin D)) {t : Mutable} {st : FiniteState S}
    (ht : StateRep d n h N t st) :
    StateRep d n h N (runTrial ((xs.map fun x => (x.1.val,x.2.val),
      trialEnvironment a s tab R k g n h N D H U ss Bmin Bmax),t))
      ((finiteProcess a d R k g n D U ss Bmin Bmax hn).run xs st) := by
  rw [Process.run_fold]
  induction xs generalizing t st with
  | nil => exact ht
  | cons x xs ih =>
    exact ih (tick_rep a hd hn hs htab ht R k g U ss Bmin Bmax hcap x)

/-- Final finite coordinate view of the retained arrays. -/
def readState (S : SaddleSystem) (t : Mutable) : FiniteState S :=
  (fun c => Storage.read t.1.1 c.val,fun j => (Storage.read t.1.2.1 j.val).1)

theorem StateRep.read_eq {d : SysData ℝ S.N S.p S.q} {n h N : Nat}
    {t : Mutable} {st : FiniteState S} (ht : StateRep d n h N t st) :
    readState S t = st := by
  apply Prod.ext
  · funext c; exact ht.dynamic.primal c
  · funext j; exact congrArg Prod.fst (ht.dynamic.column j)

/-- Start from the actual finite zero-state initialization, then run
the stored trial. Its decoded result is the finite reference result
for every draw tape. -/
theorem initializedTrial_eq (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n h N D H : Nat} [NeZero D] (hn : 0 < n)
    {s : Static} (hs : StaticRep a d n s)
    {tab : SamplerTables} (htab : SamplerTablesRep d n H tab)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (hcap : 0 < (samplerParameters n U ss D H).1)
    (hp : N = 2 ^ h) (hf : S.p + S.q + S.p ≤ N) (xs : List (Fin D × Fin D)) :
    readState S (runTrial ((xs.map fun x => (x.1.val,x.2.val),
      trialEnvironment a s tab R k g n h N D H U ss Bmin Bmax),
      initState (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N))) =
      (finiteProcess a d R k g n D U ss Bmin Bmax hn).run xs (zeroState S) :=
  (runTrial_rep a hd hn hs htab R k g U ss Bmin Bmax hcap xs
    (initialize_rep hs R k g U ss Bmin Bmax h N hp hf)).read_eq

/-- Any event about the stored result has exactly the corresponding
finite-process event probability under the original draw law. -/
theorem initializedTrial_probability (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}
    (hd : d.Rep S) {n h N D H : Nat} [NeZero D] (hn : 0 < n)
    {s : Static} (hs : StaticRep a d n s)
    {tab : SamplerTables} (htab : SamplerTablesRep d n H tab)
    (R : ℝ) (k g K : Nat) (U ss Bmin Bmax : ℝ) (hcap : 0 < (samplerParameters n U ss D H).1)
    (hp : N = 2 ^ h) (hf : S.p + S.q + S.p ≤ N) (goal : FiniteState S → Prop) :
    (Law.uniform (Fin D × Fin D)).probability K (fun xs =>
      goal (readState S (runTrial ((xs.map fun x => (x.1.val,x.2.val),
        trialEnvironment a s tab R k g n h N D H U ss Bmin Bmax),
        initState (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N))))) =
    (Law.uniform (Fin D × Fin D)).probability K (fun xs =>
      goal ((finiteProcess a d R k g n D U ss Bmin Bmax hn).run xs (zeroState S))) := by
  congr 1
  funext xs
  rw [initializedTrial_eq a hd hn hs htab R k g U ss Bmin Bmax hcap hp hf xs]

end BlockFlow.Impl.Finite
