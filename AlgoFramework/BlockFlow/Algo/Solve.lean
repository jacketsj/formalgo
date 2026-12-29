import BlockFlow.Algo.Trial
import BlockFlow.Impl.ResidualCheck
import BlockFlow.Impl.FEval
import BlockFlow.Impl.BuildData

/-!
# A2(c): solving the saddle system with retries (task A2c)

`solveM` tries the attempts `gs` in order: each attempt `g : Fin K → Fin D × Fin D` is a tape of
`K` double draws; it runs one trial (A1c) with the `F` oracle answered by the coefficient
evaluator (`withF (evalF …)`, G18/L3c), checks the residuals exactly (L3b), and returns the
first iterate that passes. At `ℝ`:
* soundness: a returned `(r, v)` has both residuals `≤ η` and lies in the domain (what the
  refinement lemma P8 consumes);
* value: the result is `solveVal`, i.e. `Process.retry` over the attempts, so
  `P(none) = (per-attempt failure)^t` (`Process.retry_none`).

Frozen (manager-written).
-/

namespace BlockFlow.Algo

open Engine Engine.Independent Engine.Stochastic BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Impl

/-- The `F` provider from coefficients. -/
def fProv {V : Type} {N : ℕ} (cf : FCoefs V N) (h : V) : Method.Reduction (LRet V N) (OpRet V) :=
  withF (evalF cf.1 cf.2.1 cf.2.2 h)

/-- Solve with retries. -/
def solveM {V : Type} [Inhabited V] (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (cf : FCoefs V S.N) (h η B' Bcut : V) (D nUp nDown nBis K : ℕ) :
    List (Fin K → Fin D × Fin D) → Method (OpRet V) (Option ((Fin S.N → V) × (Fin S.p → V)))
  | [] => pure none
  | g :: gs => do
      let o ← (trialRun S d B' Bcut D nUp nDown nBis (List.ofFn g)).link (fProv cf h)
      match o with
      | .state r v => do
          let ok ← (residualCheckM d η r v).link (fProv cf h)
          if ok then pure (some (r, v)) else solveM S d cf h η B' Bcut D nUp nDown nBis K gs
      | _ => solveM S d cf h η B' Bcut D nUp nDown nBis K gs

/-- The final iterate of one attempt (the analyzed process). -/
noncomputable def runOf (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (B' Bcut : ℝ)
    (D nUp nDown nBis K : ℕ) (g : Fin K → Fin D × Fin D) : Iter S :=
  (SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run (List.ofFn g)
    (0, 0)

/-- The acceptance test. -/
def Passes (S : SaddleSystem) (η : ℝ) (s : Iter S) : Prop :=
  (∀ j, |S.priceResidual s.1 s.2 j| ≤ η) ∧ (∀ c, |S.primalResidual s.1 s.2 c| ≤ η) ∧ S.Dom s.1

/-- One attempt, mathematically. -/
noncomputable def attemptVal (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (η B' Bcut : ℝ)
    (D nUp nDown nBis K : ℕ) (g : Fin K → Fin D × Fin D) : Option (Iter S) := by
  classical
  exact if Passes S η (runOf S d B' Bcut D nUp nDown nBis K g)
    then some (runOf S d B' Bcut D nUp nDown nBis K g) else none

/-- The result of `solveM` at `ℝ`, mathematically. -/
noncomputable def solveVal (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (η B' Bcut : ℝ)
    (D nUp nDown nBis K : ℕ) (gs : List (Fin K → Fin D × Fin D)) : Option (Iter S) :=
  (Process.retry (attemptVal S d η B' Bcut D nUp nDown nBis K)).run gs none

-- Sketch: induction on gs. Per attempt: `withF_ensures` (G18) with `hF` turns `trialRun_spec`
-- (A1c) and `residualCheckM_spec` (L3b) into statements about the linked methods; the trial
-- returns `Resp.state` of `runOf`, the check returns `true ↔ Passes`. `Process.retry` on
-- `x :: xs` from `none` is `(retry …).run xs (attempt x)` and a `some` state is absorbing
-- (`Process.run_isSome`).
/-- **Correctness at `ℝ`.** -/
theorem solveM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (cf : FCoefs ℝ S.N) (h : ℝ)
    (hF : ∀ c t, cf.1 c * (cf.2.1 c - cf.2.2 c / (if 0 < 1 + h * t then 1 + h * t else 1)) =
      S.F (fun _ => t) c)
    (η : ℝ) {B' : ℝ} (hB' : 0 < B') (Bcut : ℝ) (D : ℕ) [NeZero D] (nUp nDown nBis K : ℕ)
    (gs : List (Fin K → Fin D × Fin D)) :
    ((solveM S d cf h η B' Bcut D nUp nDown nBis K gs).link exact).Ensures
      (fun o => o = solveVal S d η B' Bcut D nUp nDown nBis K gs) := by
  have hF_eval : ∀ c t,
      ((evalF cf.1 cf.2.1 cf.2.2 h c t).link exact).Ensures
        (fun z => z = S.F (fun _ => t) c) := by
    intro c t
    refine (evalF_spec cf.1 cf.2.1 cf.2.2 h c t).weaken ?_
    intro z hz
    rw [hz]
    exact hF c t
  induction gs with
  | nil =>
      unfold solveM
      change none = none
      rfl
  | cons g gs ih =>
      rw [solveM]
      rw [Method.link_bind]
      rw [Method.ensures_bind]
      refine withF_ensures S (evalF cf.1 cf.2.1 cf.2.2 h) hF_eval
        (trialRun S d B' Bcut D nUp nDown nBis (List.ofFn g)) _ ?_
      refine (trialRun_spec S d hd hB' Bcut D nUp nDown nBis (List.ofFn g)).weaken ?_
      intro o ho
      subst ho
      rw [Method.link_bind]
      rw [Method.ensures_bind]
      refine withF_ensures S (evalF cf.1 cf.2.1 cf.2.2 h) hF_eval
        (residualCheckM d η
          ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
            (List.ofFn g) (0, 0)).1
          ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
            (List.ofFn g) (0, 0)).2) _ ?_
      refine (residualCheckM_spec S d hd η
        ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
          (List.ofFn g) (0, 0)).1
        ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
          (List.ofFn g) (0, 0)).2).weaken ?_
      intro ok hok
      cases ok with
      | false =>
          have hnot : ¬ Passes S η
              ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
                (List.ofFn g) (0, 0)) := by
            intro hp
            have := hok.mpr hp
            simp at this
          have hnone : attemptVal S d η B' Bcut D nUp nDown nBis K g = none := by
            unfold attemptVal
            simp [runOf, hnot]
          have hval : solveVal S d η B' Bcut D nUp nDown nBis K (g :: gs) =
              solveVal S d η B' Bcut D nUp nDown nBis K gs := by
            unfold solveVal
            rw [Process.retry_run_cons]
            simp [hnone]
          rw [hval]
          simpa [Method.link] using ih
      | true =>
          have hp : Passes S η
              ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
                (List.ofFn g) (0, 0)) := hok.mp rfl
          have hp' : Passes S η (runOf S d B' Bcut D nUp nDown nBis K g) := hp
          have hval : solveVal S d η B' Bcut D nUp nDown nBis K (g :: gs) =
              some ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run
                (List.ofFn g) (0, 0)) := by
            unfold solveVal
            rw [Process.retry_run_cons]
            have hsome : attemptVal S d η B' Bcut D nUp nDown nBis K g =
                some (runOf S d B' Bcut D nUp nDown nBis K g) := by
              unfold attemptVal
              rw [if_pos hp']
            rw [hsome]
            simp [runOf]
          rw [hval]
          rfl

-- Sketch: induction on gs; `attemptVal` returns `some s` only when `Passes`; absorbing states.
/-- **Soundness**: a returned iterate passes the test. -/
theorem solveVal_passes (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (η B' Bcut : ℝ)
    (D nUp nDown nBis K : ℕ) (gs : List (Fin K → Fin D × Fin D)) (s : Iter S)
    (h : solveVal S d η B' Bcut D nUp nDown nBis K gs = some s) : Passes S η s := by
  unfold solveVal at h
  refine Process.retry_support
    (attemptVal S d η B' Bcut D nUp nDown nBis K) (Passes S η) ?_ gs h
  intro g b hg
  unfold attemptVal at hg
  by_cases hp : Passes S η (runOf S d B' Bcut D nUp nDown nBis K g)
  · rw [if_pos hp] at hg
    cases hg
    exact hp
  · rw [if_neg hp] at hg
    contradiction

-- Sketch: `Process.retry_none` gives equality with event^t; the event is the failure event of
-- one attempt (`attemptVal = none ↔ ¬ Passes`); `pow_le_pow_left` with 0 ≤ event ≤ q.
/-- **Failure probability**: `≤ q^t` from a per-attempt bound `q`. -/
theorem solveVal_none (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (η B' Bcut : ℝ)
    (D nUp nDown nBis K : ℕ) [NeZero D] (t : ℕ) {q : ℚ}
    (hq : (Law.uniform (Fin K → Fin D × Fin D)).event
      (fun g => attemptVal S d η B' Bcut D nUp nDown nBis K g = none) ≤ q) :
    (Law.uniform (Fin K → Fin D × Fin D)).probability t
      (fun gs => solveVal S d η B' Bcut D nUp nDown nBis K gs = none) ≤ q ^ t := by
  unfold solveVal
  rw [Process.retry_none]
  have hev_nonneg : 0 ≤
      (Law.uniform (Fin K → Fin D × Fin D)).event
        (fun g => attemptVal S d η B' Bcut D nUp nDown nBis K g = none) := by
    classical
    unfold Independent.Law.event
    apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg
    · exact (Independent.Law.uniform _).nonneg g
    · unfold Independent.Law.indicator
      split_ifs <;> norm_num
  exact pow_le_pow_left₀ hev_nonneg hq t

-- Sketch: induction on gs; `Within.link` with `fProv` (scalar asks cost `opFee`, `F` asks are
-- `evalF`, within 8: `withF_within`, `evalF_within`), `trialRun_within` (|tape| = K),
-- `residualCheckM_within`; per attempt at most `trialCost + checkCost`.
/-- **Cost**: per attempt one trial and one check. -/
theorem solveM_within {V : Type} [Inhabited V] (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (cf : FCoefs V S.N) (h η B' Bcut : V) (D nUp nDown nBis K : ℕ)
    (gs : List (Fin K → Fin D × Fin D)) (hCost rowMax colMax : ℕ)
    (hrow : ∀ c, d.rowLen c ≤ rowMax) (hcol : ∀ j, d.colLen j ≤ colMax) :
    (solveM S d cf h η B' Bcut D nUp nDown nBis K gs).Within (opFee hCost)
      (gs.length * ((50 * (S.N + S.p + S.q + 1) + ∑ j, d.colLen j + ∑ c, d.rowLen c +
        (3 * K + 1) * maxFee S.p S.q hCost 8 rowMax colMax nUp nDown nBis) +
        (S.N + S.p + ∑ c, d.rowLen c + 1) * (2 * hCost + 8 + 20))) := by
  let F := maxFee S.p S.q hCost 8 rowMax colMax nUp nDown nBis
  let T := 50 * (S.N + S.p + S.q + 1) + ∑ j, d.colLen j + ∑ c, d.rowLen c +
    (3 * K + 1) * F
  let C := (S.N + S.p + ∑ c, d.rowLen c + 1) * (2 * hCost + 8 + 20)
  let A := T + C
  have hfits : ∀ q : LQ V S.N,
      (fProv cf h q).Within (opFee hCost) (lFee hCost 8 q) := by
    intro q
    cases q with
    | inl q' =>
        change (Method.ask q' : Method (OpRet V) (OpRet V q')).Within
          (opFee hCost) (opFee hCost q')
        exact Method.within_ask q' (opFee hCost)
    | inr ct =>
        rcases ct with ⟨c, t⟩
        exact evalF_within cf.1 cf.2.1 cf.2.2 h c t hCost
  induction gs with
  | nil =>
      unfold solveM
      exact Method.within_pure none _
  | cons g gs ih =>
      rw [solveM]
      have hT := (trialRun_within S d B' Bcut D nUp nDown nBis (List.ofFn g)
        hCost 8 rowMax colMax hrow hcol).link (fProv cf h) hfits
      have hT' : ((trialRun S d B' Bcut D nUp nDown nBis (List.ofFn g)).link
          (fProv cf h)).Within (opFee hCost) T := by
        simp only [List.length_ofFn] at hT
        exact hT
      refine (hT'.bind (m := C + gs.length * A) ?_).mono ?_
      · intro o
        cases o with
        | state r v =>
            have hC := (residualCheckM_within d η r v hCost 8).link (fProv cf h) hfits
            have hC' : ((residualCheckM d η r v).link (fProv cf h)).Within
                (opFee hCost) C := hC
            refine hC'.bind (m := gs.length * A) ?_
            intro ok
            cases ok with
            | false =>
                exact ih
            | true =>
                exact Method.within_pure _ _
        | flag b =>
            exact ih.mono (by dsimp [A, T, C, F]; omega)
        | choice k =>
            exact ih.mono (by dsimp [A, T, C, F]; omega)
        | ack =>
            exact ih.mono (by dsimp [A, T, C, F]; omega)
      · change T + (C + gs.length * A) ≤ (gs.length + 1) * A
        exact le_of_eq (by ring)

end BlockFlow.Algo
