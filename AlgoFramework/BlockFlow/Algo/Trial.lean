import BlockFlow.Impl.SolverObj
import BlockFlow.Gen.ObjectRun

/-!
# A1: one solver trial as a single priced method (task A1c)

`trialRun`: build the solver state for the zero iterate (`buildM`, L2a), run the trial client
(`Spec.trial`, A1) against the solver-state object (L2g) on the tape `xs`, return its reply.
At `ℝ` with exact services the reply is the final iterate of the analyzed process
`genProcess (sel2 B' D) (respFun …) Bcut` (R5g/G14 bound its failure probability); its cost is
`build + (3 |xs| + 1) · maxFee`.

Frozen (manager-written).
-/

namespace BlockFlow.Algo

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Impl

/-- One trial. -/
def trialRun {V : Type} [Inhabited V] (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (B' Bcut : V) (D nUp nDown nBis : ℕ) (xs : List (Fin D × Fin D)) :
    Method (LRet V S.N) (Resp V S) := do
  let st0 ← buildM d
  let r ← (solverObj S d B' Bcut D nUp nDown nBis st0).runWith (trial (V := V) S xs) st0
  pure r.1

/-- An upper bound on every request fee. -/
def maxFee (p q : ℕ) (hCost fCost rowMax colMax nUp nDown nBis : ℕ) : ℕ :=
  (rowMax + 1) * (4 * hCost + 4 * sFee p q + 40) + 2 + (nUp + nDown + nBis) * (hCost + fCost + 8) +
    2 * sFee p q + 4 * (Nat.log 2 (colMax + 1) + 2) + 20

private lemma l_scale_accounts {Q A : Type} {R : Q → Type} (F : ℕ) (p : Method R A)
    (fee : Q → ℕ) {n u : ℕ}
    (h : p.Accounts fee (fun _ t => u + t ≤ n)) :
    p.Accounts (fun q => F * fee q) (fun _ t => F * u + t ≤ F * n) := by
  induction p generalizing u with
  | done a =>
    simp only [Method.Accounts] at h ⊢
    simpa using Nat.mul_le_mul_left F (by simpa using h)
  | call q k ih =>
    intro x
    have hx : (k x).Accounts fee (fun _ t => (u + fee q) + t ≤ n) :=
      (h x).weaken (fun _ t ht => by omega)
    have hih := ih x (u := u + fee q) hx
    refine hih.weaken (fun a t ht => ?_)
    rw [Nat.mul_add] at ht
    change F * u + (F * fee q + t) ≤ F * n
    omega

private lemma l_within_scale {Q A : Type} {R : Q → Type} (F : ℕ) (p : Method R A)
    (fee : Q → ℕ) {n : ℕ} (h : p.Within fee n) :
    p.Within (fun q => F * fee q) (F * n) := by
  have h0 : p.Accounts fee (fun _ t => 0 + t ≤ n) :=
    h.weaken (fun _ t ht => by omega)
  have h' := l_scale_accounts F p fee (u := 0) h0
  exact h'.weaken (fun _ t ht => by simpa using ht)

private lemma l_solverFee_le_maxFee {V : Type} (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (D nUp nDown nBis : ℕ) (hCost fCost rowMax colMax : ℕ)
    (hrow : ∀ c, d.rowLen c ≤ rowMax)
    (q : Req S (Fin D × Fin D)) :
    solverFee S d D nUp nDown nBis hCost fCost colMax q ≤
      maxFee S.p S.q hCost fCost rowMax colMax nUp nDown nBis := by
  cases q with
  | stop =>
    simp [solverFee, maxFee]
  | opt x =>
    simp [solverFee, maxFee]
  | price j =>
    simp only [solverFee, maxFee]
    have hB : 4 * hCost + 4 * sFee S.p S.q + 40 ≤
        (rowMax + 1) * (4 * hCost + 4 * sFee S.p S.q + 40) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos rowMax)
    omega
  | block i =>
    simp only [solverFee, maxFee]
    have h1 := Nat.mul_le_mul_right (4 * hCost + 4 * sFee S.p S.q + 40)
      (Nat.add_le_add_right (hrow (d.coord i)) 1)
    omega
  | read =>
    simp [solverFee, maxFee]

-- Sketch: `Method.link_bind`/`ensures_bind`; `buildM_spec` gives st0 with RepSt … (0,0); then
-- `Object.runWith_observe` with `solverObj_realizes` (the object's `initial` is `st0`) and
-- `observe_trial` (the observed set is a singleton `pure …`; membership gives equality).
/-- **Correctness at `ℝ`.** -/
theorem trialRun_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {B' : ℝ} (hB' : 0 < B') (Bcut : ℝ) (D : ℕ) [NeZero D] (nUp nDown nBis : ℕ)
    (xs : List (Fin D × Fin D)) :
    ((trialRun S d B' Bcut D nUp nDown nBis xs).link (exactL S)).Ensures
      (fun o => o = Resp.state
        ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run xs
          (0, 0)).1
        ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run xs
          (0, 0)).2) := by
  unfold trialRun
  simp only [Method.link_bind, Method.ensures_bind]
  refine (buildM_spec S d hd).weaken (fun st0 hst0 => ?_)
  refine (Object.runWith_observe
    (p := solverObj S d B' Bcut D nUp nDown nBis st0)
    (impl := exactL S)
    (s := solverSpec S (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut (0, 0))
    (solverObj_realizes S d hd hB' Bcut D nUp nDown nBis st0 hst0)
    (trial (V := ℝ) S xs)).weaken (fun r hr => ?_)
  rw [observe_trial] at hr
  change r.1 = Resp.state
    ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run xs
      (0, 0)).1
    ((SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut).run xs
      (0, 0)).2
  exact hr

-- Sketch: `buildM_within`, then `Object.runWith_within` with feeC := fun _ => maxFee … (each
-- `solverFee` ≤ maxFee: `solverObj_within` + `Within.mono`, rowLen ≤ rowMax) and the client
-- bound `trial_within` scaled from fee 1 to the constant fee (prove the small scaling lemma:
-- a client within n under fee 1 is within F·n under the constant fee F; induction on the
-- method).
/-- **Cost of one trial.** -/
theorem trialRun_within {V : Type} [Inhabited V] (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (B' Bcut : V) (D nUp nDown nBis : ℕ) (xs : List (Fin D × Fin D))
    (hCost fCost rowMax colMax : ℕ) (hrow : ∀ c, d.rowLen c ≤ rowMax)
    (hcol : ∀ j, d.colLen j ≤ colMax) :
    (trialRun S d B' Bcut D nUp nDown nBis xs).Within (lFee hCost fCost)
      (50 * (S.N + S.p + S.q + 1) + ∑ j, d.colLen j + ∑ c, d.rowLen c +
        (3 * xs.length + 1) * maxFee S.p S.q hCost fCost rowMax colMax nUp nDown nBis) := by
  let F := maxFee S.p S.q hCost fCost rowMax colMax nUp nDown nBis
  have hbuild := buildM_within d hCost fCost
  unfold trialRun
  refine hbuild.bind (f := fun st0 =>
    (do
      let r ← (solverObj S d B' Bcut D nUp nDown nBis st0).runWith
        (trial (V := V) S xs) st0
      pure r.1)) (m := (3 * xs.length + 1) * F) ?_
  intro st0
  have hp : ∀ (q : Req S (Fin D × Fin D)) (st : SolverSt V S.N S.p S.q),
      ((solverObj S d B' Bcut D nUp nDown nBis st0).update q st).Within
        (lFee hCost fCost) F := by
    intro q st
    have h1 := solverObj_within S d B' Bcut D nUp nDown nBis st0 hCost fCost colMax hcol q st
    exact h1.mono (by
      simpa [F] using l_solverFee_le_maxFee S d D nUp nDown nBis hCost fCost rowMax colMax hrow q)
  have hclient :=
    l_within_scale F (trial (V := V) S xs) (trialFee S) (n := 3 * xs.length + 1)
      (trial_within (V := V) S xs)
  have hrun := Object.runWith_within
    (p := solverObj S d B' Bcut D nUp nDown nBis st0)
    (feeR := lFee hCost fCost)
    (feeC := fun _ : Req S (Fin D × Fin D) => F)
    hp (trial (V := V) S xs) (n := F * (3 * xs.length + 1))
    (by simpa [trialFee] using hclient) st0
  have hfinal := hrun.bind (f := fun r : Resp V S × SolverSt V S.N S.p S.q => pure r.1)
    (m := 0) (fun _ => Method.within_pure _ _)
  exact hfinal.mono (by rw [Nat.mul_comm]; omega)

end BlockFlow.Algo
