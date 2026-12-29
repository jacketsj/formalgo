import BlockFlow.Ipm.Nonlinear.Cache.RunWork
import BlockFlow.Ipm.Nonlinear.Cap.Amplify

/-!
# Actual capped attempt and independent retries

Initialize the cache afresh per trial, execute its capped sampled
loop and check the nonlinear residuals. Successful states are
returned as their original primal and price arrays. Retry lists
are supplied by the separate tape decoder.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem
open Engine.Stochastic Engine.Independent

/-- Scalar trial result before attaching mathematical evidence. -/
abbrev Pair (S : SaddleSystem) (V : Type) := (Fin S.N → V) × (Fin S.p → V)

/-- One actual trial with its public block cap and supplied draws. -/
def Program.attemptM {S : SaddleSystem} {V : Type} [Inhabited V] (p : Program S V)
    {D K : ℕ} (g : Refine.Trial D K) (b : ℕ) : Method (OpRet V) (Option (Pair S V)) := do
  let st ← seedM p.data
  let out ← p.runM (List.ofFn g) st b
  match out with
  | none => pure none
  | some st' =>
    let ok ← checkM p.data st' p.axis p.FCall p.eta
    pure (if ok then some (st'.r, st'.v) else none)

-- Sketch: Use the zero-state representation, the capped-loop
-- simulation, and exact residual acceptance. The result is the
-- underlying iterate of the reference attempted certificate.
theorem Program.attemptM_spec {S : SaddleSystem} {p : Program S ℝ} {resp : Refine.Response S}
    (hp : p.Rep resp) {D K : ℕ} [NeZero D] (g : Refine.Trial D K) (a : ℝ) :
    evalExact (p.attemptM g (Cap.limit K a)) =
      (Cap.attempt (p.process resp D) (p.charge D) (0,0) (Algo.Passes S p.eta) a K g).map Subtype.val := by
  let st := evalExact (seedM p.data)
  have h := seedM_spec hp.data
  have hrun := p.runM_spec hp (List.ofFn g) h (Cap.limit K a)
  unfold Program.attemptM Cap.attempt
  rw [evalExact_bind, evalExact_bind]
  generalize hact : evalExact (p.runM (List.ofFn g) st (Cap.limit K a)) = actual at hrun ⊢
  generalize href : Cap.run (p.process resp D) (p.charge D) (List.ofFn g) (0,0) (Cap.limit K a) = model at hrun ⊢
  cases actual with
  | none =>
    cases model with
    | none => rfl
    | some z => exact False.elim hrun
  | some out =>
    cases model with
    | none => exact False.elim hrun
    | some z =>
      have hrep : out.Rep S z.1 z.2 := hrun
      have he := checkM_spec hp.data hrep p.axis p.FCall hp.FCall p.eta
      change evalExact (checkM p.data out p.axis p.FCall p.eta) = true ↔ Algo.Passes S p.eta z at he
      simp only [evalExact_bind, evalExact_pure, Option.bind_some]
      by_cases hpass : Algo.Passes S p.eta z
      · simp [hpass, he.mpr hpass, hrep.r_eq,hrep.v_eq]
      · have hb : evalExact (checkM p.data out p.axis p.FCall p.eta) = false :=
          Bool.eq_false_iff.mpr (fun htrue => hpass (he.mp htrue))
        simp [hpass,hb]

/-- Execute retries in tape order, retaining the first success. -/
def Program.retryM {S : SaddleSystem} {V : Type} [Inhabited V] (p : Program S V)
    {D K : ℕ} (b : ℕ) : List (Refine.Trial D K) → Method (OpRet V) (Option (Pair S V))
  | [] => pure none
  | g::gs => do
    let out ← p.attemptM g b
    match out with
    | some z => pure (some z)
    | none => p.retryM b gs

-- Sketch: Each individual actual attempt has the reference value.
-- Retain its successful iterate or continue with the remaining tapes.
theorem Program.retryM_spec {S : SaddleSystem} {p : Program S ℝ} {resp : Refine.Response S}
    (hp : p.Rep resp) {D K : ℕ} [NeZero D] (a : ℝ) (gs : List (Refine.Trial D K)) :
    evalExact (p.retryM (Cap.limit K a) gs) =
      ((Process.retry (Cap.attempt (p.process resp D) (p.charge D) (0,0) (Algo.Passes S p.eta) a K)).run
        gs none).map Subtype.val := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [Program.retryM, evalExact_bind, p.attemptM_spec hp g a, Process.retry_run_cons]
    cases he : Cap.attempt (p.process resp D) (p.charge D) (0,0) (Algo.Passes S p.eta) a K g with
    | none => simpa [he] using ih
    | some z => simp [he]

/-- Full scalar attempt bill, including initialization and check. -/
def Program.Bills.attemptFee {S : SaddleSystem} {V : Type} [Inhabited V] {p : Program S V}
    (w : p.Bills) (K b : ℕ) := seedFee p.data+w.runFee K b+checkFee S w.L w.hCost w.Ffee

-- Sketch: A stopped attempt still pays its complete initialization;
-- charge the capped loop and check whenever it produces a state.
theorem Program.attemptM_within {S : SaddleSystem} {V : Type} [Inhabited V] (p : Program S V)
    (w : p.Bills) {D K : ℕ} (g : Refine.Trial D K) (b : ℕ) :
    (p.attemptM g b).Within (opFee w.hCost) (w.attemptFee K b) := by
  unfold Program.attemptM Program.Bills.attemptFee
  let C := checkFee S w.L w.hCost w.Ffee
  refine ((seedM_within p.data w.hCost).bind (m := w.runFee K b+C) ?_).mono (by unfold C; omega)
  intro st
  have hrun := p.runM_within w (List.ofFn g) st b
  rw [List.length_ofFn] at hrun
  refine hrun.bind (m := C) ?_
  intro out
  cases out with
  | none => exact Method.within_pure _ _
  | some st' =>
    exact (checkM_within p.data st' p.axis p.FCall p.eta w.L w.hCost w.Ffee w.row w.Ffits).bind
      (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: Sum the attempt allowance over the supplied retry list;
-- an early success uses no additional scalar work.
theorem Program.retryM_within {S : SaddleSystem} {V : Type} [Inhabited V] (p : Program S V)
    (w : p.Bills) {D K : ℕ} (b : ℕ) (gs : List (Refine.Trial D K)) :
    (p.retryM b gs).Within (opFee w.hCost) (gs.length*w.attemptFee K b) := by
  induction gs with
  | nil => exact Method.within_pure _ _
  | cons g gs ih =>
    rw [Program.retryM,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    refine (p.attemptM_within w g b).bind ?_
    intro out
    cases out with
    | none => exact ih
    | some z => exact Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Cache
