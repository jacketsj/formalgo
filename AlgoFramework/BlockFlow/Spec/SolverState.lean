import BlockFlow.Rbcd.General
import Engine.Observations
import Engine.Allowance

/-!
# S4: the solver state as a mutable object (PLAN §3B, level L2 contract)

Abstract state: the iterate `(r, v)` of the randomized block method. Operations:
* `stop`       → whether the trial must stop: `Bcut ≤ Σ|r| + Σ|v|` (the provider maintains the
                 sum incrementally);
* `opt x`      → the option selected by draw `x` (`Gen.Selection.select` on the rates);
* `price j`    → state becomes `priceStep r v j`;
* `block i`    → state becomes `blockStep r v i (resp r v i)` for the fixed response
                 function `resp` (an implementation computes it, e.g. bisection; R5i only needs
                 its accuracy);
* `read`       → the iterate.

The implementation (an `Object` over L0/L1 with caches and a sampling tree) is task L2; the
trial client below is level L3 (task A1).

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Rbcd

variable (S : SaddleSystem)

/-- Requests. -/
inductive Req (S : SaddleSystem) (Ω : Type) where
  | stop
  | opt (x : Ω)
  | price (j : Fin S.p)
  | block (i : Fin S.q)
  | read

/-- Responses. -/
inductive Resp (V : Type) (S : SaddleSystem) where
  | flag (b : Bool)
  | choice (k : Option (Fin (S.p + S.q)))
  | ack
  | state (r : Fin S.N → V) (v : Fin S.p → V)

/-- The state iterate. -/
abbrev Iter (S : SaddleSystem) := (Fin S.N → ℝ) × (Fin S.p → ℝ)

/-- The public behavior. -/
noncomputable def solverSpec {Ω : Type}
    (sel : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Ω → Option (Fin (S.p + S.q)))
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (Bcut : ℝ) (start : Iter S) : Protocol (Req S Ω) (Resp ℝ S) (Iter S) :=
  Protocol.function start fun q s =>
    match q with
    | .stop => (.flag ((SaddleSystem.genProcess sel resp Bcut).stop s), s)
    | .opt x => (.choice (sel s.1 s.2 x), s)
    | .price j => (.ack, S.priceStep s.1 s.2 j)
    | .block i => (.ack, S.blockStep s.1 s.2 i (resp s.1 s.2 i))
    | .read => (.state s.1 s.2, s)

/-- One step of the trial client for draw `x`: stop test, then the selected option. Returns
`false` when the trial has stopped. -/
def trialStep {V Ω : Type} (x : Ω) : Method (fun _ : Req S Ω => Resp V S) Bool := do
  let n ← Method.ask (Req.stop : Req S Ω)
  match n with
  | .flag b =>
      if b then return false
      else do
        let k ← Method.ask (Req.opt x : Req S Ω)
        match k with
        | .choice (some k) =>
            let _ ← Method.ask (Fin.addCases (fun j => Req.price j) (fun i => Req.block i) k :
              Req S Ω)
            return true
        | _ => return true
  | _ => return false

/-- The trial client on a tape of draws: run `trialStep` until it stops or the tape ends,
then read the iterate. -/
def trial {V Ω : Type} : List Ω → Method (fun _ : Req S Ω => Resp V S) (Resp V S)
  | [] => Method.ask (Req.read : Req S Ω)
  | x :: xs => do
      let go ← trialStep (V := V) S x
      if go then trial xs else Method.ask (Req.read : Req S Ω)

-- Sketch: induction on the tape, generalizing the start state. `solverSpec` is
-- `Protocol.function`, so `observe` is deterministic: unfold `Protocol.observe`,
-- `Method.interact` (`interact_bind`, `interact_ask`), `Protocol.handle` (a singleton set for a
-- function protocol). Match `Process.run`: if `blockProcess.stop s` (the `stop` reply), the
-- run returns `s` and the client reads `s`; otherwise the step of `genProcess` matches on
-- `sel s.1 s.2 x` exactly like the client (`optStep` = `Fin.addCases priceStep blockStep`).
-- (Refactor of the earlier `select`/`blockProcess` version: the old proof below should need
-- only these renamings.)
-- Note `Process.run` checks `stop` before each draw and returns the state when the tape ends.
/-- **The trial client implements the stopped block process.** -/
private lemma function_handle {I O A : Type} (init : A) (f : I → A → O × A)
    (i : I) (s : A) :
    (Protocol.function init f).handle i s = pure (f i s) := by
  apply Set.ext
  intro z
  change (Protocol.function init f).step i s z.1 z.2 ↔ z ∈ ({f i s} : Set (O × A))
  simp [Protocol.function, eq_comm]

private lemma function_handle_fun {I O A : Type} (init : A) (f : I → A → O × A) (i : I) :
    (Protocol.function init f).handle i = fun s => pure (f i s) := by
  funext s
  exact function_handle init f i s

private lemma function_handle_all {I O A : Type} (init : A) (f : I → A → O × A) :
    (Protocol.function init f).handle = fun i s => pure (f i s) := by
  funext i s
  exact function_handle init f i s

private lemma function_initial {I O A : Type} (init : A) (f : I → A → O × A) :
    (Protocol.function init f).initial = init := rfl

private lemma run_fun {S A : Type} (f : S → SetM (A × S)) (s : S) :
    StateT.run (fun s => f s) s = f s := rfl

private lemma stateT_bind_apply {S A B : Type} (f : StateT S SetM A)
    (g : A → StateT S SetM B) (s : S) :
    (f >>= g) s = (f s >>= fun x => g x.1 x.2) := StateT.run_bind f g s

private lemma stateT_pure_apply {S A : Type} (a : A) (s : S) :
    ((pure a : StateT S SetM A) s) = pure (a, s) := StateT.run_pure a s

private lemma stateT_map_apply {S A B : Type} (f : A → B) (x : StateT S SetM A) (s : S) :
    (f <$> x) s = (fun p : A × S => (f p.1, p.2)) <$> (x s) := by
  change (StateT.map f x) s = _
  apply Set.ext
  intro p
  simp [StateT.map]


private lemma interpret_pure {Q : Type} {R : Q → Type} {A : Type} {M : Type → Type} [Monad M]
    (a : A) (provide : ∀ q, M (R q)) :
    ((pure a : Method R A).interpret provide) = pure a := rfl

private lemma interpret_map {Q : Type} {R : Q → Type} {A B : Type} {M : Type → Type} [Monad M]
    [LawfulMonad M] (f : A → B) (p : Method R A) (provide : ∀ q, M (R q)) :
    (f <$> p).interpret provide = f <$> p.interpret provide := by
  rw [map_eq_bind_pure_comp, Method.interpret_bind, map_eq_bind_pure_comp]
  rfl

theorem observe_trial {Ω : Type}
    (sel : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Ω → Option (Fin (S.p + S.q)))
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (Bcut : ℝ) (xs : List Ω) (start : Iter S) :
    (solverSpec S sel resp Bcut start).observe (trial (V := ℝ) S xs) =
      pure (Resp.state ((SaddleSystem.genProcess sel resp Bcut).run xs start).1
        ((SaddleSystem.genProcess sel resp Bcut).run xs start).2) := by
  induction xs generalizing start with
  | nil =>
    rw [trial, Protocol.observe]
    simp only [Method.interact_ask, solverSpec]
    rw [function_handle_fun]
    simp [Protocol.function, SaddleSystem.genProcess, Engine.Stochastic.Process.run]
  | cons x xs ih =>
    by_cases hstop : Bcut ≤ (∑ c, |start.1 c|) + ∑ j, |start.2 j|
    · simp [trial, trialStep, Protocol.observe, Method.interact, Method.interpret, interpret_pure, interpret_map, solverSpec,
        function_handle_all, function_initial, run_fun, stateT_bind_apply, stateT_pure_apply,
        SaddleSystem.genProcess, Engine.Stochastic.Process.run, hstop]
    · cases hsel : sel start.1 start.2 x with
      | none =>
        simp [trial, trialStep, Protocol.observe, Method.interact, Method.interpret,
          interpret_pure, interpret_map, solverSpec,
          function_handle_all, function_initial, run_fun, stateT_bind_apply, stateT_pure_apply,
          SaddleSystem.genProcess, Engine.Stochastic.Process.run, hstop, hsel]
        exact ih start
      | some k =>
        induction k using Fin.addCases with
        | left j =>
          simp [trial, trialStep, Protocol.observe, Method.interact, Method.interpret,
            interpret_pure, interpret_map, solverSpec, function_handle_all, function_initial,
            run_fun, stateT_bind_apply, stateT_pure_apply, stateT_map_apply, SaddleSystem.genProcess,
            SaddleSystem.optStep, Fin.addCases_left, SaddleSystem.priceStep,
            Engine.Stochastic.Process.run, hstop, hsel]
          exact ih (S.priceStep start.1 start.2 j)
        | right i =>
          simp [trial, trialStep, Protocol.observe, Method.interact, Method.interpret,
            interpret_pure, interpret_map, solverSpec, function_handle_all, function_initial,
            run_fun, stateT_bind_apply, stateT_pure_apply, stateT_map_apply, SaddleSystem.genProcess,
            SaddleSystem.optStep, Fin.addCases_right, SaddleSystem.blockStep,
            Engine.Stochastic.Process.run, hstop, hsel]
          exact ih (S.blockStep start.1 start.2 i (resp start.1 start.2 i))
/-- Requests issued by the trial per draw: at most 3 (stop, opt, one step), plus the final read. -/
def trialFee {Ω : Type} : Req S Ω → ℕ := fun _ => 1

-- Sketch: induction on the tape; each `trialStep` asks at most three questions (`Method.Within`
-- rules for `ask`, `bind`, `pure`; see Engine/Allowance.lean), the final read one.
private lemma trialStep_within {V Ω : Type} (x : Ω) :
    (trialStep (V := V) S x).Within (trialFee S) 3 := by
  let cont : Resp V S → Method (fun _ : Req S Ω => Resp V S) Bool := fun n =>
    match n with
    | .flag b =>
        if b then pure false
        else do
          let k ← Method.ask (Req.opt x : Req S Ω)
          match k with
          | .choice (some k) =>
              do
                let _ ← Method.ask (Fin.addCases (fun j => Req.price j)
                  (fun i => Req.block i) k : Req S Ω)
                pure true
          | _ => pure true
    | _ => pure false
  have hmain : trialStep (V := V) S x = Method.ask (R := fun _ : Req S Ω => Resp V S)
      (Req.stop : Req S Ω) >>= cont := by
    unfold trialStep
    rfl
  rw [hmain]
  refine (Method.within_ask (R := fun _ : Req S Ω => Resp V S)
    (q := (Req.stop : Req S Ω)) (fee := trialFee S)).bind (f := cont) (m := 2) ?_
  intro n
  dsimp only [cont]
  cases n with
  | flag b =>
    cases b with
    | true =>
      simp only [if_true]
      exact Method.within_pure (a := false) (fee := trialFee S)
    | false =>
      simp only [Bool.false_eq_true, if_false]
      let optCont : Resp V S → Method (fun _ : Req S Ω => Resp V S) Bool := fun k =>
        match k with
        | .choice (some k) => do
            let _ ← Method.ask (R := fun _ : Req S Ω => Resp V S)
              (Fin.addCases (fun j => Req.price j)
                (fun i => Req.block i) k : Req S Ω)
            pure true
        | _ => pure true
      change (Method.ask (R := fun _ : Req S Ω => Resp V S)
        (Req.opt x : Req S Ω) >>= optCont).Within (trialFee S) 2
      refine (Method.within_ask (R := fun _ : Req S Ω => Resp V S)
        (q := (Req.opt x : Req S Ω)) (fee := trialFee S)).bind
          (f := optCont) (m := 1) ?_
      intro k
      dsimp only [optCont]
      cases k with
      | choice k =>
        cases k with
        | none =>
          exact Method.within_pure (a := true) (fee := trialFee S)
        | some k =>
          let stepCont : Resp V S → Method (fun _ : Req S Ω => Resp V S) Bool :=
            fun _ => pure true
          change (Method.ask (R := fun _ : Req S Ω => Resp V S)
            (Fin.addCases (fun j => Req.price j)
              (fun i => Req.block i) k : Req S Ω) >>= stepCont).Within
              (trialFee S) 1
          refine (Method.within_ask (R := fun _ : Req S Ω => Resp V S)
            (q := (Fin.addCases (fun j => Req.price j)
              (fun i => Req.block i) k : Req S Ω)) (fee := trialFee S)).bind
                (f := stepCont) (m := 0) ?_
          intro _
          dsimp only [stepCont]
          exact Method.within_pure (a := true) (fee := trialFee S)
      | flag b =>
        exact Method.within_pure (a := true) (fee := trialFee S)
      | ack =>
        exact Method.within_pure (a := true) (fee := trialFee S)
      | state r v =>
        exact Method.within_pure (a := true) (fee := trialFee S)
  | choice k =>
    exact Method.within_pure (a := false) (fee := trialFee S)
  | ack =>
    exact Method.within_pure (a := false) (fee := trialFee S)
  | state r v =>
    exact Method.within_pure (a := false) (fee := trialFee S)

/-- **Request count of the trial.** -/
theorem trial_within {V Ω : Type} (xs : List Ω) :
    (trial (V := V) S xs).Within (trialFee S) (3 * xs.length + 1) := by
  induction xs with
  | nil =>
    rw [trial]
    exact Method.within_ask (q := (Req.read : Req S Ω)) (fee := trialFee S)
  | cons x xs ih =>
    simp only [trial, List.length_cons]
    have h := (trialStep_within (V := V) (Ω := Ω) S x).bind
      (f := fun go : Bool => if go then trial (V := V) S xs else Method.ask (Req.read : Req S Ω))
      (m := 3 * xs.length + 1) ?_
    · exact h.mono (by omega)
    · intro go
      cases go with
      | true =>
        simp only [if_true]
        exact ih
      | false =>
        simp only [Bool.false_eq_true, if_false]
        exact (Method.within_ask (q := (Req.read : Req S Ω)) (fee := trialFee S)).mono
          (by omega : 1 ≤ 3 * xs.length + 1)



end BlockFlow.Spec
