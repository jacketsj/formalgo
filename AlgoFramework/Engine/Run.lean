import Formalgo.Lib.IR.Semantics

/-! Executable replay. Each successful run contains an erased proof of the
original big-step semantics. Fuel bounds recursion depth. Steps measure actual
execution including allocation and loop tests. LLM-generated, unreviewed. -/

namespace Engine
open Formalgo.Lib.IR

structure Result (ps : List Proc) (w : ℕ) (s : Stmt) (a : State) where
  state : State
  steps : ℕ
  valid : Exec ps w s a state steps

def known {α : Type} (o : Option α) : Option {x // o = some x} :=
  match o with
  | none => none
  | some x => some ⟨x, rfl⟩

@[simp] theorem known_if {α : Type} {p : Prop} [Decidable p] (x : α) (hp : p) :
    known (if p then some x else none) = some ⟨x, if_pos hp⟩ := by
  suffices ∀ (o : Option α) (h : o = some x), known o = some ⟨x, h⟩ from this _ (if_pos hp)
  rintro _ rfl
  rfl

def replay (ps : List Proc) (w : ℕ) :
    (fuel : ℕ) → (s : Stmt) → (a : State) → Option (Result ps w s a)
  | 0, _, _ => none
  | fuel + 1, s, a => do
    match s with
    | .skip => return ⟨_, _, .skip a⟩
    | .seq s t =>
      let x ← replay ps w fuel s a
      let y ← replay ps w fuel t x.state
      return ⟨_, _, .seq x.valid y.valid⟩
    | .setVar _ e =>
      let ⟨_, he⟩ ← known (evalExpr w a.env e)
      return ⟨_, _, .setVar a he⟩
    | .alloc _ len init =>
      let ⟨_, hl⟩ ← known (evalExpr w a.env len)
      let ⟨_, hi⟩ ← known (evalExpr w a.env init)
      if h : a.heap.length < w then return ⟨_, _, .alloc a hl hi h⟩ else none
    | .load _ b i =>
      let ⟨id, hb⟩ ← known (evalExpr w a.env b)
      let ⟨j, hi⟩ ← known (evalExpr w a.env i)
      let ⟨arr, ha⟩ ← known a.heap[id]?
      if h : j < arr.size then
        if hv : arr[j] < w then return ⟨_, _, .load a hb hi ha h hv⟩ else none
      else none
    | .store b i v =>
      let ⟨id, hb⟩ ← known (evalExpr w a.env b)
      let ⟨j, hi⟩ ← known (evalExpr w a.env i)
      let ⟨_, hv⟩ ← known (evalExpr w a.env v)
      let ⟨arr, ha⟩ ← known a.heap[id]?
      if h : j < arr.size then return ⟨_, _, .store a hb hi hv ha h⟩ else none
    | .lenOf _ b =>
      let ⟨id, hb⟩ ← known (evalExpr w a.env b)
      let ⟨arr, ha⟩ ← known a.heap[id]?
      if h : arr.size < w then return ⟨_, _, .lenOf a hb ha h⟩ else none
    | .ifThenElse c yes no =>
      let ⟨v, hv⟩ ← known (evalExpr w a.env c)
      if h : v = 0 then
        let y ← replay ps w fuel no a
        return ⟨_, _, .ifFalse (h ▸ hv) y.valid⟩
      else
        let y ← replay ps w fuel yes a
        return ⟨_, _, .ifTrue hv h y.valid⟩
    | .whileLoop c body =>
      let ⟨v, hv⟩ ← known (evalExpr w a.env c)
      if h : v = 0 then return ⟨_, _, .whileFalse (h ▸ hv)⟩
      else
        let x ← replay ps w fuel body a
        let y ← replay ps w fuel (.whileLoop c body) x.state
        return ⟨_, _, .whileTrue hv h x.valid y.valid⟩
    | .call rets fn args =>
      let ⟨pr, hf⟩ ← known ps[fn]?
      let ⟨vs, hv⟩ ← known (evalExprs w a.env args)
      if ha : vs.length = pr.params.length then
        if hr : rets.length = pr.returns.length then
          let x ← replay ps w fuel pr.body {a with env := Env.empty.setMany pr.params vs}
          if ho : ∀ r ∈ pr.returns, x.state.env r < w then
            return ⟨_, _, .call hf hv ha hr x.valid ho⟩
          else none
        else none
      else none
    | .withArena body =>
      let x ← replay ps w fuel body a
      return ⟨_, _, .withArena x.valid⟩
    | .readIn _ =>
      match h : a.inStream with
      | [] => none
      | v :: _ => if hv : v < w then return ⟨_, _, .readIn a h hv⟩ else none
    | .writeOut e =>
      let ⟨_, he⟩ ← known (evalExpr w a.env e)
      return ⟨_, _, .writeOut a he⟩

def execute (p : Prog) (w fuel : ℕ) (xs : List ℕ) : Option (List ℕ × ℕ) := do
  let r ← replay p.procs w fuel p.main ⟨Env.empty, [], xs, []⟩
  if r.state.inStream.isEmpty then return (r.state.outStream, r.steps) else none

theorem execute_sound {p : Prog} {w fuel k : ℕ} {xs ys : List ℕ}
    (h : execute p w fuel xs = some (ys, k)) :
    ∃ st, Exec p.procs w p.main ⟨Env.empty, [], xs, []⟩ st k ∧
      st.inStream = [] ∧ st.outStream = ys := by
  simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, _, h⟩ := h
  split at h
  · rename_i hin
    simp at h hin
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_, r.valid, hin, rfl⟩
  · contradiction
end Engine

namespace Engine
open Formalgo.Lib.IR

/-- A concrete trace check can be turned into an execution theorem without
exposing the final heap or environment to the caller. -/
def Outputs (p : Prog) (w : ℕ) (xs ys : List ℕ) : Prop :=
  ∃ st k, Exec p.procs w p.main ⟨Env.empty, [], xs, []⟩ st k ∧
    st.inStream = [] ∧ st.outStream = ys

theorem certify {p : Prog} {w fuel : ℕ} {xs ys : List ℕ}
    (h : (execute p w fuel xs).map Prod.fst = some ys) : Outputs p w xs ys := by
  cases hr : execute p w fuel xs with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨zs,k⟩ := p
    simp [hr] at h
    subst zs
    obtain ⟨st, he⟩ := execute_sound hr
    exact ⟨st, k, he⟩

end Engine
