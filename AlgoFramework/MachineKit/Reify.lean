import MachineKit.Compile
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Rewrite
import Lean.Meta.Tactic.Replace

/-!
# Reflect an ordinary update definition and synthesize a machine proof

LLM-generated; not checked by a human.

The elaborator reflects update syntax and proves its agreement with the
original mathematical function before applying the compiler theorem.
-/

namespace MachineKit

open Lean Meta Elab Tactic

private def children (t : Expr) : Expr × Expr :=
  (t.appFn!.appArg!.consumeMData, t.appArg!.consumeMData)

private def isAdd (t : Expr) : Bool := t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add
private def isMul (t : Expr) : Bool := t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul

/-- Inline ordinary helper definitions up to the next source operation. -/
private def expose (t : Expr) : MetaM Expr := do
  let mut e ← zetaReduce t.headBeta
  for _ in [:16] do
    e := e.consumeMData
    if !e.getAppFn.isConst || isAdd e || isMul e || e.isAppOf ``ite ||
       e.isAppOf ``OfNat.ofNat || e.isAppOf ``LT.lt || e.isAppOf ``Nat.lt then break
    if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then
      let reduced ← whnf e
      if reduced == e then break
      e := reduced
      continue
    let some body ← unfoldDefinition? e true | break
    e ← zetaReduce body.headBeta
  return e

partial def quotePair (i x t : Expr) : MetaM Expr := do
  let t ← expose t
  let op := mkConst ``CompilerLab.Arith
  if t == i then return mkApp (mkConst ``CompilerLab.Term.left) op
  if t == x then return mkApp (mkConst ``CompilerLab.Term.right) op
  if isAdd t || isMul t then
    let (a,b) := children t
    let tag := if isAdd t then ``CompilerLab.Arith.add else ``CompilerLab.Arith.mul
    return mkApp4 (mkConst ``CompilerLab.Term.app) op (mkConst tag)
      (← quotePair i x a) (← quotePair i x b)
  throwError "unsupported expression {t}. Expected + or * over the two input arguments."

private partial def quoteRule (i x old t : Expr) : MetaM Expr := do
  let t ← expose t
  if t == old then return mkConst ``Rule.keep
  if t.isAppOfArity ``ite 5 then
    let args := t.getAppArgs
    let cond ← expose args[1]!
    unless cond.isAppOf ``LT.lt || cond.isAppOf ``Nat.lt do
      throwError "expected an old-value comparison, got {cond}"
    let (l,r) := children cond
    unless l == old do throwError "comparison must have the previous cell on the left: {cond}"
    return mkApp3 (mkConst ``Rule.ifLt) (← quotePair i x r)
      (← quoteRule i x old args[3]!) (← quoteRule i x old args[4]!)
  if isAdd t && (children t).1 == old then
    return mkApp (mkConst ``Rule.add) (← quotePair i x (children t).2)
  return mkApp (mkConst ``Rule.set) (← quotePair i x t)

def reflectUpdate (f : Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let r ← withLocalDeclD `index nat fun i =>
    withLocalDeclD `payload nat fun x =>
      withLocalDeclD `previous nat fun old => do
        quoteRule i x old (mkApp3 f i x old)
  unless ← isDefEq (mkApp (mkConst ``Rule.eval) r) f do
    throwError "generated update does not implement {f}"
  return r

private theorem addLeft (old a b t : ℕ) (h : old + a = t) :
    old + (a + b) = t + b := by
  rw [← Nat.add_assoc, h]

private theorem addRight (old a b t : ℕ) (h : old + b = t) :
    old + (a + b) = a + t := by
  rw [Nat.add_comm a b, ← Nat.add_assoc, h, Nat.add_comm]

private theorem branches (p : Prop) [Decidable p] {a b c d : ℕ}
    (h₁ : a = c) (h₂ : b = d) : (if p then a else b) = (if p then c else d) := by
  rw [h₁, h₂]

private def natAdd (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Nat.add) a b

/-- Isolate the previous cell in a sum and prove the resulting equality. -/
private partial def isolate (old t : Expr) : MetaM (Option (Option Expr × Expr)) := do
  let t ← expose t
  if t == old then return some (none, ← mkEqRefl old)
  unless isAdd t do return none
  let (a, b) := children t
  let partA ← isolate old a
  let partB ← isolate old b
  match partA, partB with
  | some (none, _), none =>
    return some (some b, ← mkEqRefl (natAdd old b))
  | none, some (none, _) =>
    return some (some a, mkApp2 (mkConst ``Nat.add_comm) old a)
  | some (some rest, proof), none =>
    return some (some (natAdd rest b), mkApp5 (mkConst ``addLeft) old rest b a proof)
  | none, some (some rest, proof) =>
    return some (some (natAdd a rest), mkApp5 (mkConst ``addRight) old a rest b proof)
  | _, _ => return none

private partial def quoteProvedRule (i x old t : Expr) : MetaM (Expr × Expr) := do
  let t ← expose t
  if t.isAppOfArity ``ite 5 then
    let args := t.getAppArgs
    let cond ← expose args[1]!
    unless cond.isAppOf ``LT.lt || cond.isAppOf ``Nat.lt do
      throwError "expected an old-value comparison, got {cond}"
    let (l, r) := children cond
    unless l == old do throwError "comparison must have the previous cell on the left: {cond}"
    let threshold ← quotePair i x r
    let (yes, hy) ← quoteProvedRule i x old args[3]!
    let (no, hn) ← quoteProvedRule i x old args[4]!
    let rule := mkApp3 (mkConst ``Rule.ifLt) threshold yes no
    let proof ← mkAppOptM ``branches #[some args[1]!, some args[2]!,
      none, none, none, none, some hy, some hn]
    return (rule, proof)
  if let some (some rest, proof) ← isolate old t then
    let term ← quotePair i x rest
    return (mkApp (mkConst ``Rule.add) term, proof)
  let rule ← quoteRule i x old t
  return (rule, ← mkEqRefl (mkApp4 (mkConst ``Rule.eval) rule i x old))

/-- Reflect an update together with a proof that the reflected rule implements it. -/
def reflectProvedUpdate (f : Expr) : MetaM (Expr × Expr) := do
  let nat := mkConst ``Nat
  withLocalDeclD `index nat fun i =>
    withLocalDeclD `payload nat fun x =>
      withLocalDeclD `previous nat fun old => do
        let (rule, proof) ← quoteProvedRule i x old (mkApp3 f i x old)
        let eval := mkApp (mkConst ``Rule.eval) rule
        let expected ← mkEq (mkApp3 eval i x old) (mkApp3 f i x old)
        unless ← isDefEq (← inferType proof) expected do
          throwError "generated update does not implement {f}"
        let proof ← mkLambdaFVars #[old] proof
        let proof ← mkAppM ``funext #[proof]
        let proof ← mkLambdaFVars #[x] proof
        let proof ← mkAppM ``funext #[proof]
        let proof ← mkLambdaFVars #[i] proof
        let proof ← mkAppM ``funext #[proof]
        return (rule, ← mkExpectedTypeHint proof (← mkEq eval f))

/-- Inspect the rule or emit its program using `(store_rule% f).program`. -/
elab "store_rule% " f:term : term => do
  let e ← Elab.Term.elabTermEnsuringType f (some (mkConst ``Update))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  reflectUpdate (← instantiateMVars e)

/-- Prove a linear bound for a given update and an explicit operation list.
Instruction-set checks use the kernel and are independent of input values. -/
elab "machine_store" : tactic => focus do
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some s := target.find? (·.isAppOfArity ``MachineKit.spec 1) |
      throwError "expected a machine goal with MachineKit.spec applied to an update"
    let (rule, eq) ← reflectProvedUpdate s.appArg!
    let goal ← if ← isDefEq (mkApp (mkConst ``Rule.eval) rule) s.appArg! then
      pure goal
    else
      let rewritten ← goal.rewrite target eq (symm := true)
      goal.replaceTargetEq rewritten.eNew rewritten.eqProof
    let proof := mkApp (mkConst ``Rule.linearOn) rule
    let [support] ← goal.apply proof |
      throwError "expected a linear word RAM bound for this update"
    replaceMainGoal [support]
    evalTactic (← `(tactic|
      (apply MachineKit.supported_of_checks
       · simp
       · first | (right; simp; done) | (left; decide +kernel)
       · first | (right; simp; done) | (left; decide +kernel))))
    unless (← getGoals).isEmpty do throwError "target lacks required arithmetic"
    logInfo m!"machine_store compiled {s.appArg!}"

end MachineKit
