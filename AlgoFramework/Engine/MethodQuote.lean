import Engine.Assembly
import Engine.Exposure


/-! Eliminate the handler at a compilation boundary. The simplifier constructs
a checked equality between the closed program and a target-independent
function. A backend must still compile that entire function. -/
attribute [method_source] Engine.Method Engine.Provider Engine.Plan

namespace Engine.MethodQuote
open Lean Meta

variable {Q S A B : Type} {R : Q → Type}

private theorem askValue (d : Provider R S) (q : Q) (s : S) :
    (d.run (Method.ask q) s).value = (d.serve q s).value := rfl

private theorem pureValue (d : Provider R S) (a : A) (s : S) :
    (d.run (pure a) s).value = (a,s) := rfl

private theorem bindValue (d : Provider R S) (p : Method R A) (f : A → Method R B) (s : S) :
    (d.run (p >>= f) s).value =
      (d.run (f (d.run p s).value.1) (d.run p s).value.2).value := by
  rw [Provider.run_bind]
  rfl

private theorem mapValue (d : Provider R S) (p : Method R A) (f : A → B) (s : S) :
    (d.run (f <$> p) s).value = (f (d.run p s).value.1,(d.run p s).value.2) := by
  rw [← bind_pure_comp,bindValue]
  rfl

private theorem executeValue (d : Provider R S) (p : Method R A) :
    (d.execute p).value = (d.run p d.setup.value).value.1 := rfl

private theorem branchValue (d : Provider R S) (c : Prop) [Decidable c]
    (p q : Method R A) (s : S) :
    (d.run (if c then p else q) s).value =
      if c then (d.run p s).value else (d.run q s).value := by split <;> rfl

private theorem doneValue (d : Provider R S) (a : A) (s : S) :
    (d.run (.done a) s).value = (a,s) := rfl

private theorem callValue (d : Provider R S) (q : Q) (f : R q → Method R A) (s : S) :
    (d.run (.call q f) s).value =
      (d.run (f (d.serve q s).value.1) (d.serve q s).value.2).value := rfl

private theorem valueMap (f : A → B) (p : Plan A) :
    (p.map f).value = f p.value := rfl
private theorem valueBind (p : Plan A) (f : A → Plan B) :
    (p.bind f).value = (f p.value).value := rfl
private theorem valueEvent (a : A) (n : Nat) : (Plan.event n a).value = a := rfl
private theorem fstBranch (c : Prop) [Decidable c] (a b : A × B) :
    (if c then a else b).1 = if c then a.1 else b.1 := by split <;> rfl
private theorem sndBranch (c : Prop) [Decidable c] (a b : A × B) :
    (if c then a else b).2 = if c then a.2 else b.2 := by split <;> rfl

private theorem linkPure {J : Type} {T : J → Type} (impl : Method.Reduction R T) (a : A) :
    (pure a : Method R A).link impl = pure a := rfl

private theorem linkMap {J : Type} {T : J → Type} (impl : Method.Reduction R T)
    (f : A → B) (p : Method R A) : (f <$> p).link impl = f <$> p.link impl := by
  rw [← bind_pure_comp, Method.link_bind, ← bind_pure_comp]
  rfl

/-- Discover source definitions by output type. Leave ordinary mathematical
helpers and instances alone unless an author explicitly requests unfolding. -/
private def inlineClient (e : Expr) (base : SimpTheorems) : MetaM SimpTheorems := do
  let env ← getEnv
  let extra ← labelled `method_inline
  let sources ← labelled `method_source
  let mut pending := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut thms := base
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some (.defnInfo info) := env.find? name | continue
    if [``Method.ask,``Method.link,``Method.thenDo,``Provider.run,``Provider.execute,
        ``Plan.map,``Plan.bind,``Plan.event].contains name then continue
    let program ← withReducible do
      forallTelescopeReducing info.type fun _ body => do
        let result ← whnf body
        return sources.any result.getAppFn.isConstOf
    unless program || extra.contains name do continue
    thms := thms.addDeclToUnfoldCore name
    pending := info.value.getUsedConstants.toList ++ pending
  return thms

def normalize (e : Expr) (extra : List Name := []) : MetaM Simp.Result := do
  let mut thms ← inlineClient e {}
  for name in [``id,``Provider.stateless,``Provider.install,``Provider.map,
      ``Provider.pair,``Plan.zipWith] ++ extra do
    thms := thms.addDeclToUnfoldCore name
  for name in [``askValue,``pureValue,``bindValue,``mapValue,``executeValue,``branchValue,
      ``doneValue,``callValue,``valueEvent,``valueMap,``valueBind,``fstBranch,``sndBranch,
      ``Method.link_ask,``Method.link_bind,``linkMap,``linkPure] ++ (← labelled `method_rewrite).toList do
    thms ← thms.addConst name
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
    (congrTheorems := (← getSimpCongrTheorems))
  let r := (← simp e ctx).1
  -- Simplification deliberately skips dependent arguments. A certified
  -- reply projected to its data can still be an unreduced projection.
  let body ← Meta.transform r.expr (pre := fun x => do
    if x.isAppOfArity ``Subtype.val 3 then
      let a ← whnf x.appArg!
      if a.isAppOf ``Subtype.mk then return .visit a.appFn!.appArg!
    return .continue)
  let tail := (← simp body ctx).1
  r.mkEqTrans tail

end Engine.MethodQuote
