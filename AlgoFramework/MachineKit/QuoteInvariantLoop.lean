import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-!
# Quote a controller using an explicit loop invariant

The usual compiler infers bounds from the shape of a loop body.
Algorithms with interdependent live numeric fields can instead
provide a checked `IterationBound` on the mathematical update.
A separate expansion connects that update to its implementation.
The compiler uses the ordinary storage planner for the body,
aligns its output at the caller's original layout, and checks all
code and work through `Mobile.loopBound`. No assignment, array
address, arithmetic instruction or physical word bound is
supplied by the caller.
-/

namespace MachineKit.Control

open Engine

/-- An expansion also lifts a pass with movable handles. The new
envelope and time factor pay for the complete expanded run. -/
def Mobile.expandSource {A B : Type} [Layout A] [Layout B]
    {p q : Kernel A B} {limit factor : Nat} (c : Mobile q limit)
    (h : Kernel.Expansion p q factor) : Mobile p limit where
  stmt := c.stmt
  formed := c.formed
  factor := factor*c.factor
  range := c.range.scale factor
  sound := by
    intro W x y k st hp hr
    obtain ⟨j,hq,hj⟩ := h.run x y k hp
    obtain ⟨out,steps,run,hs,ht⟩ := c.sound hq hr
    have hle : c.range.eval W j ≤ (c.range.scale factor).eval W k :=
      c.range.mono le_rfl hj
    refine ⟨out,steps,run.widen hle,hs.widen hle,?_⟩
    calc
      steps ≤ c.factor*j := ht
      _ ≤ c.factor*(factor*k) := Nat.mul_le_mul_left _ hj
      _ = (factor*c.factor)*k := by ring

/-- Standard initializer, invariant-controlled mathematical update,
and final observation. -/
def invariantController {I S O : Type} (start : I → S) (more : S → Prop)
    (update : Kernel S S) (answer : S → O) : Kernel I O :=
  ((Kernel.act start).thenDo (Kernel.loop more update)).map answer

namespace Quote.InvariantLoop

open Lean Meta Elab Term

/-- Nested loops retain the normal inferred growth rules. The user
invariant is consumed only at the named outer controller. -/
private def nestedBound (g p : Expr) : MetaM (Name × Expr) := do
  try
    if let some summary ← observing? (computes p) then
      if (summary.find? (·.isConstOf ``Engine.Kernel.Computes.branch)).isSome then
        if let some b ← observing? (Effects.drift p) then
          return (``Mobile.loopDrift,b)
    return (``Mobile.loopDrift,← drift p)
  catch _ =>
    if let some b ← observing? (driftDuring g p) then
      return (``Mobile.loopDuring,b)
    if let some b ← observing? (Dependence.bound p) then
      return (``Mobile.loopBound,b)
    if let some b ← observing? (Effects.during g p) then
      return (``Mobile.loopDuring,b)
    if let some b ← observing? (Effects.drift p) then
      return (``Mobile.loopDrift,b)
    return (``Mobile.loop,← Effects.stratified p)

private def probe (c : Context) (g : Expr) : M Relocation.Plan := do
  let body ← normalize (mkApp g c.arg)
  let initial ← get
  if let some (t,needs) ← (observing? ((guard c body).run initial) : MetaM _) then
    set needs
    return ⟨← mkAppM ``Mobile.Probe.simple #[t],some (mkConst ``Envelope.Rate.stable)⟩
  let result ← action c (← mkAppM ``asTest #[g,c.arg])
  let p ← result.promote ``Compiled.toPass
  let iff ← mkLambdaFVars #[c.arg] (← mkAppM ``testSpec #[g,c.arg])
  let binary ← mkLambdaFVars #[c.arg] (← mkAppM ``testBound #[g,c.arg])
  return ⟨← mkAppM ``Mobile.Probe.read #[p,iff,binary],result.rate?⟩

private def applyExpandSource (c h : Expr) : MetaM Expr := do
  let ct ← inferType c
  let ht ← inferType h
  if ct.isAppOfArity ``Mobile 6 && ht.isAppOfArity ``Engine.Kernel.Expansion 5 then
    let ca := ct.getAppArgs
    let ha := ht.getAppArgs
    return mkAppN (mkConst ``Mobile.expandSource)
      #[ca[0]!, ca[1]!, ca[2]!, ca[3]!, ha[2]!, ha[3]!, ca[5]!, ha[4]!, c, h]
  mkAppM ``Mobile.expandSource #[c, h]

/-- Place a complete independent region, including its temporary
arrays, then return to the region's actual source result layout. -/
private def lowerRegion (registry : Rules) (limit p : Expr) : M Expr := do
  let view ← Storage.plan p
  let ty ← whnf (← inferType p)
  let B ← shape ty.appArg!
  let id ← mkAppOptM ``id #[some B]
  let view ← Storage.align view id
  let expansion ← mkAppM ``Kernel.Expansion.ofProjection #[view]
  let q := (← inferType expansion).appFn!.appArg!
  let impl ← Relocation.program (program registry limit ·) probe nestedBound limit q
  applyExpandSource impl.proof expansion

/-- Observers assemble fields already present at the controller exit.
Each array is written through the standard output representation. -/
private partial def observe (c : Context) (value : Expr) : M Expr := do
  let t ← expose value primitives
  if t == c.arg || (part? t).isSome then
    return ← mkAppM ``Field.output #[← field c t]
  if t.isAppOf ``Prod.mk then
    return ← mkAppM ``Output.pair #[← observe c t.appFn!.appArg!,← observe c t.appArg!]
  mkAppM ``Scalar.output #[← (← scalar c t).stableAt t]

/-- Compile a controller proof, checked body expansion, and checked
loop invariant to a portable execution certificate. The proof
continues to use the original source budget. -/
def certificate (proof expansion bound : Expr) : MetaM Expr := do
  let ty ← inferType proof
  unless ty.isAppOf ``Kernel.Solves do
    throwError "expected a proof of invariantController.Solves"
  let src ← expose ty.appFn!.appFn!.appArg! [``invariantController]
  unless src.isAppOf ``invariantController do
    throwError "expected invariantController with an explicit initializer and observation"
  let args := src.getAppArgs
  let start := args[3]!
  let more := args[4]!
  let body := args[5]!
  let answer := args[6]!
  let et ← inferType expansion
  unless et.isAppOf ``Kernel.Expansion do throwError "expected an expansion of the mathematical update"
  unless ← isDefEq et.appFn!.appFn!.appArg! body do
    throwError "the expansion does not implement the specified loop body"
  let implementation := et.appFn!.appArg!
  let bt ← inferType bound
  unless bt.isAppOf ``IterationBound && (← isDefEq bt.appArg! body) do
    throwError "the iteration invariant must bound the same mathematical update"
  let registry ← rules
  withLimit fun limit => do
    let init ← lowerRegion registry limit (← mkAppM ``Kernel.act #[start])
    let code ← lowerRegion registry limit implementation
    let bodyCode ← mkAppM ``Mobile.expandSource #[code,expansion]
    let S ← shape (← whnf (← inferType body)).appArg!
    withLocalDeclD `state S fun x => do
      let c : Context := ⟨S,x,limit⟩
      let test ← withLayoutSize (layoutNodes S) (probe c more)
      let loop ← mkAppM ``Mobile.loopBound #[test.proof,bodyCode,bound]
      let all ← mkAppM ``Mobile.thenDo #[init,loop]
      let output ← withLayoutSize (layoutNodes S) (observe c (mkApp answer x))
      certify ``Mobile.mapCertificate proof #[all,output,proof]

/-- A checked certificate term for use with the ordinary `build_word`
publisher. Native floor division is available in the inner body. -/
elab "compile_invariant_loop" "(" h:term "," implementation:term "," inv:term ")" : term => do
  let proof ← Term.elabTerm h none
  let expansion ← Term.elabTerm implementation none
  let bound ← Term.elabTerm inv none
  Term.synthesizeSyntheticMVarsNoPostponing
  withOptions (MachineKit.nativeDivision.set · true) do
    certificate (← instantiateMVars proof) (← instantiateMVars expansion) (← instantiateMVars bound)

/-- Place a normal component for use in a larger invariant-guided
program. The returned mobile code ends at the component's source layout. -/
def compileRegion (registry : Rules) (limit p : Lean.Expr) : M Lean.Expr :=
  lowerRegion registry limit p

/-- Compile a guard in the same layout context as an invariant-guided
component. -/
def compileProbe (c : Context) (g : Lean.Expr) : M Relocation.Plan := probe c g

end Quote.InvariantLoop
end MachineKit.Control

namespace MachineKit.Control.Quote.InvariantLoop
open Lean Meta Engine

/-- Compile a region whose final observation may keep fewer of
its input arrays. The existing storage planner proves this moving
boundary by exact handle relocation. Internal loop invariants and
primitive compilation are the ordinary checked procedures. -/
def compileMovingRegion (registry : Rules) (limit p : Expr) : M Expr := do
  let view ← Storage.plan p
  let ty ← whnf (← inferType p)
  let B ← shape ty.appArg!
  let id ← mkAppOptM ``id #[some B]
  let view ← Storage.alignMoving view id
  let expansion ← mkAppM ``Kernel.Expansion.ofProjection #[view]
  let q := (← inferType expansion).appFn!.appArg!
  let impl ← Relocation.program (program registry limit ·) probe nestedBound limit q
  applyExpandSource impl.proof expansion

end MachineKit.Control.Quote.InvariantLoop
