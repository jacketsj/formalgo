import MachineKit.KernelRules
import Engine.FoldRange
import Engine.BatchRange
import MachineKit.QuoteEffect
import MachineKit.BranchFacts
import MachineKit.Dependence
import MachineKit.Allocate
import MachineKit.RowIO
import MachineKit.QuoteView
import MachineKit.QuoteMobile
import Engine.FrameControl
import MachineKit.QuoteDomain
import MachineKit.QuoteRecords
import MachineKit.QuoteOrder
import MachineKit.QuoteWork
import MachineKit.QuoteCalls
import MachineKit.AdaptiveStorage
import MachineKit.RowSliceOutput
import MachineKit.ProveGrowth
import MachineKit.RowAllocate
import MachineKit.Testing
import MachineKit.Scoped
import MachineKit.Scope
import MachineKit.Entry
import MachineKit.ReadList
import MachineKit.WriteList
import MachineKit.Dispatch

/-! Translate a proof of a mathematical kernel. The front end knows
combinators and their local implementation theorems. It never sees a
specific application or searches for a proof of the requested result. -/
attribute [kernel_expansion] Engine.Kernel.first_act Engine.Kernel.second_act
  Engine.Kernel.first_thenDo Engine.Kernel.second_thenDo
  Engine.Kernel.first_loop Engine.Kernel.second_loop
  Engine.Kernel.first_branch Engine.Kernel.second_branch
  Engine.Kernel.fold_rows Engine.Kernel.scan_rows Engine.Kernel.batch_rows
  Engine.Kernel.first_scope Engine.Kernel.second_scope
  Engine.Kernel.first_allocate Engine.Kernel.second_allocate
  Engine.Kernel.first_allocateRows Engine.Kernel.second_allocateRows
  Engine.Kernel.first_localArray Engine.Kernel.second_localArray

namespace MachineKit.Control.Quote
open Lean Meta

initialize registerTraceClass `MachineKit.plan

/-- Optional planning diagnostics. Log the stages that were attempted,
even when the surrounding search restores a failed elaboration state. -/
private def stage (where_ : String) : MetaM Unit := do
  if ← isTracingEnabledFor `MachineKit.plan then
    dbg_trace s!"[MachineKit.plan {← IO.monoMsNow}] {where_}"

private def failureDetail (stageName : String) (e : Exception) : MetaM Unit := do
  if ← isTracingEnabledFor `MachineKit.plan then
    let reason ← e.toMessageData.toString
    stage s!"{stageName} failed, {reason.take 750}"

private def attempt? {α : Type} (where_ : String) (action : MetaM α) : MetaM (Option α) :=
  observing? do
    try action
    catch e =>
      failureDetail where_ e
      throw e

def asTest {A : Type} (g : A → Prop) [DecidablePred g] : A → A × Nat :=
  fun x => (x, if g x then 1 else 0)

theorem testSpec {A : Type} (g : A → Prop) [DecidablePred g] :
    ∀ x, (asTest g x).2 ≠ 0 ↔ g x := by
  intro x
  by_cases h : g x <;> simp [asTest, h]

theorem testBound {A : Type} (g : A → Prop) [DecidablePred g] :
    ∀ x, (asTest g x).2 ≤ 1 := by
  intro x
  by_cases h : g x <;> simp [asTest, h]

private inductive Test where
  | simple (t : Expr)
  | read (code : Result) (g flag iff binary : Expr)

private def unpackCompiled (ty : Expr) :
    Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  if ty.isAppOfArity ``Compiled 6 then
    let p := ty.getAppArgs
    some (p[0]!, p[1]!, p[2]!, p[3]!, p[4]!, p[5]!)
  else if ty.isAppOfArity ``Code 5 then
    let p := ty.getAppArgs
    if p[3]!.isAppOfArity ``ready 3 && p[4]!.isAppOfArity ``ready 3 then
      let ra := p[3]!.getAppArgs
      let rb := p[4]!.getAppArgs
      some (p[0]!, p[1]!, ra[1]!, rb[1]!, p[2]!, ra[2]!)
    else none
  else none

private def promotePass : Result → M Expr
  | .stable p => do
    if let some (A, B, instA, instB, k, lim) := unpackCompiled (← inferType p) then
      return mkAppN (mkConst ``Compiled.toPass) #[A, B, instA, instB, lim, k, p]
    mkAppM ``Compiled.toPass #[p]
  | .grows p _ => pure p

private def applyCodeThenDo (a b : Expr) : MetaM Expr := do
  let unpack := fun (ty : Expr) =>
    if ty.isAppOfArity ``Compiled 6 then
      let p := ty.getAppArgs
      let rA := mkApp3 (mkConst ``ready) p[0]! p[2]! p[5]!
      let rB := mkApp3 (mkConst ``ready) p[1]! p[3]! p[5]!
      some (p[0]!, p[1]!, p[4]!, rA, rB)
    else if ty.isAppOfArity ``Code 5 then
      let p := ty.getAppArgs
      some (p[0]!, p[1]!, p[2]!, p[3]!, p[4]!)
    else none
  if let (some (A, B, p, R, S), some (_, C, q, _, T)) :=
      (unpack (← inferType a), unpack (← inferType b)) then
    return mkAppN (mkConst ``Code.thenDo) #[A, B, C, p, q, R, S, T, a, b]
  mkAppM ``Code.thenDo #[a, b]

private def applyCompiledBranch (cond a b : Expr) : MetaM Expr := do
  let gt ← inferType cond
  if let (some (A, B, instA, instB, p, lim), some (_, _, _, _, q, _)) :=
      (unpackCompiled (← inferType a), unpackCompiled (← inferType b)) then
    if gt.isAppOfArity ``Guard 3 then
      let g := gt.getAppArgs[1]!
      return mkAppN (mkConst ``Compiled.branch) #[A, B, instA, instB, lim, p, q, g, cond, a, b]
  mkAppM ``Compiled.branch #[cond, a, b]

private def applyPassBranch (cond a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  let gt ← inferType cond
  if aty.isAppOfArity ``Pass 6 && bty.isAppOfArity ``Pass 6 && gt.isAppOfArity ``Guard 3 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    let g := gt.getAppArgs[1]!
    return mkAppN (mkConst ``Pass.branch)
      #[aa[0]!, aa[1]!, aa[2]!, aa[3]!, aa[5]!, aa[4]!, g, ba[4]!, cond, a, b]
  mkAppM ``Pass.branch #[cond, a, b]

private def applyPassBranchBy (c g flag iff a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  if aty.isAppOfArity ``Pass 6 && bty.isAppOfArity ``Pass 6 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    return mkAppN (mkConst ``Pass.branchBy)
      #[aa[0]!, aa[1]!, aa[2]!, aa[3]!, aa[5]!, aa[4]!, ba[4]!, g, flag, c, iff, a, b]
  mkAppM ``Pass.branchBy #[c, iff, a, b]

private def applyPassBranchByPass (c g flag iff binary a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  if aty.isAppOfArity ``Pass 6 && bty.isAppOfArity ``Pass 6 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    return mkAppN (mkConst ``Pass.branchByPass)
      #[aa[0]!, aa[1]!, aa[2]!, aa[3]!, aa[5]!, aa[4]!, ba[4]!, g, flag, c, iff, binary, a, b]
  mkAppM ``Pass.branchByPass #[c, iff, binary, a, b]

private def test (c : Context) (g : Expr) : M Test := do
  profileitM Exception "QuoteProgram.test" (← getOptions) do
    let body ← normalize (mkApp g c.arg)
    let initial ← get
    if let some (t,needs) ← (observing? ((guard c body).run initial) : MetaM _) then
      set needs
      return .simple t
    let asTestApp ← mkAppM ``asTest #[g,c.arg]
    let code ← action c asTestApp
    let sound ← mkLambdaFVars #[c.arg] (← mkAppM ``testSpec #[g,c.arg])
    let binary ← mkLambdaFVars #[c.arg] (← mkAppM ``testBound #[g,c.arg])
    let flag ← mkLambdaFVars #[c.arg] (← mkAppM ``Prod.snd #[asTestApp])
    return .read code g flag sound binary

private def branch (t : Test) (left right : Result) : M Result := do
  match t with
  | .simple cond =>
    if let (.stable a, .stable b) := (left, right) then
      return .stable (← applyCompiledBranch cond a b)
    let a ← promotePass left
    let b ← promotePass right
    return .grows (← applyPassBranch cond a b)
      (← Result.combineRate ``Envelope.Rate.join left right)
  | .read check g flag iff binary =>
    let a ← promotePass left
    let b ← promotePass right
    if let .stable c := check then
      let h ← applyPassBranchBy c g flag iff a b
      return .grows h (← Result.combineRate ``Envelope.Rate.join left right)
    let c ← promotePass check
    let h ← applyPassBranchByPass c g flag iff binary a b
    let r ← Result.combineRate ``Envelope.Rate.join left right
    return .grows h (← Result.combineRate ``Envelope.Rate.join check (.grows h r))

/-- Inlining a composed conditional duplicates every use of its output.
First summarize the branches separately when a compositional bound exists. -/
private def loopDrift (src : Expr) : MetaM Expr := do
  if let some summary ← (observing? (computes src) : MetaM _) then
    if (summary.find? (·.isConstOf ``Engine.Kernel.Computes.branch)).isSome then
      if let some bound ← (observing? (Effects.drift src) : MetaM _) then
        return bound
  drift src

private def loopBound (guard src : Expr) : MetaM (Expr × Name × Name × Name) := do
  try
    pure (← loopDrift src, ``Pass.loopDrift, ``Pass.loopByDrift, ``Mobile.loopDrift)
  catch _ =>
    if let some bound ← (observing? (driftDuring guard src) : MetaM _) then
      pure (bound, ``Pass.loopDuring, ``Pass.loopByDuring, ``Mobile.loopDuring)
    else if let some bound ← (observing? (Dependence.bound src) : MetaM _) then
      pure (bound, ``Pass.loopBound, ``Pass.loopByBound, ``Mobile.loopBound)
    else if let some bound ← (observing? (Effects.during guard src) : MetaM _) then
      pure (bound, ``Pass.loopDuring, ``Pass.loopByDuring, ``Mobile.loopDuring)
    else
      if let some effect ← (observing? (Effects.drift src) : MetaM _) then
        pure (effect, ``Pass.loopDrift, ``Pass.loopByDrift, ``Mobile.loopDrift)
      else
        let effect ← Effects.stratified src
        pure (effect, ``Pass.loopCostInvariant, ``Pass.loopByCostInvariant, ``Mobile.loop)

private def applySimpleLoop (rule : Name) (cond impl bound : Expr) : MetaM Expr := do
  let pt ← inferType impl
  let gt ← inferType cond
  if pt.isAppOfArity ``Pass 6 && gt.isAppOfArity ``Guard 3 then
    let p := pt.getAppArgs
    let g := gt.getAppArgs
    return mkAppN (mkConst rule) #[p[0]!, p[2]!, p[5]!, p[4]!, g[1]!, cond, impl, bound]
  mkAppM rule #[cond, impl, bound]

private def applyCompiledLoop (cond c : Expr) : MetaM Expr := do
  let ct ← inferType c
  let gt ← inferType cond
  if ct.isAppOfArity ``Compiled 6 && gt.isAppOfArity ``Guard 3 then
    let p := ct.getAppArgs
    let g := gt.getAppArgs
    return mkAppN (mkConst ``Compiled.loop) #[p[0]!, p[2]!, p[5]!, g[1]!, p[4]!, cond, c]
  mkAppM ``Compiled.loop #[cond, c]

private def applyRateLoop (cond impl d rate : Expr) : MetaM Expr := do
  let pt ← inferType impl
  let gt ← inferType cond
  if pt.isAppOfArity ``Pass 6 && gt.isAppOfArity ``Guard 3 then
    let p := pt.getAppArgs
    let g := gt.getAppArgs
    return mkAppN (mkConst ``Pass.loop) #[p[0]!, p[2]!, p[5]!, g[1]!, p[4]!, cond, impl, d, rate]
  mkAppM ``Pass.loop #[cond, impl, rate]

private def applyPassThenDo (a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  if aty.isAppOfArity ``Pass 6 && bty.isAppOfArity ``Pass 6 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    return mkAppN (mkConst ``Pass.thenDo)
      #[aa[0]!, aa[1]!, ba[1]!, aa[2]!, aa[3]!, ba[3]!, aa[5]!, aa[4]!, ba[4]!, a, b]
  mkAppM ``Pass.thenDo #[a, b]

private def applyStagedLoop (rule : Name) (c g flag iff binary impl bound : Expr) : MetaM Expr := do
  let pt ← inferType impl
  if pt.isAppOfArity ``Pass 6 then
    let p := pt.getAppArgs
    return mkAppN (mkConst rule) #[p[0]!, p[2]!, p[5]!, p[4]!, g, flag, c, iff, binary, impl, bound]
  mkAppM rule #[c, iff, binary, impl, bound]

private def applyPassLoopBy (c g flag iff impl d rate : Expr) : MetaM Expr := do
  let pt ← inferType impl
  if pt.isAppOfArity ``Pass 6 then
    let p := pt.getAppArgs
    return mkAppN (mkConst ``Pass.loopBy) #[p[0]!, p[2]!, p[5]!, p[4]!, g, flag, c, iff, impl, d, rate]
  mkAppM ``Pass.loopBy #[c, iff, impl, rate]

private def applyPassLoopByRate (c g flag iff binary impl d rate : Expr) : MetaM Expr := do
  let pt ← inferType impl
  if pt.isAppOfArity ``Pass 6 then
    let p := pt.getAppArgs
    return mkAppN (mkConst ``Pass.loopByRate)
      #[p[0]!, p[2]!, p[5]!, p[4]!, g, flag, c, iff, binary, impl, d, rate]
  mkAppM ``Pass.loopByRate #[c, iff, binary, impl, rate]

private def loop (t : Test) (body : Result) (guard src : Expr) : M Result := do
  profileitM Exception "QuoteProgram.loop" (← getOptions) do
    if let (.simple cond, .stable c) := (t,body) then
      return .stable (← applyCompiledLoop cond c)
    let impl ← promotePass body
    let some rate := body.rate? | do
      let (bound,direct,staged,_) ← loopBound guard src
      match t with
      | .simple cond => return .grows (← applySimpleLoop direct cond impl bound) none
      | .read check g flag iff binary =>
        let c ← promotePass check
        return .grows (← applyStagedLoop staged c g flag iff binary impl bound) none
    let d := (← inferType rate).appArg!
    let linear := some (← mkAppM ``Envelope.Rate.linear #[d])
    match t with
    | .simple cond => return .grows (← applyRateLoop cond impl d rate) linear
    | .read (.stable c) g flag iff _ =>
      return .grows (← applyPassLoopBy c g flag iff impl d rate) linear
    | .read (.grows c _) g flag iff binary =>
      return .grows (← applyPassLoopByRate c g flag iff binary impl d rate) none

private def blockCount (A : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Layout) A)
  return mkApp2 (mkConst ``Layout.count) A inst

private def allocate (c : Context) (len init : Expr) : M Result := do
  profileitM Exception "QuoteProgram.allocate" (← getOptions) do
    let n ← scalar c (mkApp len c.arg)
    let v ← scalar c (mkApp init c.arg)
    let count ← blockCount c.A
    let some blocks ← getNatValue? (← reduce count) | throwError "unknown array count in {c.A}"
    let space ← requireAtLeast blocks (← mkAppM ``LE.le #[count,c.limit])
    if let (.stable f, .stable g) := (n,v) then
      return .stable (← mkAppM ``Compiled.allocate #[f,g,space])
    let f ← n.promote ``Scalar.value
    let g ← v.promote ``Scalar.value
    return .grows (← mkAppM ``Pass.allocate #[f,g,space])
      (← Result.combineRate ``Envelope.Rate.join n v)

private def applyLocalArray (rule : Name) (len init n v body same space : Expr) : MetaM Expr := do
  let ty ← inferType body
  let parsed :=
    if ty.isAppOfArity ``Pass 6 then
      let p := ty.getAppArgs
      some (p[0]!, p[1]!, p[4]!, p[5]!)
    else
      (unpackCompiled ty).map fun (A, B, _, _, p, lim) => (A, B, p, lim)
  if let some (AL, BL, p, lim) := parsed then
    if AL.isAppOfArity ``Prod 2 && BL.isAppOfArity ``Prod 2 then
      let A := AL.appFn!.appArg!
      let B := BL.appFn!.appArg!
      let instA ← synthInstance (mkApp (mkConst ``Layout) A)
      let instB ← synthInstance (mkApp (mkConst ``Layout) B)
      return mkAppN (mkConst rule)
        #[A, B, instA, instB, lim, len, init, p, n, v, body, same, space]
  mkAppM rule #[n, v, body, same, space]

private def applyScope (rule : Name) (body same : Expr) : MetaM Expr := do
  let ty ← inferType body
  let parsed :=
    if ty.isAppOfArity ``Pass 6 then
      let p := ty.getAppArgs
      some (p[0]!, p[1]!, p[2]!, p[4]!, p[5]!)
    else
      (unpackCompiled ty).map fun (A, B, instA, _, p, lim) => (A, B, instA, p, lim)
  if let some (A, BC, instA, q, lim) := parsed then
    if BC.isAppOfArity ``Prod 2 then
      let B := BC.appFn!.appArg!
      let C := BC.appArg!
      let instB ← synthInstance (mkApp (mkConst ``Layout) B)
      let instC ← synthInstance (mkApp (mkConst ``Layout) C)
      return mkAppN (mkConst rule) #[A, B, C, instA, instB, instC, lim, q, body, same]
  mkAppM rule #[body, same]

private def localArray (c : Context) (B len init : Expr) (body : Result) : M Result := do
  let n ← (← scalar c (mkApp len c.arg)).stableAt len
  let v ← (← scalar c (mkApp init c.arg)).stableAt init
  let count ← blockCount c.A
  unless ← isDefEq count (← blockCount B) do
    throwError "the local array body must preserve its caller's number of arrays"
  let some blocks ← getNatValue? (← reduce count) | throwError "unknown array count in {c.A}"
  let space ← requireAtLeast blocks (← mkAppM ``LE.le #[count,c.limit])
  let same ← mkEqRefl count
  match body with
  | .stable h => return .stable (← applyLocalArray ``Compiled.localArray len init n v h same space)
  | .grows h r => return .grows (← applyLocalArray ``Pass.localArray len init n v h same space) r

-- The expansion already fixes both kernels. Re-inferring the intermediate
-- one by higher-order unification compares all lifted branch functions
-- repeatedly. Supply the indices directly and let Lean check the application.
private def applyExpansion (rule : Name) (impl h : Expr) : MetaM Expr := do
  let target ← inferType h
  let plan ← inferType impl
  unless target.isAppOfArity ``Engine.Kernel.Expansion 5 &&
      (plan.isAppOfArity ``Compiled 6 || plan.isAppOfArity ``Pass 6) do
    return ← mkAppM rule #[impl, h]
  let p := plan.getAppArgs
  let e := target.getAppArgs
  return mkAppN (mkConst rule) #[p[0]!,p[1]!,p[2]!,p[3]!,p[5]!,e[2]!,e[3]!,e[4]!,impl,h]

private def expanded (impl : Result) (h : Expr) : M Result := do
  match impl with
  | .stable c => return .stable (← applyExpansion ``Compiled.expand c h)
  | .grows c r =>
    let factor := (← inferType h).appArg!
    let rate ← r.mapM (fun proof => mkAppM ``Envelope.Rate.scale #[proof,factor])
    return .grows (← applyExpansion ``Pass.expand c h) rate

private def withLayouts (src A B : Expr) (build : M Result) : M Result := do
  let mut n := max (layoutNodes A) (layoutNodes B)
  if src.isAppOf ``Engine.Kernel.thenDo then
    -- Intermediate values need not have the same type as either endpoint.
    let middle ← shape src.getAppArgs[1]!
    n := max n (layoutNodes middle)
  withLayoutSize n build

partial def program (registry : Rules) (limit p : Expr) (path : List Expr := []) : M Result := do
  profileitM Exception "QuoteProgram.program" (← getOptions) do
    let src ← expose p (controls ++ registry.toList.map Prod.fst)
    if let some key := src.getAppFn.constName? then
      if let some entries := registry.find? key then
        if path.contains src then throwError "cyclic expansion of {src}"
        let h ← nextExpansion registry src entries
        let q := (← inferType h).appFn!.appArg!
        return ← expanded (← program registry limit q (src :: path)) h
    let lower := fun part => program registry limit part (src :: path)
    let ty ← whnf (← inferType p)
    unless ty.isAppOf ``Engine.Kernel do throwError "expected a Kernel, got {ty}"
    let A ← shape ty.appFn!.appArg!
    let B ← shape ty.appArg!
    withLayouts src A B do
      if let some h ← Branches.reduce? src then
        return ← expanded (← lower (← inferType h).appFn!.appArg!) h
      if src.isAppOf ``Engine.Kernel.act then
        if let some h ← expandAction? src.appArg! then
          return ← expanded (← lower (← inferType h).appFn!.appArg!) h
      if src.isAppOf ``Engine.Kernel.thenDo then
        let left ← lower src.appFn!.appArg!
        let right ← lower src.appArg!
        if let (.stable a, .stable b) := (left, right) then
          return .stable (← applyCodeThenDo a b)
        let a ← promotePass left
        let b ← promotePass right
        return .grows (← applyPassThenDo a b)
          (← Result.combineRate ``Envelope.Rate.thenDo left right)
      if src.isAppOf ``Engine.Kernel.scope then
        let count ← blockCount A
        unless ← isDefEq count (← blockCount B) do
          throwError "a private scope must retain all of its caller's arrays"
        let same ← mkEqRefl count
        match ← lower src.appArg! with
        | .stable body => return .stable (← applyScope ``Compiled.scope body same)
        | .grows body r => return .grows (← applyScope ``Pass.scope body same) r
      if src.isAppOf ``Engine.Kernel.allocateRows then
        let R ← shape src.appFn!.appFn!.appArg!
        let len := src.appArg!
        if R.isConstOf ``Nat then
          let init ← withLocalDeclD `ignored A fun x => mkLambdaFVars #[x] (mkNatLit 0)
          return ← lower (← mkAppM ``Engine.Kernel.allocate #[len,init])
        let a ← View.ofType A
        let b ← View.ofType B
        let (l,eq) ← a.transport len pure
        let zero ← mkAppOptM ``Inhabited.default #[some R,none]
        let h ← mkAppM ``Row.allocate_recode #[R,← a.forward,len,l,eq,← mkEqRefl zero]
        let impl ← lower (← inferType h).appArg!
        let logical ← a.implement b h impl
        return ← expanded logical (← mkAppM ``Row.allocate_expand #[R,len])
      if src.isAppOf ``Engine.Kernel.act || src.isAppOf ``Engine.Kernel.loop ||
          src.isAppOf ``Engine.Kernel.branch || src.isAppOf ``Engine.Kernel.allocate then
        let a ← View.ofType A
        let b ← View.ofType B
        if !(a.plain? && b.plain?) then
          if let some h ← View.reprice? src then
            return ← expanded (← lower (← inferType h).appFn!.appArg!) h
          let recode ← View.region src
          let q := (← inferType recode).appArg!
          return ← a.implement b recode (← lower q)
      withLocalDeclD `state A fun x => do
        let c : Context := ⟨A,x,limit⟩
        if src.isAppOf ``Engine.Kernel.act then return ← action c (mkApp src.appArg! x)
        if src.isAppOf ``Engine.Kernel.loop then
          let t ← test c src.appFn!.appArg!
          return ← loop t (← lower src.appArg!) src.appFn!.appArg! src.appArg!
        if src.isAppOf ``Engine.Kernel.branch then
          let t ← test c src.appFn!.appFn!.appArg!
          return ← branch t (← lower src.appFn!.appArg!) (← lower src.appArg!)
        if src.isAppOf ``Engine.Kernel.allocate then
          return ← allocate c src.appFn!.appArg! src.appArg!
        if src.isAppOf ``Engine.Kernel.localArray then
          return ← localArray c B src.appFn!.appFn!.appArg! src.appFn!.appArg!
            (← lower src.appArg!)
        throwError "no lowering for the kernel {p}"

/-- The quotation is an implementation of exactly the stated kernel.
Elaboration of the final theorem checks that identity independently. -/
def compile (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.compile" (← getOptions) do
    let registry ← rules
    let impl ← withLimit fun lim => do (← program registry lim p).promote ``Compiled.toPass
    let ty ← inferType impl
    unless ty.isAppOf ``Pass do throwError "expected a compiled kernel, found {ty}"
    unless ← isDefEq ty.appFn!.appArg! p do
      throwError "the inferred implementation {ty} does not compute {p}"
    profileitM Exception "check impl" (← getOptions) (check impl)
    return impl

private theorem stateCost {A B : Type} {p : Engine.Kernel A B} {goal : A → B → Prop}
    (cost : A → Nat) (h : p.Solves goal cost) : p.Solves goal cost := h

private partial def output (c : Context) (value : Expr) : M Expr := do
  profileitM Exception "QuoteProgram.output" (← getOptions) do
    let t ← expose value (``List.take :: primitives)
    if t.isAppOf ``List.take then
      let drop ← expose t.appArg! [``List.drop]
      let len ← expose t.appFn!.appArg! primitives
      if drop.isAppOf ``List.drop && (len.isAppOf ``HSub.hSub || len.isAppOf ``Nat.sub) then
        let lo := drop.appFn!.appArg!
        let hi := len.appFn!.appArg!
        if ← isDefEq lo len.appArg! then
          let start ← (← scalar c lo).stableAt lo
          let stop ← (← scalar c hi).stableAt hi
          let array ← field c drop.appArg!
          let R ← shape (← shape (← inferType drop.appArg!)).appArg!
          if R.isAppOf ``Prod then
            let width ← mkAppOptM ``Layout.width #[some R, none]
            let some n ← getNatValue? (← reduce width)
              | throwError "unknown record width for {R}"
            let prop ← mkAppM ``LE.le #[width, mkApp (mkConst ``Nat.succ) c.limit]
            let size ← requireAtLeast n prop
            return ← mkAppM ``Output.sliceRows #[start, stop, array, size]
          return ← mkAppM ``Output.slice #[start, stop, array]
    if t == c.arg || (part? t).isSome then return ← mkAppM ``Field.output #[← field c t]
    if t.isAppOf ``Prod.mk then
      return ← mkAppM ``Output.pair #[← output c t.appFn!.appArg!, ← output c t.appArg!]
    mkAppM ``Scalar.output #[← (← scalar c t).stableAt t]

private def mobileProbe (c : Context) (g : Expr) : M Relocation.Plan := do
  match ← test c g with
  | .simple t =>
    let gt ← inferType t
    if gt.isAppOfArity ``Guard 3 then
      let ga := gt.getAppArgs
      if ga[2]!.isAppOfArity ``ready 3 then
        let ra := ga[2]!.getAppArgs
        let p := mkAppN (mkConst ``Mobile.Probe.simple) #[ga[0]!, ra[1]!, ra[2]!, ga[1]!, t]
        return ⟨p, some (mkConst ``Envelope.Rate.stable)⟩
    return ⟨← mkAppM ``Mobile.Probe.simple #[t],some (mkConst ``Envelope.Rate.stable)⟩
  | .read check g' flag iff binary =>
    let p ← promotePass check
    let pt ← inferType p
    if pt.isAppOfArity ``Pass 6 then
      let pa := pt.getAppArgs
      let pr := mkAppN (mkConst ``Mobile.Probe.read) #[pa[0]!, pa[2]!, pa[5]!, g', flag, p, iff, binary]
      return ⟨pr, check.rate?⟩
    return ⟨← mkAppM ``Mobile.Probe.read #[p,iff,binary],check.rate?⟩

private def mobileBound (g p : Expr) : MetaM (Name × Expr) := do
  let (h,_,_,rule) ← loopBound g p
  return (rule,h)

private def finalMap (p f proof : Expr) (domain : Option Expr) : MetaM Expr := do
  stage "project final state"
  let registry ← rules
  let B ← shape (← whnf (← inferType p)).appArg!
  withLimit fun lim => do
    let moving := Relocation.needed p
    let impl ← if moving then
        pure (← Relocation.program (program registry lim ·) mobileProbe mobileBound lim p).proof
      else (← program registry lim p).promote ``Compiled.toPass
    stage "realize output"
    withLocalDeclD `finalState B fun x => do
      let ctx : Context := ⟨B, x, lim⟩
      let value := mkApp f x
      let initial ← get
      let direct ← (observing? ((output ctx value).run initial) : MetaM _)
      if let some (w,needs) := direct then
        set needs
        if let some d := domain then
          let rule := if moving then ``Mobile.mapDomainCertificate else ``Pass.mapDomainCertificate
          return ← certify rule proof #[impl,d,w,proof]
        let rule := if moving then ``Mobile.mapCertificate else ``Pass.mapCertificate
        return ← certify rule proof #[impl,w,proof]
      let state ← mkAppM ``Prod.mk #[x,value]
      let last ← mkAppM ``Engine.Kernel.act #[← mkLambdaFVars #[x] state]
      let finish ← (← program registry lim last).promote ``Compiled.toPass
      let all ← if moving then
          mkAppM ``Mobile.thenDo #[impl,← mkAppM ``Mobile.lift #[finish]]
        else mkAppM ``Pass.thenDo #[impl,finish]
      if let some d := domain then
        let rule := if moving then ``Mobile.returningDomain else ``Pass.returningDomain
        return ← certify rule proof #[d,proof,all]
      certify (if moving then ``Mobile.returning else ``Pass.returning) proof #[proof,all]

private def presentView (view proof cost : Expr) (domain : Option Expr) : MetaM Expr := do
  let type ← inferType view
  let factor := type.appArg!
  let impl := type.appFn!.appArg!
  let f := type.appFn!.appFn!.appFn!.appArg!
  let wrap := if domain.isSome then ``domainReturn else ``Engine.Kernel.Projection.returning
  let observed ← mkAppM wrap #[view,proof]
  let cert ← finalMap impl f observed domain
  match domain with
  | some d => mkAppM ``domainAbsorb #[d,cost,factor,cert]
  | none => mkAppM ``absorb #[cost,factor,cert]

private def directSolution (h p shown : Expr) (domain : Option Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.directSolution" (← getOptions) do
    if let some view ← terminal p then return ← presentView view h shown domain
    let src ← expose p controls
    if src.isAppOf ``Engine.Kernel.act then
      let view ← mkAppM ``Engine.Kernel.Projection.release #[src.appArg!]
      if let some cert ← observing? (presentView view h shown domain) then return cert
    let impl ← compile p
    if let some d := domain then return ← certify ``Pass.domainCertificate h #[impl,d,h]
    certify ``Pass.certificate h #[impl,h]

/-- Keep the direct pass for storage-preserving code. When a component
needs a different view, plan the private state across the entire region.
Domain encodings affect only the public input and output certificates. -/
private def lowerSolution (proof p cost : Expr) (domain : Option Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.lowerSolution" (← getOptions) do
    let shown ← publicTime cost
    let h ← mkAppM (if domain.isSome then ``domainCost else ``stateCost) #[shown,proof]
    let saved ← saveState
    stage "direct"
    try directSolution h p shown domain
    catch directError =>
      failureDetail "direct" directError
      stage "storage projection"
      saved.restore
      -- The last observation may consume several independently represented
      -- fields. Keep it at the boundary while placing the producer.
      let prior ← terminal p
      if let some other ← alternativeTerminal p prior then
        stage "separate output"
        if let some cert ← observing? (presentView other h shown domain) then return cert
      if let some view := prior then
        let impl := (← inferType view).appFn!.appArg!
        if let some inner ← attempt? "producer storage" (Storage.plan impl) then
          let both ← mkAppM ``Engine.Kernel.Projection.trans #[view,inner]
          if let some cert ← attempt? "producer view" (presentView both h shown domain) then
            return cert
      let some view ← attempt? "whole storage" (Storage.plan p) | throw directError
      presentView view h shown domain

private def plainSolution (proof : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType proof)
  if ty.isAppOf ``Engine.Kernel.SolvesOn then
    return ← lowerSolution proof ty.appFn!.appFn!.appFn!.appArg! ty.appArg!
      (some ty.appFn!.appFn!.appArg!)
  lowerSolution proof ty.appFn!.appFn!.appArg! ty.appArg! none

private def withReserve (proof : Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.withReserve" (← getOptions) do
    let saved ← saveState
    stage "ordinary bounds"
    try plainSolution proof
    catch e =>
      stage "reserved bounds"
      saved.restore
      -- Normalize the same mathematical estimate before using it to
      -- reserve storage. The length of an explicit batch, for example,
      -- is known without materializing that batch in the initial state.
      let ty ← inferType proof
      let law := if ty.isAppOf ``Engine.Kernel.SolvesOn then ``domainCost else ``stateCost
      let priced ← mkAppM law #[← publicTime ty.appArg!, proof]
      let checkpoint ← saveState
      -- A service can provision storage from its operation contract
      -- even when its total charge depends on all the replies. Try
      -- that local proof before searching for a global reservation.
      let tryReserve := fun (_ : Unit) => do
        let some h ← Buffers.lower? priced plainSolution | throw e
        return h
      try
        stage "service bounds"
        if let some h ← Buffers.measured? priced plainSolution then return h
      catch serviceError =>
        failureDetail "service" serviceError
        checkpoint.restore
        let some h ← observing? (tryReserve ()) | throw serviceError
        return h
      tryReserve ()

private def lower (proof : Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.lower" (← getOptions) do
    let ty ← instantiateMVars (← inferType proof)
    let on := ty.isAppOf ``Engine.Kernel.SolvesOn
    let k := if on then ty.appFn! else ty
    let p := k.appFn!.appFn!.appArg!
    -- Variant fields cannot be used as raw rows. Avoid searching for a
    -- layout of the unencoded intermediate tables before converting them.
    let needsCells := p.find? fun e => e.isAppOfArity ``List 1 &&
      (e.appArg!.find? fun t => t.isConstOf ``Bool || t.isConstOf ``Sum ||
        t.isConstOf ``Option || t.isConstOf ``Unit).isSome
    let encode := fun (_ : Unit) => do
      stage "encode fields"
      Packing.lower? p proof (← publicTime ty.appArg!) on withReserve
    if needsCells.isSome then
      let saved ← saveState
      try
        if let some h ← encode () then return h
      catch e =>
        failureDetail "encode fields" e
        saved.restore
        let some h ← attempt? "ordinary layout" (withReserve proof) | throw e
        return h
      return ← withReserve proof
    let saved ← saveState
    try withReserve proof
    catch e =>
      saved.restore
      let some h ← encode () | throw e
      return h

private def implement (proof : Expr) (next : Expr → MetaM Expr) : MetaM Expr := do
  if let some cert ← Calls.resolve? proof next then return cert
  next proof

private def prepared (proof : Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.prepared" (← getOptions) do
    -- For an input with a registered presentation, plan calls on
    -- its observations. Trying to implement a logical nested collection
    -- or tag as a raw array first can lose those observations entirely.
    let ty ← instantiateMVars (← inferType proof)
    let on := ty.isAppOf ``Engine.Kernel.SolvesOn
    let p := (if on then ty.appFn! else ty).appFn!.appFn!.appArg!
    let kty ← whnf (← inferType p)
    let a ← Packing.ofType kty.appFn!.appArg!
    -- Provisioning a service introduces an auxiliary trial of the
    -- operation. Represent private fields before adding that trial,
    -- while the source and target operations still have a shared shape.
    let p' ← expose p (``Engine.Kernel.serve :: controls)
    let preferView := p'.isAppOf ``Engine.Kernel.serve ||
      Packing.variant a.domain || (← Packing.presented a.domain)
    let throughView := fun (_ : Unit) => do
      stage "represent input and local fields"
      Packing.lower? p proof (← publicTime ty.appArg!) on (fun h => do
        stage "implement represented calls"
        implement h withReserve)
    -- The represented route and the direct route meet at withReserve.
    -- Reconsider representation only when call expansion changes the
    -- kernel. Otherwise lower would re-run the identical failed route.
    let unrepresented := fun (_ : Unit) => do
      if let some result ← Calls.resolve? proof lower then return result
      withReserve proof
    let saved ← saveState
    if preferView then
      try
        if let some result ← throughView () then return result
      catch ex =>
        failureDetail "represent input and local fields" ex
        saved.restore
        -- A function plan can itself realize operations on the public
        -- input, before any remaining state is represented.
        let some result ← observing? (unrepresented ()) | throw ex
        return result
      saved.restore
      return ← unrepresented ()
    try
      if let some result ← Calls.resolve? proof lower then return result
    catch original =>
      saved.restore
      let some result ← throughView () | throw original
      return result
    lower proof

private def solution (proof : Expr) : MetaM Expr := do
  profileitM Exception "QuoteProgram.solution" (← getOptions) do
    let ty ← inferType proof
    let p := (if ty.isAppOf ``Engine.Kernel.SolvesOn then ty.appFn! else ty).appFn!.appFn!.appArg!
    let k ← whnf (← inferType p)
    Portable.withCodecs k.appFn!.appArg! k.appArg! do
      if let some cert ← Calls.resolve? proof prepared true then return cert
      prepared proof

@[certificate_compiler Engine.Kernel.Solves]
def certificate : Frontend := solution

@[certificate_compiler Engine.Kernel.SolvesOn]
def certificateOn : Frontend := solution

end MachineKit.Control.Quote
