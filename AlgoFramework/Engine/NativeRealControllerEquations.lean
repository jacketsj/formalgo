import Engine.NativeRealControllerPlan

/-! Produce checked source equations for the scalar controller. Static
parameters are kept by a compositional register preservation proof; the
two mutable registers project to the source pair. The bounded loop lemma
then transfers the original source iteration through this projection. -/

namespace Engine.NativeReal.ControllerQuote
open Lean Meta

private def reflEq (a b : E) : MetaM E := do
  unless ← withTransparency .all (isDefEq a b) do
    throwError "controller source equality failed\n{a}\n{b}"
  mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b)

private def transEq (a b : E) : MetaM E := do
  withTransparency .all (mkEqTrans a b)

private def paramRead (a : Allocation) (s : E) (i : Nat) : MetaM E := do
  mkAppM ``Registers.paramsValue #[s, ← a.finite i]

private def registerType (a : Allocation) : E :=
  mkApp (mkConst ``Registers) (mkNatLit a.params)

private def andType (ps : List E) : MetaM E :=
  ps.foldrM (fun p q => mkAppM ``And #[p, q]) (mkConst ``True)

private def andProof (ps : List E) : MetaM E :=
  ps.foldrM (fun p q => mkAppM ``And.intro #[p, q]) (mkConst ``True.intro)

private def invariant (a : Allocation) (fields : Fields) : MetaM E :=
  withLocalDeclD `registers (registerType a) fun s => do
    let ps ← fields.params.toList.zipIdx.mapM fun (v, i) => do
      mkEq (← paramRead a s (staticBase + i)) v
    mkLambdaFVars #[s] (← andType ps)

private def conjuncts (h : E) (n : Nat) : MetaM (Array E) := do
  let mut rest := h
  let mut result := #[]
  for _ in [:n] do
    result := result.push (← mkAppM ``And.left #[rest])
    rest ← mkAppM ``And.right #[rest]
  return result

private def pairView (a : Allocation) : MetaM E :=
  withLocalDeclD `registers (registerType a) fun s => do
    let pair ← mkAppM ``Prod.mk #[← paramRead a s 0, ← paramRead a s 1]
    mkLambdaFVars #[s] pair

private def foldValue (f : FoldShape) : MetaM E := mkAppM ``List.foldr #[f.step, f.seed, f.order]

/-- Substitute preserved register values for the exact input-field expressions
which the reifier selected. The syntax-directed substitutions are subsequently
checked by equality of the resulting mathematical term with the action run. -/
private def replaceFields (fields : Fields) (reads : Array E) (e : E) : E :=
  e.replace fun t => (fields.params.idxOf? t).map fun i => reads[i]!

/-- Reconstruct the original source expression using the preserved-field
equations, one congruence at a time. -/
private def restoreFields (e : E) (eqs : Array E) : MetaM E := do
  let mut current := e
  let mut proof ← mkEqRefl e
  for h in eqs do
    let ty ← inferType h
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    let f ← withLocalDeclD `field (← inferType lhs) fun v => do
      mkLambdaFVars #[v] (current.replace fun t => if t == lhs then some v else none)
    let step ← mkCongrArg f h
    proof ← transEq proof step
    current := (mkApp f rhs).headBeta
  return proof

private def initialInvariant (p : CompiledPlan) (fields : Fields) (data initial : E) : MetaM E := do
  let before ← mkAppM ``Action.run #[p.pre.term, data, initial]
  let mut proofs := #[]
  for i in [:fields.params.size] do
    let hp ← p.pre.preserves (staticBase + i)
    let hi ← p.init.preserves (staticBase + i)
    let step ← transEq (mkApp2 hi data before) (mkApp2 hp data initial)
    let last ← reflEq (← paramRead p.allocation initial (staticBase + i)) fields.params[i]!
    proofs := proofs.push (← transEq step last)
  andProof proofs.toList

private def stepInvariant (p : CompiledPlan) (fields : Fields) (data inv : E) : MetaM E := do
  withLocalDeclD `registers (registerType p.allocation) fun s => do
    withLocalDeclD `invariant (mkApp inv s) fun h => do
      let old ← conjuncts h fields.params.size
      let mut proofs := #[]
      for i in [:fields.params.size] do
        let k ← p.allocation.finite (staticBase + i)
        let neq ← mkDecideProof (← mkAppM ``Ne #[k, p.counter])
        let hp ← p.body.preserves (staticBase + i)
        let he ← mkAppOptM ``Action.countdown_preserves
          #[some p.allocation.layout, some p.body.term, some p.counter, some k,
            some neq, some hp, some data, some s]
        proofs := proofs.push (← transEq he old[i]!)
      mkLambdaFVars #[s, h] (← andProof proofs.toList)

private def stepAgreement (source : E) (shape : Shape) (p : CompiledPlan)
    (fields : Fields) (data inv project : E) : MetaM E := do
  withLocalDeclD `registers (registerType p.allocation) fun s => do
    withLocalDeclD `invariant (mkApp inv s) fun h => do
      let eqs ← conjuncts h fields.params.size
      let reads ← (List.range fields.params.size).toArray.mapM fun i =>
        paramRead p.allocation s (staticBase + i)
      let expected := (mkApp shape.step (mkApp project s)).headBeta
      let compare ← compareShape source expected
      let lhs := replaceFields fields reads (← foldValue compare.fold)
      let rhs := replaceFields fields reads compare.threshold
      let yes := replaceFields fields reads compare.yes
      let no := replaceFields fields reads compare.no
      let conditional ← mkAppM ``compare_if #[lhs, rhs, yes, no]
      let chosen ← mkAppM ``Action.countdown_choose
        #[p.bodyPre.term, p.bodyTest, p.positive.term, p.negative.term,
          p.counter, data, s, project]
      let first ← transEq chosen conditional
      let restored ← restoreFields (← inferType conditional).appArg! eqs
      let combined ← transEq first restored
      let step ← mkAppM ``Action.countdownStep #[p.body.term, p.counter, data, s]
      let eq ← mkEq (mkApp project step) expected
      let actual ← inferType combined
      unless ← withTransparency .all (isDefEq actual eq) do
        throwError "controller iteration step disagrees with source\n{actual}\n{eq}"
      mkLambdaFVars #[s, h] (← mkExpectedTypeHint combined eq)

private def resultView (shape : Shape) : MetaM E := do
  withLocalDeclD `pair (← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]) fun v => do
    let part ← mkAppM (if shape.projectRight then ``Prod.snd else ``Prod.fst) #[v]
    mkLambdaFVars #[v] part

private def resultAgreement (p : CompiledPlan) (data inv project result : E) : MetaM E := do
  withLocalDeclD `registers (registerType p.allocation) fun s => do
    withLocalDeclD `invariant (mkApp inv s) fun h => do
      let run ← mkAppM ``Action.run #[p.after.term, data, s]
      let output ← mkAppM ``Registers.acc #[run]
      mkLambdaFVars #[s, h] (← reflEq output (mkApp result (mkApp project s)))

/-- Prove the complete scalar result equation. The actual generated action
may contain machine branches and mutable state, but its observable result
agrees with the original source branch and natural iteration. -/
def scalarAgreement (source : E) (shape : Shape) (p : CompiledPlan) (fields : Fields)
    (data : E) : MetaM E := do
  let initial ← mkAppM ``FoldLayout.initialRegisters #[p.allocation.layout, data]
  let inv ← invariant p.allocation fields
  let project ← pairView p.allocation
  let result ← resultView shape
  let hi ← initialInvariant p fields data initial
  let hsi ← stepInvariant p fields data inv
  let hs ← stepAgreement source shape p fields data inv project
  let hr ← resultAgreement p data inv project result
  let equation ← mkAppM ``Action.conditionalIteration_result
    #[p.pre.term, p.test, p.init.term, p.body.term, p.after.term, p.early.term,
      p.counter, p.protect, data, initial, project, shape.step, result, inv, hi, hsi, hs, hr]
  let n ← realNat shape.count
  let floor ← mkAppM ``Nat.floor #[n]
  let lateFloor := mkApp result (← mkAppM ``Nat.iterate #[shape.step, floor, shape.initialPair])
  let comparison ← mkAppM ``compare_if
    #[← foldValue shape.outer.fold, shape.outer.threshold, shape.outer.yes, lateFloor]
  let first ← transEq equation comparison
  let floorEq ← mkAppOptM ``Nat.floor_natCast
    #[some (mkConst ``Real), none, none, none, none, some shape.count]
  let rhs ← withLocalDeclD `count (mkConst ``Nat) fun k => do
    let late := mkApp result (← mkAppM ``Nat.iterate #[shape.step, k, shape.initialPair])
    let c ← mkAppM ``compare_if
      #[← foldValue shape.outer.fold, shape.outer.threshold, shape.outer.yes, late]
    mkLambdaFVars #[k] (← inferType c).appArg!
  transEq first (← mkCongrArg rhs floorEq)

end Engine.NativeReal.ControllerQuote
