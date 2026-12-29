import Engine.StageBound

/-! Each build produces the full machine theorem and a corollary about the
logical input. A change in the layout does not change the corollary. -/
open Lean Elab Command

elab "stage_corollary " n:ident " using " lemmaName:ident : command => liftTermElabM do
  let raw ← resolveGlobalConstNoOverload n
  let lemmaName ← resolveGlobalConstNoOverload lemmaName
  let mut proof ← Meta.mkAppM lemmaName #[mkConst raw]
  let type ← Meta.inferType proof
  if type.isForall then
    proof := mkApp proof (← Meta.mkDecideProof type.bindingDomain!)
  let name := raw ++ `linear
  addDecl (.thmDecl {name, type := ← Meta.inferType proof, value := proof, levelParams := []})

macro "compile_stage " n:ident " from " h:term : command =>
  `(derive_machine $n from Engine.Stage.Implements.refines $h
    stage_corollary $n using Engine.Stage.linearStream_of_compiled)
