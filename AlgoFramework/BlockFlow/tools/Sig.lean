import Lean

/-!
Print a signature line for every public declaration of a built module.

Usage (repository root): `lake env lean --run AlgoFramework/BlockFlow/tools/Sig.lean <Module>`

The release audit uses `--hashes <Modules...>` and `--axioms <Modules...>`
in separate processes. These modes mark each module with a two-field header.
Keep the default import environment for proof erasure. Loading extensions
accelerates transitive axiom collection but can change proof erasure.

Each line is tab-separated:
`name  kind  typeHash  valueHash  axioms`
* `typeHash` hashes the elaborated type.
* `valueHash` hashes the value for definitions, abbreviations, instances,
  structures and inductives (they are frozen entirely) and is `-` for theorems.
* `axioms` lists the transitive axioms, comma separated, for theorems and definitions.

`sorry` shows up as `sorryAx` and `native_decide` as `Lean.ofReduceBool`.
-/

open Lean

def kindAndValue (ci : ConstantInfo) : String × Option Expr :=
  match ci with
  | .thmInfo _ => ("theorem", none)
  | .defnInfo d => ("def", some d.value)
  | .axiomInfo _ => ("axiom", none)
  | .opaqueInfo o => ("opaque", some o.value)
  | .inductInfo i => ("inductive", some (mkNatLit (i.ctors.length + i.numParams * 1000)))
  | .ctorInfo _ => ("ctor", none)
  | .recInfo _ => ("rec", none)
  | .quotInfo _ => ("quot", none)

/-- Replace every proof subterm by a fixed placeholder, so a definition's frozen hash covers
only its computational content (proof fields may be filled in later). -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if (← Meta.isProof t) then return .done (mkConst ``True.intro) else return .continue)

def emitModule (env : Environment) (idx : ModuleIdx) (hashes axioms : Bool) : IO Unit := do
  let data := env.header.moduleData[idx.toNat]!
  for ci in data.constants do
    let n := ci.name
    if n.isInternalDetail || n.isImplementationDetail then continue
    let (kind, val?) := kindAndValue ci
    if kind == "rec" then continue
    let th := toString ci.type.hash
    let vh ← match (if hashes then val? else none) with
      | some v =>
        if kind == "def" || kind == "opaque" then
          let erased ← try
              let (e, _) ← ((eraseProofs v).run' {} {}).toIO
                { fileName := "<sig>", fileMap := default } { env := env }
              pure e
            catch _ => pure v
          pure (toString erased.hash)
        else pure (toString v.hash)
      | none => pure "-"
    let axs ← if axioms && (kind == "theorem" || kind == "def" || kind == "opaque") then do
        let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
          { fileName := "<sig>", fileMap := default } { env := env }
        pure (",".intercalate (axs.toList.map toString))
      else pure "-"
    IO.println s!"{n}\t{kind}\t{th}\t{vh}\t{axs}"

unsafe def main (args : List String) : IO UInt32 := do
  let hashesOnly := args.head? == some "--hashes"
  let axiomsOnly := args.head? == some "--axioms"
  let batch := hashesOnly || axiomsOnly
  let names := if batch then args.drop 1 else args.take 1
  if names.isEmpty then
    IO.eprintln "usage: Sig <Module> or Sig (--hashes|--axioms) <Modules...>"
    return 2
  let mods := names.toArray.map String.toName
  initSearchPath (← findSysroot)
  if axiomsOnly then enableInitializersExecution
  let env ← importModules (mods.map fun m => {module := m}) {} (trustLevel := 1024)
    (loadExts := axiomsOnly)
  for mod in mods do
    let some idx := env.getModuleIdx? mod | IO.eprintln s!"module {mod} not found"; return 2
    if batch then IO.println s!"module\t{mod}"
    emitModule env idx (!axiomsOnly) (!hashesOnly)
  return 0
