import MachineKit.QuoteValue

/-! Closure conversion for traversals. Capture only the values that the
step actually uses. In particular, projecting a scalar from a caller
does not duplicate all of its storage. The resulting function is checked
against the original theorem when an Algorithm is attached. -/
namespace MachineKit.Control.Quote
open Lean Meta

private partial def fieldOf (env : Environment) (x t : Expr) : Bool :=
  if t == x then true
  else if let .proj _ _ owner := t then fieldOf env x owner
  else if let some name := t.getAppFn.constName? then
    if let some info := env.getProjectionFnInfo? name then
      t.getAppNumArgs == info.numParams + 1 && fieldOf env x t.appArg!
    else false
  else false

private partial def captures (env : Environment) (x t : Expr)
    (found : Array Expr) : Array Expr := Id.run do
  if !t.containsFVar x.fvarId! then return found
  if !t.hasLooseBVars && (fieldOf env x t || t.isAppOfArity ``List.length 2 ||
      t.isAppOfArity ``List.headD 3 || t.isAppOfArity ``List.getLastD 3 ||
      t.isAppOfArity ``List.tail 2 || t.isAppOfArity ``List.dropLast 2) then
    return if found.contains t then found else found.push t
  return match t with
  | .app f a => captures env x a (captures env x f found)
  | .lam _ ty b _ | .forallE _ ty b _ => captures env x b (captures env x ty found)
  | .letE _ ty v b _ => captures env x b (captures env x v (captures env x ty found))
  | .mdata _ b | .proj _ _ b => captures env x b found
  | _ => found

/-- The parameter precedes the original binders of the source step.
Packing is a pure rearrangement of caller fields. -/
def capture (x update : Expr) : MetaM (Expr × Expr) := do
  -- A closure may pass a whole record to one function and read a
  -- projection of it elsewhere. Keep the enclosing value once. The
  -- replacement walk reconstructs each nested projection from it.
  let env ← getEnv
  let all := captures env x update #[]
  let fields := all.filter fun part => !(all.any fun owner =>
    part != owner && fieldOf env x owner &&
      (part.find? fun e => e == owner).isSome)
  if fields.isEmpty then throwError "no parameter to capture in {update}"
  let mut env := fields.back!
  for e in fields.pop.reverse do env ← mkAppM ``Prod.mk #[e,env]
  withLocalDeclD `parameter (← inferType env) fun p => do
    let mut values := #[]
    let mut rest := p
    for _ in fields.pop do
      values := values.push (← mkAppM ``Prod.fst #[rest])
      rest ← mkAppM ``Prod.snd #[rest]
    values := values.push rest
    let result := update.replace fun e =>
      if let some i := fields.idxOf? e then some values[i]! else none
    if result.containsFVar x.fvarId! then throwError "uncaptured value in {result}"
    let closed ← mkLambdaFVars #[p] result
    unless ← isDefEq (mkApp closed env) update do
      throwError "closure conversion changed {update}"
    return (closed,env)

end MachineKit.Control.Quote
