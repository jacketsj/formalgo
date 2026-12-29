import Engine.Library.StoredCase
import MachineKit.StoredShape
import Lean.Meta.Match.MatcherApp

/-! Reify ordinary expressions on mixed scalar and persistent data into
compositional stored operations. -/
namespace MachineKit.Control.Quote.Stored

open Lean Meta
open Engine
open Engine.Stored

def pairPlain {α A X B C : Type} {s : Stored α A X}
    {f : A → B} {g : A → C}
    (p : Read s (plain α B) f) (q : Read s (plain α C) g) :
    Read s (plain α (B × C)) (fun a => (f a, g a)) where
  run rows x := (p.run rows x, q.run rows x)
  ok wf h := congrArg₂ Prod.mk (p.ok wf h) (q.ok wf h)

private def writePairPlain {α A X B C : Type} {s : Stored α A X}
    {f : A → B} {g : A → C}
    (p : Write s (plain α B) f) (q : Write s (plain α C) g) :
    Write s (plain α (B × C)) (fun a => (f a, g a)) :=
  Write.comp (Write.pair p q)
    ((pairPlain (Read.fst (plain α B) (plain α C))
      (Read.snd (plain α B) (plain α C))).toWrite)

private def readIf {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {g : A → Prop} {d : DecidablePred g} {f k : A → B}
    (guard : Read s (plain α Bool) (fun a => @decide (g a) (d a)))
    (yes : Read s t f) (no : Read s t k) :
    Read s t (fun a => @ite B (g a) (d a) (f a) (k a)) where
  run rows x := if guard.run rows x then yes.run rows x else no.run rows x
  ok := by
    intro rows x a wf h
    have eq : guard.run rows x = @decide (g a) (d a) := guard.ok wf h
    letI := d a
    by_cases b : g a
    · simpa [eq, b] using yes.ok wf h
    · simpa [eq, b] using no.ok wf h

private def writeIf {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {g : A → Prop} {d : DecidablePred g} {f k : A → B}
    (guard : Read s (plain α Bool) (fun a => @decide (g a) (d a)))
    (yes : Write s t f) (no : Write s t k) :
    Write s t (fun a => @ite B (g a) (d a) (f a) (k a)) where
  run rows x := if guard.run rows x then yes.run rows x else no.run rows x
  ok := by
    intro rows x a wf h
    have eq : guard.run rows x = @decide (g a) (d a) := guard.ok wf h
    letI := d a
    by_cases b : g a
    · simpa [eq, b] using yes.ok wf h
    · simpa [eq, b] using no.ok wf h

private def readMapIf {α A X B Y C : Type} {s : Stored α A X} {t : Stored α B Y}
    {g : A → Prop} {d : DecidablePred g}
    (f : A → C → B) (l r : A → C)
    (guard : Read s (plain α Bool) (fun a => @decide (g a) (d a)))
    (yes : Read s t (fun a => f a (l a))) (no : Read s t (fun a => f a (r a))) :
    Read s t (fun a => f a (@ite C (g a) (d a) (l a) (r a))) where
  run := (readIf guard yes no).run
  ok := by
    intro rows x a wf h
    letI := d a
    have ok := (readIf guard yes no).ok wf h
    by_cases test : g a <;> simpa only [test, if_true, if_false] using ok

private def writeMapIf {α A X B Y C : Type} {s : Stored α A X} {t : Stored α B Y}
    {g : A → Prop} {d : DecidablePred g}
    (f : A → C → B) (l r : A → C)
    (guard : Read s (plain α Bool) (fun a => @decide (g a) (d a)))
    (yes : Write s t (fun a => f a (l a))) (no : Write s t (fun a => f a (r a))) :
    Write s t (fun a => f a (@ite C (g a) (d a) (l a) (r a))) where
  run := (writeIf guard yes no).run
  ok := by
    intro rows x a wf h
    letI := d a
    have ok := (writeIf guard yes no).ok wf h
    by_cases test : g a <;> simpa only [test, if_true, if_false] using ok

private def readCond {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {g : A → Bool} {f k : A → B} (guard : Read s (plain α Bool) g)
    (yes : Read s t f) (no : Read s t k) : Read s t (fun a => cond (g a) (f a) (k a)) where
  run := (Read.ite guard yes no).run
  ok := by
    intro rows x a wf h
    have ok := (Read.ite guard yes no).ok wf h
    cases he : g a <;> simpa [he] using ok

private def writeCond {α A X B Y : Type} {s : Stored α A X} {t : Stored α B Y}
    {g : A → Bool} {f k : A → B} (guard : Read s (plain α Bool) g)
    (yes : Write s t f) (no : Write s t k) : Write s t (fun a => cond (g a) (f a) (k a)) where
  run := (Write.ite guard yes no).run
  ok := by
    intro rows x a wf h
    have ok := (Write.ite guard yes no).ok wf h
    cases he : g a <;> simpa [he] using ok

private def readMatch {α A X B Y : Type} {s : Stored α A X}
    {t : Stored α B Y} {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Read s t n)
    (nodeCase : Read (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g)
    (source : A → BinaryTree α → B)
    (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a v l r, source a (.node v l r) = g (a, v, l, r)) :
    Read s t (fun a => source a (f a)) where
  run := (Read.caseTree scrutinee nilCase nodeCase).run
  ok := by
    intro rows x a wf h
    have ok := (Read.caseTree scrutinee nilCase nodeCase).ok wf h
    cases he : f a <;> simpa only [he, hn, hg] using ok

private def readMatchAt {α A X B Y : Type} [Inhabited α] {s : Stored α A X}
    {t : Stored α B Y} {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Read s t n)
    (nodeCase : Read (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g)
    (source : A → BinaryTree α → B)
    (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a v l r, source a (.node v l r) = g (a, v, l, r)) :
    Read s t (fun a => source a (f a)) where
  run := (Read.caseAt scrutinee nilCase nodeCase).run
  ok := by
    intro rows x a wf h
    have ok := (Read.caseAt scrutinee nilCase nodeCase).ok wf h
    cases he : f a <;> simpa only [he, hn, hg] using ok

private def writeMatch {α A X B Y : Type} {s : Stored α A X}
    {t : Stored α B Y} {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Write s t n)
    (nodeCase : Write (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g)
    (source : A → BinaryTree α → B)
    (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a v l r, source a (.node v l r) = g (a, v, l, r)) :
    Write s t (fun a => source a (f a)) where
  run := (Write.caseTree scrutinee nilCase nodeCase).run
  ok := by
    intro rows x a wf h
    have ok := (Write.caseTree scrutinee nilCase nodeCase).ok wf h
    cases he : f a <;> simpa only [he, hn, hg] using ok

private def writeMatchAt {α A X B Y : Type} [Inhabited α] {s : Stored α A X}
    {t : Stored α B Y} {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Write s t n)
    (nodeCase : Write (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g)
    (source : A → BinaryTree α → B)
    (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a v l r, source a (.node v l r) = g (a, v, l, r)) :
    Write s t (fun a => source a (f a)) where
  run := (Write.caseAt scrutinee nilCase nodeCase).run
  ok := by
    intro rows x a wf h
    have ok := (Write.caseAt scrutinee nilCase nodeCase).ok wf h
    cases he : f a <;> simpa only [he, hn, hg] using ok

private def hasRoot (A : Expr) : MetaM Bool := do
  return (← arenaLabel? A).isSome

/-- Products with no persistent components are ordinary values. A mixed
product retains a reference for each persistent component. -/
partial def representation (α A : Expr) : MetaM Expr := do
  let A ← whnf A
  if !(← hasRoot A) then return ← mkAppM ``Engine.Stored.plain #[α,A]
  if A.isAppOfArity ``List 1 then
    return ← mkAppM ``Engine.Stored.spine #[← headCode α A.appArg!]
  if A.isAppOfArity ``BinaryTree 1 then
    unless ← isDefEq α A.appArg! do throwError "tree label type differs from store label type"
    return ← mkAppM ``Engine.Stored.tree #[α]
  mkAppM ``Engine.Stored.prod
    #[← representation α A.appFn!.appArg!, ← representation α A.appArg!]

private def projection? (e : Expr) : Option (Bool × Expr) :=
  if e.isAppOfArity ``Prod.fst 3 then some (false,e.appArg!)
  else if e.isAppOfArity ``Prod.snd 3 then some (true,e.appArg!)
  else match e with
    | .proj ``Prod i p => some (i == 1,p)
    | _ => none

def parts (s : Expr) : MetaM (Expr × Expr × Expr) := do
  let t ← whnf (← inferType s)
  unless t.isAppOfArity ``Engine.Stored 3 do throwError "expected Stored representation, got {t}"
  let a := t.getAppArgs
  return (a[0]!,a[1]!,a[2]!)

private def op (w : Bool) (r q : Name) (args : Array Expr) : MetaM Expr :=
  mkAppM (if w then q else r) args

private def liftRead (w : Bool) (p : Expr) : MetaM Expr :=
  if w then mkAppM ``Read.toWrite #[p] else pure p

private def depends (e x : Expr) : Bool :=
  (e.find? (· == x)).isSome

private partial def packedRead (ps : Array Expr) : MetaM Expr := do
  if ps.size == 1 then return ps[0]!
  mkAppM ``pairPlain #[ps[0]!, ← packedRead (ps.extract 1 ps.size)]

private partial def packedType (ts : Array Expr) : MetaM Expr := do
  if ts.size == 1 then return ts[0]!
  mkAppM ``Prod #[ts[0]!, ← packedType (ts.extract 1 ts.size)]

private partial def unpack (p : Expr) (n : Nat) : MetaM (Array Expr) := do
  if n == 1 then return #[p]
  return #[← mkAppM ``Prod.fst #[p]] ++
    (← unpack (← mkAppM ``Prod.snd #[p]) (n-1))

partial def expose (e : Expr) : MetaM Expr := do
  let e := (← zetaReduce e.headBeta).consumeMData
  if e.isApp && e.getAppFn.consumeMData.isLambda then
    return ← expose (mkAppN e.getAppFn.consumeMData e.getAppArgs).headBeta
  if let .proj _ _ _ := e.getAppFn then
    let fn ← whnf e.getAppFn
    if fn != e.getAppFn then return ← expose (mkAppN fn e.getAppArgs).headBeta
  if let some (_,p) := projection? e then
    let v ← whnf p
    if v.isAppOfArity ``Prod.mk 4 then return ← whnf e
  return e

private partial def select (e : Expr) : MetaM Expr := do
  let e ← expose e
  if let some r ← reduceRecMatcher? e then
    if r != e then return ← select r
  return e

private def lambda (x e : Expr) : MetaM Expr := mkLambdaFVars #[x] e

/-- A suspended elimination inside an expression. Keeping the context
as a function allows a single case analysis to feed an arbitrary user
of the result, without materializing higher-order intermediate data. -/
structure Elimination where
  scrutinee : Expr
  plug : Expr → Expr
  conditional : Bool

/-- Inspect the major argument of a nested pattern match. Follow only
eliminations. Descending into arbitrary arguments would evaluate code
on branches that might never run. -/
private partial def nestedCase? (e : Expr) (seen : Std.HashSet Expr := {}) :
    MetaM (Option Elimination) := do
  let e ← expose e
  if seen.contains e then return none
  let seen := seen.insert e
  if e.isAppOfArity ``ite 5 then return some ⟨e,id,true⟩
  if let some m ← matchMatcherApp? e true then
    for i in [:m.discrs.size] do
      let d := m.discrs[i]!
      let T ← whnf (← inferType d)
      let plug := fun v => ({m with discrs := m.discrs.set! i v}).toExpr
      if T.isAppOfArity ``BinaryTree 1 then
        unless d.isAppOf ``BinaryTree.nil || d.isAppOf ``BinaryTree.node do
          return some ⟨d,plug,false⟩
      else if T.isAppOfArity ``List 1 then
        unless d.isAppOf ``List.nil || d.isAppOf ``List.cons do
          return some ⟨d,plug,false⟩
      else if let some inner ← nestedCase? d seen then
        return some { inner with plug := plug ∘ inner.plug }
    if let some out ← reduceRecMatcher? e then
      if out != e then return ← nestedCase? out seen
    return none
  if let some n := e.getAppFn.constName? then
    if let .recInfo r ← getConstInfo n then
      let i := r.getMajorIdx
      if let some d := e.getAppArgs[i]? then
        if let some inner ← nestedCase? d seen then
          return some { inner with plug := fun v => e.setArg i (inner.plug v) }
      return none
    if ← isConstructorApp e then return none
  if let some out ← unfoldDefinition? e true then
    if out != e then return ← nestedCase? out seen
  return none

/-- Find an inner conditional after the outer choices have been handled. -/
def mapChoice? (e : Expr) : MetaM (Option Elimination) := do
  if e.isAppOfArity ``ite 5 then return none
  let some m ← matchMatcherApp? e true | return none
  for i in [:m.discrs.size] do
    let some c ← nestedCase? m.discrs[i]! | continue
    if c.conditional then
      let plug := fun v => ({m with discrs := m.discrs.set! i (c.plug v)}).toExpr
      return some { c with plug }
  return none

/-- A tree matcher selected at one unknown discriminant, together with
its source equation and the two selected constructor branches. -/
structure TreeMatch where
  scrutinee : Expr
  source : Expr
  nilBody : Expr
  nilEq : Expr
  nodeEq : Expr
  nodeRep : Expr
  nodeFun : Expr

/-- Reify an elimination with an empty constructor and one constructor
carrying a nonempty tuple of fields. The same argument binder is used for
read-only expressions, allocations, recursive decisions and procedures. -/
def storedMatch? (α x e : Expr) : MetaM (Option (Name × TreeMatch)) := do
  let some _ ← matchMatcherApp? e true | return none
  let some branch ← nestedCase? e | return none
  if branch.conditional then return none
  let d := branch.scrutinee
  let DT ← whnf (← inferType d)
  let some family := DT.getAppFn.constName? | return none
  let (nilName, nodeName) ←
    if family == ``BinaryTree then pure (``BinaryTree.nil, ``BinaryTree.node)
    else if family == ``List then pure (``List.nil, ``List.cons)
    else return none
  let A ← inferType x
  let ctor := fun name => mkApp (mkConst name DT.getAppFn.constLevels!) DT.appArg!
  let nilBody ← select (branch.plug (ctor nilName))
  let source ← withLocalDeclD `scrutinee DT fun z =>
    mkLambdaFVars #[x,z] (branch.plug z)
  let hn ← mkLambdaFVars #[x] (← mkEqRefl nilBody)
  let node := ctor nodeName
  let (hg,fields) ← forallTelescope (← inferType node) fun args _ => do
    let body ← select (branch.plug (mkAppN node args))
    let hg ← mkLambdaFVars (#[x] ++ args) (← mkEqRefl body)
    return (hg, ← args.mapM inferType)
  let ctxT ← mkAppM ``Prod #[A,← packedType fields]
  let ctxS ← representation α ctxT
  let nodeFun ← withLocalDeclD `context ctxT fun c => do
    let args ← unpack (← mkAppM ``Prod.snd #[c]) fields.size
    let body ← select (branch.plug (mkAppN node args))
    let orig ← mkAppM ``Prod.fst #[c]
    mkLambdaFVars #[c] (body.replaceFVar x orig)
  return some (family,⟨d, source, nilBody, hn, hg, ctxS, nodeFun⟩)

def treeMatch? (α x e : Expr) : MetaM (Option TreeMatch) := do
  let some (family, m) ← storedMatch? α x e | return none
  return if family == ``BinaryTree then some m else none

/-- Expose a generated matcher when its discriminant is not visible
through the ordinary matcher interface. -/
def unfoldMatcher? (e : Expr) : MetaM (Option Expr) := do
  let some m ← matchMatcherApp? e true | return none
  unless ← isMatcher m.matcherName do return none
  delta? e (· == m.matcherName)


mutual

private partial def compile (w : Bool) (s x expr : Expr) : MetaM Expr := do
  let (α,A,_) ← parts s
  let e ← expose expr
  let T ← whnf (← inferType e)
  if e == x then return ← op w ``Read.id ``Write.id #[s]
  if !(← hasRoot A) && !(← hasRoot T) then
    return ← op w ``Read.pure ``Write.pure #[α, ← lambda x e]
  if let some (right,p) := projection? e then
    let P ← whnf (← inferType p)
    if P.isAppOfArity ``Prod 2 then
      let a := P.appFn!.appArg!
      let b := P.appArg!
      let q ← compile w s x p
      let proj ← if ← hasRoot P then
        op w (if right then ``Read.snd else ``Read.fst)
          (if right then ``Write.snd else ``Write.fst)
          #[← representation α a, ← representation α b]
        else
          withLocalDeclD `p P fun z => do
            op w ``Read.pure ``Write.pure
              #[α, ← lambda z (← mkAppM (if right then ``Prod.snd else ``Prod.fst) #[z])]
      return ← op w ``Read.comp ``Write.comp #[q,proj]
  if e.isAppOfArity ``Prod.mk 4 then
    let l ← compile w s x e.appFn!.appArg!
    let r ← compile w s x e.appArg!
    if ← hasRoot T then return ← op w ``Read.pair ``Write.pair #[l,r]
    return ← op w ``pairPlain ``writePairPlain #[l,r]
  if e.isAppOfArity ``List.nil 1 then
    return ← liftRead w (← mkAppM ``Read.empty #[s,← headCode α T.appArg!])
  if e.isAppOfArity ``List.cons 3 then
    unless w do throwError "a read cannot allocate a list cell"
    let row ← mkAppM ``Prod.mk #[e.appFn!.appArg!,e.appArg!]
    let save ← mkAppM ``Write.cons #[← headCode α T.appArg!]
    return ← mkAppM ``Write.comp #[← compile true s x row,save]
  if e.isAppOfArity ``BinaryTree.nil 1 then
    return ← op w ``Read.nil ``Write.nil #[s]
  if e.isAppOfArity ``BinaryTree.node 4 then
    unless w do throwError "a read cannot allocate a tree node"
    let a := e.getAppArgs
    let row ← mkAppM ``Prod.mk #[a[1]!, ← mkAppM ``Prod.mk #[a[2]!,a[3]!]]
    return ← mkAppM ``Write.comp #[← compile true s x row, ← mkAppM ``Write.node #[α]]
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    let guard ← mkAppOptM ``decide #[some a[1]!,some a[2]!]
    let g ← compile false s x guard
    let yes ← compile w s x a[3]!
    let no ← compile w s x a[4]!
    return ← op w ``readIf ``writeIf #[g,yes,no]
  if e.isAppOfArity ``cond 4 then
    let a := e.getAppArgs
    let guard ← compile false s x a[1]!
    let yes ← compile w s x a[2]!
    let no ← compile w s x a[3]!
    return ← op w ``readCond ``writeCond #[guard,yes,no]
  if let some (family, m) ← storedMatch? α x e then
    let scrut ← compile false s x m.scrutinee
    let nilCase ← compile w s x m.nilBody
    let nodeCase ← lambdaTelescope m.nodeFun fun xs body => compile w m.nodeRep xs[0]! body
    let args := #[scrut,nilCase,nodeCase,m.source,m.nilEq,m.nodeEq]
    if family == ``List then return ← op w ``Read.listCase ``Write.listCase args
    if let .some _ ← trySynthInstance (← mkAppM ``Inhabited #[α]) then
      return ← op w ``readMatchAt ``writeMatchAt args
    return ← op w ``readMatch ``writeMatch args
  if let some c ← mapChoice? e then
    let a := c.scrutinee.getAppArgs
    let fn ← withLocalDeclD `choice a[0]! fun v => mkLambdaFVars #[x,v] (c.plug v)
    let guard ← mkAppOptM ``decide #[some a[1]!,some a[2]!]
    let g ← compile false s x guard
    let yes ← compile w s x (c.plug a[3]!)
    let no ← compile w s x (c.plug a[4]!)
    return ← op w ``readMapIf ``writeMapIf #[fn,← lambda x a[3]!,← lambda x a[4]!,g,yes,no]
  if let some unfolded ← unfoldMatcher? e then
    return ← compile w s x unfolded
  if !(← hasRoot T) then
    if !(depends e x) then return ← op w ``Read.constant ``Write.constant #[s,e]
    let captured ← captureReads s x e #[] false
    if !captured.isEmpty then
      let cs := captured.map Prod.fst
      let ps := captured.map Prod.snd
      let packed ← packedRead ps
      let tuple ← packedType (← cs.mapM inferType)
      return ← withLocalDeclD `ordinary tuple fun v => do
        let vals ← unpack v cs.size
        let body := e.replace fun z =>
          match cs.idxOf? z with | some i => some vals[i]! | none => none
        if !(depends body x) then
          let p ← mkAppM ``Read.pure #[α, ← lambda v body]
          return ← liftRead w (← mkAppM ``Read.comp #[packed,p])
        else
          unfoldMore w s x e
  unfoldMore w s x e

private partial def unfoldMore (w : Bool) (s x e : Expr) : MetaM Expr := do
  if let some r ← reduceRecMatcher? e then
    if r != e then return ← compile w s x r
  if let some r ← unfoldDefinition? e true then
    if r != e then return ← compile w s x r
  throwError "cannot synthesize stored expression {e}"

/-- Collect maximal ordinary subexpressions using the input. A scalar
may itself be obtained by reading a tree. Failed captures are traversed
to find smaller ordinary subexpressions. -/
private partial def captureReads (s root expr : Expr) (seen : Array (Expr × Expr))
    (allow : Bool := true) : MetaM (Array (Expr × Expr)) := do
  let e := expr.consumeMData
  if !depends e root then return seen
  if seen.any (fun p => p.1 == e) then return seen
  if allow && !e.hasLooseBVars then
    let T ← whnf (← inferType e)
    if !T.isSort && !T.isForall && !(← isProp T) && !(← hasRoot T) then
      if let some p ← observing? (compile false s root e) then
        return seen.push (e,p)
  match e with
  | .app f a => captureReads s root a (← captureReads s root f seen)
  | .lam _ t b _ | .forallE _ t b _ => captureReads s root b (← captureReads s root t seen)
  | .letE _ t v b _ => do
    let seen ← captureReads s root t seen
    let seen ← captureReads s root v seen
    captureReads s root b seen
  | .proj _ _ a => captureReads s root a seen
  | _ => return seen

end

private def synthesize (w : Bool) (s f : Expr) : MetaM Expr := do
  let (α,A,_) ← parts s
  withLocalDeclD `input A fun x => do
    let e := (mkApp f x).headBeta
    let result ← compile w s x e
    let t ← representation α (← inferType e)
    let expected ← mkAppM (if w then ``Engine.Stored.Write else ``Engine.Stored.Read) #[s,t,f]
    unless ← isDefEq (← inferType result) expected do
      throwError "stored expression mismatch: {← inferType result} expected {expected}"
    instantiateMVars result

def read (s f : Expr) : MetaM Expr := synthesize false s f

def write (s f : Expr) : MetaM Expr := synthesize true s f

end MachineKit.Control.Quote.Stored
