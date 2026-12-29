import MachineKit.NestedIncrement
import MachineKit.ScalarBounds
import MachineKit.FrameEffect
import MachineKit.LocalEffect
import MachineKit.FreshSlice

/-! Infer protected fields across a control region. The analysis removes
a field when it cannot prove the initial bound is preserved. Loop edges
iterate this finite calculation to a fixed point. A second proof bounds
growth of all remaining fields relative to that context. -/
namespace MachineKit.Control.Quote.Effects
open Lean Meta Engine

private inductive Mask where
  | leaf (type : Expr) (held : Bool)
  | pair (left right : Mask)
  deriving BEq, Hashable, Inhabited

private partial def full (t : Expr) : Mask :=
  if t.isAppOf ``Prod then .pair (full t.appFn!.appArg!) (full t.appArg!)
  else .leaf t true

private def Mask.type : Mask → Expr
  | .leaf t _ => t
  | .pair l r => mkApp2 (mkConst ``Prod [0,0]) l.type r.type

private def meet : Mask → Mask → Mask
  | .pair l r, .pair l' r' => .pair (meet l l') (meet r r')
  | .leaf t a, .leaf _ b => .leaf t (a && b)
  | m, _ => m

private def get (x : Expr) (snd : Bool) : MetaM Expr := do
  if x.isAppOfArity ``Prod.mk 4 then return if snd then x.appArg! else x.appFn!.appArg!
  let p ← mkAppM (if snd then ``Prod.snd else ``Prod.fst) #[x]
  if x.isFVar || (part? x).isSome then return p
  normalize p

private def Mask.constant (m : Mask) (v : Bool) : Bool :=
  match m with
  | .leaf _ held => held == v
  | .pair a b => a.constant v && b.constant v

private def Mask.fill (m : Mask) (x : Expr) (replace : Option Expr) : MetaM Expr := do
  match m with
  | .leaf _ true => return x
  | .leaf t false =>
    if let some r := replace then return r
    mkAppOptM ``Inhabited.default #[some t,none]
  | .pair l r =>
    if m.constant true then return x
    if m.constant false then
      if let some r := replace then return r
    let a ← l.fill (← get x false) (← replace.mapM fun y => get y false)
    let b ← r.fill (← get x true) (← replace.mapM fun y => get y true)
    mkAppM ``Prod.mk #[a,b]

private def Mask.keep (m : Mask) : MetaM Expr :=
  withLocalDeclD `s m.type fun x => do mkLambdaFVars #[x] (← m.fill x none)

private def Mask.merge (m : Mask) : MetaM Expr :=
  withLocalDeclD `current m.type fun x =>
  withLocalDeclD `kept m.type fun y => do mkLambdaFVars #[x,y] (← m.fill y (some x))

private def cleared (keep t : Expr) : MetaM Expr := do
  if t.isConstOf ``Nat then return ← mkAppM ``Protected.zero #[keep]
  if t.isAppOf ``List && t.appArg!.isConstOf ``Nat then
    return ← mkAppM ``Protected.empty #[keep]
  if t.isAppOf ``List && t.appArg!.isAppOf ``Prod then
    let R := t.appArg!
    return ← mkAppOptM ``Protected.emptyRows #[none,some R.appFn!.appArg!,some R.appArg!,
      none,none,none,some keep]
  if t.isConstOf ``PUnit then return ← mkAppM ``Protected.unit #[keep]
  throwError "no zero representation for a field of type {t}"

private def applyProtectedSource (keep src eq : Expr) : MetaM Expr := do
  let st ← inferType src
  if st.isAppOfArity ``Source 5 then
    let sa := st.getAppArgs
    return mkAppN (mkConst ``Protected.source) #[sa[0]!, sa[1]!, sa[2]!, sa[3]!, keep, sa[4]!, src, eq]
  mkAppM ``Protected.source #[keep, src, eq]

private def applyProtectedPair (a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  if aty.isAppOfArity ``Protected 6 && bty.isAppOfArity ``Protected 6 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    return mkAppN (mkConst ``Protected.pair)
      #[aa[0]!, aa[1]!, ba[1]!, aa[2]!, aa[3]!, ba[3]!, aa[4]!, aa[5]!, ba[5]!, a, b]
  mkAppM ``Protected.pair #[a, b]

private partial def protect (keep x t : Expr) : MetaM Expr := do
  profileitM Exception "QuoteEffect.protect" (← getOptions) do
    let child := protect keep x
    let bind := fun v => mkLambdaFVars #[x] v
    if t == x || (part? t).isSome then
      let same ← match fastUnchanged? keep x t with
        | some b => pure b
        | none => isDefEq (t.replaceFVar x (mkApp keep x)) t
      unless same do
        throwError "field outside the protected projection"
      return ← applyProtectedSource keep (← observation x t) (← bind (← mkEqRefl t))
    if t.isAppOf ``Prod.mk then
      return ← applyProtectedPair (← child t.appFn!.appArg!) (← child t.appArg!)
    if t.isAppOf ``List.nil then return ← cleared keep (← inferType t)
    if t.isConstOf ``PUnit.unit then return ← mkAppM ``Protected.unit #[keep]
    if let some n ← numeral? t then
      if n == 0 then return ← mkAppM ``Protected.zero #[keep]
      if n == 1 then return ← mkAppM ``Protected.one #[keep]
    if let some (xs,i,z) := lookup? t then
      if ← isDefEq z (mkNatLit 0) then
        return ← mkAppM ``Protected.get #[← child xs,← bind i]
    if t.isAppOf ``List.length then return ← mkAppM ``Protected.size #[← child t.appArg!]
    if t.isAppOf ``List.set then
      return ← mkAppM ``Protected.set
        #[← child t.appFn!.appFn!.appArg!, ← bind t.appFn!.appArg!, ← child t.appArg!]
    if let some (limit,le) ← Bounds.reduce? x t then
      return ← mkAppM ``Protected.under #[← child limit,le]
    if t.isAppOf ``ite then
      let args := t.getAppArgs
      return ← mkAppM ``Protected.choose #[← bind args[1]!, ← child args[3]!, ← child args[4]!]
    if t.isAppOf ``Nat.sub || t.isAppOf ``HSub.hSub then
      return ← mkAppM ``Protected.sub #[← child t.appFn!.appArg!,← bind t.appArg!]
    if t.isAppOf ``Nat.max || t.isAppOf ``Max.max then
      return ← mkAppM ``Protected.max #[← child t.appFn!.appArg!,← child t.appArg!]
    if t.isAppOf ``Nat.min || t.isAppOf ``Min.min then
      if let some a ← observing? (child t.appFn!.appArg!) then
        return ← mkAppM ``Protected.minLeft #[a,← bind t.appArg!]
      return ← mkAppM ``Protected.minRight #[← bind t.appFn!.appArg!,← child t.appArg!]
    throwError "no preserved bound on {t}"

private partial def select (keep x t B : Expr) : MetaM (Mask × Expr) := do
  if B.isAppOf ``Prod then
    if t == x || (part? t).isSome then
      if fastUnchanged? keep x t != some false then
        if let some h ← observing? (protect keep x t) then return (full B,h)
    let (l,a) ← select keep x (← get t false) B.appFn!.appArg!
    let (r,b) ← select keep x (← get t true) B.appArg!
    return (.pair l r, ← applyProtectedPair a b)
  if fastUnchanged? keep x t != some false then
    if let some h ← observing? (protect keep x t) then return (.leaf B true,h)
  return (.leaf B false,← cleared keep B)

private def retained (fromView toView : Expr) : MetaM Expr := do
  profileitM Exception "QuoteEffect.retained" (← getOptions) do
    let A := (← whnf (← inferType fromView)).bindingDomain!
    withLocalDeclD `s A fun x => do
      protect fromView x (← normalize (mkApp toView x))

-- There are two independent questions at a control boundary. A stable
-- field fits the original cap. A derived field fits a polynomial in
-- that cap and the work so far. Only the former may close a cycle.
private inductive Mode where
  | stable
  | derived
  | slices
  deriving BEq, Hashable

private def Mode.rule : Mode → Name → Name → Name
  | .stable, a, _ => a
  | .derived, _, b | .slices, _, b => b

private partial def derived (merge x t B : Expr) : MetaM (Mask × Expr) := do
  profileitM Exception "QuoteEffect.derived" (← getOptions) do
    if B.isAppOf ``Prod then
      if t == x || (part? t).isSome then
        if fastUnchanged? merge x t != some false then
          if let some h ← fixedOf? merge x t then return (full B,h)
      let (l,a) ← derived merge x (← get t false) B.appFn!.appArg!
      let (r,b) ← derived merge x (← get t true) B.appArg!
      return (.pair l r, ← applyFixedBoundPair a b)
    if let some bound ← fixedOf? merge x t then return (.leaf B true,bound)
    let seed ← mkAppOptM ``id #[some (mkConst ``Unit)]
    return (.leaf B false, ← mkAppM ``FixedBound.cleared #[merge, ← cleared seed B])

private def action (mode : Mode) (input : Mask) (f : Expr) : MetaM (Mask × Expr) := do
  profileitM Exception "QuoteEffect.action" (← getOptions) do
    let A := input.type
    let B ← shape (← whnf (← inferType f)).bindingBody!
    let keep ← input.keep
    withLocalDeclD `input A fun x => do
      let t ← normalize (mkApp f x)
      if mode == .stable then
        let (out,save) ← select keep x t B
        return (out, ← mkAppM ``Preserves.action #[keep, ← out.keep, f, save])
      let merge ← input.merge
      let restore ← mkLambdaFVars #[x] (← mkEqRefl x)
      let (out,changes,bounds,stepCap?,saveCap?) ← withLocalDeclD `current A fun y => do
        let held := mkApp merge y
        let change ← changeOf held x t
        let (out,save) ← derived held x t B
        return (out, ← mkLambdaFVars #[y] change, ← mkLambdaFVars #[y] save,
          extractEnvelope change, extractEnvelope save)
      if let (some stepCap, some saveCap) := (stepCap?, saveCap?) then
        let stepEq ← mkLambdaFVars #[x] (← mkEqRefl stepCap)
        let saveEq ← mkLambdaFVars #[x] (← mkEqRefl saveCap)
        let base ← mkAppM ``Flow.actionCap #[keep, ← out.keep, f, merge]
        return (out, mkAppN base #[restore, stepCap, saveCap, changes, bounds, stepEq, saveEq])
      let uniform := fun field proof => do
        let value ← mkAppM field #[mkApp proof x]
        mkLambdaFVars #[x] (← mkEqRefl value)
      let base ← mkAppM ``Flow.action #[keep, ← out.keep, f, merge]
      let h := mkAppN base #[restore,changes,bounds, ← uniform ``Change.delta changes,
        ← uniform ``FixedBound.bound bounds]
      return (out,h)

private def narrow (mode : Mode) (out : Mask) (h : Expr) (target : Mask) : MetaM Expr := do
  if target == out then return h
  let view ← target.keep
  mkAppM (mode.rule ``Preserves.narrow ``Flow.narrow) #[h, view, ← retained (← out.keep) view]

private def allocate (mode : Mode) (input : Mask) (src : Expr) : MetaM (Mask × Expr) := do
  let keep ← input.keep
  let R ← shape src.appFn!.appFn!.appArg!
  let len := src.appArg!
  let output := Mask.pair input (.leaf (mkApp (mkConst ``List [0]) R) (mode != .stable))
  if R.isConstOf ``Nat then
    let op := mode.rule ``Preserves.allocateNats ``Flow.allocateNats
    return (output, ← mkAppM op #[keep,len])
  unless R.isAppOf ``Prod do throwError "unsupported allocation element {R}"
  let op := mode.rule ``Preserves.packed ``Flow.allocatePackedRows
  return (output, ← mkAppM op #[R.appFn!.appArg!, R.appArg!, keep, len])

-- A live slice can change even if the entire state is too large to
-- serve as an input bound. Freeze only the stable fields and treat
-- every omitted field as an arbitrary value. No size assumption is
-- made about such a value, including when it is used as a guard.
private partial def changing (freeze x t B : Expr) : MetaM (Mask × Expr) := do
  if B.isAppOf ``Prod then
    if t == x || (part? t).isSome then
      if let some h ← observing? (changeOf freeze x t) then return (full B,h)
    let (l,a) ← changing freeze x (← get t false) B.appFn!.appArg!
    let (r,b) ← changing freeze x (← get t true) B.appArg!
    return (.pair l r, ← applyChangePair a b)
  if let some h ← observing? (changeOf freeze x t) then return (.leaf B true,h)
  let seed ← mkAppOptM ``id #[some (mkConst ``Unit)]
  let h ← mkAppM ``FixedBound.cleared #[freeze, ← cleared seed B]
  return (.leaf B false, ← mkAppM ``FixedBound.change #[h])

private def sliceAction (stable input : Mask) (f : Expr) : MetaM (Mask × Expr) := do
  profileitM Exception "QuoteEffect.sliceAction" (← getOptions) do
    let A := input.type
    let B ← shape (← whnf (← inferType f)).bindingBody!
    let keep ← stable.keep
    let live ← input.keep
    let merge ← stable.merge
    let origin ← input.merge
    withLocalDeclD `original A fun old => do
      let freeze ← mkLambdaFVars #[old] (mkApp merge (mkApp live old))
      let reconstruct ← mkLambdaFVars #[old] (← mkEqRefl (mkApp live old))
      let restore ← mkLambdaFVars #[old] (← mkEqRefl old)
      let (out,delta,stepCap?) ← withLocalDeclD `item A fun x => do
        let t ← normalize (mkApp f (mkApp2 origin old x))
        let (out,step) ← changing (mkApp freeze old) x t B
        return (out,← mkLambdaFVars #[old] step, extractEnvelope step)
      if let some stepCap := stepCap? then
        let uniform ← mkLambdaFVars #[old] (← mkEqRefl stepCap)
        let rule ← mkAppM ``SliceIncrement.actionCap #[keep,live,← out.keep,f,freeze,origin]
        return (out, mkAppN rule #[reconstruct, restore, stepCap, delta, uniform])
      let d ← mkAppM ``Change.delta #[mkApp delta old]
      let uniform ← mkLambdaFVars #[old] (← mkEqRefl d)
      let rule ← mkAppM ``SliceIncrement.action #[keep,live,← out.keep,f,freeze,origin]
      return (out,mkAppN rule #[reconstruct,restore,delta,uniform])

private def sliceNarrow (fromView : Mask) (h : Expr) (toView : Mask) : MetaM Expr := do
  profileitM Exception "QuoteEffect.sliceNarrow" (← getOptions) do
    if fromView == toView then return h
    let view ← toView.keep
    mkAppM ``SliceIncrement.narrow #[h,view,← retained (← fromView.keep) view]

private def instructions : List Name :=
  [``Kernel.act, ``Kernel.thenDo, ``Kernel.loop, ``Kernel.branch, ``Kernel.scope,
   ``Kernel.allocateRows, ``Kernel.allocate, ``Kernel.first, ``Kernel.second, ``Kernel.localArray]

private def seeWorkspace (p : Expr) : MetaM Expr := do
  let init ← mkAppM ``Kernel.allocate #[p.appFn!.appFn!.appArg!,p.appFn!.appArg!]
  mkAppM ``Kernel.thenDo #[init,p.appArg!]

/-- One analysis may revisit the same subprogram along many back edges.
Share its fully elaborated proof only at the same input masks. The cache
is local to the caller's context. Results with metavariables are never
reused, since an alternative analysis can restore the elaboration state. -/
private class Memo where
  regions : IO.Ref (Std.HashMap (Mode × Mask × Expr) (Mask × Expr))
  slices : IO.Ref (Std.HashMap (Mask × Mask × Expr) (Mask × Expr))

private def Memo.fresh : MetaM Memo := do
  return ⟨← IO.mkRef {}, ← IO.mkRef {}⟩

private def remember {α : Type} [BEq α] [Hashable α]
    (store : IO.Ref (Std.HashMap α (Mask × Expr))) (key : α)
    (compute : MetaM (Mask × Expr)) : MetaM (Mask × Expr) := do
  if let some value := (← store.get)[key]? then return value
  let value ← compute
  unless value.2.hasMVar do store.modify (·.insert key value)
  return value

mutual

-- The provisional slice is intersected with the outputs admitting
-- an additive estimate until it can be carried around the back edge.
private partial def recoverable [memo : Memo] (stable input : Mask) (body : Expr) :
    MetaM (Mask × Expr) := do
  let (out,h) ← slice stable input body
  let next := meet input out
  if next == input then return (input, ← sliceNarrow out h input)
  recoverable stable next body

private partial def slice [memo : Memo] (stable input : Mask) (p : Expr) : MetaM (Mask × Expr) := do
  remember memo.slices (stable,input,p) <|
  profileitM Exception "QuoteEffect.slice" (← getOptions) do
    let t ← expose p instructions
    if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
      let (.pair a b, .pair l r) := (stable, input) | throwError "expected paired caller state"
      if t.isAppOf ``Kernel.first then
        let (out,h) ← slice a l t.appFn!.appArg!
        return (.pair out r, ← mkAppM ``SliceIncrement.first #[h,← b.keep,← r.keep])
      let (out,h) ← slice b r t.appFn!.appArg!
      return (.pair l out, ← mkAppM ``SliceIncrement.second #[h,← a.keep,← l.keep])
    if t.isAppOf ``Kernel.act then return ← sliceAction stable input t.appArg!
    if t.isAppOf ``Kernel.thenDo then
      let (middle,first) ← slice stable input t.appFn!.appArg!
      let (protectedOut,proof) ← region .stable stable t.appFn!.appArg!
      let common := meet protectedOut middle
      let saved ← narrow .stable protectedOut proof common
      let (out,last) ← slice common middle t.appArg!
      return (out, ← mkAppM ``SliceIncrement.thenDo #[first,saved,last])
    if t.isAppOf ``Kernel.branch then
      let (a,l) ← slice stable input t.appFn!.appArg!
      let (b,r) ← slice stable input t.appArg!
      let out := meet a b
      return (out, ← mkAppM ``SliceIncrement.branch
        #[← sliceNarrow a l out, ← sliceNarrow b r out,t.appFn!.appFn!.appArg!])
    if t.isAppOf ``Kernel.localArray then
      let (.pair a b,h) ← slice stable input (← seeWorkspace t)
        | throwError "expected a public result and workspace"
      return (a, ← mkAppM ``SliceIncrement.localArray #[← a.keep, ← b.keep, h])
    if t.isAppOf ``Kernel.scope then
      let (.pair a b,h) ← slice stable input t.appArg!
        | throwError "expected a scoped result"
      return (a, ← mkAppM ``SliceIncrement.scope #[← a.keep, ← b.keep, h])
    if t.isAppOf ``Kernel.allocate || t.isAppOf ``Kernel.allocateRows then
      let keep ← stable.keep
      let live ← input.keep
      let fresh ← shape (← whnf (← inferType t)).appArg!
      let array := fresh.appArg!
      let output := Mask.pair input (.leaf array false)
      let fullOutput := Mask.pair input (.leaf array true)
      if t.isAppOf ``Kernel.allocate then
        let len := t.appFn!.appArg!
        let init := t.appArg!
        if let some ok ← observing? (retained live init) then
          return (fullOutput, ← mkAppM ``SliceIncrement.fresh #[keep,live,len,init,ok])
        return (output, ← mkAppM ``SliceIncrement.allocate #[keep,live,len,init])
      let R := array.appArg!
      if R.isConstOf ``Nat then
        return (fullOutput, ← mkAppM ``SliceIncrement.freshRows #[keep,live,t.appArg!])
      unless R.isAppOf ``Prod do throwError "unsupported row type {R}"
      return (output, ← mkAppM ``SliceIncrement.packed
        #[R.appFn!.appArg!,R.appArg!,keep,live,t.appArg!])
    if t.isAppOf ``Kernel.loop then
      let (held,h) ← invariant stable t.appArg!
      let (out,body) ← recoverable held input t.appArg!
      -- A locally initialized field can grow over this loop even when
      -- it is protected on entry. First account for that growth, then
      -- let the live result depend additively on the enlarged bound.
      if out != input && held != stable then
        if let some result ← observing? (do
            let (bounded,localBound) ← recoverable held stable t.appArg!
            if bounded == held then failure
            let (live,change) ← recoverable bounded input t.appArg!
            unless live != out && meet live out == out do failure
            let base ← bounded.keep
            let protect ← retained base (← held.keep)
            let loop ← mkAppM ``SliceIncrement.nested
              #[localBound,h,change,protect,t.appFn!.appArg!]
            let fixed ← stable.keep
            let start ← input.keep
            let proof ← mkAppM ``SliceIncrement.weakenInput
              #[loop,fixed,start,← retained fixed base,← retained start (← live.keep)]
            return (live,proof)) then return result
      let loop ← mkAppM ``SliceIncrement.loop #[body,h,t.appFn!.appArg!]
      let fixed ← stable.keep
      let start ← input.keep
      return (out, ← mkAppM ``SliceIncrement.weakenInput
        #[loop,fixed,start,← retained fixed (← held.keep), ← retained start (← out.keep)])
    throwError "no bounds on a slice of {p}"

private partial def region [memo : Memo] (mode : Mode) (input : Mask) (p : Expr) : MetaM (Mask × Expr) := do
  remember memo.regions (mode,input,p) <|
  profileitM Exception "QuoteEffect.region" (← getOptions) do
    let src ← expose p instructions
    let pick := mode.rule
    if src.isAppOf ``Kernel.first || src.isAppOf ``Kernel.second then
      let .pair a b := input | throwError "expected paired caller state"
      if src.isAppOf ``Kernel.first then
        let (out,h) ← region mode a src.appFn!.appArg!
        return (.pair out b, ← mkAppM (pick ``Preserves.first ``Flow.first) #[h,← b.keep])
      let (out,h) ← region mode b src.appFn!.appArg!
      return (.pair a out, ← mkAppM (pick ``Preserves.second ``Flow.second) #[h,← a.keep])
    if src.isAppOf ``Kernel.act then return ← action mode input src.appArg!
    if src.isAppOf ``Kernel.allocateRows then return ← allocate mode input src
    if src.isAppOf ``Kernel.allocate then
      let keep ← input.keep
      let len := src.appFn!.appArg!
      let init := src.appArg!
      let out := Mask.pair input (.leaf (mkApp (mkConst ``List [0]) (mkConst ``Nat)) false)
      if mode == .stable then
        return (out, ← mkAppM ``Preserves.allocate #[keep,len,init])
      let ok ← retained keep init
      return (out, ← mkAppM ``Effect.flow #[← mkAppM ``Effect.allocate #[keep,len,init,ok]])
    if src.isAppOf ``Kernel.localArray then
      let (.pair a b,h) ← region mode input (← seeWorkspace src)
        | throwError "expected a public result and workspace"
      let op := pick ``Preserves.localArray ``Flow.localArray
      return (a, ← mkAppM op #[← a.keep, ← b.keep, h])
    if src.isAppOf ``Kernel.scope then
      let (.pair left rest,h) ← region mode input src.appArg!
        | throwError "expected a scoped result with a hidden suffix"
      let op := pick ``Preserves.scope ``Flow.scope
      return (left, ← mkAppM op #[← left.keep, ← rest.keep, h])
    if src.isAppOf ``Kernel.thenDo then
      let (mid,l) ← region mode input src.appFn!.appArg!
      let (out,r) ← region mode mid src.appArg!
      return (out, ← mkAppM (pick ``Preserves.thenDo ``Flow.thenDo) #[l,r])
    if src.isAppOf ``Kernel.branch then
      let (a,l) ← region mode input src.appFn!.appArg!
      let (b,r) ← region mode input src.appArg!
      let both := meet a b
      let h ← mkAppM (pick ``Preserves.branch ``Flow.branch)
        #[← narrow mode a l both, ← narrow mode b r both, src.appFn!.appFn!.appArg!]
      return (both,h)
    if src.isAppOf ``Kernel.loop then
      let (held,h) ← invariant input src.appArg!
      let g := src.appFn!.appArg!
      let loop ← match mode with
        | .stable => mkAppM ``Preserves.loop #[h,g]
        | .derived | .slices => do
          let (_,growth) ← region mode held src.appArg!
          mkAppM ``Flow.loop #[growth,h,g]
      if held == input then return (held,loop)
      let ok ← retained (← input.keep) (← held.keep)
      if mode == .slices then
        let (out,sub) ← recoverable held input src.appArg!
        if out != held then
          let bound ← mkAppM ``SliceIncrement.loop #[sub,h,g]
          let fixed ← held.keep
          let live ← input.keep
          let extra ← mkAppM ``SliceIncrement.weakenInput
            #[bound,fixed,live,← retained fixed fixed,← retained live (← out.keep)]
          return (out, ← mkAppM ``SliceIncrement.flow #[extra,loop,ok])
      let op := pick ``Preserves.weakenInput ``Flow.weakenInput
      return (held, ← mkAppM op #[loop, ← input.keep, ok])
    throwError "expand {p} before computing its range effect"

private partial def invariant [memo : Memo] (input : Mask) (body : Expr) : MetaM (Mask × Expr) := do
  profileitM Exception "QuoteEffect.invariant" (← getOptions) do
    let (out,h) ← region .stable input body
    let stable := meet input out
    if stable == input then return (input, ← narrow .stable out h input)
    invariant stable body

end

/-- Prove preservation through the back edge and independently bound all
the intermediate quantities computed from those preserved parameters. -/
def drift (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteEffect.drift" (← getOptions) do
    let _memo ← Memo.fresh
    let A ← shape (← whnf (← inferType p)).appArg!
    let (held,h) ← invariant (full A) p
    let body ← match ← observing? (region .derived held p) with
      | some (_,growth) => mkAppM ``Flow.repeatEffect #[growth,h]
      | none =>
        if let some (_,growth) ← observing? (region .slices held p) then
          mkAppM ``Flow.repeatEffect #[growth,h]
        else
          let (out,bound) ← slice held (full A) p
          unless out == full A do
            throwError "some fields returned to the loop lack additive bounds: {← out.keep}"
          mkAppM ``SliceIncrement.effect #[bound,h]
    let ok ← retained (← mkAppOptM ``id #[some A]) (← held.keep)
    mkAppM ``Effect.asDrift #[body,ok]


/-- Keep bounded parameters, values with additive growth, and a final
result whose size is polynomial in those values on distinct levels.
Only the first two classes have to supply the next operation's inputs. -/
def stratified (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteEffect.stratified" (← getOptions) do
    let _memo ← Memo.fresh
    let A ← shape (← whnf (← inferType p)).appArg!
    let (held,h) ← invariant (full A) p
    let (live,part) ← recoverable held (full A) p
    let (_,flow) ← region .slices live p
    let source ← mkAppOptM ``id #[some A]
    mkAppM ``SliceIncrement.stratified #[part, h, flow,
      ← retained source (← held.keep), ← retained source (← live.keep)]

/-- Use a tested upper bound on an index in every subroutine of its
iteration. The next guard must supply the bound again before reuse. -/
def during (guard p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteEffect.during" (← getOptions) do
    let _memo ← Memo.fresh
    let A ← shape (← whnf (← inferType p)).appArg!
    -- Test the shape of the guard before inferring a loop invariant.
    -- A non-numeric guard cannot contribute an upper bound.
    withLocalDeclD `s A fun x => do
      let g ← normalize (mkApp guard x)
      let op ← guardBound g
      let (held,h) ← invariant (full A) p
      let keep ← held.keep
      let left := g.appFn!.appArg!
      let body ← kabstract (← (full A).fill x none) left
      unless body.hasLooseBVars do throwError "the guard does not bound a source field"
      let limit ← mkAppM ``Min.min #[left,g.appArg!]
      let (selected,proof) ← select keep x (body.instantiate1 limit) A
      if selected == held then throwError "the guard supplies no further protected field"
      let active ← selected.keep
      let context := Lean.mkLambda `index .default (mkConst ``Nat) (mkApp active body)
      let eq ← withLocalDeclD `valid g fun valid => do
        mkLambdaFVars #[x,valid] (← mkCongrArg context (← mkAppM op #[valid]))
      let (_,growth) ← region .slices selected p
      let effect ← mkAppM ``Flow.guardedStep #[guard,h,growth,proof,eq]
      let ok ← retained (← mkAppOptM ``id #[some A]) keep
      mkAppM ``Effect.asDrift #[effect,ok]

end MachineKit.Control.Quote.Effects
