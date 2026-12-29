import MachineKit.MobileAssign
import MachineKit.MobileEntry
import MachineKit.MobileLocal
import MachineKit.QuoteStorage
import MachineKit.QuoteEffect
import MachineKit.Dependence

/-! Use the direct implementation on maximal regions that preserve
allocation order. Only the boundaries that exchange handles require
a new proof of the storage relation. -/
namespace MachineKit.Control.Quote.Relocation
open Lean Meta Engine

def needed (p : Expr) : Bool := (p.find? (·.isConstOf ``rearrange)).isSome

private def distinct : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && distinct xs

private def orderOK (n : Nat) (xs : List Nat) : Bool :=
  distinct xs && xs.all (fun i => i < n)

private theorem distinct_nodup {xs : List Nat} (h : distinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [distinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hmem => h.1 x hmem rfl, ih h.2⟩

private theorem ordered {A B : Type} [Layout A] [Layout B]
    (f : A → B) (order : List Nat) (ok : orderOK (Layout.count (A := A)) order = true)
    (eq : ∀ x, Layout.arrays (f x) =
      order.map (fun i => ((Layout.arrays x)[i]?).getD #[])) :
    ∀ x, Handles.Selection order (Layout.arrays x) (Layout.arrays (f x)) := by
  simp only [orderOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact Handles.Selection.of_map f order (distinct_nodup ok.1) ok.2 eq

/-- Along with the proof keep a linear bound when the subprogram has one. -/
structure Plan where
  proof : Expr
  rate : Option Expr

private def assign (c : Context) (order f : Expr) : M Plan := do
  let v := mkApp f c.arg
  let t ← (← tuple c v).stableAt v
  let after ← mkAppM ``Layout.arrays #[v]
  let eq ← mkLambdaFVars #[c.arg] (← mkEqRefl after)
  let sel ← mkAppM ``ordered #[f,order,← mkEqRefl (mkConst ``Bool.true),eq]
  return ⟨← mkAppM ``Mobile.assign #[t,order,sel],some (mkConst ``Envelope.Rate.stable)⟩


private def combine (op : Name) (a b : Option Expr) : M (Option Expr) := do
  let some l := a | return none
  let some r := b | return none
  return some (← mkAppM op #[l,r])

private def sameCount (A B : Expr) : MetaM Expr := do
  let size := fun T => do
    let inst ← synthInstance (mkApp (mkConst ``Layout) T)
    pure (mkApp2 (mkConst ``Layout.count) T inst)
  let n ← size A
  unless ← isDefEq n (← size B) do
    throwError "the caller's layout must survive a private scope"
  mkEqRefl n

def applyMobileThenDo (a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  if aty.isAppOfArity ``Mobile 6 && bty.isAppOfArity ``Mobile 6 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    return mkAppN (mkConst ``Mobile.thenDo)
      #[aa[0]!, aa[1]!, ba[1]!, aa[2]!, aa[3]!, ba[3]!, aa[5]!, aa[4]!, ba[4]!, a, b]
  mkAppM ``Mobile.thenDo #[a, b]

def applyMobileBranch (t a b : Expr) : MetaM Expr := do
  let aty ← inferType a
  let bty ← inferType b
  let tty ← inferType t
  if aty.isAppOfArity ``Mobile 6 && bty.isAppOfArity ``Mobile 6 &&
      tty.isAppOfArity ``Mobile.Probe 4 then
    let aa := aty.getAppArgs
    let ba := bty.getAppArgs
    let ta := tty.getAppArgs
    return mkAppN (mkConst ``Mobile.branch)
      #[aa[0]!, aa[1]!, aa[2]!, aa[3]!, aa[5]!, ta[2]!, aa[4]!, ba[4]!, t, a, b]
  mkAppM ``Mobile.branch #[t, a, b]

def applyMobileLoop (op : Name) (t body h : Expr) : MetaM Expr := do
  let bty ← inferType body
  let tty ← inferType t
  if bty.isAppOfArity ``Mobile 6 && tty.isAppOfArity ``Mobile.Probe 4 then
    let ba := bty.getAppArgs
    let ta := tty.getAppArgs
    if op == ``Mobile.loopRate then
      let d := (← inferType h).appArg!
      return mkAppN (mkConst op) #[ba[0]!, ba[2]!, ba[5]!, ba[4]!, ta[2]!, t, body, d, h]
    return mkAppN (mkConst op) #[ba[0]!, ba[2]!, ba[5]!, ba[4]!, ta[2]!, t, body, h]
  mkAppM op #[t, body, h]

def applyMobileLift (c : Expr) : MetaM Expr := do
  let ty ← inferType c
  if ty.isAppOfArity ``Pass 6 then
    let p := ty.getAppArgs
    return mkAppN (mkConst ``Mobile.lift) #[p[0]!, p[1]!, p[2]!, p[3]!, p[5]!, p[4]!, c]
  mkAppM ``Mobile.lift #[c]

def applyMobileScope (body same : Expr) : MetaM Expr := do
  let ty ← inferType body
  if ty.isAppOfArity ``Mobile 6 then
    let p := ty.getAppArgs
    let BC := p[1]!
    if BC.isAppOfArity ``Prod 2 then
      let B := BC.appFn!.appArg!
      let C := BC.appArg!
      let instB ← synthInstance (mkApp (mkConst ``Layout) B)
      let instC ← synthInstance (mkApp (mkConst ``Layout) C)
      return mkAppN (mkConst ``Mobile.scope) #[p[0]!, B, C, p[2]!, instB, instC, p[5]!, p[4]!, body, same]
  mkAppM ``Mobile.scope #[body, same]

def applyMobileLocalArray (len init start body same : Expr) : MetaM Expr := do
  let ty ← inferType body
  if ty.isAppOfArity ``Mobile 6 then
    let p := ty.getAppArgs
    let AL := p[0]!
    let BL := p[1]!
    if AL.isAppOfArity ``Prod 2 && BL.isAppOfArity ``Prod 2 then
      let A := AL.appFn!.appArg!
      let B := BL.appFn!.appArg!
      let instA ← synthInstance (mkApp (mkConst ``Layout) A)
      let instB ← synthInstance (mkApp (mkConst ``Layout) B)
      return mkAppN (mkConst ``Mobile.localArray)
        #[A, B, instA, instB, p[5]!, len, init, p[4]!, start, body, same]
  mkAppM ``Mobile.localArray #[start, body, same]

/-- Reuse the ordinary compiler on maximal contiguous subprograms.
The caller supplies the same test and growth analyses as for a fixed layout. -/
partial def program (direct : Expr → M Result) (probe : Context → Expr → M Plan)
    (bound : Expr → Expr → MetaM (Name × Expr)) (limit p : Expr) : M Plan := do
  unless needed p do
    let r ← direct p
    return ⟨← applyMobileLift (← r.promote ``Compiled.toPass), r.rate?⟩
  let src ← expose p (``rearrange :: controls)
  let ty ← whnf (← inferType p)
  let A ← shape ty.appFn!.appArg!
  let B ← shape ty.appArg!
  let lower := fun q => program direct probe bound limit q
  let mut size := max (layoutNodes A) (layoutNodes B)
  if src.isAppOf ``Kernel.thenDo then
    size := max size (layoutNodes (← shape src.getAppArgs[1]!))
  withLayoutSize size do
    if src.isAppOf ``Kernel.thenDo then
      let a ← lower src.appFn!.appArg!
      let b ← lower src.appArg!
      return ⟨← applyMobileThenDo a.proof b.proof,
        ← combine ``Envelope.Rate.thenDo a.rate b.rate⟩
    if src.isAppOf ``Kernel.scope then
      let b ← lower src.appArg!
      return ⟨← applyMobileScope b.proof (← sameCount A B), b.rate⟩
    if src.isAppOf ``Kernel.localArray then
      let len := src.appFn!.appFn!.appArg!
      let init := src.appFn!.appArg!
      let start ← lower (← mkAppM ``Kernel.allocate #[len, init])
      let body ← lower src.appArg!
      let rate ← combine ``Envelope.Rate.thenDo start.rate body.rate
      return ⟨← applyMobileLocalArray len init start.proof body.proof (← sameCount A B),
        ← rate.mapM (fun r => mkAppM ``Envelope.Rate.scale #[r,mkNatLit 2])⟩
    withLocalDeclD `state A fun x => do
      let c := Context.mk A x limit
      if src.isAppOf ``rearrange then
        return ← assign c src.appFn!.appArg! src.appArg!
      if src.isAppOf ``Kernel.branch then
        let t ← probe c src.appFn!.appFn!.appArg!
        let a ← lower src.appFn!.appArg!
        let b ← lower src.appArg!
        let both ← combine ``Envelope.Rate.join a.rate b.rate
        return ⟨← applyMobileBranch t.proof a.proof b.proof,
          ← combine ``Envelope.Rate.join t.rate both⟩
      if src.isAppOf ``Kernel.loop then
        let g := src.appFn!.appArg!
        let t ← probe c g
        let body ← lower src.appArg!
        let (op,h) ← match body.rate with
          | some r => pure (``Mobile.loopRate,r)
          | none => liftM (bound g src.appArg!)
        return ⟨← applyMobileLoop op t.proof body.proof h,none⟩
      throwError "unknown control operation surrounding a storage exchange {src.getAppFn}"

end MachineKit.Control.Quote.Relocation
