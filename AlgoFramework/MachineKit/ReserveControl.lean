import Engine.ReserveIteration
import Engine.ReserveAllocate
import MachineKit.ReserveExpr

/-! A single state transformation justifies a whole traversal or loop.
The source state and all public replies continue to be mathematical
values. The implementation can keep spare storage across the calls. -/
namespace MachineKit.Control.Quote.Buffers
open Lean Meta Engine

variable {A B S T : Type} {r : Nat} {u : Reserve S T}

private theorem fold (f : S → A → S) {g : (T × A) → T}
    (h : Reserve.Maps (u.prod (Reserve.same A)) u (fun z => f z.1 z.2) g r) :
    Kernel.Buffered ((Reserve.same (List A)).prod u) ((Reserve.same (List A)).prod u)
      (Kernel.fold f) (Kernel.fold (fun x a => g (x,a))) r 1 :=
  Kernel.Buffered.fold u f _ r (fun n s x a hx => h.run n (s,a) (x,a) ⟨hx,rfl⟩)

private theorem foldSlice [Inhabited A] (f : S → A → S) {g : (T × A) → T}
    (h : Reserve.Maps (u.prod (Reserve.same A)) u (fun z => f z.1 z.2) g r) :
    Kernel.Buffered ((IntervalBuffer.view A).prod u) ((IntervalBuffer.view A).prod u)
      (Kernel.fold f) (Kernel.forRange (fun z => IntervalBuffer.size z.1)
        (fun z i => (z.1, g (z.2, IntervalBuffer.read z.1 i default)))) r 3 :=
  Kernel.Buffered.foldSlice u f (fun x a => g (x,a)) r
    (fun n s x a hx => h.run n (s,a) (x,a) ⟨hx,rfl⟩)

private theorem scan (f : S → A → S × B) {g : (T × A) → T × B}
    (h : Reserve.Maps (u.prod (Reserve.same A)) (u.prod (Reserve.same B))
      (fun z => f z.1 z.2) g r) :
    Kernel.Buffered ((Reserve.same (List A)).prod u) ((Reserve.same (List B)).prod u)
      (Kernel.scan f) (Kernel.scan (fun x a => g (x,a))) r 1 :=
  Kernel.Buffered.scan u f _ r (fun n s x a hx => h.run n (s,a) (x,a) ⟨hx,rfl⟩)

def ops : List Name :=
  [``Kernel.act, ``Kernel.thenDo, ``Kernel.first, ``Kernel.second, ``Kernel.branch,
   ``Kernel.loop, ``Kernel.fold, ``Kernel.scan, ``Kernel.batch, ``Kernel.allocate,
   ``Kernel.allocateRows, ``Kernel.localArray]

def resultView (h : Expr) : MetaM Expr := do
  let t ← inferType h
  return t.appFn!.appFn!.appFn!.appFn!.appArg!

private def guardArgs (u test : Expr) : MetaM (Array Expr) := do
  let h ← transform u test
  return #[test, ← physical h, ← mkAppM ``guard #[h]]

/-- Propagate a representation across all control boundaries. A loop
body must leave the representation expected at its entry. -/
partial def region (u p : Expr) : MetaM Expr := do
  if u.isAppOf ``Reserve.same then return ← mkAppM ``Kernel.Buffered.refl #[p]
  let t ← expose p ops
  if t.isAppOf ``Kernel.act then
    return ← mkAppM ``Reserve.Maps.action #[← transform u t.appArg!]
  if t.isAppOf ``Kernel.thenDo then
    let l ← region u t.appFn!.appArg!
    let r ← region (← resultView l) t.appArg!
    return ← mkAppM ``Kernel.Buffered.thenDo #[l,r]
  if t.isAppOf ``Kernel.allocate then
    return ← mkAppM ``Kernel.Buffered.allocate
      #[← transform u t.appFn!.appArg!,← transform u t.appArg!]
  if t.isAppOf ``Kernel.allocateRows then
    return ← mkAppM ``Kernel.Buffered.allocateRows
      #[t.appFn!.appFn!.appArg!,← transform u t.appArg!]
  if t.isAppOf ``Kernel.localArray then
    let extra ← mkAppM ``Reserve.same #[mkApp (mkConst ``List [.zero]) (mkConst ``Nat)]
    let v ← mkAppM ``Reserve.prod #[u,extra]
    return ← mkAppM ``Kernel.Buffered.localArray
      #[← transform u t.appFn!.appFn!.appArg!,← transform u t.appFn!.appArg!,
        ← region v t.appArg!]
  if t.isAppOf ``Kernel.loop then
    let h ← region u t.appArg!
    return ← mkAppM ``Kernel.Buffered.loop (#[h] ++ (← guardArgs u t.appFn!.appArg!))
  if t.isAppOf ``Kernel.branch then
    let l ← region u t.appFn!.appArg!
    let r ← region u t.appArg!
    let args ← guardArgs u t.appFn!.appFn!.appArg!
    return ← mkAppM ``Kernel.Buffered.branch (#[l,r] ++ args)
  unless u.isAppOf ``Reserve.prod do throwError "expected a product at {p}"
  let left := u.appFn!.appArg!
  let right := u.appArg!
  if t.isAppOf ``Kernel.first then
    return ← mkAppM ``Kernel.Buffered.first #[← region left t.appFn!.appArg!,right]
  if t.isAppOf ``Kernel.second then
    return ← mkAppM ``Kernel.Buffered.second #[← region right t.appFn!.appArg!,left]
  let slice := left.isAppOf ``IntervalBuffer.view && t.isAppOf ``Kernel.fold
  unless slice || (left.isAppOf ``Reserve.same && left.appArg!.isAppOf ``List) do
    throwError "a traversal needs a separate input sequence at {p}"
  let item := if slice then left.appArg! else left.appArg!.appArg!
  let single ← mkAppM ``Reserve.prod #[right,← mkAppM ``Reserve.same #[item]]
  if t.isAppOf ``Kernel.batch then
    return ← mkAppM ``Kernel.Buffered.batch #[← region single t.appArg!]
  if t.isAppOf ``Kernel.fold || t.isAppOf ``Kernel.scan then
    let step := t.appArg!
    let S := (← inferType single).appFn!.appArg!
    let h ← withLocalDeclD `pair S fun z => do
      expression single z (mkApp2 step (← mkAppM ``Prod.fst #[z]) (← mkAppM ``Prod.snd #[z]))
    let op := if slice then ``foldSlice else if t.isAppOf ``Kernel.fold then ``fold else ``scan
    return ← mkAppM op #[step,h]
  throwError "no reserve simulation for {p}"

end MachineKit.Control.Quote.Buffers
