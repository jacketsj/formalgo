import Engine.Alignment
import Engine.Provision
import Engine.KernelProduct
import Engine.Supplies
import Engine.Algorithm
import MachineKit.ReserveControl
import MachineKit.InitialAllowance
import MachineKit.QuoteEstimate
import MachineKit.ReserveCosts

/-! At a public entry point, substitute independent blank sequences for
the empty list fields in the initial state. Allocate their capacity from
a single time estimate for the entire run. -/
namespace MachineKit.Control.Quote.Buffers
open Lean Meta Engine

private theorem reassociate {A B C D : Type} {p : Kernel A C}
    {f : A → B} {q : Kernel B C} (eq : p = (Kernel.act f).thenDo q) (r : Kernel C D) :
    p.thenDo r = (Kernel.act f).thenDo (q.thenDo r) := by
  rw [eq, Kernel.thenDo_assoc]

private theorem changeSource {A B : Type} {p q : Kernel A B}
    {goal : A → B → Prop} {time : A → Nat} (eq : p = q) (h : p.Solves goal time) :
    q.Solves goal time := eq ▸ h

private theorem changeSourceOn {A B E : Type} {p q : Kernel A B}
    {d : Domain E A} {goal : E → B → Prop} {time : A → Nat}
    (eq : p = q) (h : p.SolvesOn d goal time) : q.SolvesOn d goal time := eq ▸ h

private theorem stepLeft {A B C : Type} {p q : Kernel A B}
    (eq : p = q) (tail : Kernel B C) : p.thenDo tail = q.thenDo tail := by rw [eq]

/-- Lift a single action through any number of untouched product fields.
A nested component can thus initialize its own buffers while the rest of
the caller is passed through unchanged. -/
private partial def single? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let t ← expose p ops
  if t.isAppOf ``Kernel.act then return some (t,← mkEqRefl t)
  let first := t.isAppOf ``Kernel.first
  unless first || t.isAppOf ``Kernel.second do return none
  let some (op,h) ← single? t.appFn!.appArg! | return none
  let eq ← mkAppM (if first then ``Kernel.first_act else ``Kernel.second_act)
    #[op.appArg!,t.appArg!]
  let A ← inferType op
  let lift ← withLocalDeclD `op A fun q =>
    mkLambdaFVars #[q] (mkApp2 t.appFn!.appFn! q t.appArg!)
  let full ← mkEqTrans (← mkCongrArg lift h) eq
  return some ((← inferType eq).appArg!,full)

private partial def initial? (p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let t ← expose p ops
  unless t.isAppOf ``Kernel.thenDo do return none
  let l ← expose t.appFn!.appArg! ops
  if let some (op,eq) ← single? l then
    return some (op.appArg!,t.appArg!,← mkAppM ``stepLeft #[eq,t.appArg!])
  let some (f,tail,h) ← initial? l | return none
  return some (f,← mkAppM ``Kernel.thenDo #[tail,t.appArg!],
    ← mkAppM ``reassociate #[h,t.appArg!])

-- Traverse only initial data fields. A list mentioned in a specification,
-- guard or intermediate calculation never requests a new allocation.
private inductive Seed where
  | empty (item : Expr)
  | pair (a b : Seed)
  | cons (head : Expr) (rest : Seed)
  | value (t : Expr)

private partial def seed (e : Expr) : MetaM Seed := do
  let t ← expose e heads
  if t.isAppOf ``List.nil then return .empty t.appArg!
  if t.isAppOf ``Prod.mk then return .pair (← seed t.appFn!.appArg!) (← seed t.appArg!)
  if t.isAppOf ``List.cons then return .cons t.appFn!.appArg! (← seed t.appArg!)
  return .value t

private def Seed.items : Seed → Array Expr
  | .empty a => #[a]
  | .pair l r => l.items ++ r.items
  | .cons _ t => t.items
  | .value _ => #[]

private def Seed.fill (x a : Expr) (blank : Array Expr) : Seed → MetaM (Expr × Array Expr)
  | .empty _ => pure (blank.back!,blank.pop)
  | .pair l r => do
    let (left,b) ← l.fill x a blank
    let (right,c) ← r.fill x a b
    return (← mkAppM ``Prod.mk #[left,right],c)
  | .cons head tail => do
    let (rest,b) ← tail.fill x a blank
    return (← mkAppM ``List.cons #[head.replaceFVar x a,rest],b)
  | .value t => pure (t.replaceFVar x a,blank)

def prepare? (f : Expr) : MetaM (Option (Expr × Expr)) := do
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let tree ← seed (mkApp f x)
    let items := tree.items
    if items.isEmpty then return none
    let mut plan ← mkAppM ``Provision.root #[A]
    for item in items do
      plan ← mkAppOptM ``Provision.fresh #[none,none,none,none,none,none,none,
        some plan,some item,none]
    let u := (← inferType plan).appFn!.appFn!.appFn!.appArg!
    let B := (← inferType u).appFn!.appArg!
    withLocalDeclD `initial B fun z => do
      let mut vars := #[]
      let mut orig := z
      for _ in items do
        vars := vars.push (← mkAppM ``Prod.snd #[orig])
        orig ← mkAppM ``Prod.fst #[orig]
      let (e,_) ← tree.fill x orig vars
      return some (plan, ← expression u z e)

private def Recovers {A X : Type} (u : Reserve A X) (f : X → A) :=
  ∀ a x, u.fits 0 a x → f x = a

private theorem same (A : Type) : Recovers (Reserve.same A) id := fun _ _ h => h

private theorem slice (A : Type) : Recovers (IntervalBuffer.view A)
    (fun x => (x.2.2.drop x.1).take (x.2.1 - x.1)) := fun _ _ h => h.2.2.2.symm

private theorem both {A B X Y : Type} {u : Reserve A X} {v : Reserve B Y}
    {f : X → A} {g : Y → B} (l : Recovers u f) (r : Recovers v g) :
    Recovers (u.prod v) (fun x => (f x.1,g x.2)) :=
  fun _ _ h => Prod.ext (l _ _ h.1) (r _ _ h.2)

private partial def recover (v : Expr) : MetaM Expr := do
  if v.isAppOf ``Reserve.same then return ← mkAppM ``same #[v.appArg!]
  if v.isAppOf ``IntervalBuffer.view then return ← mkAppM ``slice #[v.appArg!]
  if v.isAppOf ``Reserve.prod then
    return ← mkAppM ``both #[← recover v.appFn!.appArg!,← recover v.appArg!]
  throwError "no final observation for {v}"

private def introduced? (proof : Expr) : MetaM (Option Expr) := do
  let ty ← inferType proof
  let on := ty.isAppOf ``Kernel.SolvesOn
  let p := (if on then ty.appFn! else ty).appFn!.appFn!.appArg!
  let some (f,tail,eq) ← initial? p | return none
  let some (init,first) ← prepare? f | return none
  let rest ← region (← destination first) tail
  let last ← resultView rest
  let h ← mkAppM (if on then ``changeSourceOn else ``changeSource) #[eq,proof]
  if last.isAppOf ``Reserve.same then
    let law := if on then ``Provision.solveOn else ``Provision.solve
    return some (← mkAppM law #[init,first,rest,h])
  let finish ← recover last
  let law := if on then ``Provision.recoverOn else ``Provision.recover
  return some (← mkAppM law #[init,first,rest,(← inferType finish).appArg!,finish,h])

private theorem supplySource {A B V : Type} {v : V} {p r : Kernel A B}
    {q : Kernel (A × V) B} (eq : p = r) (h : Kernel.Supply v r q) :
    Kernel.Supply v p q := eq.symm ▸ h

/-- Distribute products only as far as the next sequencing boundary.
This exposes a compound component's initializations without inlining the
component under loops or branches. -/
private partial def series? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let t ← expose p ops
  if t.isAppOf ``Kernel.thenDo then return some (t,← mkEqRefl t)
  let first := t.isAppOf ``Kernel.first
  unless first || t.isAppOf ``Kernel.second do return none
  let some (op,h) ← series? t.appFn!.appArg! | return none
  let eq ← mkAppM (if first then ``Kernel.first_thenDo else ``Kernel.second_thenDo)
    #[op.appFn!.appArg!,op.appArg!,t.appArg!]
  let lift ← withLocalDeclD `op (← inferType op) fun q =>
    mkLambdaFVars #[q] (mkApp2 t.appFn!.appFn! q t.appArg!)
  let full ← mkEqTrans (← mkCongrArg lift h) eq
  return some ((← inferType eq).appArg!,full)

/-- Pull just the constant seeds out of a later initialization. The
earlier computations retain their original inputs and outputs. -/
private partial def supply? (p : Expr) : MetaM (Option Expr) := do
  let t ← expose p ops
  if t.isAppOf ``Kernel.thenDo then
    let prev := t.appFn!.appArg!
    if let some h ← supply? prev then
      return some (← mkAppM ``Kernel.Supply.after #[h,t.appArg!])
    if let some h ← supply? t.appArg! then
      return some (← mkAppM ``Kernel.Supply.before #[prev,h])
    return none
  if let some (compound,eq) ← series? t then
    let some h ← supply? compound | return none
    return some (← mkAppM ``supplySource #[eq,h])
  -- A component may initialize its private fields under any number of
  -- first/second lifts, with a caller's state already live.
  let some (op,source) ← single? t | return none
  let f := op.appArg!
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let tree ← seed (mkApp f x)
    let items := tree.items
    if items.isEmpty then return none
    let mut v ← mkAppOptM ``List.nil #[some items[0]!]
    for item in items.extract 1 items.size do
      v ← mkAppM ``Prod.mk #[v, ← mkAppOptM ``List.nil #[some item]]
    let supplied ← mkAppM ``Prod #[A,← inferType v]
    withLocalDeclD `supplied supplied fun y => do
      let mut args := #[]
      let mut rest ← mkAppM ``Prod.snd #[y]
      for _ in items.extract 1 items.size do
        args := args.push (← mkAppM ``Prod.snd #[rest])
        rest ← mkAppM ``Prod.fst #[rest]
      let (out,_) ← tree.fill x (← mkAppM ``Prod.fst #[y]) (args.push rest)
      let g ← mkLambdaFVars #[y] out
      let eq ← mkLambdaFVars #[x] (← mkEqRefl (mkApp f x))
      let h ← mkAppM ``Kernel.Supply.action #[v,f,g,eq]
      if t.isAppOf ``Kernel.act then return some h
      return some (← mkAppM ``supplySource #[source,h])

-- The transformation replaces every constant empty field in one
-- initializer by a projection of the new input. No additional empty
-- fields are inserted into the body, so this pass strictly progresses.
private partial def collect (h : Expr) : MetaM Expr := do
  let some step ← supply? (← inferType h).appArg! | return h
  collect (← mkAppM ``Kernel.Supplies.extend #[h,step])

def buffered? (proof : Expr) (atEntry := false) : MetaM (Option Expr) := do
  let ty ← inferType proof
  let on := ty.isAppOf ``Kernel.SolvesOn
  let p := (if on then ty.appFn! else ty).appFn!.appFn!.appArg!
  let some first ← supply? p | return none
  -- When this region is called repeatedly, only its inputs are available
  -- for sizing storage. Solve this before introducing the buffers.
  let proof ← if atEntry then do
      let some priced ← Work.initialAllowance? proof | pure proof
      pure priced
    else pure proof
  let start ← mkAppM ``Kernel.Supplies.start #[p]
  let h ← mkAppM ``Kernel.Supplies.extend #[start,first]
  let all ← collect h
  if h == all then
    -- A single direct initializer needs no additional preparation.
    if let some solved ← introduced? proof then return some solved
  let introLaw := if on then ``Kernel.Supplies.solvesOn else ``Kernel.Supplies.solves
  let some solved ← introduced? (← mkAppM introLaw #[all,proof]) | return none
  let law := if on then ``Kernel.SolvesOn.squeeze else ``Kernel.Solves.squeeze
  return some (← mkAppM law #[solved])

/-- Computing a reservation by a proved plan preserves the original
initial state, and adds the plan's actual work to the provisioned budget. -/
private theorem computeInitialOn {A B C E : Type} {f : A → B} {q : Kernel B C}
    {d : Domain E A} {goal : E → C → Prop} {time : A → Nat}
    (a : Algorithm f) (h : ((Kernel.act f).thenDo q).SolvesOn d goal time) :
    (a.kernel.thenDo q).SolvesOn d goal (fun x => a.cost x + time x) := by
  intro x
  obtain ⟨z, k, ⟨y, i, j, ⟨rfl, rfl⟩, run, rfl⟩, hz, hk⟩ := h x
  exact (a.correct (d.encode x)).thenDo (by
    rintro _ rfl
    exact ⟨z, j, run, hz, by omega⟩)

private theorem computeInitial {A B C : Type} {f : A → B} {q : Kernel B C}
    {goal : A → C → Prop} {time : A → Nat}
    (a : Algorithm f) (h : ((Kernel.act f).thenDo q).Solves goal time) :
    (a.kernel.thenDo q).Solves goal (fun x => a.cost x + time x) :=
  computeInitialOn (d := Domain.id A) a h

private def computeReserve? (proof : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← inferType proof
  let on := ty.isAppOf ``Kernel.SolvesOn
  let p := (if on then ty.appFn! else ty).appFn!.appFn!.appArg!
  let some (f,_,eq) ← initial? p | return none
  let some a ← Costs.prepare? f | return none
  let h ← mkAppM (if on then ``changeSourceOn else ``changeSource) #[eq,proof]
  let result ← mkAppM (if on then ``computeInitialOn else ``computeInitial) #[a,h]
  return some (result, ← mkAppM ``Algorithm.cost #[a])

-- Any charged kernel supplies a positive budget, even if the first
-- operation is an allocation or a loop. Do not depend on the presence
-- of a particular initialization action.
private theorem initialPositiveOn {A B E : Type} {p : Kernel A B}
    {d : Domain E A} {goal : E → B → Prop} {time : A → Nat}
    (paid : p.Charged) (h : p.SolvesOn d goal time)
    (x : E) : 0 < time (d.encode x) := by
  obtain ⟨_, _, hr, _, hc⟩ := h x
  exact Nat.lt_of_lt_of_le (paid.positive hr) hc

private theorem initialPositive {A B : Type} {p : Kernel A B}
    {goal : A → B → Prop} {time : A → Nat}
    (paid : p.Charged) (h : p.Solves goal time) (x : A) : 0 < time x :=
  initialPositiveOn (d := Domain.id A) paid h x

-- Expose just the path of the first charge. The other factors and the
-- continuation stay abstract even for large subroutine compositions.
private partial def charged (p : Expr) : MetaM Expr := do
  let t ← expose p ops
  if t.isAppOf ``Kernel.thenDo then
    let left := t.appFn!.appArg!
    return ← mkAppOptM ``Kernel.Charged.thenDo
      #[none,none,none,some left,some t.appArg!,some (← charged left)]
  if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
    let lift := if t.isAppOf ``Kernel.first then ``Kernel.Charged.first else ``Kernel.Charged.second
    let inner := t.appFn!.appArg!
    return ← mkAppOptM lift #[none,none,some inner,some t.appArg!,some (← charged inner)]
  synthInstance (← mkAppM ``Kernel.Charged #[t])

private theorem factors {a b : Nat} (h : 0 < a * b) : 0 < a ∧ 0 < b := by
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

-- Only expose constant factors at the root of the price expression.
-- The other factors are allowed to vanish on arbitrary inputs.
private partial def scales (x value t pos : Expr) : MetaM (Array Expr) := do
  if !t.containsFVar x.fvarId! then return #[pos]
  unless t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul do return #[]
  let both ← mkAppOptM ``factors #[some (t.appFn!.appArg!.replaceFVar x value),
    some (t.appArg!.replaceFVar x value),some pos]
  return (← scales x value t.appFn!.appArg! (← mkAppM ``And.left #[both])) ++
    (← scales x value t.appArg! (← mkAppM ``And.right #[both]))

private def scaleProofs (proof time : Expr) : MetaM (Array Expr) := do
  let ty ← inferType proof
  let on := ty.isAppOf ``Kernel.SolvesOn
  let p := (if on then ty.appFn! else ty).appFn!.appFn!.appArg!
  let paid ← charged p
  let A := (← whnf (← inferType time)).bindingDomain!
  let point ← mkAppOptM ``default #[some A,none]
  let d := ty.appFn!.appFn!.appArg!
  let sample ← if on then mkAppM ``Domain.decode #[d,point] else pure point
  let value ← if on then mkAppM ``Domain.encode #[d,sample] else pure point
  let pos ← mkAppM (if on then ``initialPositiveOn else ``initialPositive) #[paid,proof,sample]
  withLocalDeclD `arg A fun x => do
    let fixed ← scales x value (mkApp time x).headBeta pos
    for t in fixed do check t
    return fixed

private def compareCost (proof cost : Expr) : MetaM Expr := do
  let time ← publicTime (← inferType proof).appArg!
  let actual ← publicTime cost
  let facts := (← observing? (scaleProofs proof time)).getD #[]
  let rec applyFacts : List Expr → MetaM Expr
    | [] => Work.comparison actual time
    | fact :: rest => do
      withLocalDeclD `positiveCoefficient (← inferType fact) fun v => do
        let fee ← applyFacts rest
        return fee.replaceFVar v fact
  applyFacts facts.toList

private theorem paysProvision {A : Type} {cost time : A → Nat} (fee : Dominated cost time)
    (k : Nat) : Dominated (fun x => cost x + k * (time x + 1)) time :=
  Dominated.add fee ⟨k, fun _ => le_rfl⟩

/-- Reuse an implementation proof with a different private state. -/
private def replacePlan {A B : Type} (f : A → B) {q : Kernel A B} {time : A → Nat}
    (h : q.Solves (fun a b => b = f a) time) : Algorithm f :=
  ⟨q, time, h⟩

/-- Prepare temporary storage while the mathematical cost of a subroutine
is still available. Skip plans whose results carry a live buffer. -/
def prepareCall (a : Expr) (atEntry := false) : MetaM Expr := do
  let proof ← mkAppM ``Algorithm.correct #[a]
  let some h ← buffered? proof atEntry | return a
  let inner := if h.isAppOf ``Kernel.Solves.squeeze then h.appArg! else h
  unless inner.isAppOf ``Provision.solve do return a
  let f := (← inferType a).appArg!
  let some (ready,cost) ← computeReserve? h | return ← mkAppM ``replacePlan #[f,h]
  -- A prepass must fit the callee's price. Otherwise keep its storage
  -- request visible to the enclosing loop or its adaptive supplier.
  if (← observing? (compareCost proof cost)).isNone then return a
  mkAppM ``replacePlan #[f,ready]

def lower? (proof : Expr) (next : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let some provisioned ← buffered? proof | return none
  let coefficient := (← inferType provisioned).appArg!.bindingBody!.appFn!.appArg!
  let ty ← inferType proof
  let some (ready,cost) ← computeReserve? provisioned |
    return some (← Work.uniform (← next provisioned) ty coefficient)
  let fee ← compareCost proof cost
  let price ← mkAppM ``paysProvision #[fee,coefficient]
  let price ← if ty.isAppOf ``Kernel.SolvesOn then
    mkAppM ``Dominated.comp #[price, ← mkAppM ``Domain.encode #[ty.appFn!.appFn!.appArg!]]
    else pure price
  return some (← Work.restate (← next ready) price)

end MachineKit.Control.Quote.Buffers
