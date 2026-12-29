import Engine.ConditionalCost
import Engine.Focus
import MachineKit.Growth
import MachineKit.ChargeBounds
import MachineKit.FoldGrowth
import MachineKit.InputViews

/-! Prices have a mathematical normal form, separate from code generation.
Only shape laws and comparisons of resource functions are used here. -/
-- Keep mathematical constructors visible until their shape laws have
-- had a chance to fire, even under projections from a previous call.
register_label_attr charge_bound
attribute [charge_atom] List.reverse List.replicate List.map List.range List.append HAppend.hAppend
  List.take List.drop List.filter List.flatten Engine.Kernel.scanResult Engine.Rectangle.tabulate

namespace MachineKit.Control.Growth
open Formalgo

/-- The selected charge is bounded by the larger polynomial envelope. -/
instance conditional {A : Type} [Formalgo.Code A Nat] (test : A → Prop) [DecidablePred test]
    {f g : A → Nat} [Growth f] [Growth g] :
    Growth (fun x => if test x then f x else g x) :=
  of_le (g := fun x => Nat.max (f x) (g x)) (fun x => by
    by_cases h : test x
    · simp only [if_pos h]; exact Nat.le_max_left _ _
    · simp only [if_neg h]; exact Nat.le_max_right _ _)

end MachineKit.Control.Growth

namespace MachineKit.Control.Quote
open Lean Meta

-- Eliminate aliases in budgets without unfolding arithmetic or entering
-- their proofs. Cost normalization is checked by conversion as well.
private partial def normalizeCost (atoms : List Name) (term : Expr) : MetaM Expr := do
  let t ← expose term (atoms ++ primitives ++ [``Nat.size, ``Nat.log, ``Nat.log2,
    ``HPow.hPow, ``List.sum])
  if t.isAppOfArity ``ite 5 then
    return mkApp2 t.appFn!.appFn! (← normalizeCost atoms t.appFn!.appArg!)
      (← normalizeCost atoms t.appArg!)
  if t.isAppOf ``List.sum then
    let mapped ← expose t.appArg! [``List.map]
    if mapped.isAppOf ``List.map then
      let items ← normalizeCost atoms mapped.appArg!
      let A := (← whnf (← inferType items)).appArg!
      let fee ← withLocalDeclD `item A fun i => do
        mkLambdaFVars #[i] (← normalizeCost atoms (mkApp mapped.appFn!.appArg! i))
      return mkApp t.appFn! (← mkAppM ``List.map #[fee,items])
  if t.isAppOf ``List.length then
    let xs ← expose t.appArg! (atoms ++ [``List.nil, ``List.cons] ++ primitives)
    if xs.isAppOf ``List.nil then return mkNatLit 0
    if xs.isAppOf ``List.cons then
      let rest ← mkAppM ``List.length #[xs.appArg!]
      return ← mkAppM ``Nat.add #[← normalizeCost atoms rest, mkNatLit 1]
  if t.isAppOf ``Nat.succ then
    return ← mkAppM ``Nat.add #[← normalizeCost atoms t.appArg!, mkNatLit 1]
  if t.isAppOf ``Nat.size || t.isAppOf ``Nat.log2 || t.isAppOf ``Nat.pred ||
      t.isAppOf ``List.length || t.isAppOf ``List.range then
    return mkApp t.appFn! (← normalizeCost atoms t.appArg!)
  if [``HAdd.hAdd, ``Nat.add, ``HMul.hMul, ``Nat.mul, ``HSub.hSub, ``Nat.sub,
      ``Min.min, ``Max.max, ``Nat.min, ``Nat.max, ``Nat.log, ``HPow.hPow].any (t.isAppOf ·) then
    return mkApp2 t.appFn!.appFn! (← normalizeCost atoms t.appFn!.appArg!)
      (← normalizeCost atoms t.appArg!)
  return t

def publicTimeWith (cost : Expr) (extraAtoms : List Name) : MetaM Expr := do
  let A := (← whnf (← inferType cost)).bindingDomain!
  let atoms := (← labelled `charge_atom).toList
  withLocalDeclD `x A fun x => do
    let raw ← normalizeCost (atoms ++ extraAtoms) (mkApp cost x)
    -- Identity and beta reduction can remain beneath projections. Keep
    -- closed coefficients opaque, since these may contain whole proofs.
    let clean ← Meta.transform raw (pre := fun e => do
      if !e.containsFVar x.fvarId! then return .done e
      if e.hasLooseBVars then return .continue
      if e.isAppOfArity ``id 2 then return .visit e.appArg!
      -- A service may cross an identity representation before its cost
      -- becomes a leaf. Keep the original argument of its size theorem.
      if (e.isAppOfArity ``Engine.Domain.decode 4 || e.isAppOfArity ``Engine.Domain.encode 4) &&
          e.appFn!.appArg!.isAppOf ``Engine.Domain.id then return .visit e.appArg!
      if let some (snd,p) := part? e then
        -- A named initialization or other transparent adapter can hide
        -- a projection of the original input from instance search.
        if p.isFVar || p.isProj || (part? p).isSome || !p.getAppFn.isConst then
          return .continue
        let v ← whnf p
        if v.isAppOf ``Prod.mk then
          return .visit (if snd then v.appArg! else v.appFn!.appArg!)
        if v != p && (v.isFVar || (part? v).isSome) then
          return .visit (← mkAppM (if snd then ``Prod.snd else ``Prod.fst) #[v])
      let t := e.headBeta
      if t != e then return .visit t
      return .continue)
    mkLambdaFVars #[x] clean

def publicTime (cost : Expr) : MetaM Expr := publicTimeWith cost []

namespace Work
open Engine

private theorem present {A : Type} {f g : A → Nat} (a b : A → Nat)
    (h : Dominated f g) (hf : ∀ x, a x = f x) (hg : ∀ x, b x = g x) :
    Dominated a b := by
  rwa [funext hf, funext hg]

private theorem times {A : Type} {f g : A → Nat} (h : Dominated f g) (k : Nat) :
    Dominated (fun x => f x * k) g := by
  simpa only [Nat.mul_comm _ k] using h.scale k

private theorem logBound {A : Type} (n : A → Nat) (base : A → Nat) :
    Dominated (fun x => Nat.log (base x) (n x)) n :=
  Dominated.of_le (fun _ => Nat.log_le_self _ _)

private theorem logProduct {A : Type} (n base : A → Nat) :
    Dominated (fun x => Nat.log (base x) (n x))
      (fun x => n x * Nat.log (base x) (n x)) := by
  apply Dominated.of_le
  intro x
  by_cases hn : n x = 0
  · simp [hn]
  · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)

private theorem mulRight {A : Type} {f g : A → Nat} (h : Dominated f g)
    (r : A → Nat) (pos : ∀ x, 0 < r x) :
    Dominated f (fun x => g x * r x) :=
  h.weaken (fun x => Nat.le_mul_of_pos_right _ (pos x))

private theorem mulLeft {A : Type} {f g : A → Nat} (h : Dominated f g)
    (l : A → Nat) (pos : ∀ x, 0 < l x) :
    Dominated f (fun x => l x * g x) :=
  h.weaken (fun x => Nat.le_mul_of_pos_left _ (pos x))

private theorem subtract {A : Type} {f g : A → Nat} (h : Dominated f g)
    (r : A → Nat) : Dominated (fun x => f x - r x) g :=
  (Dominated.of_le (f := fun x => f x - r x) (g := f) (fun _ => Nat.sub_le _ _)).trans h

private def sum (t : Expr) := t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add

-- A positive multiplicative factor may pay for either component.
private partial def positive (x t : Expr) : MetaM Expr := do
  let p ← mkAppM ``LT.lt #[mkNatLit 0, t]
  if !t.containsFVar x.fvarId! then
    for decl in ← getLCtx do
      if ← isDefEq decl.type p then return decl.toExpr
    if let some n ← numeral? t then
      if 0 < n then
        return ← mkDecideProof p
  if sum t then
    let l := t.appFn!.appArg!
    let r := t.appArg!
    if let some h ← observing? (positive x l) then
      mkAppM ``Nat.lt_of_lt_of_le #[h,← mkAppM ``Nat.le_add_right #[l,r]]
    else
      mkAppM ``Nat.lt_of_lt_of_le #[← positive x r,← mkAppM ``Nat.le_add_left #[r,l]]
  else throwError "cannot prove that {t} is positive"

-- Move a uniform factor out of a monomial. The residual product keeps
-- all its input-dependent factors, even where one of them may be zero.
private theorem carryLeft {a b k : Nat} (e : a = k * b) (c : Nat) :
    a * c = k * (b * c) := by rw [e, Nat.mul_assoc]

private theorem carryRight (c : Nat) {a b k : Nat} (e : a = k * b) :
    c * a = k * (c * b) := by rw [e, Nat.mul_left_comm]

private partial def factor? (x t : Expr) : MetaM (Option Expr) := do
  unless t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul do return none
  let a := t.appFn!.appArg!
  let b := t.appArg!
  if !a.containsFVar x.fvarId! then return some (← mkEqRefl t)
  if !b.containsFVar x.fvarId! then return some (← mkAppM ``Nat.mul_comm #[a,b])
  if let some e ← factor? x a then return some (← mkAppM ``carryLeft #[e,b])
  if let some e ← factor? x b then return some (← mkAppM ``carryRight #[a,e])
  return none

-- A charge may have a cheaper observation algorithm than its public
-- bound. Keep its precise expression until the implementation has been
-- planned. Comparisons can then use a proved public inequality.
private def upper? (x value : Expr) : MetaM (Option (Expr × Expr)) := do
  let some key := value.getAppFn.constName? | return none
  for n in ← labelled `charge_bound do
    let result : Option (Expr × Expr) ← withNewMCtxDepth do
      let thm ← mkConstWithFreshMVarLevels n
      let (args,_,conclusion) ← forallMetaTelescope (← inferType thm)
      unless conclusion.isAppOf ``LE.le do throwError "{n} must conclude an inequality"
      let lhs := conclusion.appFn!.appArg!
      unless lhs.isAppOf key && (← isDefEq lhs value) do return none
      let proof ← instantiateMVars (mkAppN thm args)
      if proof.hasMVar then return none
      let upper ← instantiateMVars conclusion.appArg!
      let f ← mkLambdaFVars #[x] value
      let g ← mkLambdaFVars #[x] upper
      let bound ← mkAppOptM ``Dominated.of_le
        #[none,some f,some g,some (← mkLambdaFVars #[x] proof)]
      return some (upper,bound)
    if result.isSome then return result
  return none

/-- Compare the charges of subcomputations, not the algorithms or their
answers. A charge can be paid by either summand of a proposed estimate. -/
private partial def coverUsing (seen : List Name) (x a b : Expr) : MetaM Expr := do
  let cover := coverUsing seen
  let bind := fun t => mkLambdaFVars #[x] t
  if ← isDefEq a b then return ← mkAppM ``Dominated.refl #[← bind a]
  if !a.containsFVar x.fvarId! then return ← mkAppM ``Dominated.const #[a,← bind b]
  if a.isAppOfArity ``ite 5 && b.isAppOfArity ``ite 5 then
    let aa := a.getAppArgs
    let bb := b.getAppArgs
    if ← isDefEq aa[1]! bb[1]! then
      if let some h ← observing? (do
        let yes ← cover x aa[3]! bb[3]!
        let no ← cover x aa[4]! bb[4]!
        mkAppM ``Dominated.iteWith #[← bind aa[1]!,← bind aa[2]!,← bind bb[2]!,yes,no]) then
        return h
  if a.isAppOf ``HSub.hSub || a.isAppOf ``Nat.sub then
    if let some h ← observing? (cover x a.appFn!.appArg! b) then
      return ← mkAppM ``subtract #[h,← bind a.appArg!]
  if sum a || a.isAppOf ``Max.max || a.isAppOf ``Nat.max then
    let both := if sum a then ``Dominated.add else ``Dominated.max
    return ← mkAppM both #[← cover x a.appFn!.appArg! b,← cover x a.appArg! b]
  if a.isAppOf ``HMul.hMul || a.isAppOf ``Nat.mul then
    let l := a.appFn!.appArg!
    let r := a.appArg!
    if !l.containsFVar x.fvarId! then
      return ← mkAppM ``Dominated.scale #[← cover x r b,l]
    if !r.containsFVar x.fvarId! then return ← mkAppM ``times #[← cover x l b,r]
    if let some e ← factor? x a then
      let rhs := (← inferType e).appArg!
      let residual ← cover x rhs.appArg! b
      let h ← mkAppM ``Dominated.scale #[residual,rhs.appFn!.appArg!]
      return ← mkAppM ``present #[← bind a, ← bind b, h, ← bind e, ← bind (← mkEqRefl b)]
  if sum b || b.isAppOf ``Max.max || b.isAppOf ``Nat.max then
    let left := if sum b then ``Dominated.left else ``Dominated.maxLeft
    let right := if sum b then ``Dominated.right else ``Dominated.maxRight
    let l := b.appFn!.appArg!
    let r := b.appArg!
    if let some h ← observing? (cover x a l) then
      return ← mkAppM left #[h,← bind r]
    if let some h ← observing? (cover x a r) then
      return ← mkAppM right #[h,← bind l]
  if b.isAppOf ``HMul.hMul || b.isAppOf ``Nat.mul then
    let l := b.appFn!.appArg!
    let r := b.appArg!
    if let some h ← observing? (do
      let pos ← bind (← positive x l)
      mkAppM ``mulLeft #[← cover x a r,← bind l,pos]) then return h
    if let some h ← observing? (do
      let pos ← bind (← positive x r)
      mkAppM ``mulRight #[← cover x a l,← bind r,pos]) then return h
    -- A uniform coefficient may be nested inside the product after
    -- distributing sums. Remove it only with a proof of positivity.
    if let some e ← factor? x b then
      if let some h ← observing? (do
        let rhs := (← inferType e).appArg!
        let k := rhs.appFn!.appArg!
        let pos ← bind (← positive x k)
        let h ← mkAppM ``mulLeft #[← cover x a rhs.appArg!,← bind k,pos]
        mkAppM ``present #[← bind a,← bind b,h,← bind (← mkEqRefl a),← bind e]) then
        return h
    -- Monadic tests are lifted out of a boolean expression by do notation.
    -- Check the shape before inspecting the two arguments of the logarithm.
    if a.isAppOfArity ``Nat.log 2 then
      if (← isDefEq a l) && (← isDefEq a.appArg! r) then
        return ← mkAppM ``present #[← bind a,← bind b,
          ← mkAppM ``logProduct #[← bind a.appArg!,← bind a.appFn!.appArg!],
          ← bind (← mkEqRefl a),← bind (← mkAppM ``Nat.mul_comm #[l,r])]
      if (← isDefEq a r) && (← isDefEq a.appArg! l) then
        return ← mkAppM ``logProduct #[← bind a.appArg!,← bind a.appFn!.appArg!]
  if a.isAppOf ``Nat.log then
    if let some h ← observing? (cover x a.appArg! b) then
      return ← mkAppM ``Dominated.trans #[← mkAppM ``logBound
        #[← bind a.appArg!,← bind a.appFn!.appArg!],h]
  if a.isAppOfArity ``ite 5 then
    let args := a.getAppArgs
    return ← mkAppOptM ``Dominated.iteLeft
      #[none,none,none,none,some (← bind args[1]!),some (← bind args[2]!),
        some (← cover x args[3]! b),some (← cover x args[4]! b)]
  if b.isAppOfArity ``ite 5 then
    let args := b.getAppArgs
    return ← mkAppOptM ``Dominated.iteRight
      #[none,none,none,none,some (← bind args[1]!),some (← bind args[2]!),
        some (← cover x a args[3]!),some (← cover x a args[4]!)]
  if let some law ← foldLengthBound? a then
    let upper := (← inferType law).appArg!
    let cert ← mkAppOptM ``Dominated.of_le
      #[none,some (← bind a),some (← bind upper),some (← bind law)]
    return ← mkAppM ``Dominated.trans #[cert,← cover x upper b]
  -- Use a registered upper bound at most once for each head on a
  -- proof branch, even when two optional suppliers refer to each other.
  if let some key := a.getAppFn.constName? then
    if !seen.contains key then
      if let some (upper,proof) ← upper? x a then
        return ← mkAppM ``Dominated.trans #[proof,← coverUsing (key :: seen) x upper b]
  throwError "cannot bound the charge {a} by {b}. Give a Dominated proof with .within"

-- Distribute products only if a structural comparison failed. This
-- preserves compact prices for the common case and keeps zero factors
-- exact. In particular, n can be charged to n * (m + 1), but not n * m.
private def polynomialContext : MetaM Simp.Context := do
  let mut laws : SimpTheorems := {}
  for n in [``Nat.add_mul, ``Nat.mul_add, ``Nat.mul_one, ``Nat.one_mul,
            ``Nat.zero_mul, ``Nat.mul_zero, ``Nat.mul_assoc, ``Nat.mul_comm,
            ``Nat.mul_left_comm] do
    laws ← laws.addConst n
  Simp.mkContext {failIfUnchanged := false} #[laws]

-- Reorder and distribute only the polynomial, treating its leaves as
-- variables. A constant coefficient may be a projection of an existence
-- proof for a whole subroutine. Reducing or sorting inside that proof
-- is both expensive and irrelevant to the comparison.
private partial def leaves (t : Expr) (acc : Array Expr) : Array Expr :=
  if sum t || t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul then
    leaves t.appArg! (leaves t.appFn!.appArg! acc)
  else if t.isRawNatLit || t.isConstOf ``Nat.zero || t.isAppOf ``OfNat.ofNat || acc.contains t then
    acc
  else acc.push t

private def distribute (l r : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let terms := leaves r (leaves l #[])
  let ctx ← polynomialContext
  let rec visit (toBind : List Expr) (xs : Array Expr) : MetaM (Expr × Expr × Expr × Expr) := do
    match toBind with
    | _ :: rest =>
      withLocalDeclD `atom (mkConst ``Nat) fun x => visit rest (xs.push x)
    | [] =>
      let simplify := fun (t : Expr) => do
        let body := t.replace fun e => (terms.findIdx? (· == e)).map fun i => xs[i]!
        let (u,_) ← simp body ctx
        return (u.expr.replaceFVars xs terms, (← u.getProof).replaceFVars xs terms)
      let (a,ha) ← simplify l
      let (b,hb) ← simplify r
      return (a,b,ha,hb)
  visit terms.toList #[]

private def cover (x a b : Expr) : MetaM Expr := coverUsing [] x a b

private def comparePrices (x : Expr) (l r : Simp.Result) : MetaM (Expr × Expr × Expr) := do
  if let some h ← observing? (cover x l.expr r.expr) then
    return (h, ← l.getProof, ← r.getProof)
  -- Eliminating a fixed observation can reveal aliases in the seed.
  -- Normalize these before sorting factors in the polynomial estimate.
  let atoms := (← labelled `charge_atom).toList
  -- Distributivity and commutativity are stated using the overloaded
  -- operations. Give primitive arithmetic the same syntactic heads.
  let canonical := fun t => do
    Meta.transform (← normalizeCost atoms t) (pre := fun e => do
      if sum e || e.isAppOf ``Nat.mul || e.isAppOf ``HMul.hMul then return .continue
      return .done e) (post := fun e => do
      if e.isAppOfArity ``Nat.add 2 || e.isAppOfArity ``Nat.mul 2 then
        let op := if e.isAppOf ``Nat.add then ``HAdd.hAdd else ``HMul.hMul
        return .done (← mkAppM op #[e.appFn!.appArg!,e.appArg!])
      return .continue)
  let (a,b,ha,hb) ← distribute (← canonical l.expr) (← canonical r.expr)
  return (← cover x a b, ← mkEqTrans (← l.getProof) ha, ← mkEqTrans (← r.getProof) hb)

-- Prices observe mathematical fields. Erase the navigation used to
-- update them before inspecting whether a loop changes a dimension.
private theorem root_get {A : Type} (x : A) : (Focus.root A).get x = x := rfl

private theorem fst_get {A B C : Type} (p : Focus A (B × C)) (x : A) :
    p.fst.get x = (p.get x).1 := rfl

private theorem snd_get {A B C : Type} (p : Focus A (B × C)) (x : A) :
    p.snd.get x = (p.get x).2 := rfl

/-- Use the same proved identities for the entry budget and the final
work comparison. This includes projections stable through inner loops. -/
def priceContext : MetaM (Simp.Context × Simp.Simprocs) := do
  let mut laws : SimpTheorems := {}
  for n in [``root_get,``fst_get,``snd_get,
            ``List.length_cons,``List.length_nil,
            ``List.length_map,``List.length_append,``List.length_range,``List.length_replicate,
            ``Rectangle.length_tabulate,``List.length_reverse,``Kernel.scanResult_length,
            ``ListWork.flatten,``Nat.log2_eq_log_two] do
    laws ← laws.addConst n
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[← Input.identities `source_size laws]
  let sums ← Simp.Simprocs.add {} ``aggregate true
  let sums ← Simp.Simprocs.add sums ``invariantCharge true
  let sums ← Simp.Simprocs.add sums ``finalFirst true
  let sums ← Simp.Simprocs.add sums ``finalSecond true
  let sums ← Simp.Simprocs.add sums ``finalLength true
  return (ctx,sums)

def comparison (a b : Expr) : MetaM Expr := do
  let A := (← whnf (← inferType a)).bindingDomain!
  let (ctx,sums) ← priceContext
  withLocalDeclD `input A fun x => do
    let (l,_) ← simp (mkApp a x) ctx #[sums]
    let (r,_) ← simp (mkApp b x) ctx #[sums]
    let compare := fun (left : Simp.Result) (price : Expr) => do
      let (h,pl,pr) ← comparePrices x left r
      mkAppM ``present #[price,b,h,← mkLambdaFVars #[x] pl,← mkLambdaFVars #[x] pr]
    try
      compare l a
    catch original =>
      -- A nested sum can contain a data-dependent conditional even after
      -- collecting equal charges. Compare both alternatives pointwise.
      let some bound ← branchBound? l.expr | throw original
      let upper := (← inferType bound).appArg!
      let fee ← mkLambdaFVars #[x] upper
      let (u,_) ← simp upper ctx #[sums]
      let le ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[← l.getProof],bound]
      let proof ← mkAppOptM ``Dominated.of_le
        #[some A,some a,some fee,some (← mkLambdaFVars #[x] le)]
      mkAppM ``Dominated.trans #[proof, ← compare u fee]

/-- Request a particular mathematical estimate. If structural accounting
does not suffice the author may prove the comparison independently. -/
def charge (proof : Expr) (estimate : Syntax) : Lean.Elab.TermElabM Expr := do
  let ty ← inferType proof
  let op ← if ty.isAppOf ``Kernel.Solves then pure ``Kernel.Solves.within
    else if ty.isAppOf ``Kernel.RunsIn then pure ``Kernel.RunsIn.within
    else throwError "expected a Solves or RunsIn theorem"
  let cost ← publicTime ty.appArg!
  let e ← Lean.Elab.Term.elabTerm estimate (some (← inferType cost))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let claim ← instantiateMVars e
  let fact ← comparison cost (← publicTime claim)
  mkAppM op #[proof,fact]

end Work
end MachineKit.Control.Quote
