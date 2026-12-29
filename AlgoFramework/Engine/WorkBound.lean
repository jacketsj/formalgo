import Engine.Plan
import Lean

/-! Publish a plan's resource theorem in the vocabulary of its components.
Additional providers participate by giving simp lemmas for their budgets. -/
namespace Engine.Plan
variable {A B C : Type}

@[simp] theorem event_budget (p : Nat) (x : A) : (event p x).budget = p := rfl
@[simp] theorem map_budget (f : A → B) (a : Plan A) : (a.map f).budget = a.budget := rfl
@[simp] theorem zipWith_budget (f : A → B → C) (a : Plan A) (b : Plan B) :
    (zipWith f a b).budget = a.budget + b.budget := rfl
@[simp] theorem bind_budget (a : Plan A) (f : A → Plan B) :
    (a.bind f).budget = a.budget + (f a.value).budget := rfl
@[simp] theorem thenWithin_budget (a : Plan A) (f : A → Plan B) (limit : Nat)
    (h : ∀ x, (f x).budget ≤ limit) :
    (a.thenWithin f limit h).budget = a.budget + limit := rfl

theorem publish (a : Plan A) {b : Nat} (eq : a.budget = b) : a.spent ≤ b :=
  a.bound.trans_eq eq

open Lean Meta Elab Command

/-- Introduce all of a declaration's parameters and evaluate only the bound.
The left side of the theorem always names the original computation. -/
elab "derive_work " n:ident " for " f:ident ids:ident* : command =>
  liftTermElabM do
    let decl ← resolveGlobalConstNoOverload f
    let info ← getConstInfo decl
    let mut thms := (← getSimpTheorems).addDeclToUnfoldCore decl
    for id in ids do
      thms := thms.addDeclToUnfoldCore (← resolveGlobalConstNoOverload id)
    let ctx ← Simp.mkContext (simpTheorems := #[thms])
      (congrTheorems := (← getSimpCongrTheorems))
    let proof ← forallTelescope info.type fun xs _ => do
      let job := mkAppN (mkConst decl (info.levelParams.map Level.param)) xs
      let budget ← mkAppM ``Plan.budget #[job]
      let (r,_) ← simp budget ctx #[← Simp.getSimprocs]
      let proof ← mkAppM ``publish #[job, ← r.getProof]
      mkLambdaFVars xs (← instantiateMVars proof)
    let name := (← getCurrNamespace) ++ n.getId
    addDecl (.thmDecl { name, type := ← inferType proof, value := proof, levelParams := info.levelParams })

end Engine.Plan
