import Engine.AccessQuote

/-! Distribute a branch through an operation before reflecting a request.
The resulting equality is checked as part of the compiler proof. -/
namespace Engine.Access

theorem return_if (c : Prop) [Decidable c] (x y : ℕ) :
    (pure (if c then x else y) : Txn ℕ) = (if c then pure x else pure y) := by
  split <;> rfl

theorem read_if (c : Prop) [Decidable c] (x y : ℕ) :
    read (if c then x else y) = (if c then read x else read y) := by
  split <;> rfl

theorem write_if (c : Prop) [Decidable c] (k x y : ℕ) :
    write k (if c then x else y) = (if c then write k x else write k y) := by
  split <;> rfl

theorem key_if (c : Prop) [Decidable c] (k j x : ℕ) :
    write (if c then k else j) x = (if c then write k x else write j x) := by
  split <;> rfl

theorem bind_if {α : Type} (c : Prop) [Decidable c] (x y : Txn α) (k : α → Txn ℕ) :
    ((if c then x else y) >>= k) = (if c then x >>= k else y >>= k) := by
  split <;> rfl

open Lean Meta

/-- Returns code and a proof that interpreting the code gives the original request. -/
def reflectRequest (f : Expr) : MetaM (Expr × Expr) := do
  try
    return (← quoteRequest f, ← mkEqRefl f)
  catch _ =>
    let mut thms : SimpTheorems := {}
    for name in [``return_if, ``read_if, ``write_if, ``key_if, ``bind_if, ``ite_not] do
      thms ← thms.addConst name
    let ctx ← Simp.mkContext (simpTheorems := #[thms])
      (congrTheorems := (← getSimpCongrTheorems))
    let body := (← unfoldDefinition? f true).getD f
    let (r, _) ← simp body ctx
    return (← quoteRequest r.expr, ← mkEqSymm (← r.getProof))

end Engine.Access
