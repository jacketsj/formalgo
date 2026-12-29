import Engine.Method

/-!
# Output sizes along arbitrary method executions

The budget measures growth of a chosen observation of the state.
Every branch, including responses to a malformed input, is covered.
The result may be used to charge subsequent allocations and scans.
-/

namespace Engine.Method

variable {Q : Type} {R : Q → Type} {A B I : Type}

/-- The observed size can increase by at most delta. -/
def Grows (size : A → Nat) (base delta : Nat) (p : Method R A) :=
  p.Ensures (fun a => size a ≤ base + delta)

namespace Grows

variable {base d e : Nat} {size : A → Nat} {weight : B → Nat}
    {p : Method R A} {f : A → Method R B}

-- Sketch: Extend the numerical allowance at each possible answer.
theorem mono (h : Grows size base d p) (he : d ≤ e) :
    Grows size base e p :=
  Ensures.weaken h fun _ ha => le_trans ha (Nat.add_le_add_left he _)

-- Sketch: Ignore a service reply whose only effect is to select
-- between continuations satisfying the same bound.
theorem any (k : ∀ a, Grows weight base d (f a)) :
    Grows weight base d (p >>= f) :=
  (ensures_bind _ _ _).mpr (any_reply _ _ k)

-- Sketch: Project the first answer to seed the next size estimate.
theorem bind (h : Grows size base d p) (e : Nat)
    (k : ∀ a, Grows weight (size a) e (f a)) :
    Grows weight base (d + e) (p >>= f) := by
  apply (ensures_bind _ _ _).mpr
  exact Ensures.weaken h fun a ha => Ensures.weaken (k a) fun b hb => by omega

-- Sketch: Summing the per-entry increases counts repetitions too.
theorem fold (size : A → Nat) (step : A → I → Method R A) (delta : I → Nat)
    (h : ∀ a i, Grows size (size a) (delta i) (step a i))
    (xs : List I) (a : A) :
    Grows size (size a) (xs.map delta).sum (xs.foldlM step a) := by
  induction xs generalizing a with
  | nil => exact (ensures_pure _ _).mpr (Nat.le_refl _)
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, List.foldlM_cons]
    exact (h a i).bind _ ih

end Grows
end Engine.Method
