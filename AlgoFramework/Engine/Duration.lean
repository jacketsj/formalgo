import Engine.Dynamics
import Mathlib.Data.Nat.Basic

/-! Measure a path independently of why its steps are legal. The same
mathematical transition system can be analyzed in several units. -/
namespace Engine.Dynamics
variable {S O : Type*}

/-- A finite prefix, including prefixes that have yet to return. -/
inductive Path (a : Dynamics S O) (fee : S → S → Nat) : S → S → Nat → Prop
  | nil (s : S) : Path a fee s s 0
  | cons {s t u n} : a.step s t → Path a fee t u n → Path a fee s u (fee s t + n)

variable {a b : Dynamics S O} {fee : S → S → Nat} {s t u : S} {n m : Nat}
    {cap : S → Nat}

theorem Path.append (p : a.Path fee s t n) (q : a.Path fee t u m) :
    a.Path fee s u (n + m) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => rw [Nat.add_assoc]; exact .cons h (ih q)

theorem Path.reach (p : a.Path fee s t n) : a.Reach s t := by
  induction p with
  | nil => exact .refl
  | cons h _ ih => exact .head h ih

def Bounded (a : Dynamics S O) (fee : S → S → Nat) (cap : S → Nat) : Prop :=
  ∀ ⦃s t n⦄, a.Path fee s t n → n ≤ cap s

abbrev Steps (a : Dynamics S O) := a.Path (fun _ _ => 1)
abbrev Duration (a : Dynamics S O) := a.Bounded (fun _ _ => 1)

theorem Path.refine (p : b.Path fee s t n) (sub : b.Refines a) :
    a.Path fee s t n := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (sub.step h) ih

theorem Bounded.refine (h : a.Bounded fee cap) (sub : b.Refines a) :
    b.Bounded fee cap := fun _ _ _ p => h (p.refine sub)

theorem Bounded.weaken {cap' : S → Nat} (h : a.Bounded fee cap)
    (le : ∀ x, cap x ≤ cap' x) : a.Bounded fee cap' :=
  fun x _ _ p => Nat.le_trans (h p) (le x)

theorem Path.telescope (p : a.Path fee s t n) (credit : S → Nat)
    (localStep : ∀ x y, a.step x y → fee x y + credit y ≤ credit x) :
    n + credit t ≤ credit s := by
  induction p with
  | nil => simp
  | cons h _ ih => have := localStep _ _ h; omega

theorem byCredit (a : Dynamics S O) (fee : S → S → Nat) (credit : S → Nat)
    (step : ∀ x y, a.step x y → fee x y + credit y ≤ credit x) :
    a.Bounded fee credit :=
  fun _ _ _ p => Nat.le_trans (Nat.le_add_right _ _) (p.telescope credit step)

theorem byRank (a : Dynamics S O) (rank : S → Nat)
    (step : ∀ x y, a.step x y → rank y < rank x) : a.Duration rank :=
  a.byCredit _ rank (fun x y h => by have := step x y h; omega)

end Engine.Dynamics
