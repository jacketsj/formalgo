import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.List.Basic

/-! Legal histories and the values observed on them. The specification can
quantify over infinitely many states and choices. Only a later implementation
needs to enumerate any of them. -/
namespace Engine

/-- The labels may be actions, evidence, or records carrying a destination. -/
structure Transitions (K E : Type*) where
  initial : K → Prop
  allows : K → E → K → Prop

namespace Transitions
variable {K E V : Type*} (p : Transitions K E)

/-- A history in chronological order. Neither values nor costs enter here. -/
inductive Trace : K → List E → Prop
  | start {k} : p.initial k → Trace k []
  | step {k j xs e} : Trace k xs → p.allows k e j → Trace j (xs ++ [e])

/-- The observable relation, optionally restricted by a whole-history predicate. -/
def Attains (value : List E → V) (k : K) (v : V) :=
  ∃ xs, p.Trace k xs ∧ value xs = v

def SubjectTo (value : List E → V) (P : List E → Prop) (k : K) (v : V) :=
  ∃ xs, p.Trace k xs ∧ value xs = v ∧ P xs

/-- Transfer an argument to a restriction of the source choices. -/
theorem Trace.weaken {p q : Transitions K E} {k xs} (h : p.Trace k xs)
    (start : ∀ i, p.initial i → q.initial i)
    (step : ∀ i e j, p.allows i e j → q.allows i e j) : q.Trace k xs := by
  induction h with
  | start hi => exact .start (start _ hi)
  | step _ he ih => exact .step ih (step _ _ _ he)

end Transitions

/-- An incremental implementation of a statistic defined on whole histories.
The initial value is determined by the specification. -/
structure Accumulator {E V : Type*} (value : List E → V) where
  update : V → E → V
  append : ∀ xs e, update (value xs) e = value (xs ++ [e])

namespace Accumulator
variable {E V W : Type*} {f : List E → V} {g : List E → W}

def fold (initial : V) (step : V → E → V) :
    Accumulator (fun xs => xs.foldl step initial) :=
  ⟨step, by intros; simp [List.foldl_append]⟩

def length : Accumulator (@List.length E) :=
  ⟨fun n _ => n + 1, by intros; simp⟩

def sum [AddMonoid V] (weight : E → V) :
    Accumulator (fun xs => (xs.map weight).sum) :=
  ⟨fun v e => v + weight e, by intros; simp⟩

/-- Attach independent observations without changing either local proof. -/
def pair (a : Accumulator f) (b : Accumulator g) :
    Accumulator (fun xs => (f xs, g xs)) :=
  ⟨fun v e => (a.update v.1 e, b.update v.2 e), fun xs e =>
    Prod.ext (a.append xs e) (b.append xs e)⟩

/-- Replace the stored value by any summary respecting one update. -/
def map (a : Accumulator f) (encode : V → W) (step : W → E → W)
    (commute : ∀ v e, step (encode v) e = encode (a.update v e)) :
    Accumulator (fun xs => encode (f xs)) :=
  ⟨step, fun xs e => (commute _ _).trans (congrArg encode (a.append xs e))⟩

theorem eval (a : Accumulator f) (xs : List E) :
    xs.foldl a.update (f []) = f xs := by
  suffices go : ∀ ys, xs.foldl a.update (f ys) = f (ys ++ xs) by simpa using go []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    rw [List.foldl_cons, a.append, ih, List.append_assoc, List.singleton_append]

/-- A local order law is needed only for pruning histories. -/
structure Ordered {S : Type*} [LE S] (a : Accumulator f) (score : V → S) : Prop where
  mono : ∀ x y e, score x ≤ score y → score (a.update x e) ≤ score (a.update y e)
  grows : ∀ x e, score x ≤ score (a.update x e)

theorem Ordered.pair {S : Type*} [LE S] {a : Accumulator f} {score : V → S}
    (h : a.Ordered score) (b : Accumulator g) :
    (a.pair b).Ordered (fun x => score x.1) :=
  ⟨fun x y e => h.mono x.1 y.1 e, fun x e => h.grows x.1 e⟩

theorem length_ordered : (length (E := E)).Ordered id :=
  ⟨fun _ _ _ h => Nat.succ_le_succ h, fun n _ => Nat.le_succ n⟩

/-- A nonnegative additive increment preserves both comparisons and growth.
The addition may be noncommutative. -/
theorem sum_ordered_of_nonneg [AddMonoid V] [Preorder V]
    [AddRightMono V] [AddLeftMono V] (weight : E → V)
    (nonneg : ∀ e, 0 ≤ weight e) : (sum weight).Ordered id :=
  ⟨fun _ _ e h => add_le_add_left h (weight e),
    fun _ e => le_add_of_nonneg_right (nonneg e)⟩

theorem sum_ordered (weight : E → Nat) : (sum weight).Ordered id :=
  ⟨fun _ _ e h => Nat.add_le_add_right h (weight e), fun n _ => Nat.le_add_right n _⟩

end Accumulator
end Engine
