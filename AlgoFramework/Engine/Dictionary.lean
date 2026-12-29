import Std.Data.TreeMap.Lemmas

namespace Engine.Dictionary

universe u v w

/-- A finite-map interface specified by its observable lookups. -/
structure Implementation (Key : Type u) (Value : Type v) [DecidableEq Key] where
  State : Type (max u v)
  empty : State
  lookup : State → Key → Option Value
  update : State → Key → Value → State
  lookup_empty : ∀ key, lookup empty key = none
  lookup_update : ∀ state key value query,
    lookup (update state key value) query =
      if key = query then some value else lookup state query

variable {Key : Type u} {Value : Type v} [DecidableEq Key]

/-- The functional model stores the value, if any, returned for each key. -/
def functional : Implementation Key Value where
  State := Key → Option Value
  empty := fun _ => none
  lookup := id
  update := fun state key value query => if key = query then some value else state query
  lookup_empty := fun _ => rfl
  lookup_update := fun _ _ _ _ => rfl

/-- An executable ordered dictionary using a lawful, transitive comparator. -/
def treeMap (cmp : Key → Key → Ordering) [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    Implementation Key Value where
  State := Std.TreeMap Key Value cmp
  empty := ∅
  lookup := fun state key => state[key]?
  update := Std.TreeMap.insert
  lookup_empty := fun _ => Std.TreeMap.getElem?_emptyc
  lookup_update := by
    intro state key value query
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

/-- A client can choose subsequent requests from the result of a lookup. -/
inductive Program (Key : Type u) (Value : Type v) (Result : Type w) where
  | pure (result : Result)
  | lookup (key : Key) (next : Option Value → Program Key Value Result)
  | update (key : Key) (value : Value) (next : Program Key Value Result)

variable {Result : Type w}

/-- Execute the same client against any implementation, returning its result
and the updated dictionary state. -/
def Program.run (impl : Implementation Key Value) :
    Program Key Value Result → impl.State → Result × impl.State
  | .pure result, state => (result, state)
  | .lookup key next, state => (next (impl.lookup state key)).run impl state
  | .update key value next, state => next.run impl (impl.update state key value)

/-- Relate the results and final lookups of any two implementations whose
initial lookups agree. This also supports runs that resume from prior states. -/
theorem Program.run_refines (program : Program Key Value Result)
    (left right : Implementation Key Value) (ls : left.State) (rs : right.State)
    (agree : ∀ key, left.lookup ls key = right.lookup rs key) :
    ((program.run left ls).1, left.lookup (program.run left ls).2) =
      ((program.run right rs).1, right.lookup (program.run right rs).2) := by
  induction program generalizing ls rs with
  | pure result =>
      exact congrArg (fun lookup => (result, lookup)) (funext agree)
  | lookup key next ih =>
      simp only [Program.run, agree key]
      exact ih (right.lookup rs key) ls rs agree
  | update key value next ih =>
      apply ih
      intro query
      simp only [Implementation.lookup_update, agree query]

/-- Lift a client's functional-model result and final lookups to any
implementation initialized with an empty dictionary. -/
theorem Program.run_from_empty (program : Program Key Value Result)
    (impl : Implementation Key Value) :
    ((program.run impl impl.empty).1, impl.lookup (program.run impl impl.empty).2) =
      program.run functional functional.empty := by
  apply program.run_refines impl functional
  intro key
  rw [impl.lookup_empty, functional.lookup_empty]

end Engine.Dictionary
