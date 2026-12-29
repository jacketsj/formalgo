import Engine.Tests

/-! Composition for a chosen observable, e.g. oracle calls or a weighted sum
of operations. Pure transformations of results preserve the observable.
A bound on these events is independent of any assumption about elapsed time. -/
namespace Engine

structure Plan (A : Type) where
  value : A
  spent : Nat
  budget : Nat
  bound : spent ≤ budget

namespace Plan
variable {A B C K V : Type}

/-- Price a primitive event. Zero is useful for isolating other observables. -/
def event (price : Nat) (a : A) : Plan A := ⟨a, price, price, le_rfl⟩

def map (f : A → B) (a : Plan A) : Plan B :=
  ⟨f a.value, a.spent, a.budget, a.bound⟩

def zipWith (f : A → B → C) (a : Plan A) (b : Plan B) : Plan C :=
  ⟨f a.value b.value, a.spent + b.spent, a.budget + b.budget, Nat.add_le_add a.bound b.bound⟩

/-- The continuation receives the result once. Its bound can depend on that result. -/
def bind (a : Plan A) (k : A → Plan B) : Plan B :=
  let b := k a.value
  ⟨b.value, a.spent + b.spent, a.budget + b.budget, Nat.add_le_add a.bound b.bound⟩

/-- Use when a continuation has a uniform bound independent of the first stage. -/
def thenWithin (a : Plan A) (k : A → Plan B) (limit : Nat)
    (h : ∀ x, (k x).budget ≤ limit) : Plan B :=
  let b := k a.value
  ⟨b.value, a.spent + b.spent, a.budget + limit,
    Nat.add_le_add a.bound (b.bound.trans (h a.value))⟩

def traverse (f : K → Plan V) : List K → Plan (List V)
  | [] => event 0 []
  | k :: ks => zipWith List.cons (f k) (traverse f ks)

@[simp] theorem traverse_value (f : K → Plan V) (ks : List K) :
    (traverse f ks).value = ks.map (fun k => (f k).value) := by
  induction ks <;> simp [traverse, event, zipWith, *]

@[simp] theorem traverse_budget (f : K → Plan V) (ks : List K) :
    (traverse f ks).budget = (ks.map (fun k => (f k).budget)).sum := by
  induction ks <;> simp [traverse, event, zipWith, *]

@[simp] theorem traverse_spent (f : K → Plan V) (ks : List K) :
    (traverse f ks).spent = (ks.map (fun k => (f k).spent)).sum := by
  induction ks <;> simp [traverse, event, zipWith, *]

variable [DecidableEq K] (d : Dictionary.Implementation K V)

private def fill (write : Nat) (f : K → Plan V) : List K → Plan d.State
  | [] => event 0 d.empty
  | k :: ks => zipWith (fun v s => d.update s k v) (f k)
      ((fill write f ks).bind (event write))

private theorem fill_eq (write : Nat) (f : K → Plan V) (ks : List K) :
    (fill d write f ks).value =
      ks.foldr (fun k s => d.update s k (f k).value) d.empty := by
  induction ks <;> simp [fill, zipWith, bind, event, *]

/-- One computation and one insertion per occurrence. Duplicate keys need no
special case because the function being materialized is deterministic. -/
def table (write : Nat) (keys : Enumeration K) (f : K → Plan V) : Plan (K → V) :=
  let t := fill d write f keys.keys
  have complete : ∀ k, d.lookup t.value k = some (f k).value := by
    intro k
    dsimp only [t]
    rw [fill_eq]
    exact (Dictionary.tabulate d keys.keys keys.covers (fun i => (f i).value)).complete k
  ⟨(Dictionary.Cache.mk (f := fun k => (f k).value) t.value complete).get,
    t.spent, t.budget, t.bound⟩

@[simp] theorem table_value (write : Nat) (keys : Enumeration K) (f : K → Plan V) (k : K) :
    (table d write keys f).value k = (f k).value :=
  Dictionary.Cache.get_eq _ _

@[simp] theorem table_budget (write : Nat) (keys : Enumeration K) (f : K → Plan V) :
    (table d write keys f).budget =
      (keys.keys.map (fun k => (f k).budget + write)).sum := by
  change (fill d write f keys.keys).budget = _
  induction keys.keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [fill, zipWith, bind, event, List.map_cons, List.sum_cons, ih]
    omega

end Plan
end Engine
