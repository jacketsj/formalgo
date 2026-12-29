import Engine.PartialService
import Engine.ProductProtocol
import Engine.CellView
import Engine.Collect

/-! Independent logical objects can share a table of fixed-size representatives.
A request acts on just its own key, and legality is checked in that key's
logical state. -/
namespace Engine

namespace CellView
variable {K V M : Type}

/-- Represent every key that fits the allocated capacity. -/
abbrev within (index : K → Nat) (capacity : Nat) (rel : V → M → Prop)
    (xs : List V) (model : K → M) : Prop :=
  CellView (fun k : {k // index k < capacity} => index k.val) rel xs (fun k => model k.val)

end CellView

namespace Kernel
variable {K I O V M : Type}

/-- Read the representative at the requested key, apply its action, and
replace that representative while returning the action's reply. -/
def keyed (index : K → Nat) (fallback : V) (f : V × I → V × O) :
    Kernel (List V × (K × I)) (List V × O) :=
  act fun x =>
    let i := index x.2.1
    let next := f ((x.1[i]?).getD fallback, x.2.2)
    (x.1.set i next.1, next.2)

namespace ServesOn
variable [DecidableEq K] {index : K → Nat} {fallback : V} {f : V × I → V × O}
    {spec : K → Protocol I O M} {legal : K → M → I → Prop} {rel : V → M → Prop}

/-- Lift a one-row action law to all keys using the same representation
relation. The cell view supplies valid addresses and preserves other keys. -/
theorem keyed_of_action (injective : Function.Injective index)
    (step : ∀ k i v m, rel v m → legal k m i → ∃ n,
      (spec k).step i m (f (v, i)).2 n ∧ rel (f (v, i)).1 n) :
    (Kernel.keyed index fallback f).ServesOn (Protocol.each spec) (Protocol.eachLegal legal)
      (CellView index rel) (fun _ _ => 0) (fun _ _ => 1) := by
  apply ServesOn.of_action
  rintro ⟨k, i⟩ xs m hview hlegal
  let v := (xs[index k]?).getD fallback
  obtain ⟨n, hstep, hrep⟩ := step k i v (m k) (hview.read k fallback) hlegal
  exact ⟨Function.update m k n, ⟨n, hstep, rfl⟩, hview.set injective k _ _ hrep⟩

omit [DecidableEq K] in
private theorem action_law {k : K}
    (one : (act f).ServesOn (spec k) (legal k) rel (fun _ _ => 0) (fun _ _ => 1)) :
    ∀ i v m, rel v m → legal k m i → ∃ n,
      (spec k).step i m (f (v, i)).2 n ∧ rel (f (v, i)).1 n := by
  intro i v m hr ha
  obtain ⟨w, o, j, n, hrun, hstep, hrep, _⟩ := one i v m hr ha
  change (w, o) = f (v, i) ∧ j = 1 at hrun
  exact ⟨n, by rw [← hrun.1]; exact hstep, by rw [← hrun.1]; exact hrep⟩

/-- Existing certified single-object actions lift to the keyed service. -/
theorem keyed (injective : Function.Injective index)
    (one : ∀ k, (act f).ServesOn (spec k) (legal k) rel (fun _ _ => 0) (fun _ _ => 1)) :
    (Kernel.keyed index fallback f).ServesOn (Protocol.each spec) (Protocol.eachLegal legal)
      (CellView index rel) (fun _ _ => 0) (fun _ _ => 1) :=
  keyed_of_action injective (fun k => action_law (one k))

/-- A bounded key domain only needs a local transition law on admitted keys. -/
theorem keyedWithin_of_action (capacity : Nat) (injective : Function.Injective index)
    (step : ∀ k, index k < capacity → ∀ i v m, rel v m → legal k m i → ∃ n,
      (spec k).step i m (f (v, i)).2 n ∧ rel (f (v, i)).1 n) :
    (Kernel.keyed index fallback f).ServesOn (Protocol.each spec)
      (Protocol.eachWithin index capacity legal) (CellView.within index capacity rel)
      (fun _ _ => 0) (fun _ _ => 1) := by
  apply ServesOn.of_action
  rintro ⟨k, i⟩ xs m hview ⟨fits, hlegal⟩
  let key : {k // index k < capacity} := ⟨k, fits⟩
  let v := (xs[index k]?).getD fallback
  obtain ⟨n, hstep, hrep⟩ :=
    step k fits i v (m k) (hview.read key fallback) hlegal
  have hs := hview.set (fun a b eq => Subtype.ext (injective eq)) key _ _ hrep
  have eq : Function.update (fun j : {k // index k < capacity} => m j.val) key n =
      (fun j => Function.update m k n j.val) := by
    funext j
    by_cases same : j.val = k
    · have hj : j = key := Subtype.ext same
      subst j
      simp [key]
    · have hj : j ≠ key := fun he => same (congrArg Subtype.val he)
      simp only [Function.update_of_ne hj, Function.update_of_ne same]
  rw [eq] at hs
  exact ⟨Function.update m k n, ⟨n, hstep, rfl⟩, hs⟩

theorem keyedWithin (capacity : Nat) (injective : Function.Injective index)
    (one : ∀ k, index k < capacity →
      (act f).ServesOn (spec k) (legal k) rel (fun _ _ => 0) (fun _ _ => 1)) :
    (Kernel.keyed index fallback f).ServesOn (Protocol.each spec)
      (Protocol.eachWithin index capacity legal) (CellView.within index capacity rel)
      (fun _ _ => 0) (fun _ _ => 1) :=
  keyedWithin_of_action capacity injective (fun k fits => action_law (one k fits))

end ServesOn
end Kernel

namespace Component
variable {P K I O V M : Type} [Inhabited V]

/-- Allocate a single table of default representatives during setup. -/
def keyed (capacity : P → Nat) (index : K → Nat) (fallback : V) (f : V × I → V × O) :
    Component P (K × I) O where
  State := List V
  setup := (Kernel.allocateRows V capacity).map Prod.snd
  call := Kernel.keyed index fallback f

variable [DecidableEq K] {capacity : P → Nat} {index : K → Nat} {fallback : V}
    {f : V × I → V × O} {spec : P → K → Protocol I O M}
    {legal : P → K → M → I → Prop} {rel : P → V → M → Prop}

/-- Setup pays the capacity once. Each subsequent legal request pays
only for the one-row action. -/
theorem keyed_ok (injective : Function.Injective index) (fits : ∀ x k, index k < capacity x)
    (initial : ∀ x k, rel x default (spec x k).initial)
    (one : ∀ x k, (Kernel.act f).ServesOn (spec x k) (legal x k) (rel x)
      (fun _ _ => 0) (fun _ _ => 1)) :
    (keyed capacity index fallback f).ProvidesOn
      (fun x => Protocol.each (spec x)) (fun x => Protocol.eachLegal (legal x))
      (fun x => capacity x + 2) (fun _ _ _ => 1) := by
  intro x
  refine ⟨CellView index (rel x), fun _ _ => 0, List.replicate (capacity x) default,
    capacity x + 2, Kernel.ServesOn.keyed injective (one x), ?_, ?_, le_rfl⟩
  · exact ⟨(x, List.replicate (capacity x) default), capacity x + 1, 1,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · exact CellView.replicate index (rel x) (capacity x) default _ (fits x) (initial x)

/-- The capacity may vary with setup input, including when the set of
possible keys is infinite. Only keys in that input's allocated range
need initialization and local transition laws. -/
theorem keyedWithin (injective : Function.Injective index)
    (initial : ∀ x k, index k < capacity x → rel x default (spec x k).initial)
    (one : ∀ x k, index k < capacity x →
      (Kernel.act f).ServesOn (spec x k) (legal x k) (rel x)
        (fun _ _ => 0) (fun _ _ => 1)) :
    (keyed capacity index fallback f).ProvidesOn
      (fun x => Protocol.each (spec x))
      (fun x => Protocol.eachWithin index (capacity x) (legal x))
      (fun x => capacity x + 2) (fun _ _ _ => 1) := by
  intro x
  refine ⟨CellView.within index (capacity x) (rel x), fun _ _ => 0,
    List.replicate (capacity x) default, capacity x + 2,
    Kernel.ServesOn.keyedWithin (capacity x) injective (one x), ?_, ?_, le_rfl⟩
  · exact ⟨(x, List.replicate (capacity x) default), capacity x + 1, 1,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · exact CellView.replicate _ (rel x) (capacity x) default _ (fun k => k.property)
      (fun k => initial x k.val k.property)

end Component
end Engine
