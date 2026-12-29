import Mathlib.Logic.Function.Basic

/-! An indexed list of representatives implements an extensional
mathematical function on its keys. The representative relation is
independent of both the key indexing and the model's value type. -/

namespace Engine

structure CellView {K V M : Type} (index : K → Nat) (rel : V → M → Prop)
    (xs : List V) (model : K → M) : Prop where
  law : ∀ k, ∃ v, xs[index k]? = some v ∧ rel v (model k)

namespace CellView
variable {K V M : Type} {index : K → Nat} {rel : V → M → Prop}
  {xs : List V} {model : K → M}

/-- Every modeled key has a valid representative position. -/
theorem valid (h : CellView index rel xs model) (k : K) : index k < xs.length := by
  obtain ⟨v, hv, _⟩ := h.law k
  exact (List.getElem?_eq_some_iff.mp hv).1

/-- A read meets the representative relation regardless of the fallback
value, because the modeled key has a valid position. -/
theorem read (h : CellView index rel xs model) (k : K) (fallback : V) :
    rel ((xs[index k]?).getD fallback) (model k) := by
  obtain ⟨v, hv, hr⟩ := h.law k
  simpa [hv] using hr

theorem readElem (h : CellView index rel xs model) (k : K) :
    rel (xs[index k]'(h.valid k)) (model k) := by
  obtain ⟨v, hv, hr⟩ := h.law k
  rw [List.getElem?_eq_getElem (h.valid k)] at hv
  rw [Option.some.inj hv]
  exact hr

/-- A write at a key only requires that no different key uses that
particular representative position. -/
theorem setAt [DecidableEq K] (h : CellView index rel xs model) (k : K) (v : V) (m : M)
    (related : rel v m) (unique : ∀ j, index j = index k → j = k) :
    CellView index rel (xs.set (index k) v) (Function.update model k m) := by
  constructor
  intro j
  by_cases hj : j = k
  · subst j
    exact ⟨v, List.getElem?_set_self (h.valid k), by simpa using related⟩
  · have hi : index k ≠ index j := fun he => hj (unique j he.symm)
    obtain ⟨old, ho, hr⟩ := h.law j
    exact ⟨old, by rw [List.getElem?_set_ne hi]; exact ho,
      by simpa only [Function.update_of_ne hj] using hr⟩

theorem set [DecidableEq K] (h : CellView index rel xs model)
    (injective : Function.Injective index) (k : K) (v : V) (m : M) (related : rel v m) :
    CellView index rel (xs.set (index k) v) (Function.update model k m) :=
  h.setAt k v m related (fun _ he => injective he)

/-- A replicated representative establishes a view whenever it relates
to the desired model at each key and the indices fit the capacity. -/
theorem replicate (index : K → Nat) (rel : V → M → Prop) (capacity : Nat)
    (v : V) (model : K → M) (fits : ∀ k, index k < capacity)
    (related : ∀ k, rel v (model k)) :
    CellView index rel (List.replicate capacity v) model :=
  ⟨fun k => ⟨v, List.getElem?_replicate_of_lt (fits k), related k⟩⟩

/-- Restrict or change the key space through a pure map. -/
theorem reindex {L : Type} (h : CellView index rel xs model) (f : L → K) :
    CellView (fun j => index (f j)) rel xs (fun j => model (f j)) :=
  ⟨fun j => h.law (f j)⟩

/-- Change the mathematical view by a pointwise implication of
representative relations. -/
theorem consequence {N : Type} {rel' : V → N → Prop} {model' : K → N}
    (h : CellView index rel xs model)
    (imp : ∀ k v, rel v (model k) → rel' v (model' k)) :
    CellView index rel' xs model' := by
  constructor
  intro k
  obtain ⟨v, hv, hr⟩ := h.law k
  exact ⟨v, hv, imp k v hr⟩

/-- A functional representative relation determines the extensional
model uniquely for a given list and indexing. -/
theorem model_ext {model' : K → M} (h : CellView index rel xs model)
    (h' : CellView index rel xs model')
    (unique : ∀ v m n, rel v m → rel v n → m = n) : model = model' := by
  funext k
  obtain ⟨v, hv, hr⟩ := h.law k
  obtain ⟨w, hw, hs⟩ := h'.law k
  have he := Option.some.inj (hv.symm.trans hw)
  subst w
  exact unique _ _ _ hr hs

/-- Equality representatives expose the entire extensional snapshot
through ordinary optional list reads, with any fallback. -/
theorem snapshot {index : K → Nat} {xs : List V} {model : K → V}
    (h : CellView index Eq xs model) (fallback : V) :
    (fun k => (xs[index k]?).getD fallback) = model := by
  funext k
  exact h.read k fallback

/-- The canonical identity view on a finite index set. -/
abbrev FinView {n : Nat} (xs : List V) (model : Fin n → V) : Prop :=
  CellView Fin.val Eq xs model

theorem fin (xs : List V) : FinView xs (fun k : Fin xs.length => xs[k.val]) :=
  ⟨fun k => ⟨xs[k.val], List.getElem?_eq_getElem k.isLt, rfl⟩⟩

theorem ofFn {n : Nat} (model : Fin n → V) : FinView (List.ofFn model) model :=
  ⟨fun k => ⟨model k, by simp [k.isLt], rfl⟩⟩

/-- When the finite key space covers exactly the list, its snapshot
reconstructs the list. -/
theorem fin_snapshot {n : Nat} {xs : List V} {model : Fin n → V}
    (h : FinView xs model) (hlen : xs.length = n) : xs = List.ofFn model := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · obtain ⟨v, hv, hr⟩ := h.law ⟨i, hi⟩
    change xs[i]? = some v at hv
    change v = model ⟨i, hi⟩ at hr
    rw [hv, hr, List.getElem?_ofFn, dif_pos hi]
  · have hn : xs.length ≤ i := hlen.symm ▸ Nat.le_of_not_gt hi
    simp [List.getElem?_eq_none hn, hi]

theorem fin_ext {n : Nat} {xs ys : List V} {model : Fin n → V}
    (h : FinView xs model) (h' : FinView ys model)
    (hx : xs.length = n) (hy : ys.length = n) : xs = ys :=
  (h.fin_snapshot hx).trans (h'.fin_snapshot hy).symm

end CellView
end Engine
