import Engine.Library.Navigation
import Engine.Library.UnitBounds

namespace Engine.Library.Frontier

open Incidence

variable {A V E : Type}

/-- Every incidence direction occurs among the flattened labels. -/
theorem Adjacency.flatten_covers {g : Incidence V E} {key : V → Nat}
    {arc : A → Direction E} {rows : Rows A} {dest : A → Nat}
    (ha : Adjacency g key arc rows dest) (d : Direction E) :
    ∃ a ∈ rows.flatten, arc a = d := by
  obtain ⟨a, hm, he⟩ := ha.covers d
  have hi := ha.size (g.tail d)
  refine ⟨a, List.mem_flatten.mpr ⟨_, List.getElem_mem hi, ?_⟩, he⟩
  simpa [row, List.getElem?_eq_getElem hi] using hm

/-- When labels are directions, every direction belongs to the flattened rows. -/
theorem Adjacency.mem_flatten {g : Incidence V E} {key : V → Nat}
    {rows : Rows (Direction E)} {dest : Direction E → Nat}
    (ha : Adjacency g key id rows dest) (d : Direction E) :
    d ∈ rows.flatten := by
  obtain ⟨a, hm, he⟩ := ha.flatten_covers d
  change a = d at he
  simpa only [he] using hm

/-- Any listing equal to the flattened rows contains every direction. -/
theorem Adjacency.mem_listing {g : Incidence V E} {key : V → Nat}
    {rows : Rows (Direction E)} {dest : Direction E → Nat} {xs : List (Direction E)}
    (ha : Adjacency g key id rows dest) (he : xs = rows.flatten) (d : Direction E) :
    d ∈ xs := by
  rw [he]
  exact ha.mem_flatten d

variable {g : Incidence V E} {key : V → Nat} {arc : A → Direction E}
    {enabled : Direction E → Prop} {s : V} {m : Table (Option A)} {n : Nat}

/-- The unit bound excludes vertices too far below the source label. -/
theorem Navigation.excluded [Fintype V] (hv : Navigation g key arc enabled s m n)
    {h : V → Nat} {v : V} (hb : g.UnitBounds enabled h)
    (hle : h v + Fintype.card V ≤ h s) : ¬ marked m (key v) := by
  intro hm
  obtain ⟨hw, _, he, _⟩ := hv.path v hm
  have hshort := hb.short hw (by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact he a ha)
  exact (not_lt_of_ge hle) hshort

/-- Marked vertices have indicator one, and other vertices have indicator zero. -/
def indicator (key : V → Nat) (m : Table (Option A)) (v : V) : Nat :=
  if marked m (key v) then 1 else 0

/-- The finite set of vertices assigned one. -/
def region [Fintype V] (b : V → Nat) : Finset V :=
  Finset.univ.filter (fun v => b v = 1)

@[simp] theorem mem_region [Fintype V] {b : V → Nat} {v : V} :
    v ∈ region b ↔ b v = 1 := by
  simp [region]

@[simp] theorem indicator_eq_one {v : V} :
    indicator key m v = 1 ↔ marked m (key v) := by
  by_cases hm : marked m (key v) <;> simp [indicator, hm]

theorem Navigation.root_mem [Fintype V] (hv : Navigation g key arc enabled s m n) :
    s ∈ region (indicator key m) := by
  simpa using hv.root

theorem Navigation.notMem [Fintype V] (hv : Navigation g key arc enabled s m n)
    {h : V → Nat} {v : V} (hb : g.UnitBounds enabled h)
    (hle : h v + Fintype.card V ≤ h s) : v ∉ region (indicator key m) := by
  simpa using hv.excluded hb hle

theorem Navigation.region_closed [Fintype V] (hv : Navigation g key arc enabled s m n)
    (d : Direction E) (ht : g.tail d ∈ region (indicator key m))
    (he : enabled d) : g.head d ∈ region (indicator key m) := by
  simp only [mem_region, indicator_eq_one] at ht ⊢
  exact hv.closed d ht he

theorem Navigation.binary (_hv : Navigation g key arc enabled s m n) (v : V) :
    indicator key m v = 0 ∨ indicator key m v = 1 := by
  by_cases hm : marked m (key v) <;> simp [indicator, hm]

end Engine.Library.Frontier
