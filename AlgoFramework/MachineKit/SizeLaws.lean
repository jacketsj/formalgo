import MachineKit.Drift

/-! Local field and array bounds used by the range analyses. -/
namespace MachineKit.Control.SizeOK
open Layout
variable {B C : Type} [Layout B] [Layout C]

theorem nat_iff {n x : Nat} : SizeOK n x ↔ x < n := by
  constructor
  · exact fun h => h.fits x (List.mem_singleton_self _)
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv
      change v ∈ [x] at hv
      simpa only [List.mem_singleton.mp hv] using h
    · intro a ha
      change a ∈ [] at ha
      simp at ha

theorem list_iff {n : Nat} {xs : List Nat} :
    SizeOK n xs ↔ xs.length < n ∧ ∀ v ∈ xs, v < n := by
  constructor
  · intro h
    exact ⟨h.fits _ (List.mem_singleton_self _), fun v hv =>
      h.bounded xs.toArray (List.mem_singleton_self _) v (by simpa using hv)⟩
  · rintro ⟨hlen, hcap⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      change v ∈ [xs.length] at hv
      simpa only [List.mem_singleton.mp hv] using hlen
    · intro a ha v hv
      change a ∈ [xs.toArray] at ha
      have he := List.mem_singleton.mp ha
      subst a
      exact hcap v (by simpa using hv)

theorem pair_iff {n : Nat} {x : B} {y : C} :
    SizeOK n (x, y) ↔ SizeOK n x ∧ SizeOK n y := by
  constructor
  · intro h
    exact ⟨⟨fun v hv => h.fits v (List.mem_append_left _ hv),
        fun a ha => h.bounded a (List.mem_append_left _ ha)⟩,
      ⟨fun v hv => h.fits v (List.mem_append_right _ hv),
        fun a ha => h.bounded a (List.mem_append_right _ ha)⟩⟩
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      change v ∈ fields x ++ fields y at hv
      exact (List.mem_append.mp hv).elim (hx.fits v) (hy.fits v)
    · intro a ha
      change a ∈ arrays x ++ arrays y at ha
      exact (List.mem_append.mp ha).elim (hx.bounded a) (hy.bounded a)

theorem get {n : Nat} {xs : List Nat} {i : Nat}
    (h : SizeOK n xs) (hn : 0 < n) : SizeOK n ((xs[i]?).getD 0) := by
  apply nat_iff.mpr
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact (list_iff.mp h).2 _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi), hn]

theorem set {n : Nat} {xs : List Nat} {i v : Nat}
    (h : SizeOK n xs) (hv : SizeOK n v) : SizeOK n (xs.set i v) := by
  obtain ⟨hlen, hcap⟩ := list_iff.mp h
  refine list_iff.mpr ⟨by simpa using hlen, ?_⟩
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with hm | rfl
  · exact hcap w hm
  · exact nat_iff.mp hv

theorem drop {n : Nat} {xs : List Nat} (h : SizeOK n xs) (i : Nat) :
    SizeOK n (xs.drop i) := by
  obtain ⟨hlen, hcap⟩ := list_iff.mp h
  refine list_iff.mpr ⟨?_, fun v hv => hcap v (List.mem_of_mem_drop hv)⟩
  have hlen' : (xs.drop i).length ≤ xs.length := by
    simp only [List.length_drop]
    exact Nat.sub_le _ _
  exact hlen'.trans_lt hlen

end MachineKit.Control.SizeOK
