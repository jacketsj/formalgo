import Engine.Trail
import Engine.Footprint

/-! Empty paths and stability of paths under independent edits. -/
namespace Engine.Trail

variable {A : Type} [Inhabited A] {xs ys : List A} {next : A → Nat}
    {stop p i : Nat} {is : List Nat} {keys : Set Nat}

@[simp] theorem at_stop : Trail xs next stop stop is ↔ is = [] :=
  ⟨fun h => h.unique .nil, by rintro rfl; exact .nil⟩

@[simp] theorem empty_iff : Trail xs next stop p [] ↔ p = stop :=
  ⟨fun h => h.empty, by rintro rfl; exact .nil⟩

/-- A mutation to a disjoint region cannot affect the visited sequence. -/
theorem preserve (h : Trail xs next stop p is) (edit : ChangedOnly xs ys keys)
    (apart : Disjoint keys (indices is)) : Trail ys next stop p is :=
  h.frame edit.length fun j hj => edit.disjoint apart j hj

/-- The first unprocessed item is fresh for the observed prefix. -/
theorem boundary {done rest : List Nat} (h : Trail xs next stop p (done ++ i :: rest)) :
    i ∉ done := by
  intro hi
  exact (List.nodup_append.mp h.nodup).2.2 i hi i (by simp) rfl

end Engine.Trail
