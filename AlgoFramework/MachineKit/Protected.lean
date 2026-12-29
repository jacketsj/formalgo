import MachineKit.Changes

/-! A protected observation is bounded by a selected part of the
current state. Such observations compose without bounding the other
fields of the evolving state. -/

namespace MachineKit.Control
open Layout

structure Protected {A B : Type} [Layout A] [Layout B] (keep : A → A) (f : A → B) : Prop where
  sound : ∀ {m x}, 1 < m → SizeOK m (keep x) → SizeOK m (f x)

namespace Protected
variable {A B C : Type} [Layout A] [Layout B] [Layout C] {keep : A → A}

theorem root (keep : A → A) : Protected keep keep :=
  ⟨fun _ h => h⟩

/-- A source observation depends only on the protected state when
projecting to that state leaves the observation unchanged. -/
theorem source (keep : A → A) {f : A → B} (s : Source f)
    (eq : ∀ x, f (keep x) = f x) : Protected keep f := by
  constructor
  intro m x _ h
  rw [← eq x]
  exact s.sound h

theorem start {keep : A → A} (a : Protected (id : A → A) keep)
    {m : Nat} {x : A} (hm : 1 < m) (h : SizeOK m x) : SizeOK m (keep x) :=
  a.sound hm h

theorem pair {f : A → B} {g : A → C} (a : Protected keep f) (b : Protected keep g) :
    Protected keep (fun x => (f x, g x)) := by
  constructor
  intro m x hm h
  exact SizeOK.pair_iff.mpr ⟨a.sound hm h, b.sound hm h⟩

theorem zero (keep : A → A) : Protected keep (fun _ => (0 : Nat)) :=
  ⟨fun hm _ => SizeOK.nat_iff.mpr (Nat.zero_lt_of_lt hm)⟩

theorem one (keep : A → A) : Protected keep (fun _ => (1 : Nat)) :=
  ⟨fun hm _ => SizeOK.nat_iff.mpr hm⟩

theorem empty (keep : A → A) : Protected keep (fun _ => ([] : List Nat)) :=
  ⟨fun hm _ => SizeOK.list_iff.mpr ⟨Nat.zero_lt_of_lt hm, by simp⟩⟩

theorem unit (keep : A → A) : Protected keep (fun _ => ()) := by
  constructor
  intro m x _ _
  refine ⟨?_, ?_⟩
  · intro v hv
    change v ∈ [] at hv
    simp at hv
  · intro a ha
    change a ∈ [] at ha
    simp at ha

theorem size {f : A → List Nat} (a : Protected keep f) :
    Protected keep (fun x => (f x).length) :=
  ⟨fun hm h => SizeOK.nat_iff.mpr (SizeOK.list_iff.mp (a.sound hm h)).1⟩

theorem get {f : A → List Nat} (a : Protected keep f) (i : A → Nat) :
    Protected keep (fun x => ((f x)[i x]?).getD 0) := by
  constructor
  intro m x hm h
  apply SizeOK.nat_iff.mpr
  by_cases hi : i x < (f x).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact (SizeOK.list_iff.mp (a.sound hm h)).2 _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi), Nat.zero_lt_of_lt hm]

variable {f g : A → Nat}

theorem minLeft (a : Protected keep f) (g : A → Nat) :
    Protected keep (fun x => Nat.min (f x) (g x)) :=
  ⟨fun hm h => SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp (a.sound hm h)))⟩

theorem minRight (f : A → Nat) (b : Protected keep g) :
    Protected keep (fun x => Nat.min (f x) (g x)) :=
  ⟨fun hm h => SizeOK.nat_iff.mpr ((min_le_right _ _).trans_lt (SizeOK.nat_iff.mp (b.sound hm h)))⟩

theorem sub (a : Protected keep f) (g : A → Nat) :
    Protected keep (fun x => f x - g x) :=
  ⟨fun hm h => SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp (a.sound hm h)))⟩

theorem max (a : Protected keep f) (b : Protected keep g) :
    Protected keep (fun x => Nat.max (f x) (g x)) :=
  ⟨fun hm h => SizeOK.nat_iff.mpr
    (max_lt (SizeOK.nat_iff.mp (a.sound hm h)) (SizeOK.nat_iff.mp (b.sound hm h)))⟩

theorem choose {f g : A → B} (pred : A → Prop) [DecidablePred pred]
    (a : Protected keep f) (b : Protected keep g) :
    Protected keep (fun x => if pred x then f x else g x) := by
  constructor
  intro m x hm h
  by_cases hp : pred x
  · simpa [hp] using a.sound hm h
  · simpa [hp] using b.sound hm h

theorem set {f : A → List Nat} (a : Protected keep f) (i : A → Nat)
    (b : Protected keep g) : Protected keep (fun x => (f x).set (i x) (g x)) := by
  constructor
  intro m x hm h
  obtain ⟨hlen, hcap⟩ := SizeOK.list_iff.mp (a.sound hm h)
  have hv := SizeOK.nat_iff.mp (b.sound hm h)
  refine SizeOK.list_iff.mpr ⟨by simpa using hlen, ?_⟩
  intro v hm'
  rcases List.mem_or_eq_of_mem_set hm' with hmem | rfl
  · exact hcap v hmem
  · exact hv

end Protected
end MachineKit.Control
