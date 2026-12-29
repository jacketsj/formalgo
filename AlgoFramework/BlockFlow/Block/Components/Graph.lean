import BlockFlow.Core.Graph

/-! # Joining components at one vertex each

Identify the least vertex of each weak component with a common hub.
All edges keep their indices, including loops and parallel edges.
-/
namespace BlockFlow.Digraph

open Relation

variable {n m : ℕ} (G : Digraph n m)

theorem reversePath {u v} (h : ReflTransGen G.Adj u v) :
    ReflTransGen G.Adj v u := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he⟩ := step
    exact .head ⟨e, he.symm⟩ ih

noncomputable def component (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (ReflTransGen G.Adj u)

theorem mem_component {u v} : v ∈ G.component u ↔ ReflTransGen G.Adj u v := by
  classical
  simp [component]

noncomputable def root (u : Fin n) : Fin n :=
  (G.component u).min' ⟨u, G.mem_component.mpr .refl⟩

theorem path_root (u : Fin n) : ReflTransGen G.Adj u (G.root u) :=
  G.mem_component.mp (Finset.min'_mem _ _)

-- Sketch: Reachability gives the same finite set in either direction.
theorem root_eq {u v} (h : ReflTransGen G.Adj u v) : G.root u = G.root v := by
  have he : G.component u = G.component v := by
    ext w
    rw [mem_component, mem_component]
    exact ⟨(G.reversePath h).trans, h.trans⟩
  unfold root
  simp only [he]

@[simp] theorem root_root (u : Fin n) : G.root (G.root u) = G.root u :=
  (G.root_eq (G.path_root u)).symm

abbrev Hub := Option {u : Fin n // G.root u ≠ u}

noncomputable def number := Fintype.equivFin G.Hub

/-- Collapse each component root to the common hub under an explicit numbering `num` (D78). -/
noncomputable def collapseWith {k : ℕ} (num : G.Hub ≃ Fin k) (u : Fin n) : Fin k :=
  num (if h : G.root u = u then none else some ⟨u, h⟩)

/-- The joined graph under an explicit numbering `num` of `G.Hub` (D78). -/
noncomputable def joinedWith {k : ℕ} (num : G.Hub ≃ Fin k) : Digraph k m :=
  ⟨G.collapseWith num ∘ G.tail, G.collapseWith num ∘ G.head⟩

noncomputable def collapse (u : Fin n) : Fin (Fintype.card G.Hub) :=
  G.collapseWith G.number u

noncomputable def joined : Digraph (Fintype.card G.Hub) m :=
  G.joinedWith G.number

theorem collapseWith_root {k : ℕ} (num : G.Hub ≃ Fin k) (u : Fin n) :
    G.collapseWith num (G.root u) = num none := by
  simp [collapseWith]

theorem collapse_root (u : Fin n) : G.collapse (G.root u) = G.number none :=
  G.collapseWith_root G.number u

theorem collapseWith_eq {k : ℕ} (num : G.Hub ≃ Fin k) {v : Fin n} (hv : G.root v ≠ v)
    (u : Fin n) : G.collapseWith num u = G.collapseWith num v ↔ u = v := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  by_cases hu : G.root u = u <;> simp [collapseWith, hv, hu] at h
  exact h

theorem collapse_eq {v : Fin n} (hv : G.root v ≠ v) (u : Fin n) :
    G.collapse u = G.collapse v ↔ u = v :=
  G.collapseWith_eq G.number hv u

-- Sketch: One edge provides a vertex whose root maps to the hub.
theorem collapseWith_onto {k : ℕ} (num : G.Hub ≃ Fin k) (hm : 1 ≤ m) :
    Function.Surjective (G.collapseWith num) := by
  intro v
  obtain ⟨_|⟨u,h⟩, rfl⟩ := num.surjective v
  · exact ⟨_, G.collapseWith_root num (G.tail ⟨0, hm⟩)⟩
  · exact ⟨u, by simp [collapseWith, h]⟩

theorem collapse_onto (hm : 1 ≤ m) : Function.Surjective G.collapse :=
  G.collapseWith_onto G.number hm

theorem joinedWith_size {k : ℕ} (num : G.Hub ≃ Fin k) (hm : 1 ≤ m) : k ≤ n := by
  simpa using Fintype.card_le_of_surjective _ (G.collapseWith_onto num hm)

theorem joined_size (hm : 1 ≤ m) : Fintype.card G.Hub ≤ n :=
  G.joinedWith_size G.number hm

theorem joinedWith_path {k : ℕ} (num : G.Hub ≃ Fin k) {u v} (h : ReflTransGen G.Adj u v) :
    ReflTransGen (G.joinedWith num).Adj (G.collapseWith num u) (G.collapseWith num v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := step
    · exact ih.tail ⟨e, Or.inl ⟨rfl,rfl⟩⟩
    · exact ih.tail ⟨e, Or.inr ⟨rfl,rfl⟩⟩

theorem joined_path {u v} (h : ReflTransGen G.Adj u v) :
    ReflTransGen G.joined.Adj (G.collapse u) (G.collapse v) :=
  G.joinedWith_path G.number h

-- Sketch: Every vertex has a path to the common hub.
theorem joinedWith_connected {k : ℕ} (num : G.Hub ≃ Fin k) (hm : 1 ≤ m) :
    (G.joinedWith num).Connected := by
  have path (v) : ReflTransGen (G.joinedWith num).Adj v (num none) := by
    obtain ⟨u, rfl⟩ := G.collapseWith_onto num hm v
    rw [← G.collapseWith_root num u]
    exact G.joinedWith_path num (G.path_root u)
  exact fun u v => (path u).trans ((G.joinedWith num).reversePath (path v))

theorem joined_connected (hm : 1 ≤ m) : G.joined.Connected :=
  G.joinedWith_connected G.number hm

/-- Build a hub numbering from any concrete collapse map sending component roots to `hub`
and mapping non-roots bijectively onto the remaining vertices (D78). -/
noncomputable def hubEquivOf {k : ℕ} (hub : Fin k) (c : Fin n → Fin k)
    (hnonroot : ∀ u, G.root u ≠ u → c u ≠ hub)
    (hinj : ∀ u v, G.root u ≠ u → G.root v ≠ v → c u = c v → u = v)
    (hsurj : ∀ w : Fin k, w ≠ hub → ∃ u, G.root u ≠ u ∧ c u = w) :
    G.Hub ≃ Fin k :=
  Equiv.ofBijective (fun x : G.Hub => match x with | none => hub | some u => c u.1)
    ⟨by
      rintro (_ | ⟨u, hu⟩) (_ | ⟨v, hv⟩) h
      · rfl
      · exact (hnonroot v hv h.symm).elim
      · exact (hnonroot u hu h).elim
      · exact congrArg some (Subtype.ext (hinj u v hu hv h)),
     by
      intro w
      by_cases hw : w = hub
      · exact ⟨none, hw.symm⟩
      · obtain ⟨u, hu, rfl⟩ := hsurj w hw
        exact ⟨some ⟨u, hu⟩, rfl⟩⟩

theorem collapseWith_hubEquivOf {k : ℕ} (hub : Fin k) (c : Fin n → Fin k)
    (hroot : ∀ u, G.root u = u → c u = hub)
    (hnonroot : ∀ u, G.root u ≠ u → c u ≠ hub)
    (hinj : ∀ u v, G.root u ≠ u → G.root v ≠ v → c u = c v → u = v)
    (hsurj : ∀ w : Fin k, w ≠ hub → ∃ u, G.root u ≠ u ∧ c u = w) (u : Fin n) :
    G.collapseWith (G.hubEquivOf hub c hnonroot hinj hsurj) u = c u := by
  unfold collapseWith hubEquivOf
  split_ifs with h
  · exact (hroot u h).symm
  · rfl

end BlockFlow.Digraph
