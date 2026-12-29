import Engine.FixedGridLiveBounds
import Engine.FixedGridTrial

/-!
# Coordinate invariants of the finite storage loop

Every replaced primal coordinate is bounded by the public bracket,
and every new price is bounded by the public inverse power cap
or its previous magnitude at zero scale. Thus the evolving
coordinate numerators have a uniform bound on arbitrary raw
draw tapes, regardless of the cache or stopping-heap values.
-/

namespace Engine.FixedGrid.Storage

structure CoordinatesWithin (P : Nat) (t : Dynamic) : Prop where
  primal : ∀ r∈t.1, magnitude r ≤ P
  price : ∀ z∈t.2.1, magnitude z.1 ≤ P

private theorem member_set {A : Type} (xs : List A) (i : Nat) (x y : A)
    (hy : y ∈ xs.set i x) : y ∈ xs ∨ y=x := by
  obtain ⟨j, hj, hy⟩ := List.mem_iff_getElem.mp hy
  rw [List.getElem_set] at hy
  split at hy
  · exact Or.inr hy.symm
  · exact Or.inl (hy ▸ List.getElem_mem _)

private theorem read_property {A : Type} [Inhabited A] {p : A → Prop}
    {xs : List A} (hz : p default) (hs : ∀ x∈xs, p x) (i : Nat) :
    p (Storage.read xs i) := by
  unfold Storage.read Coordinates.read
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact hs _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : xs.length ≤ i)]
    exact hz

theorem CoordinatesWithin.readPrimal {P : Nat} {t : Dynamic}
    (h : CoordinatesWithin P t) (i : Nat) : magnitude (Storage.read t.1 i) ≤ P :=
  read_property (by change 0 ≤ P; exact Nat.zero_le _) h.primal i

theorem CoordinatesWithin.readPrice {P : Nat} {t : Dynamic}
    (h : CoordinatesWithin P t) (i : Nat) : magnitude (Storage.read t.2.1 i).1 ≤ P :=
  read_property (p := fun z : ColumnState => magnitude z.1 ≤ P)
    (by change 0 ≤ P; exact Nat.zero_le _) h.price i

theorem CoordinatesWithin.setPrimal {P : Nat} {t : Dynamic} (ht : CoordinatesWithin P t)
    (c : Nat) {r : Parts} (hr : magnitude r ≤ P) : CoordinatesWithin P (setPrimal t c r) := by
  unfold Storage.setPrimal
  split
  · refine ⟨?_, ht.price⟩
    intro x hx
    rcases member_set _ _ _ _ hx with he | rfl
    · exact ht.primal _ he
    · exact hr
  · exact ht

theorem CoordinatesWithin.setColumn {P : Nat} {t : Dynamic} (ht : CoordinatesWithin P t)
    {u : Updates.ColumnUpdate} (hu : magnitude u.2.1 ≤ P) :
    CoordinatesWithin P (setColumn t u) := by
  unfold Storage.setColumn setColumnState
  split
  · refine ⟨ht.primal, ?_⟩
    intro x hx
    rcases member_set _ _ _ _ hx with he | rfl
    · exact ht.price _ he
    · exact hu
  · exact ht

private theorem clip_le (P : Nat) (x : Parts) :
    magnitude (BlockData.clip P x) ≤ magnitude x := by
  unfold BlockData.clip magnitude
  exact Nat.add_le_add (min_le_left _ _) (min_le_left _ _)

/-- Static grid and power controls bound both newly generated
coordinates without depending on root right-hand sides. -/
def responseNumeratorBound (p : Params) : Nat :=
  2*p.1*p.1*p.2.2.2.2.2.1+p.1*p.2.2.2.2.2.1

def priceNumeratorBound (p : Params) : Nat := 2*p.1*p.2.2.1

theorem selectedRoot_le (x : SelectedInput) :
    magnitude (selectedBlockOutput x).1 ≤ responseNumeratorBound x.2.1 := by
  let a := BlockSolve.rootInput (BlockTransition.solverInput (gather (blockRequest x)))
  have h := Equation.autoSolve_magnitude_le a
  exact h

private theorem selectedRowPrice_le {x : SelectedInput} {P : Nat}
    (ht : CoordinatesWithin P x.2.2.2.1.1) {r : Updates.Row}
    (hr : r ∈ (gather (blockRequest x)).1) : magnitude r.2.2.1 ≤ P := by
  change r ∈ (List.range (rowCount x.1 (selectedBlock x))).map (gatherRow (blockRequest x)) at hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact ht.readPrice _

theorem selectedColumnPrices_le {x : SelectedInput} {P : Nat}
    (ht : CoordinatesWithin P x.2.2.2.1.1) (hc : priceNumeratorBound x.2.1 ≤ P) :
    ∀ u∈(selectedBlockOutput x).2.1, magnitude u.2.1 ≤ P := by
  intro u hu
  let input := gather (blockRequest x)
  let header := BlockTransition.updateHeader input.2
    (BlockTransition.solveRate (BlockTransition.solverInput input))
  change u ∈ input.1.map (Updates.blockRow header) at hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  have hp := selectedRowPrice_le ht hr
  have hb := Price.correctPrice_magnitude_le (Updates.correctionInput header r)
  change magnitude (Updates.blockRow header r).2.1 ≤ P
  exact hb.trans (max_le ((clip_le _ _).trans hp) hc)

theorem selectedPrice_le {x : SelectedInput} {P : Nat}
    (ht : CoordinatesWithin P x.2.2.2.1.1) (hc : priceNumeratorBound x.2.1 ≤ P) :
    magnitude (selectedPriceOutput x).2.1 ≤ P :=
  (Price.cachedPredict_magnitude_le _).trans (max_le (ht.readPrice _) hc)

/-- Every selected write preserves the bound on all dynamic
coordinates, even if the raw coefficient records or cache are invalid. -/
theorem selectedStep_coordinates {x : SelectedInput} {P : Nat}
    (ht : CoordinatesWithin P x.2.2.2.1.1)
    (hp : priceNumeratorBound x.2.1 ≤ P) (hr : responseNumeratorBound x.2.1 ≤ P) :
    CoordinatesWithin P (selectedStep x).1 := by
  unfold selectedStep
  split
  · exact ht.setColumn (selectedPrice_le ht hp)
  · split
    · unfold blockStep
      rw [applyBlock_dynamic]
      unfold scatterBlock writeColumns
      have hcols := selectedColumnPrices_le ht hp
      have hroot := (selectedRoot_le x).trans hr
      let t := setPrimal x.2.2.2.1.1 (blockCoordinate x) (selectedBlockOutput x).1
      change CoordinatesWithin P ((selectedBlockOutput x).2.1.foldl setColumn t)
      have hstart : CoordinatesWithin P t := ht.setPrimal _ hroot
      have hfold (us : List Updates.ColumnUpdate) (s : Dynamic) (hs : CoordinatesWithin P s)
          (hu : ∀ u∈us, magnitude u.2.1 ≤ P) : CoordinatesWithin P (us.foldl setColumn s) := by
        induction us generalizing s with
        | nil => exact hs
        | cons u us ih =>
          exact ih (setColumn s u) (hs.setColumn (hu u (by simp)))
            (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      exact hfold _ _ hstart hcols
    · exact ht

theorem tick_coordinates {e : TrialEnv} {s : Mutable} {P : Nat}
    (ht : CoordinatesWithin P s.1) (hp : priceNumeratorBound e.2.1 ≤ P)
    (hr : responseNumeratorBound e.2.1 ≤ P) (x : Draw) :
    CoordinatesWithin P (tick e s x).1 := by
  unfold tick
  split
  · exact ht
  · exact selectedStep_coordinates ht hp hr

end Engine.FixedGrid.Storage
