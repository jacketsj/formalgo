import BlockFlow.Impl.Hierarchy.Layer

/-!
# Construct all refinement layers backwards

The common-refinement partition at level i requires agreement on
levels i through the current top. Build these layers backwards,
always grouping the pair of one retained partition label and the
dense rank for the previously constructed suffix. Emit layers by
cons so they appear in increasing level order.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level

/-- Dense rank of the first represented suffix and its explicit layers. -/
structure SuffixData (n : ℕ) where
  ranks : Vector (Fin n) n
  layers : List (LayerData n)

variable {n : ℕ} (s : PrefixData n)

/-- Compute the requested number of suffix layers. The base rank
has one equality class, as there are no remaining label constraints. -/
def suffixPlan : ℕ → Charged (SuffixData n)
  | 0 => Charged.pay (2 * n + 1) ⟨emptyRanks n, []⟩
  | k + 1 => (suffixPlan k).thenDo fun x =>
    let i := s.length - (k + 1)
    let key := pairKey (Method.readVector (s.frame i)) x.ranks
    (layerPlan key).thenDo fun d =>
      Charged.pay 3 ⟨d.ranks, d :: x.layers⟩

-- Sketch: Each backward grouping prepends one retained layer.
theorem suffixPlan_length (k : ℕ) :
    (suffixPlan s k).value.layers.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [suffixPlan, ih]

/-- The represented suffix at the current prefix's final k indices. -/
def SuffixData.Rep (x : SuffixData n) (k : ℕ) : Prop :=
  RepresentsRefinement s.model.labels s.length (s.length - k) (Method.readVector x.ranks) ∧
    ∀ i : Fin x.layers.length, (x.layers.get i).Rep s.model.labels s.length (s.length - k + i.val)

-- Sketch: The empty suffix has no label constraints. At each new
-- index combine the previous dense rank with that index's actual
-- partition label. The earlier suffix layers keep their representation.
theorem suffixPlan_rep (k : ℕ) (hk : k ≤ s.length) :
    SuffixData.Rep s (suffixPlan s k).value k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [suffixPlan] using emptyRanks_rep s.model.labels s.length
    · intro i
      exact Fin.elim0 i
  | succ k ih =>
    let x := (suffixPlan s k).value
    let i := s.length - (k + 1)
    have hi : i < s.length := by dsimp [i]; omega
    have he : i + 1 = s.length - k := by dsimp [i]; omega
    have hx := ih (by omega)
    have hr := hx.1
    change RepresentsRefinement s.model.labels s.length (s.length - k)
      (Method.readVector x.ranks) at hr
    rw [← he] at hr
    let d := (layerPlan (pairKey (s.model.labels i) x.ranks)).value
    have hd : d.Rep s.model.labels s.length i := layerPlan_step hi x.ranks hr
    refine ⟨hd.1, ?_⟩
    change ∀ j : Fin (d :: x.layers).length,
      ((d :: x.layers).get j).Rep s.model.labels s.length (i + j.val)
    intro j
    refine Fin.cases ?_ (fun t => ?_) j
    · simpa using hd
    · have ht := hx.2 t
      have hm : i + (t.val + 1) = s.length - k + t.val := by omega
      change (x.layers.get t).Rep s.model.labels s.length (i + (t.val + 1))
      rw [hm]
      exact ht

/-- The complete refinement structure, with layers from bottom to top. -/
def refinementPlan : Charged (List (LayerData n)) :=
  (suffixPlan s s.length).thenDo fun x => Charged.pay 1 x.layers

-- Sketch: One grouping per committed level gives exactly that many
-- retained refinement layers.
theorem refinementPlan_length : (refinementPlan s).value.length = s.length :=
  suffixPlan_length s s.length

-- Sketch: The complete suffix starts at the singleton index zero,
-- so each retained layer represents the corresponding prefix index.
theorem refinementPlan_rep (i : Fin (refinementPlan s).value.length) :
    ((refinementPlan s).value.get i).Rep s.model.labels s.length i.val := by
  change ((suffixPlan s s.length).value.layers.get i).Rep s.model.labels s.length i.val
  have h := (suffixPlan_rep s s.length le_rfl).2 i
  simpa only [Nat.sub_self, Nat.zero_add] using h

end BlockFlow.Impl.Hierarchy
