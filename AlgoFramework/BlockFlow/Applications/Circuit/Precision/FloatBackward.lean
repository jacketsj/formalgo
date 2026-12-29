import BlockFlow.Applications.Circuit.Precision.FloatBackGate
import BlockFlow.Applications.Circuit.Precision.FloatForward

/-! # Represented normalized reverse traversal

The finite pass reads the saved forward mantissas and exponents,
and updates signed grid accumulators. Its interpretation is
exactly the rounded normalized reverse pass, at every prefix.
The representation is canonical after every updated coordinate.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid

variable {J n : Nat}

def CanonicalVector {n : Nat} (v : Vector Parts n) : Prop :=
  ∀ i : Fin n, canonical v[i.val]

theorem bump_canonical {n : Nat} (a : Vector Parts n) (i : Fin n) (z : Parts)
    (ha : CanonicalVector a) : CanonicalVector (bumpWords a i z) := by
  intro j
  by_cases h : i=j
  · subst j
    simp only [bumpWords,Vector.getElem_set_self,add]
    exact normalize_canonical _
  · rw [bumpWords,Vector.getElem_set_ne _ _ (fun he => h (Fin.ext he))]
    exact ha j

theorem backGate_canonical (b : Nat) (g : Gate J n) (v : Vector Words n)
    (a : Vector Parts n) (z : Vector Parts J) (t : Parts)
    (ha : CanonicalVector a) (hz : CanonicalVector z) :
    CanonicalVector (backGate b g v a z t).1 ∧ CanonicalVector (backGate b g v a z t).2 := by
  cases g with
  | input j => exact ⟨ha,bump_canonical _ _ _ hz⟩
  | constant a ha' => exact ⟨ha,hz⟩
  | add i j =>
    simp only [backGate]
    split
    · exact ⟨ha,hz⟩
    · exact ⟨bump_canonical _ _ _ (bump_canonical _ _ _ ha),hz⟩
  | mul i j =>
    simp only [backGate]
    split
    · exact ⟨ha,hz⟩
    · exact ⟨bump_canonical _ _ _ (bump_canonical _ _ _ ha),hz⟩
  | div i j =>
    simp only [backGate]
    split
    · exact ⟨ha,hz⟩
    · exact ⟨bump_canonical _ _ _ (bump_canonical _ _ _ ha),hz⟩

def backwardWords (b : Nat) : {n : Nat} → DAG J n → Vector Words n →
    Vector Parts n → Vector Parts J → Vector Parts J
  | _, .empty, _, _, z => z
  | _, .snoc (n := n) d g, v, a, z =>
    let r := backGate b g v.pop a.pop z a[n]
    backwardWords b d v.pop r.1 r.2

theorem backward_exact (b : Nat) (d : DAG J n) (v : Vector Words n)
    (hv : ∀ i : Fin n, Valid b v[i.val]) (a : Vector Parts n) (z : Vector Parts J) :
    (backwardWords b d v a z).map (Engine.FixedGrid.value (scale b)) =
      Routes.backward (gridRound b) (routes (gridRound b) d (v.map (real b)))
        (a.map (Engine.FixedGrid.value (scale b))) (z.map (Engine.FixedGrid.value (scale b))) := by
  induction d generalizing z with
  | empty => rfl
  | @snoc n d g ih =>
    have hv' : ∀ i : Fin n, Valid b v.pop[i.val] := by
      intro i
      exact (Vector.getElem_pop (xs := v) (i := i.val) (by omega)) ▸ hv i.castSucc
    have h := backGate_exact b g v.pop hv' a.pop z a[n]
    simp only [backwardWords,Routes.backward,routes,← Vector.map_pop,Vector.getElem_map]
    calc
      _ = Routes.backward (gridRound b) (routes (gridRound b) d (v.pop.map (real b)))
          ((backGate b g v.pop a.pop z a[n]).1.map (Engine.FixedGrid.value (scale b)))
          ((backGate b g v.pop a.pop z a[n]).2.map (Engine.FixedGrid.value (scale b))) :=
        ih v.pop hv' _ _
      _ = _ := congrArg₂ (Routes.backward (gridRound b) (routes (gridRound b) d (v.pop.map (real b)))) h.1 h.2

theorem backward_canonical (b : Nat) (d : DAG J n) (v : Vector Words n)
    (a : Vector Parts n) (z : Vector Parts J) (ha : CanonicalVector a) (hz : CanonicalVector z) :
    CanonicalVector (backwardWords b d v a z) := by
  induction d generalizing z with
  | empty => exact hz
  | @snoc n d g ih =>
    have ha' : CanonicalVector a.pop := by
      intro i
      exact (Vector.getElem_pop (xs := a) (i := i.val) (by omega)) ▸ ha i.castSucc
    have h := backGate_canonical b g v.pop a.pop z a[n] ha' hz
    exact ih _ _ _ h.1 h.2

def normalizedWords (b : Nat) (c : Circuit J) (v : Vector Words c.size) : Vector Parts J :=
  backwardWords b c.dag v ((Vector.replicate c.size (0,0)).set c.out.val (scale b,0))
    (Vector.replicate J (0,0))

/-- Supplying the represented forward table yields exactly the earlier
normalized mathematical result with the already verified local
rounding providers. -/
theorem normalized_words_exact (b : Nat) (c : Circuit J) (v : Vector Words c.size)
    (x : Fin J → ℝ) (hv : ∀ i : Fin c.size, Valid b v[i.val])
    (he : v.map (real b) = forward (floatingRound b) x c.dag) :
    (normalizedWords b c v).map (Engine.FixedGrid.value (scale b)) =
      normalized c x (floatingRound b) (gridRound b) (gridRound b) := by
  unfold normalizedWords
  rw [backward_exact b _ _ hv,he]
  simp only [normalized,Vector.map_set,Vector.map_replicate,Engine.FixedGrid.value,raw,
    Nat.cast_zero,sub_zero,zero_div]
  rw [div_self (show (scale b : ℝ) ≠ 0 by unfold scale; positivity)]

theorem normalized_words_canonical (b : Nat) (c : Circuit J) (v : Vector Words c.size) :
    CanonicalVector (normalizedWords b c v) := by
  apply backward_canonical
  · intro i
    by_cases h : i = c.out
    · subst i
      simp [canonical]
    · have hn : c.out.val ≠ i.val := fun he => h (Fin.ext he.symm)
      simp [Vector.getElem_set_ne c.out.isLt i.isLt hn,canonical]
  · intro i; simp [canonical]

end BlockFlow.Applications.Circuit.Precision.FloatWords
