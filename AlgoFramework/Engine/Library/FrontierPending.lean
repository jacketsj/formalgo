import Engine.Library.Frontier

namespace Engine.Library.Frontier

open PartialMap
variable {A : Type}

/-- Every live edge from a marked vertex leads to a marked vertex or
appears among the labels still to be processed by a frame. -/
def Pending (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (m : Table A) (q : List Frame) : Prop :=
  ∀ u a v, marked m u → edge r dest use u a v →
    marked m v ∨ ∃ j, (u, j) ∈ q ∧ a ∈ (row r u).drop j

theorem pending_start [Inhabited A] (r : Rows A) (dest : A → Nat)
    (use : A → Bool) (s : Nat) (_hs : s < r.length) :
    Pending r dest use (start r s).1 (start r s).2 := by
  intro u a v hu he
  have eq : u = s := by
    by_contra hne
    apply hu
    simp [start, cells_set_ne _ _ (Ne.symm hne)]
  subst u
  exact Or.inr ⟨0, by simp [start], by simpa using he.1⟩

private theorem pending_advance_old
    {r : Rows A} {dest : A → Nat} {use : A → Bool} {m n : Table A}
    {u j : Nat} {rest : List Frame} (h : Pending r dest use m ((u, j) :: rest))
    (hj : j < (row r u).length)
    (keep : ∀ k, marked m k → marked n k)
    (done : use (row r u)[j] = true → marked n (dest (row r u)[j]))
    (x : Nat) (a : A) (v : Nat) (hx : marked m x) (he : edge r dest use x a v) :
    marked n v ∨ ∃ k, (x, k) ∈ (u, j + 1) :: rest ∧ a ∈ (row r x).drop k := by
  rcases h x a v hx he with hv | ⟨k, hk, ha⟩
  · exact Or.inl (keep v hv)
  · rcases List.mem_cons.mp hk with eq | hrest
    · have ex := congrArg Prod.fst eq
      have ek := congrArg Prod.snd eq
      change x = u at ex
      change k = j at ek
      subst x
      subst k
      rw [List.drop_eq_getElem_cons hj] at ha
      rcases List.mem_cons.mp ha with eq | htail
      · subst a
        rw [← he.2.2]
        exact Or.inl (done he.2.1)
      · exact Or.inr ⟨j + 1, List.mem_cons_self, htail⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hrest, ha⟩

theorem Pending.advance_step [Inhabited A] {r : Rows A} {dest : A → Nat}
    {use : A → Bool} {z : State A} (h : Pending r dest use z.1 z.2)
    (hb : Bounded r dest) (len : z.1.length = r.length)
    (within : ∀ f ∈ z.2, f.1 < r.length) :
    Pending r dest use (advance r dest use z).1 (advance r dest use z).2 := by
  rcases z with ⟨m, q⟩
  cases q with
  | nil => simpa [advance] using h
  | cons top rest =>
    rcases top with ⟨u, j⟩
    change Pending r dest use (visit r dest use m u j rest).1
      (visit r dest use m u j rest).2
    by_cases hj : j < (row r u).length
    · simp only [visit, hj, ↓reduceIte, List.getElem?_eq_getElem hj, Option.getD_some]
      let a := (row r u)[j]
      let v := dest a
      change Pending r dest use
        (if use a && (cells m v).isNone then
          (m.set v (some (u, a)), (v, 0) :: (u, j + 1) :: rest)
         else (m, (u, j + 1) :: rest)).1
        (if use a && (cells m v).isNone then
          (m.set v (some (u, a)), (v, 0) :: (u, j + 1) :: rest)
         else (m, (u, j + 1) :: rest)).2
      by_cases hfresh : (use a && (cells m v).isNone) = true
      · simp only [hfresh, ↓reduceIte]
        have absent : cells m v = none :=
          Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp hfresh).2
        have bound : v < m.length := by
          rw [len]
          exact hb u (within (u, j) List.mem_cons_self) a (List.getElem_mem hj)
        have ext := cells_extends_set m v (u, a) bound absent
        have new_mark : marked (m.set v (some (u, a))) v := by
          simp [marked, cells_set_self _ _ bound]
        intro x b y hx he
        by_cases eq : x = v
        · subst x
          exact Or.inr ⟨0, List.mem_cons_self, by simpa using he.1⟩
        · have old_mark : marked m x := by
            simpa only [marked, cells_set_ne _ _ (Ne.symm eq)] using hx
          rcases pending_advance_old h hj (fun _ hm => ext.retains hm)
              (fun _ => new_mark) x b y old_mark he with hy | ⟨k, hk, ha⟩
          · exact Or.inl hy
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, ha⟩
      · simp only [hfresh]
        have done : use a = true → marked m v := by
          intro live hm
          apply hfresh
          simp [live, hm]
        exact pending_advance_old h hj (fun _ hm => hm) done
    · simp only [visit, hj, ↓reduceIte]
      intro x a v hx he
      rcases h x a v hx he with hv | ⟨k, hk, ha⟩
      · exact Or.inl hv
      · rcases List.mem_cons.mp hk with eq | hrest
        · have ex := congrArg Prod.fst eq
          have ek := congrArg Prod.snd eq
          change x = u at ex
          change k = j at ek
          subst x
          subst k
          rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt hj)] at ha
          simp at ha
        · exact Or.inr ⟨k, hrest, ha⟩

theorem Pending.closed {r : Rows A} {dest : A → Nat} {use : A → Bool}
    {m : Table A} (h : Pending r dest use m []) :
    ∀ u a v, marked m u → edge r dest use u a v → marked m v := by
  intro u a v hu he
  simpa using h u a v hu he

end Engine.Library.Frontier
