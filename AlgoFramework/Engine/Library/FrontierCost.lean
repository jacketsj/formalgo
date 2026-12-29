import Engine.Library.Frontier

namespace Engine.Library.Frontier

open PartialMap

variable {A : Type} [Inhabited A]

private def potential (r : Rows A) (z : State A) : Nat :=
  unspent r (fun xs => xs.length + 1) z.1 +
    (z.2.map (fun f => (row r f.1).length - f.2 + 1)).sum

private def validState (r : Rows A) (z : State A) : Prop :=
  z.1.length = r.length ∧ ∀ f ∈ z.2, f.1 < r.length

omit [Inhabited A] in
private theorem credits_set (r : Rows A) (m : Table A) (v : Nat) (w : Nat × A)
    (hv : v < r.length) (hm : m.length = r.length) (he : cells m v = none) :
    unspent r (fun xs => xs.length + 1) m =
      (row r v).length + 1 + unspent r (fun xs => xs.length + 1) (m.set v (some w)) := by
  have h := unspent_set r (fun xs => xs.length + 1) m v w (by omega) he
  simpa [row, List.getElem?_eq_getElem hv] using h

private theorem start_valid (r : Rows A) (s : Nat) (hs : s < r.length) :
    validState r (start r s) := by
  simp [validState, start, hs]

private theorem start_potential (r : Rows A) (s : Nat) (hs : s < r.length) :
    potential r (start r s) = time r := by
  have h := credits_set r (List.replicate r.length none) s (s, default) hs
    (by simp) (by simp)
  rw [unspent_blank, ListWork.add, ListWork.flatten, ListWork.constant] at h
  simp [potential, start, time] at *
  omega

private theorem step_credits (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (hb : Bounded r dest) (z : State A) (hz : validState r z) (hne : z.2 ≠ []) :
    validState r (advance r dest use z) ∧
      potential r (advance r dest use z) + 1 = potential r z := by
  obtain ⟨m, q⟩ := z
  cases q with
  | nil => simp at hne
  | cons f rest =>
    obtain ⟨u, j⟩ := f
    obtain ⟨hm, hf⟩ := hz
    have hu : u < r.length := hf (u, j) (by simp)
    have hr : ∀ f ∈ rest, f.1 < r.length := fun f h => hf f (by simp [h])
    simp only [advance, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.headD_cons,
      List.tail_cons, visit]
    by_cases hj : j < (row r u).length
    · let a := ((row r u)[j]?).getD default
      have ha : a ∈ row r u := by
        simp [a, List.getElem?_eq_getElem hj]
      have hv : dest a < r.length := hb u hu a ha
      simp only [hj, ↓reduceIte]
      change validState r (if use a && (cells m (dest a)).isNone then
          (m.set (dest a) (some (u, a)), (dest a, 0) :: (u, j + 1) :: rest)
        else (m, (u, j + 1) :: rest)) ∧ _
      split
      · rename_i h
        have he : cells m (dest a) = none := by
          simp at h
          exact h.2
        have paid := credits_set r m (dest a) (u, a) hv hm he
        constructor
        · simp [validState, hm, hv, hu]
          exact fun v k h => hr (v, k) h
        · simp [potential]
          dsimp [a] at paid
          omega
      · constructor
        · simp [validState, hm, hu]
          exact fun v k h => hr (v, k) h
        · simp [potential]
          omega
    · simp [hj]
      constructor
      · exact ⟨hm, hr⟩
      · simp [potential]
        omega

theorem exhausted (r : Rows A) (dest : A → Nat) (use : A → Bool) (s : Nat)
    (hs : s < r.length) (hb : Bounded r dest) :
    (History.atStep (advance r dest use) (start r s) (time r)).2 = [] := by
  let next := advance r dest use
  let init := start r s
  have budget : ∀ n, validState r (History.atStep next init n) ∧
      ((History.atStep next init n).2 = [] ∨
        potential r (History.atStep next init n) + n ≤ time r) := by
    intro n
    induction n with
    | zero =>
      exact ⟨start_valid r s hs, Or.inr (by simp [init, start_potential r s hs])⟩
    | succ n ih =>
      rw [History.atStep_succ]
      let z := History.atStep next init n
      change validState r z ∧ (z.2 = [] ∨ potential r z + n ≤ time r) at ih
      change validState r (next z) ∧ ((next z).2 = [] ∨ potential r (next z) + (n + 1) ≤ time r)
      by_cases h : z.2 = []
      · have hfix : next z = z := by simp [next, advance, h]
        rw [hfix]
        exact ⟨ih.1, Or.inl h⟩
      · have hstep := step_credits r dest use hb z ih.1 h
        have hbnd := ih.2.resolve_left h
        refine ⟨hstep.1, Or.inr ?_⟩
        change potential r (advance r dest use z) + (n + 1) ≤ time r
        omega
  let z := History.atStep next init (time r)
  change z.2 = []
  rcases (budget (time r)).2 with h | h
  · exact h
  · change potential r z + time r ≤ time r at h
    cases hq : z.2 with
    | nil => rfl
    | cons f rest =>
      unfold potential at h
      simp [hq] at h

end Engine.Library.Frontier
