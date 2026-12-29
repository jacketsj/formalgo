import Engine.Trajectory
import Engine.Observations

/-! Extend finite prefixes to returning paths using local progress and a bound
on all prefixes from the initial state. -/
namespace Engine.Dynamics
variable {I S O : Type*} {a : Dynamics S O} {s t : S} {n : Nat}
    {fee : S → S → Nat}

theorem Path.telescope_eq (p : a.Path fee s t n) (credit : S → Nat)
    (localStep : ∀ x y, a.step x y → fee x y + credit y = credit x) :
    n + credit t = credit s := by
  induction p with
  | nil => simp
  | cons h _ ih => have := localStep _ _ h; omega

/-- Any prefix can be completed within the original bound. Progress can depend
on the prefix, so it need only hold at reachable states. -/
theorem Path.complete (p : a.Steps s t n) {cap : Nat}
    (bound : ∀ ⦃u k⦄, a.Steps s u k → k ≤ cap)
    (progress : ∀ ⦃u k⦄, a.Steps s u k → (∃ o, a.returns u o) ∨ ∃ v, a.step u v) :
    ∃ u m o, a.Steps t u m ∧ a.returns u o ∧ n + m ≤ cap := by
  suffices go : ∀ fuel t k, a.Steps s t k → cap < k + fuel →
      ∃ u m o, a.Steps t u m ∧ a.returns u o ∧ k + m ≤ cap from
    go (cap + 1) t n p (by omega)
  intro fuel
  induction fuel with
  | zero => exact fun _ _ path hl => (Nat.not_lt_of_ge (bound path) (by simpa using hl)).elim
  | succ fuel ih =>
    intro t k path hl
    rcases progress path with ⟨o,done⟩ | ⟨v,move⟩
    · exact ⟨t,0,o,.nil _,done,by simpa using bound path⟩
    · obtain ⟨u,m,o,suffix,done,hm⟩ :=
        ih v (k + 1) (path.append (.cons move (.nil _))) (by omega)
      exact ⟨u,1 + m,o,.cons move suffix,done,by omega⟩

theorem possibleFrom {cap : Nat}
    (bound : ∀ ⦃u k⦄, a.Steps s u k → k ≤ cap)
    (progress : ∀ ⦃u k⦄, a.Steps s u k → (∃ o, a.returns u o) ∨ ∃ v, a.step u v) :
    Possible (a.results s) := by
  obtain ⟨u,_,o,path,done,_⟩ := (Path.nil (a := a) (fee := fun _ _ => 1) s).complete bound progress
  exact ⟨o,u,path.reach,done⟩

theorem Duration.complete {cap : S → Nat} (bound : a.Duration cap) (p : a.Steps s t n)
    (progress : ∀ u, a.Reach s u → (∃ o, a.returns u o) ∨ ∃ v, a.step u v) :
    ∃ u m o, a.Steps t u m ∧ a.returns u o ∧ n + m ≤ cap s :=
  p.complete (fun _ _ path => bound path) (fun u _ path => progress u path.reach)

namespace Tracks
variable {init : I → S} {P : I → Nat → S → Prop} {i : I}

/-- A rank needs to decrease only where the tracked facts hold. It may depend
on the original input. -/
theorem byRankFrom (h : a.Tracks init P) (rank : I → S → Nat)
    (drop : ∀ i n s t, P i n s → a.step s t → rank i t < rank i s) :
    ∀ ⦃i t n⦄, a.Steps (init i) t n → n ≤ rank i (init i) := by
  have credit := h.derive (fun i n s => n + rank i s ≤ rank i (init i))
    (fun i => by simp) (fun i n s t hp hr move => by have := drop i n s t hp move; omega)
  intro i t n path
  have := credit path
  omega

theorem complete (h : a.Tracks init P) (p : a.Steps (init i) t n) {cap : I → Nat}
    (bound : ∀ ⦃i u k⦄, a.Steps (init i) u k → k ≤ cap i)
    (progress : ∀ i k u, P i k u → (∃ o, a.returns u o) ∨ ∃ v, a.step u v) :
    ∃ u m o, a.Steps t u m ∧ a.returns u o ∧ n + m ≤ cap i :=
  p.complete (fun _ _ path => bound path) (fun u k path => progress i k u (h path))

theorem possible (h : a.Tracks init P) {cap : I → Nat}
    (bound : ∀ ⦃i u k⦄, a.Steps (init i) u k → k ≤ cap i)
    (progress : ∀ i k u, P i k u → (∃ o, a.returns u o) ∨ ∃ v, a.step u v) (i : I) :
    Possible (a.results (init i)) :=
  possibleFrom (cap := cap i) (fun _ _ path => bound path) (fun u k path => progress i k u (h path))

end Tracks
end Engine.Dynamics
