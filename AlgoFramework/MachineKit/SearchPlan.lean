import Engine.ScanCursor
import Engine.Algorithm
import MachineKit.PlanRules

/-! A call to a search over an indexed family pays only for positions it
advances over, plus fixed work. The implementation uses a saved index. -/
namespace Engine.seek

variable {X : Type} (stop start : X → Nat) (test : X → Nat → Prop) [∀ x, DecidablePred (test x)]

private abbrev more (x : X × Nat) : Prop := x.2 < stop x.1 ∧ ¬test x.1 x.2
private def advance (x : X × Nat) := (x.1, x.2 + 1)

/-- Lower a search at any starting position. The expression for the
predicate is still checked by the action compiler. -/
@[function_plan] def algorithm :
    Algorithm (fun x => seek (stop x) (start x) (test x)) where
  kernel := ((Kernel.loop (more stop test) (Kernel.act advance)).prepare
    (fun x => (x, start x))).map Prod.snd
  cost x := 2 * (seek (stop x) (start x) (test x) - start x) + 3
  correct := by
    intro x
    let target := seek (stop x) (start x) (test x)
    let I (s : X × Nat) := s.1 = x ∧ start x ≤ s.2 ∧ s.2 ≤ target
    let rank (s : X × Nat) := target - s.2
    have initial : I (x, start x) := ⟨rfl, le_rfl, start_le _ _ _⟩
    have run := Kernel.meets_rank_loop (g := more stop test) advance I rank (by
      rintro ⟨y,i⟩ ⟨same,hlo,hhi⟩ ⟨lt,fail⟩
      change y = x at same
      subst y
      have hne : i ≠ target := by
        intro e
        change i < stop x at lt
        change ¬test x i at fail
        rw [e] at lt fail
        exact fail (found lt)
      have hi := lt_of_le_of_ne hhi hne
      refine ⟨⟨rfl, Nat.le.step hlo, hi⟩, ?_⟩
      change target - (i+1) < target - i
      change i < target at hi
      omega) initial
    refine ((run.prepare (fun y => (y, start y))).map Prod.snd (fun s hs => ?_)).weaken
      (fun _ h => h) ?_
    · obtain ⟨⟨same,lo,hi⟩,done⟩ := hs
      apply Nat.le_antisymm hi
      by_contra! lt
      apply done
      rw [more, same]
      refine ⟨?_, missed lo lt⟩
      by_cases h : start x ≤ stop x
      · exact lt.trans_le (le_stop h _)
      · unfold target at lt
        rw [eq_of_end (Nat.le_of_not_le h)] at lt
        exact False.elim ((Nat.not_le.mpr lt) lo)
    · change 1 + (2 * (target - start x) + 1) + 1 ≤ 2 * (target - start x) + 3
      omega

@[simp] theorem algorithm_cost (x : X) :
    (algorithm stop start test).cost x =
      2 * (seek (stop x) (start x) (test x) - start x) + 3 := rfl

end Engine.seek

namespace Engine.ScanCursor.scan
variable {X A : Type}

/-- Search from the current cursor using only indexed observations.
No suffix is allocated. A caller may capture a changing environment. -/
@[function_plan] def algorithm [Inhabited A] (values : X → List A) (test : X → A → Prop)
    [∀ x, DecidablePred (test x)] (start : X → Nat) :
    Algorithm (fun x => scan (values x) (test x) (start x)) where
  kernel := (seek.algorithm (fun x => (values x).length) start
    (fun x j => test x (((values x)[j]?).getD default))).kernel
  cost x := 2 * (scan (values x) (test x) (start x) - start x) + 3
  correct := by
    intro x
    have h := eq_seek (values x) (test x) (start x)
      (fun j => test x (((values x)[j]?).getD default))
      (fun j hj => by simp [List.getElem?_eq_getElem hj])
    simp only [h]
    exact (seek.algorithm (fun x => (values x).length) start
      (fun x j => test x (((values x)[j]?).getD default))).correct x

@[simp] theorem algorithm_cost [Inhabited A] (values : X → List A) (test : X → A → Prop)
    [∀ x, DecidablePred (test x)] (start : X → Nat) (x : X) :
    (algorithm values test start).cost x =
      2 * (scan (values x) (test x) (start x) - start x) + 3 := rfl

end Engine.ScanCursor.scan
