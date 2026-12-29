import Engine.Charged
import Engine.Algorithm

/-! Edit a prefix of a list, carrying a state from left to right. The first
step returning a false continuation flag is included in the edited prefix.
The mathematical charge counts exactly the number of edits. -/

namespace Engine

variable {A S : Type}

/-- Edit the next element, and either continue with the new state or keep
the remaining suffix unchanged. -/
def editPrefix (step : S → A → A × S × Bool) (s : S) : List A → Charged (List A × S)
  | [] => .free ([], s)
  | a :: rest =>
    let t := step s a
    if t.2.2 then
      let tail := editPrefix step t.2.1 rest
      .pay (1 + tail.cost) (t.1 :: tail.value.1, tail.value.2)
    else .pay 1 (t.1 :: rest, t.2.1)
termination_by structural xs => xs

namespace editPrefix

variable (step : S → A → A × S × Bool)

@[simp] theorem nil (s : S) : editPrefix step s [] = .free ([], s) := rfl

theorem cons (s : S) (a : A) (rest : List A) : editPrefix step s (a :: rest) =
    let t := step s a
    if t.2.2 then
      let tail := editPrefix step t.2.1 rest
      .pay (1 + tail.cost) (t.1 :: tail.value.1, tail.value.2)
    else .pay 1 (t.1 :: rest, t.2.1) := rfl

@[simp] theorem value_length (s : S) (xs : List A) :
    (editPrefix step s xs).value.1.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [cons]
    dsimp only
    split <;> simp [ih]

theorem cost_le_length (s : S) (xs : List A) : (editPrefix step s xs).cost ≤ xs.length := by
  induction xs generalizing s with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [cons]
    dsimp only
    split
    · simp only [Charged.pay_cost, List.length_cons]
      have h := ih (step s a).2.1
      omega
    · simp

private abbrev EditState (A S : Type) := List A × S × Nat × Bool

private abbrev active (z : EditState A S) : Prop := z.2.2.1 < z.1.length ∧ z.2.2.2 = true

private def advance [Inhabited A] (step : S → A → A × S × Bool) (z : EditState A S) :
    EditState A S :=
  let t := step z.2.1 ((z.1[z.2.2.1]?).getD default)
  (z.1.set z.2.2.1 t.1, t.2.1, z.2.2.1 + 1, t.2.2)

private def finish (z : EditState A S) : List A × S := (z.1, z.2.1)

private theorem advance_cons [Inhabited A] (pre : List A) (s : S) (a : A) (rest : List A) :
    advance step (pre ++ a :: rest, s, pre.length, true) =
      (pre ++ (step s a).1 :: rest, (step s a).2.1, pre.length + 1, (step s a).2.2) := by
  simp only [advance, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, List.set_append_right _ _ (Nat.le_refl _),
    List.set_cons_zero]

private theorem loop_run [Inhabited A] (s : S) (xs pre : List A) :
    ∃ out, (Kernel.loop active (Kernel.act (advance step))).run
      (pre ++ xs, s, pre.length, true) out (2 * (editPrefix step s xs).cost + 1) ∧
      finish out = (pre ++ (editPrefix step s xs).value.1, (editPrefix step s xs).value.2) := by
  induction xs generalizing s pre with
  | nil =>
    refine ⟨(pre ++ [], s, pre.length, true), ?_, ?_⟩
    · exact Kernel.Repeat.stop (by simp [active])
    · simp [finish]
  | cons a rest ih =>
    have hg : active (pre ++ a :: rest, s, pre.length, true) := by simp [active]
    let t := step s a
    have hb : (Kernel.act (advance step)).run (pre ++ a :: rest, s, pre.length, true)
        (pre ++ t.1 :: rest, t.2.1, pre.length + 1, t.2.2) 1 :=
      ⟨(advance_cons step pre s a rest).symm, rfl⟩
    cases hflag : t.2.2 with
    | false =>
      have he : editPrefix step s (a :: rest) = .pay 1 (t.1 :: rest, t.2.1) := by
        rw [cons]
        change (if t.2.2 then _ else _) = _
        simp [hflag]; rfl
      rw [he]
      refine ⟨(pre ++ t.1 :: rest, t.2.1, pre.length + 1, t.2.2), ?_, rfl⟩
      exact Kernel.Repeat.step hg hb (Kernel.Repeat.stop (by simp [active, hflag]))
    | true =>
      have he : editPrefix step s (a :: rest) =
          .pay (1 + (editPrefix step t.2.1 rest).cost)
            (t.1 :: (editPrefix step t.2.1 rest).value.1,
              (editPrefix step t.2.1 rest).value.2) := by
        rw [cons]
        change (if t.2.2 then _ else _) = _
        simp [hflag]; rfl
      obtain ⟨out, hr, ho⟩ := ih t.2.1 (pre ++ [t.1])
      have hr' : (Kernel.loop active (Kernel.act (advance step))).run
          (pre ++ t.1 :: rest, t.2.1, pre.length + 1, t.2.2) out
            (2 * (editPrefix step t.2.1 rest).cost + 1) := by
        simpa [List.append_assoc, hflag] using hr
      rw [he]
      refine ⟨out, ?_, ?_⟩
      · simp only [Charged.pay_cost]
        have hc : 2 * (1 + (editPrefix step t.2.1 rest).cost) + 1 =
            1 + 1 + (2 * (editPrefix step t.2.1 rest).cost + 1) := by omega
        rw [hc]
        exact Kernel.Repeat.step hg hb hr'
      · simpa [List.append_assoc] using ho

/-- Edit in place using a single index and continuation flag. Work counts
one action and one guard per actual edit, plus initialization and exit. -/
def algorithm [Inhabited A] :
    Algorithm (fun x : List A × S => (editPrefix step x.2 x.1).value) where
  kernel := ((Kernel.loop active (Kernel.act (advance step))).prepare
    (fun x => (x.1, x.2, 0, true))).map finish
  cost x := 2 * (editPrefix step x.2 x.1).cost + 3
  correct := by
    rintro ⟨xs, s⟩
    obtain ⟨out, hr, he⟩ := loop_run step s xs []
    have work : (Kernel.loop active (Kernel.act (advance step))).Meets (xs, s, 0, true)
        (fun out => finish out = (editPrefix step s xs).value)
        (2 * (editPrefix step s xs).cost + 1) :=
      ⟨out, _, by simpa using hr, by simpa using he, le_rfl⟩
    exact ((work.prepare (x := (xs, s)) (fun x => (x.1, x.2, 0, true))).map finish
      (fun _ h => h)).weaken (fun _ h => h) (by dsimp; omega)

@[simp] theorem algorithm_cost [Inhabited A] (xs : List A) (s : S) :
    (algorithm step).cost (xs, s) = 2 * (editPrefix step s xs).cost + 3 := rfl

end editPrefix

end Engine
