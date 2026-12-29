import Engine.Worklist

namespace Engine.Fifo

universe u v

variable {A : Type u} {S : Type v}

private def contents (q : List A × List A) : List A :=
  q.1 ++ q.2.reverse

private def dequeue : List A × List A → Option (A × (List A × List A))
  | (x :: xs, rear) => some (x, (xs, rear))
  | ([], rear) =>
    match rear.reverse with
    | [] => none
    | x :: xs => some (x, (xs, []))

private theorem dequeue_none {q : List A × List A} (h : dequeue q = none) :
    contents q = [] := by
  obtain ⟨front, rear⟩ := q
  cases front with
  | nil => cases hr : rear.reverse <;> simp_all [dequeue, contents]
  | cons x xs => simp [dequeue] at h

private theorem dequeue_some {q rest : List A × List A} {x : A}
    (h : dequeue q = some (x, rest)) : contents q = x :: contents rest := by
  obtain ⟨front, rear⟩ := q
  cases front with
  | nil =>
    cases hr : rear.reverse with
    | nil => simp [dequeue, hr] at h
    | cons y ys =>
      simp only [dequeue, hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [contents, hr]
  | cons y ys =>
    simp only [dequeue, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- A FIFO with a front list and a rear list kept in reverse order. -/
def queue (A : Type u) : Priority.Queue A (fun _ => 0) where
  Rep := List A × List A
  empty := ([], [])
  push := fun x (front, rear) => (front, x :: rear)
  pop := dequeue
  contents := contents
  Valid := fun _ => True
  empty_valid := trivial
  empty_contents := rfl
  push_spec := by
    intro q x _
    refine ⟨trivial, ?_⟩
    simpa [contents, List.append_assoc] using List.perm_append_singleton x (contents q)
  pop_none := fun _ h => dequeue_none h
  pop_some := fun _ h => ⟨trivial, List.Perm.of_eq (dequeue_some h), fun _ _ => le_rfl⟩

/-- The priority queue batch inserts from right to left. -/
theorem pushAll (xs : List A) (q : (queue A).Rep) :
    (queue A).contents ((queue A).pushAll xs q) = (queue A).contents q ++ xs.reverse := by
  induction xs with
  | nil => simp [Priority.Queue.pushAll]
  | cons x xs ih =>
    rw [Priority.Queue.pushAll]
    have step (r : (queue A).Rep) : (queue A).contents ((queue A).push x r) =
        (queue A).contents r ++ [x] := by
      simp [queue, contents, List.append_assoc]
    simp [step, ih, List.append_assoc]

theorem pop {q rest : (queue A).Rep} {x : A} (h : (queue A).pop q = some (x, rest)) :
    (queue A).contents q = x :: (queue A).contents rest :=
  dequeue_some h

/-- Count the elements moved when an empty front is refilled from the rear. -/
def meter (A : Type u) : Priority.Worklist.Meter (queue A) where
  push := fun x q => ((queue A).push x q, 0)
  pop := fun q => ((queue A).pop q).map fun (x, rest) =>
    (x, rest, if q.1.isEmpty then q.2.length else 0)
  push_eq := fun _ _ => rfl
  pop_eq := by
    intro q
    cases (queue A).pop q with
    | none => rfl
    | some item => cases item; rfl

private theorem popCharge {q rest : (queue A).Rep} {x : A} {c : ℕ}
    (h : (meter A).pop q = some (x, rest, c)) :
    c + rest.2.length = q.2.length := by
  obtain ⟨front, rear⟩ := q
  cases front with
  | nil =>
    cases hr : rear.reverse with
    | nil => simp [meter, queue, dequeue, hr] at h
    | cons y ys =>
      simp only [meter, queue, dequeue, hr, List.isEmpty_iff, ↓reduceIte,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | cons y ys =>
    simp only [meter, queue, dequeue, List.isEmpty_iff, reduceCtorEq, ↓reduceIte,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp

private theorem pushAllMeasured (xs : List A) (q : (queue A).Rep) :
    (queue A).pushAllMeasured (meter A).push xs q = ((queue A).pushAll xs q, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Priority.Queue.pushAllMeasured, ih, Priority.Queue.pushAll]
    rfl

private theorem rearLength (xs : List A) (q : (queue A).Rep) :
    ((queue A).pushAll xs q).2.length = xs.length + q.2.length := by
  induction xs with
  | nil => simp [Priority.Queue.pushAll]
  | cons x xs ih =>
    change ((queue A).pushAll xs q).2.length + 1 = (x :: xs).length + q.2.length
    simp only [ih, List.length_cons]
    omega

private theorem drainCharge (expand : S → A → S × List A) (fuel : ℕ) (s : S)
    (q : (queue A).Rep) :
    let r := Priority.Worklist.drain (meter A) expand fuel s q
    r.charge ≤ r.pushes + q.2.length := by
  induction fuel generalizing s q with
  | zero => simp [Priority.Worklist.drain]
  | succ fuel ih =>
    cases hp : (meter A).pop q with
    | none => simp [Priority.Worklist.drain, hp]
    | some item =>
      obtain ⟨x, rest, c⟩ := item
      have hpop := popCharge hp
      have htail := ih (expand s x).1 ((queue A).pushAll (expand s x).2 rest)
      simp only [rearLength] at htail
      simp only [Priority.Worklist.drain, hp, pushAllMeasured, Nat.add_zero]
      omega

/-- Each reversal moves only elements paid for by earlier insertions. -/
theorem charge (expand : S → A → S × List A) (fuel : ℕ) (s : S) (seed : List A) :
    (Priority.Worklist.run (meter A) expand fuel s seed).charge ≤
      (Priority.Worklist.run (meter A) expand fuel s seed).pushes := by
  have h := drainCharge expand fuel s ((queue A).pushAll seed (queue A).empty)
  simp only [rearLength] at h
  have hempty : ((queue A).empty).2.length = 0 := rfl
  simp only [hempty, Nat.add_zero] at h
  simpa only [Priority.Worklist.run, pushAllMeasured, Nat.zero_add, Nat.add_comm] using h

/-- An ordered queue invariant holds after all pending items have been
processed, with fuel supplied by the initial items and the potential. The
same budget bounds insertions, removals, and moves during rear reversals. -/
theorem complete (expand : S → A → S × List A) (potential : S → ℕ)
    (init : S) (seed : List A) (I : S → List A → Prop)
    (initial : I init seed.reverse)
    (step : ∀ s x rest, I s (x :: rest) →
      I (expand s x).1 (rest ++ (expand s x).2.reverse))
    (pays : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s)
    (fuel : ℕ) (enough : seed.length + potential init ≤ fuel) :
    let m := seed.length + potential init
    let r := Priority.Worklist.run (meter A) expand fuel init seed
    I r.state [] ∧ r.pushes ≤ m ∧ r.pops ≤ m ∧ r.charge ≤ m := by
  have finish (fuel : ℕ) (s : S) (q : (queue A).Rep)
      (inv : I s ((queue A).contents q))
      (enough : ((queue A).contents q).length + potential s ≤ fuel) :
      let r := Priority.Worklist.drain (meter A) expand fuel s q
      I r.state [] ∧ r.pushes ≤ potential s ∧
        r.pops ≤ ((queue A).contents q).length + potential s := by
    induction fuel generalizing s q with
    | zero =>
      have empty : (queue A).contents q = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [Priority.Worklist.drain, empty] using inv
    | succ fuel ih =>
      have erase := (meter A).pop_eq q
      cases hp : (meter A).pop q with
      | none =>
        simp only [hp, Option.map_none] at erase
        have empty := (queue A).pop_none trivial erase.symm
        simpa [Priority.Worklist.drain, hp, empty] using inv
      | some item =>
        obtain ⟨x, rest, c⟩ := item
        simp only [hp, Option.map_some] at erase
        have before := pop erase.symm
        have nextContents := pushAll (expand s x).2 rest
        have paid := pays s x
        rw [before, List.length_cons] at enough
        have nextLength := congrArg List.length nextContents
        simp only [List.length_append, List.length_reverse] at nextLength
        obtain ⟨hi, pushes, pops⟩ := ih (expand s x).1 ((queue A).pushAll (expand s x).2 rest)
          (nextContents.symm ▸ step s x _ (before ▸ inv)) (by omega)
        simp only [Priority.Worklist.drain, hp, pushAllMeasured, before, List.length_cons]
        exact ⟨hi, by omega, by omega⟩
  have contents : (queue A).contents ((queue A).pushAll seed (queue A).empty) = seed.reverse := by
    rw [pushAll, (queue A).empty_contents, List.nil_append]
  have ⟨inv, pushes, pops⟩ := finish fuel init _ (contents.symm ▸ initial) (by
    rwa [contents, List.length_reverse])
  have hcharge := charge expand fuel init seed
  simp only [contents, List.length_reverse] at pops
  simp only [Priority.Worklist.run, pushAllMeasured, Nat.zero_add] at hcharge ⊢
  exact ⟨inv, by omega, pops, by omega⟩

end Engine.Fifo
