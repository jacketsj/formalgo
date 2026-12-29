import Engine.HeapWork

namespace Engine.Priority.Worklist

universe u v

variable {A : Type u} {S : Type v} {key : A → ℕ} {Q : Queue A key}

/-- Complete a worklist when a queue invariant guarantees that each pop
selects a safe item and the subsequent insertions preserve the invariant. -/
theorem completeWhen (M : Meter Q) (expand : S → A → S × List A)
    (potential : S → ℕ) (init : S) (seed : List A) (I : S → List A → Prop)
    (safe : S → A → List A → Prop) (order : S → Q.Rep → Prop)
    (start : order init (Q.pushAll seed Q.empty))
    (pick : ∀ s q x rest, Q.Valid q → order s q → Q.pop q = some (x, rest) →
      safe s x (Q.contents rest) ∧ order (expand s x).1 (Q.pushAll (expand s x).2 rest))
    (initial : I init seed)
    (perm : ∀ s {xs ys}, xs.Perm ys → I s xs → I s ys)
    (step : ∀ s x rest, I s (x :: rest) → safe s x rest →
      I (expand s x).1 ((expand s x).2 ++ rest))
    (pays : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s) :
    I (run M expand (seed.length + potential init) init seed).state [] := by
  have finish (fuel : ℕ) (s : S) (q : Q.Rep) (valid : Q.Valid q)
      (ordered : order s q) (inv : I s (Q.contents q))
      (enough : (Q.contents q).length + potential s ≤ fuel) :
      I (drainOrdinary (Q := Q) expand fuel s q).1 [] := by
    induction fuel generalizing s q with
    | zero =>
      have empty : Q.contents q = [] := List.length_eq_zero_iff.mp (by omega)
      simpa only [drainOrdinary, empty] using inv
    | succ fuel ih =>
      cases pop : Q.pop q with
      | none =>
        simpa only [drainOrdinary, pop, Q.pop_none valid pop] using inv
      | some item =>
        obtain ⟨x, rest⟩ := item
        obtain ⟨restValid, contents, _⟩ := Q.pop_some valid pop
        obtain ⟨safePick, nextOrdered⟩ := pick s q x rest valid ordered pop
        have nextInv := step s x (Q.contents rest) (perm s contents inv) safePick
        obtain ⟨nextValid, nextContents⟩ := Q.pushAll_spec (expand s x).2 restValid
        have poppedLength := contents.length_eq
        have nextLength := Q.length_pushAll (expand s x).2 restValid
        have paid := pays s x
        simp only [List.length_cons] at poppedLength
        simpa only [drainOrdinary, pop] using
          ih (expand s x).1 (Q.pushAll (expand s x).2 rest) nextValid nextOrdered
            (perm _ nextContents.symm nextInv) (by omega)
  have state := congrArg Prod.fst (run_eq M expand (seed.length + potential init) init seed)
  change (run M expand (seed.length + potential init) init seed).state = _ at state
  rw [state]
  obtain ⟨valid, contents⟩ := Q.pushAll_spec seed Q.empty_valid
  rw [Q.empty_contents, List.append_nil] at contents
  exact finish _ init _ valid start (perm init contents.symm initial) (by rw [contents.length_eq])

/-- A permutation-invariant property of the state and pending items holds
with an empty worklist after running for the initial item count plus potential. -/
theorem complete (M : Meter Q) (expand : S → A → S × List A)
    (potential : S → ℕ) (init : S) (seed : List A) (I : S → List A → Prop)
    (initial : I init seed)
    (perm : ∀ s {xs ys}, xs.Perm ys → I s xs → I s ys)
    (step : ∀ s x rest, I s (x :: rest) → (∀ y ∈ rest, key x ≤ key y) →
      I (expand s x).1 ((expand s x).2 ++ rest))
    (pays : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s) :
    I (run M expand (seed.length + potential init) init seed).state [] := by
  refine completeWhen M expand potential init seed I
    (fun _ x rest => ∀ y ∈ rest, key x ≤ key y) (fun _ _ => True)
    trivial ?_ initial perm step pays
  intro _ _ x _ valid _ pop
  obtain ⟨_, contents, minimum⟩ := Q.pop_some valid pop
  exact ⟨fun y hy => minimum y (contents.mem_iff.mpr (List.mem_cons_of_mem x hy)), trivial⟩

-- The original public inventory includes both generated fuel lemmas.
-- Keep their old names for compatibility after moving the induction.
alias complete._proof_1_1 := completeWhen._proof_1_1
alias complete._proof_1_2 := completeWhen._proof_1_2

/-- Complete a worklist using a leftist heap, with bounds on insertions,
successful removals, and key comparisons. -/
theorem complete_leftist (key : A → ℕ) (expand : S → A → S × List A)
    (potential : S → ℕ) (init : S) (seed : List A) (I : S → List A → Prop)
    (initial : I init seed)
    (perm : ∀ s {xs ys}, xs.Perm ys → I s xs → I s ys)
    (step : ∀ s x rest, I s (x :: rest) → (∀ y ∈ rest, key x ≤ key y) →
      I (expand s x).1 ((expand s x).2 ++ rest))
    (pays : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s) :
    let m := seed.length + potential init
    let r := run (Leftist.meter key) expand m init seed
    I r.state [] ∧ r.pushes ≤ m ∧ r.pops ≤ m ∧
      r.charge ≤ (1 + 3 * Nat.log 2 (m + 1)) * m :=
  ⟨complete (Leftist.meter key) expand potential init seed I initial perm step pays,
    Leftist.worklist key expand potential pays (seed.length + potential init) init seed⟩

end Engine.Priority.Worklist
