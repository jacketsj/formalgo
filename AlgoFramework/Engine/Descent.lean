import Engine.Algorithm

/-! A single recursive call under a saved context can be scheduled as
a descent followed by an unwinding traversal. The mathematical recursive
equations remain the author's specification. -/

namespace Engine.Algorithm
variable {A B F : Type}

/-- Descent records the continuation frames. Their fold applied to the
remaining mathematical result is invariant, and each saved frame is
paid for by the decrease of the original rank. -/
private theorem descend_meets (f : A → B) (more : A → Prop) (child : A → A)
    (save : A → F) (combine : F → B → B) (rank : A → Nat)
    (step_eq : ∀ x, more x → f x = combine (save x) (f (child x)))
    (drop : ∀ x, more x → rank (child x) < rank x) (x : A) :
    (Kernel.loop (fun s : A × List F => more s.1)
      (Kernel.act (fun s => (child s.1, save s.1 :: s.2)))).Meets (x, [])
      (fun s => ¬ more s.1 ∧ s.2.length ≤ rank x ∧
        s.2.foldl (fun b frame => combine frame b) (f s.1) = f x)
      (2 * rank x + 1) := by
  let I (s : A × List F) :=
    s.2.length + rank s.1 ≤ rank x ∧
      s.2.foldl (fun b frame => combine frame b) (f s.1) = f x
  have step : ∀ s, I s → more s.1 →
      I (child s.1, save s.1 :: s.2) ∧ rank (child s.1) < rank s.1 := by
    intro s hi hm
    obtain ⟨hsize, hfold⟩ := hi
    have hdrop := drop s.1 hm
    refine ⟨⟨?_, ?_⟩, hdrop⟩
    · change (save s.1 :: s.2).length + rank (child s.1) ≤ rank x
      simp only [List.length_cons]
      omega
    · change s.2.foldl (fun b frame => combine frame b)
        (combine (save s.1) (f (child s.1))) = f x
      rw [← step_eq s.1 hm]
      exact hfold
  have run := Kernel.meets_rank_loop (fun s => (child s.1, save s.1 :: s.2)) I
    (fun s => rank s.1) step (x := (x, [])) (by simp [I])
  exact run.weaken (fun s hs => ⟨hs.2, Nat.le_trans (Nat.le_add_right _ _) hs.1.1, hs.1.2⟩)
    (Nat.le_refl _)

/-- Unwinding the saved frames computes their ordinary context fold.
Each iteration removes one frame, independently of its contents. -/
private theorem unwind_meets [Inhabited F] (combine : F → B → B) (b : B) (frames : List F) :
    (Kernel.loop (fun s : B × List F => s.2 ≠ [])
      (Kernel.act (fun s => (combine (s.2.headD default) s.1, s.2.tail)))).Meets (b, frames)
      (fun s => s.1 = frames.foldl (fun acc frame => combine frame acc) b)
      (2 * frames.length + 1) := by
  let I (s : B × List F) :=
    s.2.foldl (fun acc frame => combine frame acc) s.1 =
      frames.foldl (fun acc frame => combine frame acc) b
  have step : ∀ s, I s → s.2 ≠ [] →
      I (combine (s.2.headD default) s.1, s.2.tail) ∧ s.2.tail.length < s.2.length := by
    rintro ⟨acc, remaining⟩ hi hm
    cases remaining with
    | nil => exact False.elim (hm rfl)
    | cons frame rest => exact ⟨hi, Nat.lt_succ_self _⟩
  have run := Kernel.meets_rank_loop
    (fun s => (combine (s.2.headD default) s.1, s.2.tail)) I
    (fun s => s.2.length) step (x := (b, frames)) rfl
  refine run.weaken ?_ (Nat.le_refl _)
  intro s hs
  have he : s.2 = [] := by
    by_contra hn
    exact hs.2 hn
  have hf := hs.1
  change s.2.foldl (fun acc frame => combine frame acc) s.1 =
    frames.foldl (fun acc frame => combine frame acc) b at hf
  simpa only [he, List.foldl_nil] using hf

/-- Schedule a recursive equation with exactly one recursive child and
a saved context. The rank bounds the number of descent steps, which
also bounds the number of pending frames. Both loops' final tests and
all initialization, base, and projection actions are charged. -/
def descent [Inhabited F] (f : A → B) (more : A → Prop) (base : A → B)
    (child : A → A) (save : A → F) (combine : F → B → B) (rank : A → Nat)
    (base_eq : ∀ x, ¬ more x → f x = base x)
    (step_eq : ∀ x, more x → f x = combine (save x) (f (child x)))
    (drop : ∀ x, more x → rank (child x) < rank x) : Algorithm f where
  kernel := (Kernel.act (fun a => (a, ([] : List F)))).thenDo
    ((Kernel.loop (fun s : A × List F => more s.1)
      (Kernel.act (fun s => (child s.1, save s.1 :: s.2)))).thenDo
      ((Kernel.act (fun s => (base s.1, s.2))).thenDo
        ((Kernel.loop (fun s : B × List F => s.2 ≠ [])
          (Kernel.act (fun s => (combine (s.2.headD default) s.1, s.2.tail)))).map Prod.fst)))
  cost x := 4 * rank x + 5
  correct := by
    intro x
    obtain ⟨⟨stop, frames⟩, i, hd, hs, hi⟩ :=
      descend_meets f more child save combine rank step_eq drop x
    obtain ⟨⟨result, rest⟩, j, hu, he, hj⟩ := unwind_meets combine (base stop) frames
    have hbase := base_eq stop hs.1
    have hlen := hs.2.1
    have hresult : result = f x := by
      calc
        result = frames.foldl (fun acc frame => combine frame acc) (base stop) := he
        _ = frames.foldl (fun acc frame => combine frame acc) (f stop) := by rw [hbase]
        _ = f x := hs.2.2
    refine ⟨result, 1 + (i + (1 + (j + 1))), ?_, hresult, ?_⟩
    · exact ⟨(x, []), 1, i + (1 + (j + 1)), ⟨rfl, rfl⟩,
        ⟨(stop, frames), i, 1 + (j + 1), hd,
          ⟨(base stop, frames), 1, j + 1, ⟨rfl, rfl⟩,
            ⟨(result, rest), j, 1, hu, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · dsimp only at hi hj hlen ⊢
      omega

end Engine.Algorithm
