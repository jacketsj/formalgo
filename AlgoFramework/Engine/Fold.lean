import Engine.KernelLaws

/-! Metered list traversals and induction principles over their processed
prefixes. The step may inspect the full accumulator and the current element. -/
namespace Engine.Kernel

variable {A B S : Type}

/-- Fold a list from left to right, retaining it alongside the final accumulator. -/
def fold (update : S → A → S) : Kernel (List A × S) (List A × S) where
  run x y k := y = (x.1, x.1.foldl update x.2) ∧ k = x.1.length + 1

/-- The standard fold specification pays one unit per element and a final unit. -/
theorem fold_correct (update : S → A → S) :
    (fold update).Solves (fun x y => y.1 = x.1 ∧ y.2 = x.1.foldl update x.2)
      (fun x => x.1.length + 1) :=
  fun x => ⟨(x.1, x.1.foldl update x.2), x.1.length + 1,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Nat.le_refl _⟩

/-- Prefix induction specialised to one input list. The step may use the
fact that the current element and the unprocessed suffix come from that list. -/
theorem foldl_invariant_on (update : S → A → S) (I : List A → S → Prop)
    (xs : List A) (s : S) (init : I [] s)
    (step : ∀ pre a rest state, xs = pre ++ a :: rest → I pre state →
      I (pre ++ [a]) (update state a)) : I xs (xs.foldl update s) := by
  have aux : ∀ rest pre state, xs = pre ++ rest → I pre state →
      I xs (rest.foldl update state) := by
    intro rest
    induction rest with
    | nil =>
      intro pre state h hi
      simpa [h] using hi
    | cons a rest ih =>
      intro pre state h hi
      exact ih (pre ++ [a]) (update state a) (by simpa [List.append_assoc] using h)
        (step pre a rest state h hi)
  exact aux xs [] s rfl init

/-- Standard prefix induction when the transition needs no suffix information. -/
theorem foldl_invariant (update : S → A → S) (I : List A → S → Prop)
    (xs : List A) (s : S) (init : I [] s)
    (step : ∀ pre state a, I pre state → I (pre ++ [a]) (update state a)) :
    I xs (xs.foldl update s) :=
  foldl_invariant_on update I xs s init (fun pre a _ state _ => step pre state a)

/-- Derive a specification from the invariant for a single input-dependent
prefix, including any facts about its remaining suffix. -/
theorem solves_fold_on (update : S → A → S) (I : (List A × S) → List A → S → Prop)
    {goal : (List A × S) → (List A × S) → Prop}
    (init : ∀ x, I x [] x.2)
    (step : ∀ x pre a rest state, x.1 = pre ++ a :: rest → I x pre state →
      I x (pre ++ [a]) (update state a))
    (finish : ∀ x state, I x x.1 state → goal x (x.1, state)) :
    (fold update).Solves goal (fun x => x.1.length + 1) := by
  intro x
  exact ⟨(x.1, x.1.foldl update x.2), _, ⟨rfl, rfl⟩,
    finish x _ (foldl_invariant_on update (I x) x.1 x.2 (init x) (step x)), Nat.le_refl _⟩

theorem solves_fold (update : S → A → S) (I : (List A × S) → List A → S → Prop)
    {goal : (List A × S) → (List A × S) → Prop}
    (init : ∀ x, I x [] x.2)
    (step : ∀ x pre state a, I x pre state → I x (pre ++ [a]) (update state a))
    (finish : ∀ x state, I x x.1 state → goal x (x.1, state)) :
    (fold update).Solves goal (fun x => x.1.length + 1) :=
  solves_fold_on update I init (fun x pre a _ state _ => step x pre state a) finish

/-- Traverse left to right, emitting one element and updating the accumulator
at each position. The emitted list has the same length as its input. -/
def scanResult (update : S → A → S × B) : List A → S → List B × S
  | [], s => ([], s)
  | a :: rest, s =>
    let next := update s a
    let out := scanResult update rest next.1
    (next.2 :: out.1, out.2)

def scan (update : S → A → S × B) : Kernel (List A × S) (List B × S) where
  run x y k := y = scanResult update x.1 x.2 ∧ k = x.1.length + 1

theorem scanResult_length (update : S → A → S × B) (xs : List A) (s : S) :
    (scanResult update xs s).1.length = xs.length := by
  induction xs generalizing s <;> simp [scanResult, *]

theorem scanResult_state (update : S → A → S × B) (xs : List A) (s : S) :
    (scanResult update xs s).2 = xs.foldl (fun state a => (update state a).1) s := by
  induction xs generalizing s <;> simp [scanResult, *]

theorem scan_correct (update : S → A → S × B) :
    (scan update).Solves (fun x y => y = scanResult update x.1 x.2 ∧ y.1.length = x.1.length ∧
      y.2 = x.1.foldl (fun state a => (update state a).1) x.2) (fun x => x.1.length + 1) :=
  fun x => ⟨scanResult update x.1 x.2, _, ⟨rfl, rfl⟩,
    ⟨rfl, scanResult_length .., scanResult_state ..⟩, Nat.le_refl _⟩

/-- Prefix induction for a scan, tracking its already emitted elements as well
as the accumulator and consumed input. -/
theorem scanResult_invariant_on (update : S → A → S × B)
    (I : List A → List B → S → Prop) (xs : List A) (s : S) (init : I [] [] s)
    (step : ∀ pre a rest out state, xs = pre ++ a :: rest → I pre out state →
      I (pre ++ [a]) (out ++ [(update state a).2]) (update state a).1) :
    I xs (scanResult update xs s).1 (scanResult update xs s).2 := by
  have aux : ∀ rest pre out state, xs = pre ++ rest → I pre out state →
      I xs (out ++ (scanResult update rest state).1) (scanResult update rest state).2 := by
    intro rest
    induction rest with
    | nil =>
      intro pre out state h hi
      simpa [scanResult, h] using hi
    | cons a rest ih =>
      intro pre out state h hi
      have hs := ih (pre ++ [a]) (out ++ [(update state a).2]) (update state a).1
        (by simpa [List.append_assoc] using h) (step pre a rest out state h hi)
      simpa [scanResult, List.append_assoc] using hs
  simpa using aux xs [] [] s rfl init

theorem solves_scan_on (update : S → A → S × B)
    (I : (List A × S) → List A → List B → S → Prop)
    {goal : (List A × S) → (List B × S) → Prop}
    (init : ∀ x, I x [] [] x.2)
    (step : ∀ x pre a rest out state, x.1 = pre ++ a :: rest → I x pre out state →
      I x (pre ++ [a]) (out ++ [(update state a).2]) (update state a).1)
    (finish : ∀ x out state, I x x.1 out state → goal x (out, state)) :
    (scan update).Solves goal (fun x => x.1.length + 1) := by
  intro x
  exact ⟨scanResult update x.1 x.2, _, ⟨rfl, rfl⟩,
    finish x _ _ (scanResult_invariant_on update (I x) x.1 x.2 (init x) (step x)), Nat.le_refl _⟩

theorem solves_scan (update : S → A → S × B)
    (I : (List A × S) → List A → List B → S → Prop)
    {goal : (List A × S) → (List B × S) → Prop}
    (init : ∀ x, I x [] [] x.2)
    (step : ∀ x pre a out state, I x pre out state →
      I x (pre ++ [a]) (out ++ [(update state a).2]) (update state a).1)
    (finish : ∀ x out state, I x x.1 out state → goal x (out, state)) :
    (scan update).Solves goal (fun x => x.1.length + 1) :=
  solves_scan_on update I init (fun x pre a _ out state _ => step x pre a out state) finish

end Engine.Kernel
