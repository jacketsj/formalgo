import Engine.RationalReplayUpdateWork

/-! The complete replay update preserves the old coordinate
count. Every guarded scalar replacement remains within the
retained cap. The final floor is subject to the same guard,
so even arbitrary finite controller paths retain a uniform
field envelope through successive history replays. -/

namespace Engine.RationalWords.ReplayUpdate

open Engine

-- Sketch: The final floor scan writes one existing row per
-- coordinate index. Its output array has the old length.
theorem output_length (x : Input) : (output x).2.length=(old x).length := by
  have aux (p : FloorFold.Env) (s : ScatterFold.Acc) (is : List Nat) :
      (is.foldl (FloorFold.step p) s).2.length=s.2.length := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih =>
      rw [List.foldl_cons,ih]
      simp [FloorFold.step]
  change (FloorFold.output (floorInput x)).2.2.length=(old x).length
  unfold FloorFold.output
  rw [aux]
  exact floor_count x

-- Sketch: Initial floor cells satisfy the preceding guarded
-- division's cap. Each succeeding floor replacement fits
-- that same public bound and untouched entries retain it.
theorem output_fields (x : Input) (B : Nat) (hc : Guard.cap (cap x)≤B)
    (h : ∀ a ∈ old x, WordMetric.Fits B a) : ∀ a ∈ (output x).2, WordMetric.Fits B a := by
  have hp : ∀ a ∈ (floorInput x).2.2, WordMetric.Fits B a := floor_fields x B hc h
  have aux (p : FloorFold.Env) (hp : Guard.cap p.1≤B) (s : ScatterFold.Acc) (is : List Nat)
      (hs : ∀ a ∈ s.2, WordMetric.Fits B a) : ∀ a ∈ (is.foldl (FloorFold.step p) s).2, WordMetric.Fits B a := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih =>
      rw [List.foldl_cons]
      apply ih
      intro a ha
      change a ∈ s.2.set i (FloorGuard.run (FloorFold.request ((p,s),i))).2 at ha
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact hs a ha
      · have hw := FloorGuard.run_within (FloorFold.request ((p,s),i))
        have hn := hw.1.trans hp
        have hd := hw.2.trans hp
        obtain ⟨h₁,h₂⟩ := FixedGrid.part_le_magnitude (FloorGuard.run (FloorFold.request ((p,s),i))).2.1
        exact WordMetric.prod (WordMetric.prod (WordMetric.nat (h₁.trans hn)) (WordMetric.nat (h₂.trans hn))) (WordMetric.nat hd)
  exact aux (floorInput x).1 hc (floorInput x).2 _ hp

-- Sketch: Each scatter stage and the final floor retain or
-- lower the incoming success flag, which is initialized to
-- one at each independently guarded update.
theorem output_flag (x : Input) : (output x).1≤1 := by
  have hfold {P : Type} (step : P → ScatterFold.Acc → Nat → ScatterFold.Acc)
      (h : ∀ p s i, (step p s i).1 ≤ s.1) (p : P) (s : ScatterFold.Acc) (is : List Nat) :
      (is.foldl (step p) s).1 ≤ s.1 := by
    induction is generalizing s with
    | nil => exact le_rfl
    | cons i is ih => rw [List.foldl_cons]; exact (ih _).trans (h _ _ _)
  have hscatter {P : Type} (size : P → Nat) (term : P → Nat → ScatterFold.Update) (z : ScatterFold.Input P) :
      (ScatterFold.output size term z).2.1 ≤ z.2.1 := hfold (ScatterFold.step term) (fun _ _ _ => min_le_left _ _) _ _ _
  have ha : (afterBase x).1.2.1≤1 := hscatter _ _ _
  have he : (afterEndpoint x).1.2.1≤1 := (hscatter _ _ _).trans ((min_le_right _ _).trans ha)
  have hd : (afterDiv x).1.2.1≤1 := (hscatter _ _ _).trans he
  have hf : (FloorFold.output (floorInput x)).2.1 ≤ (floorInput x).2.1 := hfold FloorFold.step (fun _ _ _ => min_le_left _ _) _ _ _
  exact hf.trans hd

end Engine.RationalWords.ReplayUpdate
